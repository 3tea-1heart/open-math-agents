import OMAReductions.R_Erdos1059_erdos_1059_R2
import Mathlib
/-! Adapted from Johan Land, https://github.com/beetree/math_erdos_1059
   Prime avoidance for a sparse set of shifts (2026).
   Changes: specialized, pruned, combined and ported to Lean 4.33.1.
   Shortened local names for the single-file limit.

   在辅助素数的单位群上构造筛权 R²。若某个位移的差没有辅助素因子，
   则该项的筛权由相应的余项 Ri² 控制。wou 给出余项的二阶矩上界，
   wor 给出主项的二阶矩下界。woq 利用原始特征和的均值估计，将两类矩
   从单位群转移到素数。wAv 汇集这些界，wnt 用加权平均选出所需的素数。 -/
/- Truncated sieve, local moments, finite Fourier expansion and transfer to primes.
   Adapted from the Lean formalization by Johan Land, Copyright (c) 2026 Johan Land. All rights reserved.
   Apache License 2.0 for the attributed moment estimates.
   Includes adapted Rankin bounds from OpenAI, Improved Long Gaps Between Primes,
   commit 03a1190, Apache 2.0. The two analytic inputs are explicit hypotheses.
   We only need windows with mass in [X/2,5X]. -/
section
open OMA.R_Erdos1059_erdos_1059_R2

-- Parameters
section
namespace Erdos1059.Parameters
open Real Filter Asymptotics Topology
noncomputable def x (X : ℝ) : ℝ := Real.log X
noncomputable def z (X : ℝ) : ℝ := (x X) ^ 100
noncomputable def y (X : ℝ) : ℝ := Real.exp (x X / (Real.log (x X)) ^ 5)
noncomputable def D (X : ℝ) : ℝ := X ^ ((1 : ℝ) / 100)
noncomputable def beta (X : ℝ) : ℝ := 1 / Real.log (y X)
noncomputable def u (X : ℝ) : ℝ := Real.log (D X) / Real.log (y X)
noncomputable def wM (X : ℝ) : ℝ :=
  Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2 + (x X) ^ (-(86 : ℝ))
theorem wis (X : ℝ) : Real.log (y X) = x X / (Real.log (x X)) ^ 5 := by
  unfold y
  exact Real.log_exp _
theorem wkR {X : ℝ} (hX : 0 < X) : Real.log (D X) = x X / 100 := by
  unfold D x
  rw [Real.log_rpow hX]
  ring
theorem u_eq {X : ℝ} (hX : 0 < X) (hx : 0 < x X) :
    u X = (Real.log (x X)) ^ 5 / 100 := by
  unfold u
  rw [wkR hX, wis]
  have wBB : x X ≠ 0 := hx.ne'
  field_simp
theorem wfj (X : ℝ) : u X = Real.log (D X) * beta X := by
  unfold u beta
  ring
theorem wgA : ∀ᶠ X in atTop, 0 < x X :=
  Real.tendsto_log_atTop.eventually_gt_atTop 0
theorem won : ∀ᶠ X in atTop, 0 < Real.log (x X) :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0
theorem wft : ∀ᶠ X in atTop, 0 < z X := by
  filter_upwards [wgA] with X hx
  unfold z
  positivity
theorem wgu : ∀ᶠ X in atTop, 0 < D X := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  unfold D
  positivity
theorem wfr : ∀ᶠ X in atTop, 0 < beta X := by
  filter_upwards [wgA, won] with X hx hlogx
  unfold beta
  rw [wis]
  positivity
theorem wbl : Tendsto x atTop atTop :=
  Real.tendsto_log_atTop
theorem wlJ : Tendsto (fun X ↦ Real.log (x X)) atTop atTop :=
  Real.tendsto_log_atTop.comp wbl
theorem wcK : Tendsto z atTop atTop := by
  unfold z
  have h : Tendsto (fun t : ℝ ↦ t ^ 100) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 100 ≠ 0)
  exact h.comp wbl
theorem wlH : Tendsto D atTop atTop := by
  unfold D
  exact tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)
lemma wlI (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t / (Real.log t) ^ n) atTop atTop := by
  have wcq := (tendsto_exp_div_pow_atTop n).comp Real.tendsto_log_atTop
  have h_eq : (fun t : ℝ ↦ t / (Real.log t) ^ n) =ᶠ[atTop]
      (fun t : ℝ ↦ Real.exp (Real.log t) / (Real.log t) ^ n) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.exp_log ht]
  exact wcq.congr' h_eq.symm
theorem wzx : Tendsto (fun X ↦ Real.log (y X)) atTop atTop := by
  have h_eq : (fun X ↦ Real.log (y X)) = (fun X ↦ x X / (Real.log (x X)) ^ 5) := by
    ext X; exact wis X
  rw [h_eq]
  exact (wlI 5).comp wbl
theorem wzE : Tendsto y atTop atTop := by
  have h_eq : y =ᶠ[atTop] (fun X ↦ Real.exp (Real.log (y X))) := by
    filter_upwards with X; unfold y; rw [Real.log_exp]
  refine Tendsto.congr' h_eq.symm (Real.tendsto_exp_atTop.comp wzx)
theorem wlK : Tendsto u atTop atTop := by
  have hu : u =ᶠ[atTop] fun X ↦ (Real.log (x X)) ^ 5 / 100 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop 0] with X hX hx
    exact u_eq (by linarith) hx
  refine Tendsto.congr' hu.symm ?_
  have h5 : Tendsto (fun t : ℝ ↦ t ^ 5 / 100) atTop atTop := by
    have hp : Tendsto (fun t : ℝ ↦ t ^ 5) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 5 ≠ 0)
    exact hp.atTop_div_const (by norm_num : (0 : ℝ) < 100)
  exact h5.comp wlJ
theorem wjo : ∀ᶠ X in atTop, z X < y X := by
  have wqN := (wlI 6).comp Real.tendsto_log_atTop
  have h_ev := wqN.eventually_gt_atTop 100
  filter_upwards [h_ev, Real.tendsto_log_atTop.eventually_gt_atTop 1] with X hX hx
  unfold z y
  have wpR : 100 < x X / (Real.log (x X)) ^ 6 := hX
  have whW : 0 < Real.log (x X) := Real.log_pos (by unfold x; exact hx)
  have wjU : 0 < (Real.log (x X)) ^ 5 := pow_pos whW 5
  have wrR : 0 < (Real.log (x X)) ^ 6 := pow_pos whW 6
  have weC : 100 * (Real.log (x X)) ^ 6 < x X := by
    rwa [lt_div_iff₀ wrR] at wpR
  rw [← Real.log_lt_log_iff (by positivity) (Real.exp_pos _)]
  rw [Real.log_exp, Real.log_pow]
  norm_cast
  have h_eq : (100 : ℝ) * Real.log (x X) = 100 * (Real.log (x X)) ^ 6 / (Real.log (x X)) ^ 5 := by
    have : (Real.log (x X)) ^ 5 ≠ 0 := wjU.ne'
    field_simp
  rw [h_eq]
  exact div_lt_div_of_pos_right weC wjU
theorem wjn : ∀ᶠ X in atTop, y X < X := by
  have wry := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 1
  filter_upwards [wry, eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 1] with X hlogx hX hx
  unfold y
  have wpS : X = Real.exp (x X) := by
    unfold x; rw [Real.exp_log (by linarith)]
  conv_rhs => rw [wpS]
  rw [Real.exp_lt_exp]
  have wrQ : 1 < (Real.log (x X)) ^ 5 := one_lt_pow₀ hlogx (by norm_num : 5 ≠ 0)
  have wcs : 0 < x X := by unfold x; linarith
  have : x X / (Real.log (x X)) ^ 5 < x X / 1 := by
    apply div_lt_div_of_pos_left wcs zero_lt_one wrQ
  simpa using this
theorem wjl {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∀ᶠ X in atTop, ∀ k ≤ K X, (k : ℝ) ≤ x X := by
  have wG := (isLittleO_iff.mp hK) (c := 1) zero_lt_one
  filter_upwards [wG, Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hX wug
  intro k hk
  have wcE : (k : ℝ) ≤ (K X : ℝ) := Nat.cast_le.mpr hk
  simp only [Real.norm_eq_abs] at hX
  rw [abs_of_pos wug] at hX
  have : (K X : ℝ) ≤ x X := by
    unfold x
    linarith [le_trans (le_abs_self _) hX]
  linarith
theorem wji {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X in atTop, ∀ k ≤ K X, C * (k : ℝ) * beta X ≤ u X / 2 := by
  by_cases hC0 : C = 0
  · subst hC0
    have hu := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0
    filter_upwards [hu, Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)] with X hlogx hx hX
    intro k _
    simp only [MulZeroClass.zero_mul]
    have wvN : 0 < u X := by
      unfold u
      have hlogD : 0 < Real.log (D X) := by
        unfold D
        rw [Real.log_rpow (by linarith)]
        positivity
      have hlogy : 0 < Real.log (y X) := by
        unfold y
        rw [Real.log_exp]
        have wcs : 0 < x X := by unfold x; linarith
        positivity
      positivity
    linarith
  · have Cpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have eps_pos : 0 < 1 / (200 * C) := by positivity
    have wG := (isLittleO_iff.mp hK) (c := 1 / (200 * C)) eps_pos
    have wpT := Real.tendsto_log_atTop.eventually_gt_atTop 1
    filter_upwards [wG, wpT, eventually_gt_atTop (1 : ℝ)] with X hX wvU hX1
    intro k hk
    simp only [Real.norm_eq_abs] at hX
    have wvW : 0 < Real.log X := Real.log_pos hX1
    rw [abs_of_pos wvW] at hX
    have wpE : (K X : ℝ) ≤ (1 / (200 * C)) * x X := by
      unfold x
      linarith [le_trans (le_abs_self _) hX]
    have wBs : (k : ℝ) ≤ (1 / (200 * C)) * x X :=
      le_trans (Nat.cast_le.mpr hk) wpE
    have hlogD : Real.log (D X) = x X / 100 := by
      unfold D x
      rw [Real.log_rpow (by linarith)]
      ring
    have wsF : u X = Real.log (D X) * beta X := by
      unfold u beta
      ring
    rw [wsF, hlogD]
    have wcR : 0 < beta X := by
      unfold beta y
      rw [Real.log_exp]
      have wcs : 0 < x X := by unfold x; linarith
      have whW : 0 < Real.log (x X) := by
        have : 1 < x X := by unfold x; exact wvU
        exact Real.log_pos this
      positivity
    have wAV : C * (k : ℝ) ≤ (x X / 100) / 2 := by
      have : C * (k : ℝ) ≤ C * ((1 / (200 * C)) * x X) := by gcongr
      have wew : C * ((1 / (200 * C)) * x X) = x X / 200 := by
        field_simp
      linarith [this, wew]
    calc
      C * (k : ℝ) * beta X ≤ ((x X / 100) / 2) * beta X := by gcongr
      _ = (x X / 100 * beta X) / 2 := by ring
theorem wzy {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    Tendsto (fun X ↦ 2 * (K X : ℝ) * Real.log (D X) / z X) atTop (𝓝 0) := by
  have h_eq : (fun X ↦ 2 * (K X : ℝ) * Real.log (D X) / z X) =ᶠ[atTop]
      (fun X ↦ (1 / 50 : ℝ) * (((K X : ℝ) / x X) * (x X) ^ (-(98 : ℝ)))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop (0 : ℝ)] with X hX hx
    unfold D z
    rw [Real.log_rpow (by linarith)]
    have hlogD : (1 : ℝ) / 100 * Real.log X = x X / 100 := by unfold x; ring
    rw [hlogD]
    have h100 : (x X) ^ 100 = (x X) ^ (100 : ℝ) := (Real.rpow_natCast (x X) 100).symm
    rw [h100]
    have wgV : 2 * (K X : ℝ) * (x X / 100) / (x X) ^ (100 : ℝ) =
        (1 / 50 : ℝ) * (((K X : ℝ) / x X) * ((x X) ^ 2 / (x X) ^ (100 : ℝ))) := by
      have : x X ≠ 0 := hx.ne'
      field_simp
      ring
    rw [wgV]
    congr 2
    have wpb : (x X) ^ 2 = (x X) ^ (2 : ℝ) := (Real.rpow_natCast (x X) 2).symm
    rw [wpb, ← Real.rpow_sub hx]
    congr 1
    norm_num
  refine Tendsto.congr' h_eq.symm ?_
  have wgT : Tendsto (fun X ↦ (K X : ℝ) / x X) atTop (𝓝 0) := by
    rw [← isLittleO_iff_tendsto']
    · exact hK
    · filter_upwards [wbl.eventually_gt_atTop (0 : ℝ)] with X hx wcg
      exact False.elim (hx.ne' wcg)
  have wbq : Tendsto (fun X ↦ (x X) ^ (-(98 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 98)).comp wbl
  have wcB : Tendsto (fun X ↦ ((K X : ℝ) / x X) * (x X) ^ (-(98 : ℝ))) atTop (𝓝 0) := by
    simpa using wgT.mul wbq
  have wjM : Tendsto (fun X ↦ (1 / 50 : ℝ) * (((K X : ℝ) / x X) * (x X) ^ (-(98 : ℝ)))) atTop (𝓝 0) := by
    simpa using wcB.const_mul (1 / 50 : ℝ)
  exact wjM
lemma woD {s : ℝ} (hs : 10 ≤ s) :
    s - (1 / 200 : ℝ) * s ^ 5 ≤ -s := by
  have hs2 : 100 ≤ s ^ 2 := by
    have : 10 ^ 2 ≤ s ^ 2 := by gcongr
    linarith
  have hs4 : 10000 ≤ s ^ 4 := by
    have : (s ^ 2) ^ 2 = s ^ 4 := by ring
    rw [← this]
    have : 100 ^ 2 ≤ (s ^ 2) ^ 2 := by gcongr
    linarith
  have hs5 : 400 * s ≤ s ^ 5 := by
    calc
      400 * s ≤ s ^ 4 * s := by
        have wdT : 0 ≤ s := by linarith
        have : 400 ≤ s ^ 4 := by linarith
        gcongr
      _ = s ^ 5 := by ring
  calc
    s - (1 / 200 : ℝ) * s ^ 5 ≤ s - (1 / 200 : ℝ) * (400 * s) := by
      have : 0 ≤ (1 / 200 : ℝ) := by norm_num
      gcongr
    _ = -s := by ring
lemma wzw :
    Tendsto (fun s : ℝ ↦ Real.exp (s - (1 / 200 : ℝ) * s ^ 5)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) ?_ ?_
  · filter_upwards with s
    positivity
  · filter_upwards [eventually_ge_atTop (10 : ℝ)] with s hs
    exact Real.exp_le_exp_of_le (woD hs)
theorem wzA :
    Tendsto (fun X ↦ x X * Real.exp (-u X / 2)) atTop (𝓝 0) := by
  have wcq := wzw.comp wlJ
  have h_eq : (fun X ↦ x X * Real.exp (-u X / 2)) =ᶠ[atTop]
      (fun X ↦ Real.exp (Real.log (x X) - (1 / 200 : ℝ) * (Real.log (x X)) ^ 5)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop (0 : ℝ)] with X hX hx
    unfold u D y
    rw [Real.log_rpow (by linarith)]
    rw [Real.log_exp]
    have hlogD : (1 : ℝ) / 100 * Real.log X = x X / 100 := by unfold x; ring
    rw [hlogD]
    have h_u : (x X / 100) / (x X / (Real.log (x X)) ^ 5) = (Real.log (x X)) ^ 5 / 100 := by
      have : x X ≠ 0 := hx.ne'
      field_simp
    rw [h_u]
    have : -((Real.log (x X)) ^ 5 / 100) / 2 = -(1 / 200 : ℝ) * (Real.log (x X)) ^ 5 := by ring
    rw [this]
    have wre : x X = Real.exp (Real.log (x X)) := (Real.exp_log hx).symm
    nth_rw 1 [wre]
    rw [← Real.exp_add]
    congr 1
    ring
  exact wcq.congr' h_eq.symm
theorem wzB :
    Tendsto (fun X ↦ x X * (Real.log (D X) / z X) ^ 2) atTop (𝓝 0) := by
  have h_eq : (fun X ↦ x X * (Real.log (D X) / z X) ^ 2) =ᶠ[atTop]
      (fun X ↦ (1 / 10000 : ℝ) * (x X) ^ (-(197 : ℝ))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop (0 : ℝ)] with X hX hx
    unfold D z
    rw [Real.log_rpow (by linarith)]
    have hlogD : (1 : ℝ) / 100 * Real.log X = x X / 100 := by unfold x; ring
    rw [hlogD]
    have whe : (x X / 100) / (x X) ^ 100 = (1 / 100 : ℝ) * (x X) ^ (-(99 : ℝ)) := by
      have h100 : (x X) ^ 100 = (x X) ^ (100 : ℝ) := (Real.rpow_natCast (x X) 100).symm
      rw [h100]
      have wbV : (x X / 100) / (x X) ^ (100 : ℝ) = (1 / 100 : ℝ) * (x X / (x X) ^ (100 : ℝ)) := by ring
      rw [wbV]
      congr 1
      nth_rw 1 [← Real.rpow_one (x X)]
      rw [← Real.rpow_sub hx]
      congr 1
      norm_num
    rw [whe, mul_pow]
    have h_sq : ((x X) ^ (-(99 : ℝ))) ^ 2 = (x X) ^ (-(198 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      congr 1
      norm_num
    rw [h_sq]
    have : (1 / 100 : ℝ) ^ 2 = (1 / 10000 : ℝ) := by norm_num
    rw [this]
    have : x X * ((1 / 10000 : ℝ) * (x X) ^ (-(198 : ℝ))) =
        (1 / 10000 : ℝ) * (x X * (x X) ^ (-(198 : ℝ))) := by ring
    rw [this]
    congr 1
    nth_rw 1 [← Real.rpow_one (x X)]
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  refine Tendsto.congr' h_eq.symm ?_
  have wbq := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 197)
  have wcq := wbq.comp wbl
  simpa using wcq.const_mul (1 / 10000 : ℝ)
theorem wzD :
    Tendsto (fun X ↦ x X * (x X) ^ (-(86 : ℝ))) atTop (𝓝 0) := by
  have h_eq : (fun X ↦ x X * (x X) ^ (-(86 : ℝ))) =ᶠ[atTop]
      (fun X ↦ (x X) ^ (-(85 : ℝ))) := by
    filter_upwards [wbl.eventually_gt_atTop (0 : ℝ)] with X hx
    nth_rw 1 [← Real.rpow_one (x X)]
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  refine Tendsto.congr' h_eq.symm ?_
  have wbq := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 85)
  exact wbq.comp wbl
theorem wzC :
    Tendsto (fun X ↦ x X * wM X) atTop (𝓝 0) := by
  have wcT : (fun X ↦ x X * wM X) = (fun X ↦
      x X * Real.exp (-u X / 2) + x X * (Real.log (D X) / z X) ^ 2 + x X * (x X) ^ (-(86 : ℝ))) := by
    ext X; unfold wM; ring
  rw [wcT]
  have h1 := wzA
  have h2 := wzB
  have h3 := wzD
  simpa using (h1.add h2).add h3
theorem wzz {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    Tendsto (fun X ↦ (K X : ℝ) * wM X) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds wzC ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop (0 : ℝ)] with X hX hx
    unfold wM
    have wfI : 0 ≤ Real.exp (-u X / 2) := (Real.exp_pos _).le
    have h_sq : 0 ≤ (Real.log (D X) / z X) ^ 2 := sq_nonneg _
    have wbq : 0 ≤ (x X) ^ (-(86 : ℝ)) := Real.rpow_nonneg hx.le _
    have wcU : 0 ≤ Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2 + (x X) ^ (-(86 : ℝ)) := by
      linarith
    exact mul_nonneg (Nat.cast_nonneg _) wcU
  · filter_upwards [wjl hK, eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop (0 : ℝ)] with X wvT hX hx
    specialize wvT (K X) (le_refl _)
    unfold wM
    have wfI : 0 ≤ Real.exp (-u X / 2) := (Real.exp_pos _).le
    have h_sq : 0 ≤ (Real.log (D X) / z X) ^ 2 := sq_nonneg _
    have wbq : 0 ≤ (x X) ^ (-(86 : ℝ)) := Real.rpow_nonneg hx.le _
    have wcU : 0 ≤ Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2 + (x X) ^ (-(86 : ℝ)) := by
      linarith
    gcongr
theorem wom {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k ≤ K X, (k : ℝ) * wM X < ε := by
  have weB := wzz hK
  have h_ev := (tendsto_order.mp weB).2 ε hε
  have wsu : ∀ᶠ X in atTop, 0 ≤ wM X := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop (0 : ℝ)] with X hX hx
    unfold wM
    have wfI : 0 ≤ Real.exp (-u X / 2) := (Real.exp_pos _).le
    have h_sq : 0 ≤ (Real.log (D X) / z X) ^ 2 := sq_nonneg _
    have wbq : 0 ≤ (x X) ^ (-(86 : ℝ)) := Real.rpow_nonneg hx.le _
    linarith
  filter_upwards [h_ev, wsu] with X hX htail
  intro k hk
  have wcE : (k : ℝ) ≤ (K X : ℝ) := Nat.cast_le.mpr hk
  calc
    (k : ℝ) * wM X ≤ (K X : ℝ) * wM X := by gcongr
    _ < ε := hX
end Erdos1059.Parameters
end

-- AuxiliaryPrimes
section
open scoped BigOperators
namespace Erdos1059.AuxiliaryPrimes
section Definitions
def wfk (ι : Type*) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  Finset.filter (fun p => p.1 < p.2) Finset.univ
def wiC {ι : Type*} [Fintype ι] (h : ι → ℕ) : ℕ :=
  ∏ i : ι, h i
def wgs {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) : ℕ :=
  ∏ p ∈ wfk ι, Nat.dist (h p.1) (h p.2)
def Delta {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) : ℕ :=
  wiC h * wgs h
end Definitions
section Positivity
end Positivity
section ModuloPrimes
theorem wme (a b c : ℕ) :
    (a : ZMod c) = (b : ZMod c) ↔ c ∣ Nat.dist a b := by
  rcases le_total a b with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    constructor
    · intro h
      have hsub : ((b : ZMod c) - (a : ZMod c)) = 0 := sub_eq_zero.mpr h.symm
      have hcast : ((b : ZMod c) - (a : ZMod c)) = ((b - a : ℕ) : ZMod c) :=
        (Nat.cast_sub hle).symm
      rw [hcast] at hsub
      exact (CharP.cast_eq_zero_iff (ZMod c) c (b - a)).mp hsub
    · intro hdvd
      have hcast : ((b - a : ℕ) : ZMod c) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod c) c (b - a)).mpr hdvd
      have hsub : ((b : ZMod c) - (a : ZMod c)) = ((b - a : ℕ) : ZMod c) :=
        (Nat.cast_sub hle).symm
      rw [← hsub] at hcast
      exact (sub_eq_zero.mp hcast).symm
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
    constructor
    · intro h
      have hsub : ((a : ZMod c) - (b : ZMod c)) = 0 := sub_eq_zero.mpr h
      have hcast : ((a : ZMod c) - (b : ZMod c)) = ((a - b : ℕ) : ZMod c) :=
        (Nat.cast_sub hle).symm
      rw [hcast] at hsub
      exact (CharP.cast_eq_zero_iff (ZMod c) c (a - b)).mp hsub
    · intro hdvd
      have hcast : ((a - b : ℕ) : ZMod c) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod c) c (a - b)).mpr hdvd
      have hsub : ((a : ZMod c) - (b : ZMod c)) = ((a - b : ℕ) : ZMod c) :=
        (Nat.cast_sub hle).symm
      rw [← hsub] at hcast
      exact sub_eq_zero.mp hcast
theorem wwT {ι : Type*} [Fintype ι] [LinearOrder ι] {h : ι → ℕ}
    {q : ℕ} (wbE : ¬(q ∣ Delta h)) (i : ι) :
    ¬(q ∣ h i) := by
  intro hdvd
  apply wbE
  have wtA : q ∣ wiC h :=
    dvd_trans hdvd (Finset.dvd_prod_of_mem h (Finset.mem_univ i))
  exact dvd_mul_of_dvd_left wtA (wgs h)
theorem wyC {ι : Type*} [Fintype ι] [LinearOrder ι] {h : ι → ℕ}
    {q : ℕ} (wbE : ¬(q ∣ Delta h)) {i j : ι} (hij : i ≠ j) :
    (h i : ZMod q) ≠ (h j : ZMod q) := by
  intro heq
  apply wbE
  have wtx : q ∣ wgs h := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmem : (i, j) ∈ wfk ι := by
        rw [wfk, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      have whK : q ∣ Nat.dist (h i) (h j) := (wme (h i) (h j) q).mp heq
      exact dvd_trans whK (Finset.dvd_prod_of_mem (fun p => Nat.dist (h p.1) (h p.2)) hmem)
    · have hmem : (j, i) ∈ wfk ι := by
        rw [wfk, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hgt⟩
      have whK : q ∣ Nat.dist (h j) (h i) :=
        (wme (h j) (h i) q).mp heq.symm
      exact dvd_trans whK (Finset.dvd_prod_of_mem (fun p => Nat.dist (h p.1) (h p.2)) hmem)
  exact dvd_mul_of_dvd_right wtx (wiC h)
theorem wjd {ι : Type*} [Fintype ι] [LinearOrder ι] {h : ι → ℕ}
    {q : ℕ} (hq : q.Prime) (wbE : ¬(q ∣ Delta h)) (i : ι) :
    (h i).Coprime q :=
  ((Nat.Prime.coprime_iff_not_dvd hq).mpr (wwT wbE i)).symm
end ModuloPrimes
section UnitRoots
def weg {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ)
    (q : ℕ) (hq : q.Prime) (wbE : ¬(q ∣ Delta h)) (i : ι) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime (h i) (wjd hq wbE i)
theorem wgl {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ)
    (q : ℕ) (hq : q.Prime) (wbE : ¬(q ∣ Delta h)) (i : ι) :
    (weg h q hq wbE i : ZMod q) = (h i : ZMod q) :=
  ZMod.coe_unitOfCoprime (h i) (wjd hq wbE i)
theorem wmd {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ)
    (q : ℕ) (hq : q.Prime) (wbE : ¬(q ∣ Delta h)) :
    Function.Injective (weg h q hq wbE) := by
  intro i j hij
  by_contra hne
  have wum := wyC wbE hne
  have hval : (weg h q hq wbE i : ZMod q) = (weg h q hq wbE j : ZMod q) := by
    rw [hij]
  rw [wgl, wgl] at hval
  exact wum hval
end UnitRoots
section AuxiliaryPrimesSet
end AuxiliaryPrimesSet
section DeltaBounds
end DeltaBounds
end Erdos1059.AuxiliaryPrimes
end

-- OmittedPrimes
section
open scoped BigOperators
open Erdos1059.AuxiliaryPrimes
namespace Erdos1059.OmittedPrimes
section DivisibilityAndCounting
end DivisibilityAndCounting
section ReciprocalSums
end ReciprocalSums
section PrimeFilters
noncomputable def wfv (z y : ℝ) : Finset ℕ :=
  (Finset.Ioc (Nat.floor z) (Nat.floor y)).filter (fun q => q.Prime ∧ z < (q : ℝ))
noncomputable def wbC (z y : ℝ) (Δ : ℕ) : Finset ℕ :=
  (wfv z y).filter (fun q => ¬(q ∣ Δ))
theorem wkT {z y : ℝ} {q : ℕ} (hy : 0 ≤ y) :
    q ∈ wfv z y ↔ q.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ y := by
  rw [wfv, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_hz, hqy⟩, hprime, hzq⟩
    have wuX : (q : ℝ) ≤ y := by
      calc
        (q : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hqy
        _ ≤ y := Nat.floor_le hy
    exact ⟨hprime, hzq, wuX⟩
  · rintro ⟨hprime, hzq, hqy⟩
    have wuW : q ≤ Nat.floor y := Nat.le_floor hqy
    have wtQ : Nat.floor z < q := by
      rcases le_or_gt 0 z with hz0 | hz0
      · have : (Nat.floor z : ℝ) ≤ z := Nat.floor_le hz0
        exact_mod_cast (show (Nat.floor z : ℝ) < (q : ℝ) by linarith)
      · have : Nat.floor z = 0 := Nat.floor_of_nonpos hz0.le
        rw [this]
        exact hprime.pos
    exact ⟨⟨wtQ, wuW⟩, hprime, hzq⟩
theorem wbN {z y : ℝ} {Δ q : ℕ} (hy : 0 ≤ y) :
    q ∈ wbC z y Δ ↔ q.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ ¬(q ∣ Δ) := by
  rw [wbC, Finset.mem_filter, wkT hy]
  tauto
end PrimeFilters
section OmissionMass
end OmissionMass
section UniformBounds
end UniformBounds
end Erdos1059.OmittedPrimes
end

-- Supports
section
namespace Erdos1059
open scoped BigOperators Classical
structure wa (ι : Type*) (α : Type*) (P : Finset α) where
  supp : ι → Finset α
  pairwise_disjoint : ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → Disjoint (supp i₁) (supp i₂)
  subset_aux : ∀ i, supp i ⊆ P
namespace wa
section Basic
variable {ι α : Type*} {P : Finset α}
theorem ext {s t : wa ι α P} (h : ∀ i, s.supp i = t.supp i) : s = t := by
  cases s; cases t
  congr
  funext i
  exact h i
def empty : wa ι α P where
  supp _ := ∅
  pairwise_disjoint _ _ _ := by simp
  subset_aux _ := Finset.empty_subset _
instance : Inhabited (wa ι α P) := ⟨empty⟩
end Basic
section TotalSupp
variable {ι α : Type*} [DecidableEq α] [Fintype ι] {P : Finset α}
def wd (s : wa ι α P) : Finset α :=
  Finset.biUnion Finset.univ s.supp
theorem wN (s : wa ι α P) : s.wd ⊆ P :=
  Finset.biUnion_subset.mpr (fun i _ => s.subset_aux i)
theorem wcj (s : wa ι α P) (x : α) :
    x ∈ s.wd ↔ ∃ i, x ∈ s.supp i := by
  simp [wd]
end TotalSupp
section Deletion
variable {ι α : Type*} [DecidableEq α] {P : Finset α}
def wi (s : wa ι α P) (R : Finset α) : wa ι α P where
  supp i := s.supp i \ R
  pairwise_disjoint _ _ hne :=
    (s.pairwise_disjoint hne).mono Finset.sdiff_subset Finset.sdiff_subset
  subset_aux i := Finset.sdiff_subset.trans (s.subset_aux i)
@[simp]
theorem wei (s : wa ι α P) (R : Finset α) (i : ι) :
    (s.wi R).supp i = s.supp i \ R := rfl
theorem wzM [Fintype ι] (s : wa ι α P) (R : Finset α) :
    (s.wi R).wd = s.wd \ R := by
  ext x
  simp only [wcj, wei, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hx, hnx⟩
    exact ⟨⟨i, hx⟩, hnx⟩
  · rintro ⟨⟨i, hx⟩, hnx⟩
    exact ⟨i, hx, hnx⟩
end Deletion
section CoordinateAssignment
variable {ι α : Type*} {P : Finset α}
noncomputable def wg (s : wa ι α P) (x : α) : Option ι :=
  if h : ∃ i, x ∈ s.supp i then some (Classical.choose h) else none
theorem wcx (s : wa ι α P) (x : α) (i : ι) :
    s.wg x = some i ↔ x ∈ s.supp i := by
  dsimp [wg]
  split_ifs with h
  · constructor
    · intro heq
      injection heq with heq'
      rw [← heq']
      exact Classical.choose_spec h
    · intro hx
      have hspec := Classical.choose_spec h
      by_cases heq : Classical.choose h = i
      · rw [heq]
      · exfalso
        exact Finset.disjoint_left.mp (s.pairwise_disjoint heq) hspec hx
  · constructor
    · intro heq; contradiction
    · intro hx; exfalso; exact h ⟨i, hx⟩
theorem wgn (s : wa ι α P) (x : α) :
    s.wg x = none ↔ ∀ i, x ∉ s.supp i := by
  dsimp [wg]
  split_ifs with h
  · simp [h]
  · simp only [true_iff]
    intro i hi
    exact h ⟨i, hi⟩
theorem wcn [DecidableEq α] [Fintype ι]
    (s : wa ι α P) (x : α) :
    s.wg x = none ↔ x ∉ s.wd := by
  simp [wgn, wcj]
theorem wgo [DecidableEq α] [Fintype ι]
    (s : wa ι α P) (x : α) :
    s.wg x ≠ none ↔ x ∈ s.wd := by
  rw [ne_eq, wcn, not_not]
end CoordinateAssignment
section DeletedPieces
variable {ι α : Type*} [DecidableEq α] {P : Finset α}
def wcO (s : wa ι α P) (R : Finset α) (i : ι) : Finset α :=
  s.supp i ∩ R
theorem wwG (s : wa ι α P) (R : Finset α) (i : ι) (x : α) :
    x ∈ s.wcO R i ↔ x ∈ R ∧ s.wg x = some i := by
  simp only [wcO, Finset.mem_inter, wcx, and_comm]
theorem wlp (s : wa ι α P) (R : Finset α) (i : ι) :
    (s.wi R).supp i ∪ s.wcO R i = s.supp i := by
  simp only [wei, wcO, Finset.sdiff_union_inter]
end DeletedPieces
section Reconstruction
variable {ι α : Type*} {P : Finset α}
def wdE [DecidableEq ι] (R : Finset α) (σ : α → Option ι) (i : ι) : Finset α :=
  R.filter (fun q => σ q = some i)
theorem wiu [DecidableEq ι] (R : Finset α) (σ : α → Option ι) (i : ι) :
    wdE R σ i ⊆ R :=
  Finset.filter_subset _ _
theorem wwY [DecidableEq ι] (R : Finset α) (σ : α → Option ι) :
    ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → Disjoint (wdE R σ i₁) (wdE R σ i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [wdE, Finset.mem_filter] at hx1 hx2
  have h1 := hx1.2
  have h2 := hx2.2
  rw [h1] at h2
  cases h2
  exact hne rfl
theorem wwZ [DecidableEq ι] (R : Finset α) (σ : α → Option ι)
    (hR : R ⊆ P) (i : ι) :
    wdE R σ i ⊆ P :=
  (wiu R σ i).trans hR
def wxS [DecidableEq α] [DecidableEq ι] (s' : wa ι α P) (R : Finset α)
    (hR : R ⊆ P) (hs' : ∀ i, Disjoint (s'.supp i) R) (σ : α → Option ι) : wa ι α P where
  supp i := s'.supp i ∪ wdE R σ i
  pairwise_disjoint := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨s'.pairwise_disjoint hne, (hs' i₁).mono_right (wiu R σ i₂)⟩,
            ⟨((hs' i₂).mono_right (wiu R σ i₁)).symm,
             wwY R σ hne⟩⟩
  subset_aux i := Finset.union_subset (s'.subset_aux i) (wwZ R σ hR i)
@[simp]
theorem wBF [DecidableEq α] [DecidableEq ι] (s' : wa ι α P) (R : Finset α)
    (hR : R ⊆ P) (hs' : ∀ i, Disjoint (s'.supp i) R) (σ : α → Option ι) (i : ι) :
    (wxS s' R hR hs' σ).supp i = s'.supp i ∪ wdE R σ i := rfl
theorem wyI [DecidableEq α] (s₁ s₂ : wa ι α P)
    (R : Finset α) (wqE : s₁.wi R = s₂.wi R)
    (whc : ∀ q ∈ R, s₁.wg q = s₂.wg q) :
    s₁ = s₂ := by
  apply wa.ext
  intro i
  have h1 : s₁.supp i = (s₁.wi R).supp i ∪ s₁.wcO R i :=
    (s₁.wlp R i).symm
  have h2 : s₂.supp i = (s₂.wi R).supp i ∪ s₂.wcO R i :=
    (s₂.wlp R i).symm
  rw [h1, h2, wqE]
  have hp : s₁.wcO R i = s₂.wcO R i := by
    ext x
    simp only [wwG]
    by_cases hx : x ∈ R
    · simp only [hx, true_and, whc x hx]
    · simp only [hx, false_and]
  rw [hp]
end Reconstruction
section PairEncoding
variable {ι α : Type*} {P : Finset α}
end PairEncoding
section ConductorCoverage
variable {ι α : Type*} {P : Finset α}
def wcM (ι : Type*) :=
  { p : Option ι × Option ι // p ≠ (none, none) }
instance [DecidableEq ι] : DecidableEq (wcM ι) :=
  inferInstanceAs (DecidableEq { p : Option ι × Option ι // p ≠ (none, none) })
instance [Fintype ι] [DecidableEq ι] : Fintype (wcM ι) :=
  inferInstanceAs (Fintype { p : Option ι × Option ι // p ≠ (none, none) })
theorem wmY [Fintype ι] [DecidableEq ι] :
    Fintype.card (wcM ι) = (Fintype.card ι) ^ 2 + 2 * (Fintype.card ι) := by
  change Fintype.card { p : Option ι × Option ι // p ≠ (none, none) } = _
  have hcompl : Fintype.card { p : Option ι × Option ι // p ≠ (none, none) } =
      Fintype.card (Option ι × Option ι) - Fintype.card { p : Option ι × Option ι // p = (none, none) } := by
    exact Fintype.card_subtype_compl (fun p => p = (none, none))
  have hsingleton : Fintype.card { p : Option ι × Option ι // p = (none, none) } = 1 := by
    exact Fintype.card_subtype_eq (none, none)
  have hprod : Fintype.card (Option ι × Option ι) = (Fintype.card ι + 1) * (Fintype.card ι + 1) := by
    simp [Fintype.card_prod, Fintype.card_option]
  rw [hcompl, hsingleton, hprod]
  have hring : (Fintype.card ι + 1) * (Fintype.card ι + 1) =
      (Fintype.card ι) ^ 2 + 2 * (Fintype.card ι) + 1 := by ring
  rw [hring, Nat.add_sub_cancel]
theorem wmZ [Fintype ι] [DecidableEq ι] {k : ℕ} (h : Fintype.card ι ≤ k) :
    Fintype.card (wcM ι) ≤ 3 * k ^ 2 := by
  rw [wmY]
  by_cases hk : k = 0
  · subst hk
    have : Fintype.card ι = 0 := by omega
    simp [this]
  · have : Fintype.card ι ≤ k := h
    have : 1 ≤ k := Nat.pos_of_ne_zero hk
    nlinarith
end ConductorCoverage
section SupportProducts
variable {ι : Type*} {P : Finset ℕ}
def wo (s : wa ι ℕ P) (i : ι) : ℕ :=
  ∏ q ∈ s.supp i, q
def wh [Fintype ι] (s : wa ι ℕ P) : ℕ :=
  ∏ q ∈ s.wd, q
theorem wzL [Fintype ι] (s : wa ι ℕ P) :
    s.wh = ∏ i, s.wo i := by
  dsimp [wh, wo, wd]
  rw [Finset.prod_biUnion]
  intro i₁ _ i₂ _ hne
  exact s.pairwise_disjoint hne
theorem wzI [Fintype ι] (s : wa ι ℕ P) (R : Finset ℕ) :
    (s.wi R).wh ∣ s.wh := by
  dsimp [wh]
  rw [wzM]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun q => q) Finset.sdiff_subset
theorem wzJ [Fintype ι] (s : wa ι ℕ P) (R : Finset ℕ)
    (hpos : 0 < s.wh) :
    (s.wi R).wh ≤ s.wh :=
  Nat.le_of_dvd hpos (wzI s R)
def wcd [Fintype ι] (s : wa ι ℕ P) (D : ℕ) : Prop :=
  s.wh ≤ D
end SupportProducts
end wa
end Erdos1059
end

-- Coefficients
section
namespace Erdos1059
open scoped BigOperators
noncomputable section
def a (B : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then 1 else -(1 / (B * Real.log (d : ℝ)))
@[simp]
theorem a_one (B : ℝ) : a B 1 = 1 := by simp [a]
theorem wfm {B : ℝ} {d : ℕ} (hd : d ≠ 1) :
    a B d = -(1 / (B * Real.log (d : ℝ))) := by simp [a, hd]
@[simp]
theorem wiP (B : ℝ) : |a B 1| = 1 := by simp [a_one]
theorem a_neg {B : ℝ} {d : ℕ} (hB : 0 < B) (hd : 1 < d) : a B d < 0 := by
  rw [wfm (ne_of_gt hd)]
  have whH : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos whH
  have hdenom : 0 < B * Real.log (d : ℝ) := mul_pos hB hlog
  exact neg_neg_of_pos (one_div_pos.mpr hdenom)
theorem wdh {B : ℝ} {d : ℕ} (hB : 0 < B) (hd : 1 < d) :
    |a B d| = 1 / (B * Real.log (d : ℝ)) := by
  have hneg := a_neg hB hd
  rw [abs_of_neg hneg]
  rw [wfm (ne_of_gt hd)]
  ring
theorem wmq {B : ℝ} {d : ℕ}
    (hB : 0 < B) (wki : 1 ≤ d) (wbc : d ≠ 1) : a B d ≤ 0 := by
  have wcr : 1 < d := by omega
  exact le_of_lt (a_neg hB wcr)
theorem wiM {B : ℝ} {d : ℕ} (rho : ℕ → ℝ)
    (hB : 0 < B) (wki : 1 ≤ d) (wbc : d ≠ 1) (hrho : 0 ≤ rho d) :
    a B d * rho d ≤ 0 := by
  have hneg : a B d ≤ 0 := wmq hB wki wbc
  exact mul_nonpos_of_nonpos_of_nonneg hneg hrho
def wl (S : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S.erase 1, rho d / Real.log (d : ℝ)
abbrev B := wl
def wj (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, (a B d) ^ 2 * rho d
abbrev A := wj
def wL (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ) : ℝ :=
  ∑ d ∈ S, (a B d) ^ 2 * rho d * Real.rpow (d : ℝ) gamma
theorem wyS (S : Finset ℕ) (rho : ℕ → ℝ) (B : ℝ)
    (h1 : 1 ∈ S) (hrho1 : rho 1 = 1) (hB : B ≠ 0)
    (hdef : (∑ d ∈ S.erase 1, rho d / Real.log (d : ℝ)) = B) :
    ∑ d ∈ S, a B d * rho d = 0 := by
  rw [← Finset.add_sum_erase S _ h1]
  have hterm1 : a B 1 * rho 1 = 1 := by simp [a_one, hrho1]
  rw [hterm1]
  have hterms : ∀ d ∈ S.erase 1, a B d * rho d = -((rho d / Real.log (d : ℝ)) / B) := by
    intro d hd
    have wbc : d ≠ 1 := Finset.ne_of_mem_erase hd
    rw [wfm wbc]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [Finset.sum_congr rfl hterms]
  rw [Finset.sum_neg_distrib]
  have hsum : (∑ d ∈ S.erase 1, (rho d / Real.log (d : ℝ)) / B) = 1 := by
    calc
      (∑ d ∈ S.erase 1, (rho d / Real.log (d : ℝ)) / B)
        = (∑ d ∈ S.erase 1, rho d / Real.log (d : ℝ)) / B := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ = B / B := by rw [hdef]
      _ = 1 := div_self hB
  rw [hsum]
  ring
theorem wlu (S : Finset ℕ) (rho : ℕ → ℝ)
    (h1 : 1 ∈ S) (hrho1 : rho 1 = 1) (hB : wl S rho ≠ 0) :
    ∑ d ∈ S, a (wl S rho) d * rho d = 0 :=
  wyS S rho (wl S rho) h1 hrho1 hB rfl
theorem wlr (S : Finset ℕ) (rho : ℕ → ℝ) (B : ℝ)
    (h1 : 1 ∈ S) (hrho1 : rho 1 = 1) (wp : ∀ d ∈ S, 0 ≤ rho d) :
    1 ≤ wj B S rho := by
  unfold wj
  rw [← Finset.add_sum_erase S _ h1]
  have hterm1 : (a B 1) ^ 2 * rho 1 = 1 := by simp [a_one, hrho1]
  rw [hterm1]
  have wfO : 0 ≤ ∑ d ∈ S.erase 1, (a B d) ^ 2 * rho d := by
    apply Finset.sum_nonneg
    intro d hd
    have wbx : d ∈ S := Finset.mem_of_mem_erase hd
    exact mul_nonneg (sq_nonneg _) (wp d wbx)
  linarith
theorem wiO {B : ℝ} {e d : ℕ}
    (hB : 0 < B) (he : 1 < e) (hed : e ≤ d) :
    |a B d| ≤ |a B e| := by
  have hd : 1 < d := lt_of_lt_of_le he hed
  rw [wdh hB hd, wdh hB he]
  have whL : 0 < (e : ℝ) := by positivity
  have wtI : (e : ℝ) ≤ (d : ℝ) := by exact_mod_cast hed
  have wch : Real.log (e : ℝ) ≤ Real.log (d : ℝ) :=
    Real.log_le_log whL wtI
  have wcF : B * Real.log (e : ℝ) ≤ B * Real.log (d : ℝ) :=
    mul_le_mul_of_nonneg_left wch (le_of_lt hB)
  have wtF : (1 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have whI : 0 < B * Real.log (e : ℝ) :=
    mul_pos hB (Real.log_pos wtF)
  exact one_div_le_one_div_of_le whI wcF
theorem wmu {B : ℝ} {e d : ℕ}
    (hB : 0 < B) (he : 1 ≤ e) (hd : 0 < d) (hed : e ∣ d)
    (whF : 1 < d → |a B d| ≤ 1) :
    |a B d| ≤ |a B e| := by
  by_cases he1 : e = 1
  · subst he1
    rw [wiP]
    by_cases hd1 : d = 1
    · subst hd1; rw [wiP]
    · have wcr : 1 < d := by omega
      exact whF wcr
  · have wtE : 1 < e := by omega
    have wtJ : e ≤ d := Nat.le_of_dvd hd hed
    exact wiO hB wtE wtJ
theorem wiN {B : ℝ} {d : ℕ}
    (hB : 0 < B) {L : ℝ} (hL : 1 < L) (hBL : 1 ≤ B * Real.log L)
    (hd : L ≤ (d : ℝ)) :
    |a B d| ≤ 1 := by
  have wdR : 1 < (d : ℝ) := hL.trans_le hd
  have wcr : 1 < d := by exact_mod_cast wdR
  rw [wdh hB wcr]
  have wch : Real.log L ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by positivity) hd
  have wcF : B * Real.log L ≤ B * Real.log (d : ℝ) :=
    mul_le_mul_of_nonneg_left wch (le_of_lt hB)
  have whI : 0 < B * Real.log L := by linarith
  have whJ : 1 / (B * Real.log (d : ℝ)) ≤ 1 / (B * Real.log L) :=
    one_div_le_one_div_of_le whI wcF
  have wpn : 1 / (B * Real.log L) ≤ 1 := by
    have := one_div_le_one_div_of_le (zero_lt_one (α := ℝ)) hBL
    simpa using this
  exact whJ.trans wpn
theorem wxt {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, |f i| ≤ |g i|) :
    ∏ i ∈ s, |f i| ≤ ∏ i ∈ s, |g i| := by
  apply Finset.prod_le_prod
  · intro i _
    exact abs_nonneg (f i)
  · intro i hi
    exact h i hi
theorem wnG {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (R : Finset ℕ) (i : ι) :
    (s.wi R).wo i ∣ s.wo i := by
  dsimp [wa.wo, wa.wi]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun q => q) Finset.sdiff_subset
theorem wgp {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (hP : ∀ q ∈ P, 0 < q) (i : ι) :
    0 < s.wo i := by
  dsimp [wa.wo]
  apply Finset.prod_pos
  intro q hq
  exact hP q (s.subset_aux i hq)
theorem wob {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (i : ι) {q : ℕ} (hq : q ∈ s.supp i) :
    q ∣ s.wo i := by
  dsimp [wa.wo]
  exact Finset.dvd_prod_of_mem (fun x => x) hq
theorem wwq {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (i : ι) {q : ℕ} (hq : q ∈ s.supp i)
    (hP : ∀ p ∈ P, 0 < p) :
    q ≤ s.wo i := by
  have hpos : 0 < s.wo i := wgp s hP i
  have hdvd : q ∣ s.wo i := wob s i hq
  exact Nat.le_of_dvd hpos hdvd
theorem wwK {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (i : ι) (hne : s.wo i ≠ 1) :
    (s.supp i).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  apply hne
  dsimp [wa.wo]
  rw [hempty, Finset.prod_empty]
theorem wnK {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (i : ι) {L : ℝ}
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ))
    (hne : s.wo i ≠ 1) :
    L ≤ (s.wo i : ℝ) := by
  obtain ⟨q, hq⟩ := wwK s i hne
  have hqP : q ∈ P := s.subset_aux i hq
  have hLq : L ≤ (q : ℝ) := we q hqP
  have wdS : q ≤ s.wo i := wwq s i hq wI
  have wuP : (q : ℝ) ≤ (s.wo i : ℝ) := by exact_mod_cast wdS
  exact hLq.trans wuP
theorem wmt {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (R : Finset ℕ) (i : ι)
    (B : ℝ) (hB : 0 < B)
    {L : ℝ} (hL : 1 < L) (hBL : 1 ≤ B * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ)) :
    |a B (s.wo i)| ≤ |a B ((s.wi R).wo i)| := by
  have hdvd : (s.wi R).wo i ∣ s.wo i := wnG s R i
  have hpos : 0 < s.wo i := wgp s wI i
  have whL : 1 ≤ (s.wi R).wo i := wgp (s.wi R) wI i
  apply wmu hB whL hpos hdvd
  intro wcr
  have hne : s.wo i ≠ 1 := by omega
  have hge := wnK s i wI we hne
  exact wiN hB hL hBL hge
theorem wxs {ι : Type*} [Fintype ι] {P : Finset ℕ}
    (s : wa ι ℕ P) (R : Finset ℕ)
    (B : ℝ) (hB : 0 < B)
    {L : ℝ} (hL : 1 < L) (hBL : 1 ≤ B * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ)) :
    ∏ i : ι, |a B (s.wo i)| ≤ ∏ i : ι, |a B ((s.wi R).wo i)| := by
  apply wxt Finset.univ
  intro i _
  exact wmt s R i B hB hL hBL wI we
theorem woS {ι : Type*} [Fintype ι] {P : Finset ℕ}
    (s : wa ι ℕ P) (R : Finset ℕ)
    (B : ℝ) (hB : 0 < B)
    {L : ℝ} (hL : 1 < L) (hBL : 1 ≤ B * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ))
    (c : ℝ) (hc : |c| ≤ ∏ i : ι, |a B (s.wo i)|) :
    |c| ≤ ∏ i : ι, |a B ((s.wi R).wo i)| :=
  hc.trans (wxs s R B hB hL hBL wI we)
theorem wmW {α : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset α) (c : α → ℝ) (oneIndex : α)
    (hts : t ⊆ s) (wfL : oneIndex ∈ t)
    (wuu : c oneIndex = 1)
    (hnonpos : ∀ i ∈ s, i ≠ oneIndex → c i ≤ 0)
    (hcancel : ∑ i ∈ s, c i = 0) :
    0 ≤ ∑ i ∈ t, c i ∧ (∑ i ∈ t, c i) ≤ 1 := by
  have hsplit : ∑ i ∈ s, c i = (∑ i ∈ t, c i) + (∑ i ∈ s \ t, c i) := by
    rw [add_comm, Finset.sum_sdiff hts]
  have wvw : ∑ i ∈ s \ t, c i ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hi_s : i ∈ s := (Finset.mem_sdiff.mp hi).1
    have whO : i ∉ t := (Finset.mem_sdiff.mp hi).2
    have weN : i ≠ oneIndex := fun h => whO (h ▸ wfL)
    exact hnonpos i hi_s weN
  have hlower : 0 ≤ ∑ i ∈ t, c i := by
    linarith [hcancel, hsplit, wvw]
  have hupper : (∑ i ∈ t, c i) ≤ 1 := by
    rw [← Finset.add_sum_erase t c wfL, wuu]
    have wBA : ∑ i ∈ t.erase oneIndex, c i ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have hi_t : i ∈ t := Finset.mem_of_mem_erase hi
      have weN : i ≠ oneIndex := Finset.ne_of_mem_erase hi
      exact hnonpos i (hts hi_t) weN
    linarith
  exact ⟨hlower, hupper⟩
theorem wyh {α : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset α) (c : α → ℝ) (oneIndex : α)
    (hts : t ⊆ s) (wfL : oneIndex ∈ t)
    (hnonpos : ∀ i ∈ s, i ≠ oneIndex → c i ≤ 0)
    (hcancel : ∑ i ∈ s, c i = 0) :
    ∑ i ∈ t, c i = ∑ i ∈ s \ t, |c i| := by
  have hsplit : (∑ i ∈ t, c i) + (∑ i ∈ s \ t, c i) = 0 := by
    rw [add_comm, Finset.sum_sdiff hts, hcancel]
  have heq : ∀ i ∈ s \ t, |c i| = - c i := by
    intro i hi
    have hi_s : i ∈ s := (Finset.mem_sdiff.mp hi).1
    have whO : i ∉ t := (Finset.mem_sdiff.mp hi).2
    have weN : i ≠ oneIndex := fun h => whO (h ▸ wfL)
    exact abs_of_nonpos (hnonpos i hi_s weN)
  rw [Finset.sum_congr rfl heq]
  rw [Finset.sum_neg_distrib]
  linarith
theorem wyg (S : Finset ℕ) (T : Finset ℕ) (rho : ℕ → ℝ) (B : ℝ)
    (hTS : T ⊆ S) (h1T : 1 ∈ T) (hB : 0 < B)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hrho1 : rho 1 = 1) (hcancel : ∑ d ∈ S, a B d * rho d = 0) :
    0 ≤ ∑ d ∈ T, a B d * rho d ∧ (∑ d ∈ T, a B d * rho d) ≤ 1 := by
  apply wmW S T (fun d => a B d * rho d) 1 hTS h1T
  · simp [a_one, hrho1]
  · intro d hd wbc
    exact wiM rho hB (wC d hd) wbc (wp d hd)
  · exact hcancel
theorem wyi (S : Finset ℕ) (T : Finset ℕ) (rho : ℕ → ℝ) (B : ℝ)
    (hTS : T ⊆ S) (h1T : 1 ∈ T) (hB : 0 < B)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hcancel : ∑ d ∈ S, a B d * rho d = 0) :
    ∑ d ∈ T, a B d * rho d = ∑ d ∈ S \ T, |a B d * rho d| := by
  apply wyh S T (fun d => a B d * rho d) 1 hTS h1T
  · intro d hd wbc
    exact wiM rho hB (wC d hd) wbc (wp d hd)
  · exact hcancel
def wdj (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (cutoff : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ S.filter (fun (d : ℕ) => (d : ℝ) ≤ cutoff / (m : ℝ) ∧ Nat.Coprime d m),
    a B d * rho d
theorem woe (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (cutoff : ℝ) (m : ℕ)
    (h1 : 1 ∈ S) (hcutoff : 1 ≤ cutoff / (m : ℝ)) (hB : 0 < B)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hrho1 : rho 1 = 1) (hcancel : ∑ d ∈ S, a B d * rho d = 0) :
    0 ≤ wdj B S rho cutoff m ∧ wdj B S rho cutoff m ≤ 1 := by
  unfold wdj
  have hcutoff' : ((1 : ℕ) : ℝ) ≤ cutoff / (m : ℝ) := by simpa using hcutoff
  apply wyg S _ rho B (Finset.filter_subset _ _)
  · rw [Finset.mem_filter]
    exact ⟨h1, hcutoff', Nat.coprime_one_left m⟩
  · exact hB
  · exact wC
  · exact wp
  · exact hrho1
  · exact hcancel
theorem wof (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (cutoff : ℝ) (m : ℕ)
    (h1 : 1 ∈ S) (hcutoff : 1 ≤ cutoff / (m : ℝ)) (hB : 0 < B)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hcancel : ∑ d ∈ S, a B d * rho d = 0) :
    wdj B S rho cutoff m =
      ∑ d ∈ S \ (S.filter (fun (d : ℕ) => (d : ℝ) ≤ cutoff / (m : ℝ) ∧ Nat.Coprime d m)),
        |a B d * rho d| := by
  unfold wdj
  have hcutoff' : ((1 : ℕ) : ℝ) ≤ cutoff / (m : ℝ) := by simpa using hcutoff
  apply wyi S _ rho B (Finset.filter_subset _ _)
  · rw [Finset.mem_filter]
    exact ⟨h1, hcutoff', Nat.coprime_one_left m⟩
  · exact hB
  · exact wC
  · exact wp
  · exact hcancel
end
end Erdos1059
end

-- PrimeProducts
section
namespace Erdos1059
namespace PrimeProducts
open scoped BigOperators
noncomputable section
def wm (q : ℕ) : ℝ := 1 / ((q : ℝ) - 2)
def rho (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, wm q
@[simp]
theorem wfe : rho 1 = 1 := by
  simp [rho]
theorem wfT {q : ℕ} (hq : 3 ≤ q) : 0 < wm q := by
  dsimp [wm]
  have : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
  exact one_div_pos.mpr (by linarith)
theorem wir {q : ℕ} (hq : 3 ≤ q) : 0 ≤ wm q :=
  le_of_lt (wfT hq)
theorem wlm {d : ℕ} (h : ∀ q ∈ d.primeFactors, 3 ≤ q) :
    0 < rho d := by
  dsimp [rho]
  apply Finset.prod_pos
  intro q hq
  exact wfT (h q hq)
theorem wix {d : ℕ} (h : ∀ q ∈ d.primeFactors, 3 ≤ q) :
    0 ≤ rho d :=
  le_of_lt (wlm h)
theorem wed {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    rw [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
  · intro p hp
    exact (hs p hp).squarefree
theorem wyM {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {s : Finset ℕ} (hs : s ⊆ P) :
    Squarefree (∏ p ∈ s, p) :=
  wed (fun p hp => hP p (hs hp))
theorem wyL {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) :=
  wyM hP (subset_rfl)
theorem wls {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {d : ℕ} (hd : d ∈ (∏ p ∈ P, p).divisors) : Squarefree d :=
  (wyL hP).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
theorem wcl {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s :=
  Nat.primeFactors_prod hs
theorem wxc {q : ℕ} (hq : q.Prime) : q.primeFactors = {q} := by
  have hprod : ∏ p ∈ ({q} : Finset ℕ), p = q := Finset.prod_singleton (fun x => x) q
  conv_lhs => rw [← hprod]
  apply Nat.primeFactors_prod
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact hq
theorem wff {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    rho (∏ p ∈ s, p) = ∏ p ∈ s, wm p := by
  dsimp [rho]
  rw [wcl hs]
theorem wiz {q : ℕ} (hq : q.Prime) : rho q = wm q := by
  dsimp [rho]
  rw [wxc hq, Finset.prod_singleton]
theorem wyl {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    rho (a * b) = rho a * rho b := by
  dsimp [rho]
  rw [Nat.primeFactors_mul ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have wuH := Nat.prime_of_mem_primeFactors hpa
    have wid : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
    have wie : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
    have wbL : p ∣ Nat.gcd a b := Nat.dvd_gcd wid wie
    rw [hcop.gcd_eq_one] at wbL
    exact Nat.Prime.not_dvd_one wuH wbL
  exact Finset.prod_union hdisj
theorem wjg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).divisors = P.powerset.image (fun s => ∏ p ∈ s, p) := by
  ext d
  rw [Finset.mem_image]
  constructor
  · intro hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have wbA : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
    have wpH : Squarefree (∏ p ∈ P, p) := wed hP
    have wtm : Squarefree d := wpH.squarefree_of_dvd hdvd
    have weK : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree wtm
    refine ⟨d.primeFactors, ?_, weK⟩
    rw [Finset.mem_powerset]
    rw [← Nat.primeFactors_prod hP]
    exact Nat.primeFactors_mono hdvd (ne_of_gt wbA)
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_powerset] at hs
    have wpG : ∏ p ∈ P, p ≠ 0 := (Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'
    have hdvd : ∏ p ∈ s, p ∣ ∏ p ∈ P, p := Finset.prod_dvd_prod_of_subset s P (fun p => p) hs
    exact Nat.mem_divisors.mpr ⟨hdvd, wpG⟩
theorem wxA (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
  intro s hs t ht heq
  dsimp at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hs ht
  have wbM : ∀ p ∈ s, p.Prime := fun p hp => hP p (hs hp)
  have wdz : ∀ p ∈ t, p.Prime := fun p hp => hP p (ht hp)
  have h1 := Nat.primeFactors_prod wbM
  have h2 := Nat.primeFactors_prod wdz
  rw [heq] at h1
  exact h1.symm.trans h2
theorem wym {P : Finset ℕ} (wb : ∀ p ∈ P, p.Prime)
    (we : ∀ p ∈ P, 3 ≤ p) {d : ℕ} (hd : d ∈ (∏ p ∈ P, p).divisors) :
    0 < rho d := by
  apply wlm
  intro q hq
  have wcX : q ∣ d := Nat.dvd_of_mem_primeFactors hq
  have weS : q ∣ ∏ p ∈ P, p := wcX.trans (Nat.dvd_of_mem_divisors hd)
  have wbA : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (wb p hp).pos)
  have weV : q ∈ P := by
    rw [← Nat.primeFactors_prod wb]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, weS, ne_of_gt wbA⟩
  exact we q weV
theorem wbP {P : Finset ℕ} (wb : ∀ p ∈ P, p.Prime)
    (we : ∀ p ∈ P, 3 ≤ p) {d : ℕ} (hd : d ∈ (∏ p ∈ P, p).divisors) :
    0 ≤ rho d :=
  le_of_lt (wym wb we hd)
theorem wyj {ι : Type*} {P : Finset ℕ}
    (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime) (i : ι) :
    rho (s.wo i) = ∏ p ∈ s.supp i, wm p := by
  dsimp [wa.wo]
  have wvB : ∀ p ∈ s.supp i, p.Prime := fun p hp => hP p (s.subset_aux i hp)
  exact wff wvB
theorem wln {ι : Type*} [DecidableEq ι] [Fintype ι] {P : Finset ℕ}
    (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime) :
    rho s.wh = ∏ i : ι, rho (s.wo i) := by
  dsimp [wa.wh]
  have wvI : ∀ p ∈ s.wd, p.Prime := fun p hp =>
    hP p (s.wN hp)
  rw [wff wvI]
  dsimp [wa.wd]
  rw [Finset.prod_biUnion]
  · congr 1 with i
    exact (wyj s hP i).symm
  · intro i₁ _ i₂ _ hne
    exact s.pairwise_disjoint hne
@[simp]
theorem wxv : (∏ p ∈ (∅ : Finset ℕ), p) = 1 :=
  Finset.prod_empty
@[simp]
theorem wAD : (1 : ℕ).divisors = {1} :=
  Nat.divisors_one
theorem wea {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    1 ∈ (∏ p ∈ P, p).divisors := by
  have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
  exact Nat.mem_divisors.mpr ⟨one_dvd _, ne_of_gt hpos⟩
theorem wec {P : Finset ℕ} (wb : ∀ p ∈ P, p.Prime)
    (we : ∀ p ∈ P, 5 ≤ p) (B : ℝ) :
    1 ≤ wj B (∏ p ∈ P, p).divisors rho := by
  have h1 : 1 ∈ (∏ p ∈ P, p).divisors := wea wb
  have wp : ∀ d ∈ (∏ p ∈ P, p).divisors, 0 ≤ rho d :=
    fun d hd => wbP wb (fun p hp => by have := we p hp; omega) hd
  exact wlr (∏ p ∈ P, p).divisors rho B h1 wfe wp
end
end PrimeProducts
end Erdos1059
end

-- SupportEnumeration
section
namespace Erdos1059
open scoped BigOperators Classical
namespace wa
section Enumeration
variable {ι α : Type*} {P : Finset α}
noncomputable def wfi (s : wa ι α P) (q : P) : Option ι :=
  s.wg q.val
theorem wzG [DecidableEq α] :
    Function.Injective (wfi (ι := ι) (α := α) (P := P)) := by
  intro s t h
  apply wa.ext
  intro i
  ext x
  by_cases hxP : x ∈ P
  · let q : P := ⟨x, hxP⟩
    have hq : wfi s q = wfi t q := congrFun h q
    dsimp [wfi] at hq
    rw [← wcx s x i, ← wcx t x i]
    rw [hq]
  · constructor
    · intro hx
      exact False.elim (hxP (s.subset_aux i hx))
    · intro hx
      exact False.elim (hxP (t.subset_aux i hx))
instance wAG [Finite ι] [DecidableEq α] : Finite (wa ι α P) :=
  Finite.of_injective wfi wzG
noncomputable instance wAH [Fintype ι] [DecidableEq α] :
    Fintype (wa ι α P) :=
  Fintype.ofFinite (wa ι α P)
end Enumeration
section CommonSupportAssignment
variable {ι α : Type*} [Fintype ι] [DecidableEq α] {P : Finset α}
noncomputable def wbo {S : Finset α} (s : wa ι α P) (hs : s.wd = S)
    (q : Subtype (· ∈ S)) : ι :=
  (s.wg q.val).get (by
    rw [Option.isSome_iff_ne_none, wa.wgo, hs]
    exact q.2)
theorem wfp {S : Finset α} (s : wa ι α P) (hs : s.wd = S)
    (q : Subtype (· ∈ S)) :
    s.wg q.val = some (wbo s hs q) := by
  dsimp [wbo]
  exact (Option.some_get _).symm
theorem wlR {S : Finset α} (s₁ s₂ : wa ι α P)
    (hs₁ : s₁.wd = S) (hs₂ : s₂.wd = S)
    (h : wbo s₁ hs₁ = wbo s₂ hs₂) : s₁ = s₂ := by
  apply wa.ext
  intro i
  ext x
  by_cases hxS : x ∈ S
  · let q : Subtype (· ∈ S) := ⟨x, hxS⟩
    have hq : wbo s₁ hs₁ q = wbo s₂ hs₂ q := congrFun h q
    have h1 : s₁.wg x = some (wbo s₁ hs₁ q) := wfp s₁ hs₁ q
    have h2 : s₂.wg x = some (wbo s₂ hs₂ q) := wfp s₂ hs₂ q
    rw [← wcx, ← wcx]
    rw [h1, h2, hq]
  · constructor
    · intro hx
      have : x ∈ s₁.wd := by rw [wcj]; exact ⟨i, hx⟩
      rw [hs₁] at this
      exact False.elim (hxS this)
    · intro hx
      have : x ∈ s₂.wd := by rw [wcj]; exact ⟨i, hx⟩
      rw [hs₂] at this
      exact False.elim (hxS this)
end CommonSupportAssignment
end wa
end Erdos1059
end

-- LocalFactors
section
namespace Erdos1059
open scoped BigOperators
namespace Local
variable {Ω 𝕜 : Type*} [Fintype Ω] [DecidableEq Ω] [Field 𝕜]
def wc (f : Ω → 𝕜) : 𝕜 := (∑ x, f x) / Fintype.card Ω
def delta (a x : Ω) : 𝕜 := if x = a then 1 else 0
def wX (a x : Ω) : 𝕜 :=
  (1 - (Fintype.card Ω : 𝕜) * delta a x) / ((Fintype.card Ω : 𝕜) - 1)
@[simp] theorem wlz (a : Ω) : ∑ x, (delta a x : 𝕜) = 1 := by
  simp [delta]
@[simp] theorem wlA (a : Ω) (f : Ω → 𝕜) :
    ∑ x, delta a x * f x = f a := by
  simp [delta, ite_mul]
omit [Fintype Ω] in
theorem wnR (a x : Ω) : (delta a x : 𝕜) ^ 2 = delta a x := by
  simp only [delta]
  split_ifs <;> norm_num
omit [Fintype Ω] in
theorem wnQ {a b : Ω} (hab : a ≠ b) (x : Ω) :
    (delta a x : 𝕜) * delta b x = 0 := by
  simp only [delta]
  split_ifs <;> simp_all
theorem wiS (a : Ω) : wc (wX a : Ω → 𝕜) = 0 := by
  simp [wc, wX, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
theorem wzb (a : Ω) (f : Ω → 𝕜) :
    (∑ x, wX a x * f x) =
      ((∑ x, f x) - (Fintype.card Ω : 𝕜) * f a) /
        ((Fintype.card Ω : 𝕜) - 1) := by
  simp only [wX, div_mul_eq_mul_div, sub_mul, one_mul, mul_assoc]
  simp [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
theorem wjr (a x : Ω) :
    (wX a x : 𝕜) ^ 2 =
      (1 + ((Fintype.card Ω : 𝕜) ^ 2 - 2 * Fintype.card Ω) * delta a x) /
        ((Fintype.card Ω : 𝕜) - 1) ^ 2 := by
  rw [wX, div_pow]
  congr 1
  have h := wnR (𝕜 := 𝕜) a x
  linear_combination (Fintype.card Ω : 𝕜) ^ 2 * h
theorem wjq {a b : Ω} (hab : a ≠ b) (x : Ω) :
    (wX a x : 𝕜) * wX b x =
      (1 - (Fintype.card Ω : 𝕜) * delta a x -
        (Fintype.card Ω : 𝕜) * delta b x) /
        ((Fintype.card Ω : 𝕜) - 1) ^ 2 := by
  simp only [wX, div_mul_div_comm, ← pow_two]
  congr 1
  have h := wnQ (𝕜 := 𝕜) hab x
  linear_combination (Fintype.card Ω : 𝕜) ^ 2 * h
variable [CharZero 𝕜]
theorem wmK (hN : 1 < Fintype.card Ω) (a : Ω) :
    wc (fun x => (wX a x : 𝕜) ^ 2) = 1 / ((Fintype.card Ω : 𝕜) - 1) := by
  have hN0 : (Fintype.card Ω : 𝕜) ≠ 0 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 0)
  have hN1 : (Fintype.card Ω : 𝕜) - 1 ≠ 0 := by
    have : (Fintype.card Ω : 𝕜) ≠ 1 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 1)
    exact sub_ne_zero.mpr this
  simp only [wc, wjr, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, wlz, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN0, hN1]
  ring
theorem wmH (hN : 1 < Fintype.card Ω) {a b : Ω} (hab : a ≠ b) :
    wc (fun x => (wX a x : 𝕜) * wX b x) =
      -(1 / ((Fintype.card Ω : 𝕜) - 1)) ^ 2 := by
  have hN0 : (Fintype.card Ω : 𝕜) ≠ 0 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 0)
  have hN1 : (Fintype.card Ω : 𝕜) - 1 ≠ 0 := by
    have : (Fintype.card Ω : 𝕜) ≠ 1 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 1)
    exact sub_ne_zero.mpr this
  simp only [wc, wjq hab, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, wlz, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN0, hN1]
  ring
theorem wmJ (hN : 1 < Fintype.card Ω)
    (a : Ω) (f : Ω → 𝕜) (hf : ∑ x, f x = 0) :
    wc (fun x => wX a x * f x) = -f a / ((Fintype.card Ω : 𝕜) - 1) := by
  have hN0 : (Fintype.card Ω : 𝕜) ≠ 0 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 0)
  have hN1 : (Fintype.card Ω : 𝕜) - 1 ≠ 0 := by
    have : (Fintype.card Ω : 𝕜) ≠ 1 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 1)
    exact sub_ne_zero.mpr this
  rw [wc, wzb, hf]
  field_simp [hN0, hN1]
  ring
theorem wmL (hN : 1 < Fintype.card Ω)
    (a : Ω) (f : Ω → 𝕜) (hf : ∑ x, f x = 0) :
    wc (fun x => wX a x ^ 2 * f x) =
      ((Fintype.card Ω : 𝕜) - 2) * f a / ((Fintype.card Ω : 𝕜) - 1) ^ 2 := by
  have hN0 : (Fintype.card Ω : 𝕜) ≠ 0 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 0)
  have hN1 : (Fintype.card Ω : 𝕜) - 1 ≠ 0 := by
    have : (Fintype.card Ω : 𝕜) ≠ 1 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 1)
    exact sub_ne_zero.mpr this
  simp only [wc, wjr, div_mul_eq_mul_div, add_mul, one_mul, mul_assoc,
    ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, wlA, hf, zero_add]
  field_simp [hN0, hN1]
theorem wmI (hN : 1 < Fintype.card Ω)
    {a b : Ω} (hab : a ≠ b) (f : Ω → 𝕜) (hf : ∑ x, f x = 0) :
    wc (fun x => wX a x * wX b x * f x) =
      -(f a + f b) / ((Fintype.card Ω : 𝕜) - 1) ^ 2 := by
  have hN0 : (Fintype.card Ω : 𝕜) ≠ 0 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 0)
  have hN1 : (Fintype.card Ω : 𝕜) - 1 ≠ 0 := by
    have : (Fintype.card Ω : 𝕜) ≠ 1 := by exact_mod_cast (by omega : Fintype.card Ω ≠ 1)
    exact sub_ne_zero.mpr this
  simp only [wc, wjq hab, div_mul_eq_mul_div, sub_mul, one_mul,
    mul_assoc, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, wlA, hf]
  field_simp [hN0, hN1]
  ring
end Local
end Erdos1059
end

-- GramBound
section
namespace Erdos1059
open scoped BigOperators
theorem wxR {ι : Type*} (s : Finset ι)
    (K : ι → ι → ℝ) (c : ι → ℝ) (C : ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ C) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * (c i * c j)) ≤ C * ∑ i ∈ s, c i ^ 2 := by
  have hterm : ∀ i ∈ s, ∀ j ∈ s,
      K i j * (c i * c j) ≤ K i j * (c i ^ 2 + c j ^ 2) / 2 := by
    intro i hi j hj
    have hsq := sq_nonneg (c i - c j)
    have hh := mul_le_mul_of_nonneg_left
      (show c i * c j ≤ (c i ^ 2 + c j ^ 2) / 2 by nlinarith) (hK i hi j hj)
    nlinarith
  have hswap : (∑ i ∈ s, ∑ j ∈ s, K i j * c j ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, K i j * c i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsymm j hj i hi]
  calc
    (∑ i ∈ s, ∑ j ∈ s, K i j * (c i * c j)) ≤
        ∑ i ∈ s, ∑ j ∈ s, K i j * (c i ^ 2 + c j ^ 2) / 2 :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = ∑ i ∈ s, (∑ j ∈ s, K i j) * c i ^ 2 := by
      simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hswap]
      simp only [← Finset.sum_mul]
      ring
    _ ≤ ∑ i ∈ s, C * c i ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
    _ = C * ∑ i ∈ s, c i ^ 2 := (Finset.mul_sum ..).symm
theorem wmx {ι : Type*} (s : Finset ι)
    (G : ι → ι → ℝ) (c : ι → ℝ) (C : ℝ)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, G i j = G j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |G i j| ≤ C) :
    (∑ i ∈ s, ∑ j ∈ s, |G i j * (c i * c j)|) ≤ C * ∑ i ∈ s, c i ^ 2 := by
  have h := wxR s (fun i j => |G i j|) (fun i => |c i|) C
    (fun _ _ _ _ => abs_nonneg _) (fun i hi j hj => congrArg abs (hsymm i hi j hj)) hrow
  simpa only [abs_mul, sq_abs] using h
theorem wlG {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (c : ι → ℝ) (C : ℝ)
    (hsymm : ∀ i j, g i j = g j i)
    (hrow : ∀ i, ∑ j, |g i j| ≤ C) :
    (∑ i, ∑ j, |c i * c j * g i j|) ≤ C * ∑ i, c i ^ 2 := by
  have h := wmx Finset.univ g c C
    (fun i _ j _ => hsymm i j) (fun i _ => hrow i)
  simpa only [mul_comm] using h
theorem wzt {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (c : ι → ℝ) (C : ℝ)
    (hsymm : ∀ i j, g i j = g j i)
    (hrow : ∀ i, ∑ j, |g i j| ≤ C) :
    |∑ i, ∑ j, c i * c j * g i j| ≤ C * ∑ i, c i ^ 2 := by
  calc
    |∑ i, ∑ j, c i * c j * g i j|
        ≤ ∑ i, |∑ j, c i * c j * g i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i * c j * g i j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ C * ∑ i, c i ^ 2 :=
      wlG g c C hsymm hrow
theorem woX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ℝ) (c : ι → ℝ) (ε : ℝ)
    (hsymm : ∀ i j, g i j = g j i)
    (hrow : ∀ i, ∑ j, |g i j - if i = j then 1 else 0| ≤ ε) :
    |(∑ i, ∑ j, c i * c j * g i j) - ∑ i, c i ^ 2|
      ≤ ε * ∑ i, c i ^ 2 := by
  have he : ∀ i j, (g i j - if i = j then 1 else 0) =
      (g j i - if j = i then 1 else 0) := by
    intro i j
    rw [hsymm i j]
    simp only [eq_comm]
  have h := wzt
    (fun i j => g i j - if i = j then 1 else 0) c ε he hrow
  have heq : (∑ i, ∑ j, c i * c j * (g i j - if i = j then 1 else 0)) =
      (∑ i, ∑ j, c i * c j * g i j) - ∑ i, c i ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_ite, pow_two]
  rw [heq] at h
  exact h
end Erdos1059
end

-- ProductGram
section
namespace Erdos1059
open scoped BigOperators
section ProductGram
variable {Q I : Type*} [Fintype Q] [Fintype I]
  [DecidableEq Q] [DecidableEq I]
def wQ (ρ : Q → ℝ) (a b : Q → I) : ℝ :=
  ∏ q, if a q = b q then 1 else -ρ q
def wu (ρ : Q → ℝ) : ℝ :=
  ∏ q, (1 + ((Fintype.card I : ℝ) - 1) * ρ q)
omit [Fintype I] [DecidableEq Q] in
theorem wli (ρ : Q → ℝ) (a b : Q → I) :
    wQ ρ a b = wQ ρ b a := by
  simp only [wQ, eq_comm]
theorem wwC (r : ℝ) (hr : 0 ≤ r) (a : I) :
    (∑ b : I, |if a = b then (1 : ℝ) else -r|) =
      1 + ((Fintype.card I : ℝ) - 1) * r := by
  have hterm (b : I) :
      |if a = b then (1 : ℝ) else -r| =
        r + (1 - r) * (if a = b then 1 else 0) := by
    by_cases hab : a = b <;> simp [hab, abs_of_nonneg hr]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  ring
theorem wxO (ρ : Q → ℝ) (hρ : ∀ q, 0 ≤ ρ q)
    (a : Q → I) :
    (∑ b : Q → I, |wQ ρ a b|) = wu (I := I) ρ := by
  calc
    (∑ b : Q → I, |wQ ρ a b|)
        = ∑ b : Q → I, ∏ q, |if a q = b q then (1 : ℝ) else -ρ q| := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.abs_prod _ _
    _ = ∏ q, ∑ i : I, |if a q = i then (1 : ℝ) else -ρ q| :=
      (Fintype.prod_sum (fun q i => |if a q = i then (1 : ℝ) else -ρ q|)).symm
    _ = wu (I := I) ρ := by
      unfold wu
      apply Finset.prod_congr rfl
      intro q _
      exact wwC (ρ q) (hρ q) (a q)
theorem wlj {J : Type*} [Fintype J]
    (ρ : Q → ℝ) (hρ : ∀ q, 0 ≤ ρ q) (a : Q → I)
    (e : J → (Q → I)) (he : Function.Injective e) :
    (∑ j, |wQ ρ a (e j)|) ≤ wu (I := I) ρ := by
  classical
  calc
    (∑ j, |wQ ρ a (e j)|)
        = ∑ b ∈ Finset.univ.image e, |wQ ρ a b| := by
          rw [Finset.sum_image]
          intro i _ j _ hij
          exact he hij
    _ ≤ ∑ b : Q → I, |wQ ρ a b| :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
    _ = wu (I := I) ρ := wxO ρ hρ a
theorem wxN {J : Type*} [Fintype J]
    (ρ : Q → ℝ) (hρ : ∀ q, 0 ≤ ρ q)
    (e : J → (Q → I)) (he : Function.Injective e) (c : J → ℝ) :
    (∑ i, ∑ j, |c i * c j * wQ ρ (e i) (e j)|) ≤
      wu (I := I) ρ * ∑ i, c i ^ 2 := by
  apply wlG
  · intro i j
    exact wli ρ (e i) (e j)
  · intro i
    exact wlj ρ hρ (e i) e he
theorem wxP {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Q → ℝ) (hρ : ∀ q, 0 ≤ ρ q)
    (e : J → (Q → I)) (he : Function.Injective e) (i : J) :
    (∑ j, |wQ ρ (e i) (e j) - if i = j then 1 else 0|) ≤
      wu (I := I) ρ - 1 := by
  have hterm (j : J) :
      |wQ ρ (e i) (e j) - if i = j then 1 else 0| =
        |wQ ρ (e i) (e j)| - if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [wQ]
    · simp [hij]
  calc
    _ = (∑ j, |wQ ρ (e i) (e j)|) - 1 := by
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      simp
    _ ≤ wu (I := I) ρ - 1 :=
      sub_le_sub_right (wlj ρ hρ (e i) e he) 1
theorem wxQ {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Q → ℝ) (hρ : ∀ q, 0 ≤ ρ q)
    (e : J → (Q → I)) (he : Function.Injective e) (c : J → ℝ) :
    |(∑ i, ∑ j, c i * c j * wQ ρ (e i) (e j)) - ∑ i, c i ^ 2| ≤
      (wu (I := I) ρ - 1) * ∑ i, c i ^ 2 := by
  apply woX
  · intro i j
    exact wli ρ (e i) (e j)
  · intro i
    exact wxP ρ hρ e he i
end ProductGram
end Erdos1059
end

-- PrimeCoordinates
section
namespace Erdos1059
open scoped BigOperators
namespace PrimeCoordinate
variable {q : ℕ} [NeZero q]
theorem wyY (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∑ u : (ZMod q)ˣ, χ (u : ZMod q) = 0 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp hχ
  apply eq_zero_of_mul_eq_self_left hb
  calc
    χ (b : ZMod q) * ∑ u : (ZMod q)ˣ, χ (u : ZMod q) =
        ∑ u : (ZMod q)ˣ, χ ((b * u : (ZMod q)ˣ) : ZMod q) := by
      simp [Finset.mul_sum, map_mul]
    _ = ∑ u : (ZMod q)ˣ, χ (u : ZMod q) :=
      Fintype.sum_equiv (Equiv.mulLeft b) _ _ (fun _ => rfl)
theorem wgc (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∑ u : (ZMod q)ˣ, star (χ (u : ZMod q)) = 0 := by
  simpa only [map_sum, map_zero, starRingEnd_apply] using
    congrArg (starRingEnd ℂ) (wyY χ hχ)
theorem wfo (hq : q.Prime) : (Fintype.card (ZMod q)ˣ : ℂ) = (q : ℂ) - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq, Nat.cast_sub hq.one_le]
  simp
theorem wfX (hq : q.Prime) (hlarge : 3 ≤ q) : 1 < Fintype.card (ZMod q)ˣ := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  omega
noncomputable def psi (a x : (ZMod q)ˣ) : ℂ := Local.wX a x
theorem wmN (hq : q.Prime) (hlarge : 3 ≤ q)
    (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Local.wc (fun x => psi a x * star (χ (x : ZMod q))) =
      -star (χ (a : ZMod q)) / ((q : ℂ) - 2) := by
  have h := Local.wmJ (wfX hq hlarge) a
    (fun x : (ZMod q)ˣ => star (χ (x : ZMod q))) (wgc χ hχ)
  have heq : (Fintype.card (ZMod q)ˣ : ℂ) - 1 = (q : ℂ) - 2 := by
    rw [wfo hq]
    ring
  simpa only [psi, heq] using h
theorem wmP (hq : q.Prime) (hlarge : 3 ≤ q)
    (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Local.wc (fun x => psi a x ^ 2 * star (χ (x : ZMod q))) =
      ((q : ℂ) - 3) * star (χ (a : ZMod q)) / ((q : ℂ) - 2) ^ 2 := by
  have h := Local.wmL (wfX hq hlarge) a
    (fun x : (ZMod q)ˣ => star (χ (x : ZMod q))) (wgc χ hχ)
  have heq : (Fintype.card (ZMod q)ˣ : ℂ) - 1 = (q : ℂ) - 2 := by
    rw [wfo hq]
    ring
  have heq' : (Fintype.card (ZMod q)ˣ : ℂ) - 2 = (q : ℂ) - 3 := by
    rw [wfo hq]
    ring
  simpa only [psi, heq, heq'] using h
theorem wmO (hq : q.Prime) (hlarge : 3 ≤ q)
    {a b : (ZMod q)ˣ} (hab : a ≠ b) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Local.wc (fun x => psi a x * psi b x * star (χ (x : ZMod q))) =
      -(star (χ (a : ZMod q)) + star (χ (b : ZMod q))) / ((q : ℂ) - 2) ^ 2 := by
  have h := Local.wmI (wfX hq hlarge) hab
    (fun x : (ZMod q)ˣ => star (χ (x : ZMod q))) (wgc χ hχ)
  have heq : (Fintype.card (ZMod q)ˣ : ℂ) - 1 = (q : ℂ) - 2 := by
    rw [wfo hq]
    ring
  simpa only [psi, heq] using h
end PrimeCoordinate
end Erdos1059
end

-- TupleAverages
section
namespace Erdos1059
open scoped BigOperators Classical
section DependentProduct
variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (Ω : Q → Type*) [∀ q, Fintype (Ω q)]
variable {𝕜 : Type*} [Field 𝕜]
theorem wiU (f : (q : Q) → Ω q → 𝕜) :
    Local.wc (fun x : (q : Q) → Ω q => ∏ q, f q (x q)) = ∏ q, Local.wc (f q) := by
  classical
  dsimp [Local.wc]
  rw [← Fintype.prod_sum]
  rw [Fintype.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]
theorem wmM (f g : (q : Q) → Ω q → 𝕜) :
    Local.wc (fun x : (q : Q) → Ω q => (∏ q, f q (x q)) * ∏ q, g q (x q)) =
      ∏ q, Local.wc (fun y => f q y * g q y) := by
  have h (x : (q : Q) → Ω q) : (∏ q, f q (x q)) * (∏ q, g q (x q)) = ∏ q, (f q (x q) * g q (x q)) := by
    rw [← Finset.prod_mul_distrib]
  simp_rw [h]
  exact wiU Ω (fun q y => f q y * g q y)
end DependentProduct
section LocalBasis
variable {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
def rho (Ω : Type*) [Fintype Ω] (𝕜 : Type*) [Field 𝕜] : 𝕜 :=
  1 / ((Fintype.card Ω : 𝕜) - 1)
noncomputable def wD (root : ι → Ω) (u : Option ι) (x : Ω) (𝕜 : Type*) [Field 𝕜] : 𝕜 :=
  match u with
  | none => 1
  | some i => Local.wX (root i) x
@[simp]
theorem wip (root : ι → Ω) (x : Ω) (𝕜 : Type*) [Field 𝕜] :
    (wD root none x 𝕜) = 1 := rfl
@[simp]
theorem wiq (root : ι → Ω) (i : ι) (x : Ω) (𝕜 : Type*) [Field 𝕜] :
    (wD root (some i) x 𝕜) = Local.wX (root i) x := rfl
theorem wkQ (root : ι → Ω) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [Nonempty Ω] :
    Local.wc (fun x : Ω => (wD root none x 𝕜) * wD root none x 𝕜) = (1 : 𝕜) := by
  dsimp [Local.wc]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card Ω : 𝕜) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
  exact div_self hcard
theorem wwy (root : ι → Ω) (i : ι) (𝕜 : Type*) [Field 𝕜] :
    Local.wc (fun x : Ω => (wD root (some i) x 𝕜) * wD root none x 𝕜) = (0 : 𝕜) := by
  simp only [wiq, wip, mul_one]
  exact Local.wiS (root i)
theorem wwx (root : ι → Ω) (j : ι) (𝕜 : Type*) [Field 𝕜] :
    Local.wc (fun x : Ω => (wD root none x 𝕜) * wD root (some j) x 𝕜) = (0 : 𝕜) := by
  simp only [wip, wiq, one_mul]
  exact Local.wiS (root j)
theorem wwz [DecidableEq ι] (root : ι → Ω) (i j : ι) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (hcard : 1 < Fintype.card Ω) (hinj : Function.Injective root) :
    Local.wc (fun x : Ω => (wD root (some i) x 𝕜) * wD root (some j) x 𝕜) =
      (rho Ω 𝕜) * (if i = j then 1 else -rho Ω 𝕜) := by
  by_cases hij : i = j
  · subst j
    simp only [wD, ite_true, mul_one, ← sq]
    exact Local.wmK hcard (root i)
  · simp only [wD, hij, ite_false]
    have hmul := Local.wmH (𝕜 := 𝕜) hcard (hinj.ne hij)
    have hneg : -(1 / ((Fintype.card Ω : 𝕜) - 1)) ^ 2 = (rho Ω 𝕜) * -rho Ω 𝕜 := by
      dsimp [rho]
      ring
    rw [hmul, hneg]
end LocalBasis
section ProductBasis
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
noncomputable def wf (root : (q : Subtype (· ∈ P)) → ι → ΩP q) (s : wa ι α P)
    (x : (q : Subtype (· ∈ P)) → ΩP q) (𝕜 : Type*) [Field 𝕜] : 𝕜 :=
  ∏ q, wD (root q) (s.wg q.val) (x q) 𝕜
omit [Fintype ι] [DecidableEq ι] in
theorem wiG (root : (q : Subtype (· ∈ P)) → ι → ΩP q) (s t : wa ι α P) :
    Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q =>
      wf ΩP root s x ℝ * wf ΩP root t x ℝ) =
      ∏ q : Subtype (· ∈ P), Local.wc (fun y => (wD (root q) (s.wg q.val) y ℝ) *
        wD (root q) (t.wg q.val) y ℝ) := by
  exact wmM (𝕜 := ℝ) ΩP
    (fun q y => wD (root q) (s.wg q.val) y ℝ)
    (fun q y => wD (root q) (t.wg q.val) y ℝ)
omit [DecidableEq ι] in
theorem wlV
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q) (s t : wa ι α P)
    (hne : s.wd ≠ t.wd) :
    Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q =>
      wf ΩP root s x ℝ * wf ΩP root t x ℝ) = 0 := by
  rw [wiG]
  have hdiff : ∃ x, (x ∈ s.wd ∧ x ∉ t.wd) ∨ (x ∈ t.wd ∧ x ∉ s.wd) := by
    by_contra hc
    apply hne
    ext x
    constructor
    · intro hxs
      by_contra hxnt
      exact hc ⟨x, Or.inl ⟨hxs, hxnt⟩⟩
    · intro hxt
      by_contra hxns
      exact hc ⟨x, Or.inr ⟨hxt, hxns⟩⟩
  obtain ⟨x, ⟨hxs, hxnt⟩ | ⟨hxt, hxns⟩⟩ := hdiff
  · have hxP : x ∈ P := s.wN hxs
    let q₀ : Subtype (· ∈ P) := ⟨x, hxP⟩
    have hnone : t.wg q₀.val = none := by
      rw [wa.wcn]
      exact hxnt
    have hsome : ∃ i, s.wg q₀.val = some i := by
      have wun : s.wg q₀.val ≠ none := by
        rw [wa.wgo]
        exact hxs
      cases heq : s.wg q₀.val with
      | none => contradiction
      | some i => exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := hsome
    apply Finset.prod_eq_zero (Finset.mem_univ q₀)
    rw [hi, hnone]
    exact wwy (root q₀) i ℝ
  · have hxP : x ∈ P := t.wN hxt
    let q₀ : Subtype (· ∈ P) := ⟨x, hxP⟩
    have hnone : s.wg q₀.val = none := by
      rw [wa.wcn]
      exact hxns
    have hsome : ∃ i, t.wg q₀.val = some i := by
      have wun : t.wg q₀.val ≠ none := by
        rw [wa.wgo]
        exact hxt
      cases heq : t.wg q₀.val with
      | none => contradiction
      | some i => exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := hsome
    apply Finset.prod_eq_zero (Finset.mem_univ q₀)
    rw [hnone, hi]
    exact wwx (root q₀) i ℝ
end ProductBasis
section CommonSupportBlock
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
def wlt {S : Finset α} (hSP : S ⊆ P) :
    Subtype (· ∈ S) ≃ { q : Subtype (· ∈ P) // q.val ∈ S } where
  toFun q := ⟨⟨q.val, hSP q.2⟩, q.2⟩
  invFun p := ⟨p.1.val, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem wxC
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    {S : Finset α} (hSP : S ⊆ P)
    (s t : wa ι α P) (hs : s.wd = S) (ht : t.wd = S) :
    (∏ q : Subtype (· ∈ P), Local.wc (fun y =>
      (wD (root q) (s.wg q.val) y ℝ) * wD (root q) (t.wg q.val) y ℝ)) =
    (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
      wQ (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ)
        (wa.wbo s hs) (wa.wbo t ht) := by
  classical
  let F (q : Subtype (· ∈ P)) : ℝ :=
    Local.wc (fun y => (wD (root q) (s.wg q.val) y ℝ) *
      wD (root q) (t.wg q.val) y ℝ)
  let p : Subtype (· ∈ P) → Prop := fun q => q.val ∈ S
  have : DecidablePred p := Classical.decPred _
  have hsplit : (∏ q : Subtype (· ∈ P), F q) =
      (∏ q : Subtype p, F q.1) *
      (∏ q : Subtype (fun x => ¬ p x), F q.1) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
  have hcompl : (∏ q : Subtype (fun x => ¬ p x), F q.1) = 1 := by
    apply Finset.prod_eq_one
    intro ⟨q, hqnot⟩ _
    dsimp [F]
    have weX : s.wg q.val = none := by
      rw [wa.wcn, hs]
      exact hqnot
    have wfa : t.wg q.val = none := by
      rw [wa.wcn, ht]
      exact hqnot
    rw [weX, wfa]
    have := hnonempty q
    exact wkQ (root q) ℝ
  rw [hcompl, mul_one] at hsplit
  rw [hsplit]
  have hequiv : (∏ q : Subtype p, F q.1) =
      ∏ q : Subtype (· ∈ S), F ⟨q.val, hSP q.2⟩ := by
    exact (Fintype.prod_equiv (wlt hSP) (fun q => F ⟨q.val, hSP q.2⟩) (fun q => F q.1) (fun _ => rfl)).symm
  rw [hequiv]
  have hterm (q : Subtype (· ∈ S)) :
      F ⟨q.val, hSP q.2⟩ =
        (rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
          (if wa.wbo s hs q = wa.wbo t ht q then 1
           else -rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) := by
    dsimp [F]
    have wvs : s.wg q.val = some (wa.wbo s hs q) :=
      wa.wfp s hs q
    have wvF : t.wg q.val = some (wa.wbo t ht q) :=
      wa.wfp t ht q
    rw [wvs, wvF]
    exact wwz (root ⟨q.val, hSP q.2⟩)
      (wa.wbo s hs q) (wa.wbo t ht q) ℝ
      (hcard ⟨q.val, hSP q.2⟩) (hroot ⟨q.val, hSP q.2⟩)
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  rfl
theorem wlU
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    {S : Finset α} (hSP : S ⊆ P)
    (s t : wa ι α P) (hs : s.wd = S) (ht : t.wd = S) :
    Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q =>
      wf ΩP root s x ℝ * wf ΩP root t x ℝ) =
    (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
      wQ (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ)
        (wa.wbo s hs) (wa.wbo t ht) := by
  rw [wiG]
  exact wxC ΩP root hroot hcard hnonempty hSP s t hs ht
theorem wAp {J : Type*} [Fintype J]
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    {S : Finset α} (hSP : S ⊆ P)
    (tup : J → wa ι α P) (wbH : ∀ j, (tup j).wd = S)
    (wdC : Function.Injective tup)
    (c : J → ℝ) :
    (∑ i, ∑ j, |c i * c j * Local.wc (fun x => wf ΩP root (tup i) x ℝ * wf ΩP root (tup j) x ℝ)|) ≤
      (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        ∑ i, c i ^ 2 := by
  let ρ : Subtype (· ∈ S) → ℝ := fun q => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ
  have hρ : ∀ q, 0 ≤ ρ q := by
    intro q
    dsimp [ρ, rho]
    apply div_nonneg (by norm_num)
    have : (2 : ℝ) ≤ (Fintype.card (ΩP ⟨q.val, hSP q.2⟩) : ℝ) := by
      exact_mod_cast (hcard ⟨q.val, hSP q.2⟩)
    linarith
  let e : J → (Subtype (· ∈ S) → ι) := fun j => wa.wbo (tup j) (wbH j)
  have he : Function.Injective e := by
    intro i j hij
    exact wdC (wa.wlR (tup i) (tup j) (wbH i) (wbH j) hij)
  have hpair (i j : J) :
      Local.wc (fun x => wf ΩP root (tup i) x ℝ * wf ΩP root (tup j) x ℝ) =
        (∏ q : Subtype (· ∈ S), ρ q) * wQ ρ (e i) (e j) :=
    wlU ΩP root hroot hcard hnonempty hSP (tup i) (tup j)
      (wbH i) (wbH j)
  simp_rw [hpair]
  have hterm (i j : J) :
      |c i * c j * ((∏ q : Subtype (· ∈ S), ρ q) * wQ ρ (e i) (e j))| =
        (∏ q : Subtype (· ∈ S), ρ q) * |c i * c j * wQ ρ (e i) (e j)| := by
    have wcW : 0 ≤ ∏ q : Subtype (· ∈ S), ρ q :=
      Finset.prod_nonneg fun q _ => hρ q
    have : c i * c j * ((∏ q : Subtype (· ∈ S), ρ q) * wQ ρ (e i) (e j)) =
        (∏ q : Subtype (· ∈ S), ρ q) * (c i * c j * wQ ρ (e i) (e j)) := by ring
    rw [this, abs_mul, abs_of_nonneg wcW]
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]
  have hbound := wxN (I := ι) ρ hρ e he c
  have wcW : 0 ≤ ∏ q : Subtype (· ∈ S), ρ q :=
    Finset.prod_nonneg fun q _ => hρ q
  calc
    (∏ q : Subtype (· ∈ S), ρ q) * ∑ i, ∑ j, |c i * c j * wQ ρ (e i) (e j)| ≤
        (∏ q : Subtype (· ∈ S), ρ q) * (wu (I := ι) ρ * ∑ i, c i ^ 2) :=
          mul_le_mul_of_nonneg_left hbound wcW
    _ = (∏ q : Subtype (· ∈ S), ρ q) * wu (I := ι) ρ * ∑ i, c i ^ 2 := by ring
theorem wAq {J : Type*} [Fintype J] [DecidableEq J]
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    {S : Finset α} (hSP : S ⊆ P)
    (tup : J → wa ι α P) (wbH : ∀ j, (tup j).wd = S)
    (wdC : Function.Injective tup)
    (c : J → ℝ) :
    |(∑ i, ∑ j, c i * c j * Local.wc (fun x => wf ΩP root (tup i) x ℝ * wf ΩP root (tup j) x ℝ)) -
      (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) * ∑ i, c i ^ 2| ≤
      (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) - 1) *
        ∑ i, c i ^ 2 := by
  let ρ : Subtype (· ∈ S) → ℝ := fun q => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ
  have hρ : ∀ q, 0 ≤ ρ q := by
    intro q
    dsimp [ρ, rho]
    apply div_nonneg (by norm_num)
    have : (2 : ℝ) ≤ (Fintype.card (ΩP ⟨q.val, hSP q.2⟩) : ℝ) := by
      exact_mod_cast (hcard ⟨q.val, hSP q.2⟩)
    linarith
  let e : J → (Subtype (· ∈ S) → ι) := fun j => wa.wbo (tup j) (wbH j)
  have he : Function.Injective e := by
    intro i j hij
    exact wdC (wa.wlR (tup i) (tup j) (wbH i) (wbH j) hij)
  have hpair (i j : J) :
      Local.wc (fun x => wf ΩP root (tup i) x ℝ * wf ΩP root (tup j) x ℝ) =
        (∏ q : Subtype (· ∈ S), ρ q) * wQ ρ (e i) (e j) :=
    wlU ΩP root hroot hcard hnonempty hSP (tup i) (tup j)
      (wbH i) (wbH j)
  simp_rw [hpair]
  have wcW : 0 ≤ ∏ q : Subtype (· ∈ S), ρ q :=
    Finset.prod_nonneg fun q _ => hρ q
  have hrew : (∑ i, ∑ j, c i * c j * ((∏ q : Subtype (· ∈ S), ρ q) * wQ ρ (e i) (e j))) =
      (∏ q : Subtype (· ∈ S), ρ q) * ∑ i, ∑ j, c i * c j * wQ ρ (e i) (e j) := by
    have h1 (i : J) (j : J) : c i * c j * ((∏ q : Subtype (· ∈ S), ρ q) * wQ ρ (e i) (e j)) =
        (∏ q : Subtype (· ∈ S), ρ q) * (c i * c j * wQ ρ (e i) (e j)) := by ring
    simp_rw [h1, ← Finset.mul_sum]
  rw [hrew, ← mul_sub, abs_mul, abs_of_nonneg wcW]
  have hbound := wxQ (I := ι) ρ hρ e he c
  calc
    (∏ q : Subtype (· ∈ S), ρ q) * |(∑ i, ∑ j, c i * c j * wQ ρ (e i) (e j)) - ∑ i, c i ^ 2| ≤
        (∏ q : Subtype (· ∈ S), ρ q) * ((wu (I := ι) ρ - 1) * ∑ i, c i ^ 2) :=
          mul_le_mul_of_nonneg_left hbound wcW
    _ = (∏ q : Subtype (· ∈ S), ρ q) * (wu (I := ι) ρ - 1) * ∑ i, c i ^ 2 := by ring
end CommonSupportBlock
section PrimeUnitSpecialization
variable {q : ℕ} [NeZero q]
theorem wna (hq : q.Prime) :
    (Fintype.card (ZMod q)ˣ : ℝ) = (q : ℝ) - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have : 1 ≤ q := hq.one_le
  rw [Nat.cast_sub this, Nat.cast_one]
theorem wgb (hq : q.Prime) :
    rho (ZMod q)ˣ ℝ = 1 / ((q : ℝ) - 2) := by
  dsimp [rho]
  have hc := wna hq
  rw [hc]
  congr 1
  ring
end PrimeUnitSpecialization
end Erdos1059
end

-- GlobalMoments
section
open scoped BigOperators Classical
namespace Erdos1059
section LinearAverages
variable {Ω 𝕜 : Type*} [Fintype Ω] [Field 𝕜]
theorem wfn {ι : Type*} (s : Finset ι) (f : ι → Ω → 𝕜) :
    Local.wc (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Local.wc (f i) := by
  dsimp [Local.wc]
  rw [Finset.sum_comm, Finset.sum_div]
theorem wiT (c : 𝕜) (f : Ω → 𝕜) :
    Local.wc (fun x => c * f x) = c * Local.wc f := by
  dsimp [Local.wc]
  rw [← Finset.mul_sum, mul_div_assoc]
end LinearAverages
section GlobalPolynomial
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
variable (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
noncomputable def wba (T : Finset (wa ι α P))
    (c : wa ι α P → ℝ) (x : (q : Subtype (· ∈ P)) → ΩP q) : ℝ :=
  ∑ s ∈ T, c s * wf ΩP root s x ℝ
omit [Fintype ι] [DecidableEq ι] in
theorem wAi (T : Finset (wa ι α P)) (c : wa ι α P → ℝ) :
    Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q => (wba ΩP root T c x) ^ 2) =
      ∑ s ∈ T, ∑ t ∈ T, c s * c t *
        Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ) := by
  dsimp [wba]
  have hsq (x : (q : Subtype (· ∈ P)) → ΩP q) :
      (∑ s ∈ T, c s * wf ΩP root s x ℝ) ^ 2 =
        ∑ s ∈ T, ∑ t ∈ T, (c s * c t) * (wf ΩP root s x ℝ * wf ΩP root t x ℝ) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp_rw [hsq]
  rw [wfn]
  apply Finset.sum_congr rfl
  intro s _
  rw [wfn]
  apply Finset.sum_congr rfl
  intro t _
  rw [wiT]
end GlobalPolynomial
section BlockDecomposition
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
def wk (T : Finset (wa ι α P)) (S : Finset α) : Finset (wa ι α P) :=
  T.filter (fun s => s.wd = S)
noncomputable def wn (s : wa ι α P) : ℝ :=
  ∏ q : Subtype (· ∈ s.wd), rho (ΩP ⟨q.val, s.wN q.2⟩) ℝ
noncomputable def wE (T : Finset (wa ι α P)) (c : wa ι α P → ℝ) : ℝ :=
  ∑ s ∈ T, (c s) ^ 2 * wn ΩP s
omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
lemma wiD {β γ M : Type*} [DecidableEq γ] [AddCommMonoid M]
    (s : Finset β) (g : β → γ) (h : β → M) :
    (∑ x ∈ s, h x) = ∑ y ∈ s.image g, ∑ x ∈ s.filter (fun x => g x = y), h x := by
  exact (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem g) h).symm
omit [DecidableEq ι] in
theorem wlE (T : Finset (wa ι α P))
    (f : wa ι α P → wa ι α P → ℝ)
    (wcg : ∀ s t, s.wd ≠ t.wd → f s t = 0) :
    (∑ s ∈ T, ∑ t ∈ T, f s t) =
      ∑ S ∈ T.image wa.wd,
        ∑ s ∈ wk T S,
          ∑ t ∈ wk T S, f s t := by
  have h1 : (∑ s ∈ T, ∑ t ∈ T, f s t) =
      ∑ S ∈ T.image wa.wd,
        ∑ s ∈ wk T S, ∑ t ∈ T, f s t := by
    exact wiD T wa.wd (fun s => ∑ t ∈ T, f s t)
  rw [h1]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro s hs
  have h2 : (∑ t ∈ T, f s t) =
      ∑ S' ∈ T.image wa.wd,
        ∑ t ∈ wk T S', f s t := by
    exact wiD T wa.wd (fun t => f s t)
  rw [h2]
  have wdy : s.wd = S := (Finset.mem_filter.mp hs).2
  rw [Finset.sum_eq_single_of_mem S hS]
  intro S' hS' hne
  apply Finset.sum_eq_zero
  intro t ht
  have wvG : t.wd = S' := (Finset.mem_filter.mp ht).2
  apply wcg
  rw [wdy, wvG]
  exact hne.symm
omit [DecidableEq ι] [(q : ↥P) → DecidableEq (ΩP q)] in
theorem wlX (T : Finset (wa ι α P)) (c : wa ι α P → ℝ) :
    wE ΩP T c =
      ∑ S ∈ T.image wa.wd,
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
  dsimp [wE, wk]
  exact wiD T wa.wd (fun s => (c s) ^ 2 * wn ΩP s)
omit [DecidableEq ι] [(q : ↥P) → DecidableEq (ΩP q)] in
lemma wly (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    {S : Finset α} (hSP : S ⊆ P) :
    (∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s) =
      (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) * ∑ s ∈ wk T S, (c s) ^ 2 := by
  have h (s : wa ι α P) (hs : s ∈ wk T S) :
      wn ΩP s = ∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ := by
    have wdy : s.wd = S := (Finset.mem_filter.mp hs).2
    dsimp [wn]
    subst wdy
    rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [h s hs]
  ring
end BlockDecomposition
section BlockGramBounds
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
theorem wAm
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    {S : Finset α} (hSP : S ⊆ P) :
    (∑ s ∈ wk T S, ∑ t ∈ wk T S,
      |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)|) ≤
      wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
  let J := {s : wa ι α P // s ∈ wk T S}
  have hsum : (∑ s ∈ wk T S, ∑ t ∈ wk T S,
      |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)|) =
      ∑ i : J, ∑ j : J,
        |c i.val * c j.val * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root j.val x ℝ)| := by
    have h1 (i : J) :
        (∑ j : J, |c i.val * c j.val * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root j.val x ℝ)|) =
          ∑ t ∈ wk T S, |c i.val * c t * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root t x ℝ)| :=
      Finset.sum_attach (wk T S) (fun t => |c i.val * c t * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root t x ℝ)|)
    simp_rw [h1]
    exact (Finset.sum_attach (wk T S) (fun s => ∑ t ∈ wk T S, |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)|)).symm
  rw [hsum]
  let tup : J → wa ι α P := fun i => i.val
  have wbH (i : J) : (tup i).wd = S := (Finset.mem_filter.mp i.2).2
  have wdC : Function.Injective tup := Subtype.val_injective
  have hbound := wAp ΩP root hroot hcard hnonempty hSP tup wbH wdC (fun i => c i.val)
  have wcV : (∑ i : J, (c i.val) ^ 2) = ∑ s ∈ wk T S, (c s) ^ 2 :=
    Finset.sum_attach (wk T S) (fun s => (c s) ^ 2)
  rw [wcV] at hbound
  have hdiag := wly ΩP T c hSP
  calc
    (∑ i : J, ∑ j : J,
        |c i.val * c j.val * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root j.val x ℝ)|) ≤
      (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        ∑ s ∈ wk T S, (c s) ^ 2 := hbound
    _ = wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        ((∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) * ∑ s ∈ wk T S, (c s) ^ 2) := by ring
    _ = wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by rw [hdiag]
theorem wAn
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    {S : Finset α} (hSP : S ⊆ P) :
    |(∑ s ∈ wk T S, ∑ t ∈ wk T S,
        c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)) -
      ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s| ≤
      (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) - 1) *
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
  let J := {s : wa ι α P // s ∈ wk T S}
  have hsum : (∑ s ∈ wk T S, ∑ t ∈ wk T S,
      c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)) =
      ∑ i : J, ∑ j : J,
        c i.val * c j.val * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root j.val x ℝ) := by
    have h1 (i : J) :
        (∑ j : J, c i.val * c j.val * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root j.val x ℝ)) =
          ∑ t ∈ wk T S, c i.val * c t * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root t x ℝ) :=
      Finset.sum_attach (wk T S) (fun t => c i.val * c t * Local.wc (fun x => wf ΩP root i.val x ℝ * wf ΩP root t x ℝ))
    simp_rw [h1]
    exact (Finset.sum_attach (wk T S) (fun s => ∑ t ∈ wk T S, c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ))).symm
  rw [hsum]
  let tup : J → wa ι α P := fun i => i.val
  have wbH (i : J) : (tup i).wd = S := (Finset.mem_filter.mp i.2).2
  have wdC : Function.Injective tup := Subtype.val_injective
  have hbound := wAq ΩP root hroot hcard hnonempty hSP tup wbH wdC (fun i => c i.val)
  have wcV : (∑ i : J, (c i.val) ^ 2) = ∑ s ∈ wk T S, (c s) ^ 2 :=
    Finset.sum_attach (wk T S) (fun s => (c s) ^ 2)
  have hdiag := wly ΩP T c hSP
  have hrew1 : (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) * ∑ i : J, (c i.val) ^ 2 =
      ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
    rw [wcV, hdiag]
  have hrew2 : (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
      (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) - 1) *
      ∑ i : J, (c i.val) ^ 2 =
      (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) - 1) *
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
    rw [wcV]
    calc
      (∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) *
        (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) - 1) *
        ∑ s ∈ wk T S, (c s) ^ 2 =
        (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) - 1) *
          ((∏ q : Subtype (· ∈ S), rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) * ∑ s ∈ wk T S, (c s) ^ 2) := by ring
      _ = (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, hSP q.2⟩) ℝ) - 1) *
          ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by rw [hdiag]
  rw [hrew1] at hbound
  rw [hrew2] at hbound
  exact hbound
end BlockGramBounds
section GlobalBounds
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
omit [DecidableEq ι] in
lemma wR {T : Finset (wa ι α P)} {S : Finset α}
    (hS : S ∈ T.image wa.wd) : S ⊆ P := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hS
  exact s.wN
theorem woV
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    (B : ℝ)
    (hB : ∀ (S : Finset α) (hS : S ∈ T.image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho (ΩP ⟨q.val, wR hS q.2⟩) ℝ) ≤ B) :
    (∑ s ∈ T, ∑ t ∈ T,
      |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)|) ≤
      B * wE ΩP T c := by
  have wcg (s t : wa ι α P) (hne : s.wd ≠ t.wd) :
      |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)| = 0 := by
    rw [wlV ΩP root s t hne, mul_zero, abs_zero]
  rw [wlE T _ wcg]
  have whC (S : Finset α) (hS : S ∈ T.image wa.wd) :
      (∑ s ∈ wk T S, ∑ t ∈ wk T S,
        |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)|) ≤
        B * ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
    have hbound := wAm ΩP root hroot hcard hnonempty T c (wR hS)
    have hB_S := hB S hS
    have hnonneg : 0 ≤ ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
      apply Finset.sum_nonneg
      intro s _
      apply mul_nonneg (sq_nonneg _)
      dsimp [wn]
      apply Finset.prod_nonneg
      intro q _
      dsimp [rho]
      apply div_nonneg (by norm_num)
      have : (2 : ℝ) ≤ (Fintype.card (ΩP ⟨q.val, s.wN q.2⟩) : ℝ) := by
        exact_mod_cast (hcard ⟨q.val, s.wN q.2⟩)
      linarith
    calc
      (∑ s ∈ wk T S, ∑ t ∈ wk T S,
        |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)|) ≤
        wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, (wR hS) q.2⟩) ℝ) *
          ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := hbound
      _ ≤ B * ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s :=
        mul_le_mul_of_nonneg_right hB_S hnonneg
  calc
    (∑ S ∈ T.image wa.wd,
      ∑ s ∈ wk T S, ∑ t ∈ wk T S,
        |c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)|) ≤
      ∑ S ∈ T.image wa.wd,
        B * ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s :=
          Finset.sum_le_sum whC
    _ = B * ∑ S ∈ T.image wa.wd,
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by rw [← Finset.mul_sum]
    _ = B * wE ΩP T c := by rw [wlX]
theorem woW
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    (B : ℝ)
    (hB : ∀ (S : Finset α) (hS : S ∈ T.image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho (ΩP ⟨q.val, wR hS q.2⟩) ℝ) ≤ B) :
    |Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q => (wba ΩP root T c x) ^ 2) -
      wE ΩP T c| ≤
      (B - 1) * wE ΩP T c := by
  have wcg (s t : wa ι α P) (hne : s.wd ≠ t.wd) :
      c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ) = 0 := by
    rw [wlV ΩP root s t hne, mul_zero]
  have wev : Local.wc (fun x => (wba ΩP root T c x) ^ 2) =
      ∑ S ∈ T.image wa.wd,
        ∑ s ∈ wk T S, ∑ t ∈ wk T S,
          c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ) := by
    rw [wAi, wlE T _ wcg]
  have wdP : wE ΩP T c =
      ∑ S ∈ T.image wa.wd,
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s :=
    wlX ΩP T c
  have whC (S : Finset α) (hS : S ∈ T.image wa.wd) :
      |(∑ s ∈ wk T S, ∑ t ∈ wk T S,
          c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)) -
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s| ≤
        (B - 1) * ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
    have hbound := wAn ΩP root hroot hcard hnonempty T c (wR hS)
    have hB_S := hB S hS
    have hnonneg : 0 ≤ ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by
      apply Finset.sum_nonneg
      intro s _
      apply mul_nonneg (sq_nonneg _)
      dsimp [wn]
      apply Finset.prod_nonneg
      intro q _
      dsimp [rho]
      apply div_nonneg (by norm_num)
      have : (2 : ℝ) ≤ (Fintype.card (ΩP ⟨q.val, s.wN q.2⟩) : ℝ) := by
        exact_mod_cast (hcard ⟨q.val, s.wN q.2⟩)
      linarith
    have wpr : wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, (wR hS) q.2⟩) ℝ) - 1 ≤ B - 1 := by
      linarith
    calc
      |(∑ s ∈ wk T S, ∑ t ∈ wk T S,
          c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)) -
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s| ≤
        (wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ΩP ⟨q.val, (wR hS) q.2⟩) ℝ) - 1) *
          ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := hbound
      _ ≤ (B - 1) * ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s :=
        mul_le_mul_of_nonneg_right wpr hnonneg
  calc
    |Local.wc (fun x => (wba ΩP root T c x) ^ 2) - wE ΩP T c| =
      |∑ S ∈ T.image wa.wd,
        ((∑ s ∈ wk T S, ∑ t ∈ wk T S,
            c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)) -
          ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s)| := by
        rw [wev, wdP, ← Finset.sum_sub_distrib]
    _ ≤ ∑ S ∈ T.image wa.wd,
        |(∑ s ∈ wk T S, ∑ t ∈ wk T S,
            c s * c t * Local.wc (fun x => wf ΩP root s x ℝ * wf ΩP root t x ℝ)) -
          ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ T.image wa.wd,
        (B - 1) * ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s :=
          Finset.sum_le_sum whC
    _ = (B - 1) * ∑ S ∈ T.image wa.wd,
        ∑ s ∈ wk T S, (c s) ^ 2 * wn ΩP s := by rw [← Finset.mul_sum]
    _ = (B - 1) * wE ΩP T c := by rw [wdP]
theorem wjw
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    (B : ℝ)
    (hB : ∀ (S : Finset α) (hS : S ∈ T.image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho (ΩP ⟨q.val, wR hS q.2⟩) ℝ) ≤ B) :
    (2 - B) * wE ΩP T c ≤
      Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q => (wba ΩP root T c x) ^ 2) ∧
      Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q => (wba ΩP root T c x) ^ 2) ≤
        B * wE ΩP T c := by
  have hbound := woW ΩP root hroot hcard hnonempty T c B hB
  rw [abs_sub_le_iff] at hbound
  constructor <;> linarith
end GlobalBounds
section RowFactorBounds
variable {Q I : Type*} [Fintype Q] [Fintype I]
theorem wxG (ρ : Q → ℝ) (hρ : ∀ q, 0 ≤ ρ q) (hI : 1 ≤ Fintype.card I) :
    wu (I := I) ρ ≤ Real.exp (((Fintype.card I : ℝ) - 1) * ∑ q, ρ q) := by
  dsimp [wu]
  have hprod : (∏ q : Q, (1 + ((Fintype.card I : ℝ) - 1) * ρ q)) ≤
      ∏ q : Q, Real.exp (((Fintype.card I : ℝ) - 1) * ρ q) := by
    apply Finset.prod_le_prod
    · intro q _
      have : 0 ≤ ((Fintype.card I : ℝ) - 1) * ρ q := by
        apply mul_nonneg
        · have : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hI
          linarith
        · exact hρ q
      linarith
    · intro q _
      rw [add_comm]
      exact Real.add_one_le_exp (((Fintype.card I : ℝ) - 1) * ρ q)
  have hexp : (∏ q : Q, Real.exp (((Fintype.card I : ℝ) - 1) * ρ q)) =
      Real.exp (∑ q : Q, ((Fintype.card I : ℝ) - 1) * ρ q) := by
    rw [← Real.exp_sum]
  rw [hexp, ← Finset.mul_sum] at hprod
  exact hprod
end RowFactorBounds
end Erdos1059
end

-- TruncatedPolynomial
section
namespace Erdos1059
open scoped Classical BigOperators
section Truncated
variable {ι : Type*} [Fintype ι] {P : Finset ℕ}
noncomputable def wt (D : ℕ) : Finset (wa ι ℕ P) :=
  Finset.univ.filter (fun s => s.wcd D)
@[simp]
theorem wwI {D : ℕ} {s : wa ι ℕ P} :
    s ∈ wt (ι := ι) (P := P) D ↔ s.wcd D := by
  simp [wt]
theorem wck {D : ℕ} {s : wa ι ℕ P} :
    s ∈ wt (ι := ι) (P := P) D ↔ s.wh ≤ D :=
  wwI
noncomputable def wx (B : ℝ) (s : wa ι ℕ P) : ℝ :=
  ∏ j : ι, a B (s.wo j)
theorem wgi (B : ℝ) (s : wa ι ℕ P) :
    |wx B s| = ∏ j : ι, |a B (s.wo j)| := by
  dsimp [wx]
  exact Finset.abs_prod _ _
@[simp]
theorem wzP (B : ℝ) :
    wx (ι := ι) (P := P) B (wa.empty (ι := ι) (P := P)) = 1 := by
  dsimp [wx]
  have h (j : ι) : a B ((wa.empty (ι := ι) (P := P)).wo j) = 1 := by
    dsimp [wa.wo, wa.empty]
    exact a_one B
  have heq : ∏ j : ι, a B ((wa.empty (ι := ι) (P := P)).wo j) =
      ∏ j : ι, (1 : ℝ) := Finset.prod_congr rfl (fun j _ => h j)
  rw [heq, Finset.prod_const_one]
variable [DecidableEq ι]
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
variable (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
noncomputable def wee
    (D : ℕ) (B : ℝ)
    (x : (q : Subtype (· ∈ P)) → ΩP q) : ℝ :=
  wba ΩP root (wt (ι := ι) (P := P) D) (wx B) x
noncomputable def wcv
    (D : ℕ) (B : ℝ) : ℝ :=
  wE ΩP (wt (ι := ι) (P := P) D) (wx B)
theorem wxE (i : ι) (f : ι → ℝ) :
    ∏ j : ι, f j = f i * ∏ j : {j : ι // j ≠ i}, f j.val := by
  have heq : ∏ j : ι, f j = f i * ∏ j ∈ Finset.univ.erase i, f j := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  rw [heq]
  congr 1
  exact Finset.prod_subtype (p := fun x => x ≠ i) (Finset.univ.erase i) (fun _ => by simp) f
end Truncated
end Erdos1059
end

-- ResidualPolynomial
section
namespace Erdos1059
open scoped Classical BigOperators
section Residual
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
def wdG (s : wa ι ℕ P) (i : ι) :
    wa {j : ι // j ≠ i} ℕ P where
  supp j := s.supp j.val
  pairwise_disjoint := fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hne =>
    s.pairwise_disjoint (by intro h; apply hne; ext; exact h)
  subset_aux := fun ⟨j, _⟩ => s.subset_aux j
omit [Fintype ι] [DecidableEq ι] in
theorem wiw (s : wa ι ℕ P) (i : ι) (j : {j : ι // j ≠ i}) :
    (wdG s i).supp j = s.supp j.val := rfl
def wbp (i : ι) (t : wa {j : ι // j ≠ i} ℕ P) (U : Finset ℕ) :
    wa ι ℕ P where
  supp j := if h : j = i then (U ∩ P) \ t.wd else t.supp ⟨j, h⟩
  pairwise_disjoint := by
    intro j₁ j₂ hne
    dsimp
    by_cases h1 : j₁ = i
    · have h2 : ¬ j₂ = i := by rintro rfl; exact hne h1
      rw [dif_pos h1, dif_neg h2]
      have hsub : t.supp ⟨j₂, h2⟩ ⊆ t.wd := by
        intro x hx
        rw [wa.wcj]
        exact ⟨⟨j₂, h2⟩, hx⟩
      exact Finset.disjoint_sdiff.symm.mono_right hsub
    · by_cases h2 : j₂ = i
      · rw [dif_neg h1, dif_pos h2]
        have hsub : t.supp ⟨j₁, h1⟩ ⊆ t.wd := by
          intro x hx
          rw [wa.wcj]
          exact ⟨⟨j₁, h1⟩, hx⟩
        exact Finset.disjoint_sdiff.mono_left hsub
      · rw [dif_neg h1, dif_neg h2]
        exact t.pairwise_disjoint (by intro h; apply hne; cases h; rfl)
  subset_aux := by
    intro j
    dsimp
    by_cases h : j = i
    · rw [dif_pos h]
      exact Finset.sdiff_subset.trans Finset.inter_subset_right
    · rw [dif_neg h]
      exact t.subset_aux ⟨j, h⟩
@[simp]
theorem wdl (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) (hU : U ⊆ P) (hdisj : Disjoint U t.wd) :
    (wbp i t U).supp i = U := by
  dsimp [wbp]
  rw [dif_pos rfl]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ⟨⟨hxU, _⟩, _⟩; exact hxU
  · intro hxU
    exact ⟨⟨hxU, hU hxU⟩, Finset.disjoint_left.mp hdisj hxU⟩
@[simp]
theorem wdk (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) {j : ι} (hj : j ≠ i) :
    (wbp i t U).supp j = t.supp ⟨j, hj⟩ := by
  dsimp [wbp]
  rw [dif_neg hj]
@[simp]
theorem wyf (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) :
    wdG (wbp i t U) i = t := by
  apply wa.ext
  rintro ⟨j, hj⟩
  rw [wiw, wdk _ _ _ hj]
theorem wgt (s : wa ι ℕ P) (i : ι) :
    Disjoint (s.supp i) (wdG s i).wd := by
  rw [Finset.disjoint_left]
  intro x hx htot
  rw [wa.wcj] at htot
  obtain ⟨⟨j, hj⟩, hjx⟩ := htot
  rw [wiw] at hjx
  exact Finset.disjoint_left.mp (s.pairwise_disjoint hj.symm) hx hjx
@[simp]
theorem wgB (s : wa ι ℕ P) (i : ι) :
    wbp i (wdG s i) (s.supp i) = s := by
  apply wa.ext
  intro j
  by_cases hj : j = i
  · rw [hj, wdl i _ _ (s.subset_aux i) (wgt s i)]
  · rw [wdk _ _ _ hj, wiw]
theorem wzN (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) (hU : U ⊆ P) (hdisj : Disjoint U t.wd) :
    (wbp i t U).wd = t.wd ∪ U := by
  ext x
  simp only [wa.wcj, Finset.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · rw [h, wdl i t U hU hdisj] at hj
      exact Or.inr hj
    · rw [wdk _ _ _ h] at hj
      exact Or.inl ⟨⟨j, h⟩, hj⟩
  · rintro (⟨⟨j, hj⟩, hjx⟩ | wpP)
    · exact ⟨j, by rw [wdk _ _ _ hj]; exact hjx⟩
    · exact ⟨i, by rw [wdl i t U hU hdisj]; exact wpP⟩
theorem wlO (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) (hU : U ⊆ P) (hdisj : Disjoint U t.wd) :
    (wbp i t U).wh = (∏ q ∈ U, q) * t.wh := by
  dsimp [wa.wh]
  rw [wzN i t U hU hdisj]
  rw [Finset.prod_union hdisj.symm]
  rw [mul_comm]
theorem wzK (s : wa ι ℕ P) (i : ι) :
    s.wh = (∏ q ∈ s.supp i, q) * (wdG s i).wh := by
  have h := wlO i (wdG s i) (s.supp i)
    (s.subset_aux i) (wgt s i)
  rw [wgB s i] at h
  exact h
theorem wnJ (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) (hU : U ⊆ P) (hdisj : Disjoint U t.wd) :
    (wbp i t U).wo i = ∏ q ∈ U, q := by
  dsimp [wa.wo]
  rw [wdl i t U hU hdisj]
theorem wnI (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) (j : {j : ι // j ≠ i}) :
    (wbp i t U).wo j.val = t.wo j := by
  dsimp [wa.wo]
  rw [wdk _ _ _ j.property]
noncomputable def wbQ (i : ι) (t : wa {j : ι // j ≠ i} ℕ P) (D : ℕ) :
    Finset (Finset ℕ) :=
  P.powerset.filter (fun U => Disjoint U t.wd ∧ (∏ q ∈ U, q) * t.wh ≤ D)
theorem wdc {i : ι} {t : wa {j : ι // j ≠ i} ℕ P} {D : ℕ} {U : Finset ℕ} :
    U ∈ wbQ i t D ↔
      U ⊆ P ∧ Disjoint U t.wd ∧ (∏ q ∈ U, q) * t.wh ≤ D := by
  simp [wbQ]
theorem wxz {U : Finset ℕ} (hU : U ⊆ P) (hP : ∀ q ∈ P, 0 < q) :
    0 < ∏ q ∈ U, q := by
  apply Finset.prod_pos
  intro q hq
  exact hP q (hU hq)
theorem wmX
    {i : ι} {t : wa {j : ι // j ≠ i} ℕ P} {D : ℕ}
    (hP : ∀ q ∈ P, 0 < q) (ht : ¬ t.wcd D) :
    wbQ i t D = ∅ := by
  dsimp [wbQ]
  rw [Finset.filter_eq_empty_iff]
  intro U hU
  rw [Finset.mem_powerset] at hU
  simp only [not_and]
  intro _
  dsimp [wa.wcd] at ht
  have wvD : D < t.wh := lt_of_not_ge ht
  have hpos : 0 < ∏ q ∈ U, q := wxz hU hP
  have hprod : D < (∏ q ∈ U, q) * t.wh := by
    calc D < t.wh := wvD
    _ ≤ (∏ q ∈ U, q) * t.wh := Nat.le_mul_of_pos_left _ hpos
  exact not_le_of_gt hprod
theorem wzq (D : ℕ) (coord : ι)
    (F : wa ι ℕ P → ℝ) :
    (∑ s ∈ wt (ι := ι) (P := P) D, F s) =
      ∑ t : wa {j : ι // j ≠ coord} ℕ P,
        ∑ U ∈ wbQ coord t D,
          F (wbp coord t U) := by
  have wqk :
    (∑ s ∈ wt (ι := ι) (P := P) D, F s) =
      ∑ p ∈ (Finset.univ : Finset (wa {j : ι // j ≠ coord} ℕ P)).sigma
        (fun t => wbQ coord t D), F (wbp coord p.1 p.2) := by
    refine Finset.sum_bij'
      (fun s _ => ⟨wdG s coord, s.supp coord⟩)
      (fun p _ => wbp coord p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [wt, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [wdc]
      refine ⟨s.subset_aux coord, wgt s coord, ?_⟩
      rw [← wzK s coord]
      exact hs
    · intro p hp
      rw [Finset.mem_sigma] at hp
      rw [wdc] at hp
      simp only [wt, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [wa.wcd]
      rw [wlO coord p.1 p.2 hp.2.1 hp.2.2.1]
      exact hp.2.2.2
    · intro s _
      exact wgB s coord
    · intro ⟨t, U⟩ hp
      rw [Finset.mem_sigma] at hp
      rw [wdc] at hp
      congr 1
      · exact wyf coord t U
      · exact wdl coord t U hp.2.1 hp.2.2.1
    · intro s _
      dsimp
      congr 1
      exact (wgB s coord).symm
  rw [wqk]
  exact Finset.sum_sigma (Finset.univ : Finset (wa {j : ι // j ≠ coord} ℕ P))
    (fun t => wbQ coord t D) (fun p => F (wbp coord p.1 p.2))
theorem wzQ (B : ℝ) (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P) (U : Finset ℕ)
    (hU : U ⊆ P) (hdisj : Disjoint U t.wd) :
    wx (ι := ι) (P := P) B (wbp i t U) =
      a B (∏ q ∈ U, q) * wx (ι := {j : ι // j ≠ i}) (P := P) B t := by
  dsimp [wx]
  rw [wxE i]
  rw [wnJ i t U hU hdisj]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [wnI i t U j]
variable (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
variable (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
noncomputable def wm (q : ℕ) : ℝ :=
  if hq : q ∈ P then rho (ΩP ⟨q, hq⟩) ℝ else 0
omit [(q : ↥P) → DecidableEq (ΩP q)] in
@[simp]
theorem wkO {q : ℕ} (hq : q ∈ P) :
    wm ΩP q = rho (ΩP ⟨q, hq⟩) ℝ := by
  dsimp [wm]
  simp [hq]
theorem woE {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {a x : Ω} (h : x ≠ a) :
    Local.wX a x = rho Ω ℝ := by
  dsimp [Local.wX, Local.delta, rho]
  simp [h]
theorem wzY (i : ι) (t : wa {j : ι // j ≠ i} ℕ P)
    (U : Finset ℕ) (hU : U ⊆ P) (hdisj : Disjoint U t.wd)
    (x : (q : Subtype (· ∈ P)) → ΩP q)
    (hx : ∀ q : Subtype (· ∈ P), x q ≠ root q i) :
    wf ΩP root (wbp i t U) x ℝ =
      (∏ q ∈ U, wm ΩP q) *
        wf ΩP (fun q ⟨j, _⟩ => root q j) t x ℝ := by
  let s := wbp i t U
  let root_rem : (q : Subtype (· ∈ P)) → {j : ι // j ≠ i} → ΩP q := fun q ⟨j, _⟩ => root q j
  have hfactor (q : Subtype (· ∈ P)) :
      wD (root q) (s.wg q.val) (x q) ℝ =
        (if q.val ∈ U then wm ΩP q.val else 1) *
          wD (root_rem q) (t.wg q.val) (x q) ℝ := by
    by_cases hqU : q.val ∈ U
    · have hsi : s.wg q.val = some i := by
        rw [wa.wcx]
        rw [wdl i t U hU hdisj]
        exact hqU
      have htnone : t.wg q.val = none := by
        rw [wa.wcn]
        exact Finset.disjoint_left.mp hdisj hqU
      rw [hsi, htnone]
      dsimp [wD]
      rw [woE (hx q)]
      rw [wkO ΩP q.property]
      rw [if_pos hqU, mul_one]
    · simp only [hqU, ite_false, one_mul]
      by_cases htot : q.val ∈ t.wd
      · rw [wa.wcj] at htot
        obtain ⟨⟨j, hj⟩, hjq⟩ := htot
        have htcoord : t.wg q.val = some ⟨j, hj⟩ := by
          rw [wa.wcx]; exact hjq
        have hscoord : s.wg q.val = some j := by
          rw [wa.wcx]
          rw [wdk i t U hj]
          exact hjq
        rw [htcoord, hscoord]
        dsimp [wD, root_rem]
      · have htcoord : t.wg q.val = none := by
          rw [wa.wcn]; exact htot
        have hscoord : s.wg q.val = none := by
          rw [wa.wcn]
          intro hsmem
          rw [wa.wcj] at hsmem
          obtain ⟨j, hjq⟩ := hsmem
          by_cases hj : j = i
          · rw [hj, wdl i t U hU hdisj] at hjq
            exact hqU hjq
          · rw [wdk i t U hj] at hjq
            apply htot
            rw [wa.wcj]
            exact ⟨⟨j, hj⟩, hjq⟩
        rw [htcoord, hscoord]
        dsimp [wD]
  have hprod : wf ΩP root s x ℝ =
      (∏ q : Subtype (· ∈ P), (if q.val ∈ U then wm ΩP q.val else 1)) *
        wf ΩP root_rem t x ℝ := by
    dsimp [wf]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    exact hfactor q
  rw [hprod]
  congr 1
  have heq : ∏ q : Subtype (· ∈ P), (if q.val ∈ U then wm ΩP q.val else 1) =
      ∏ q ∈ P, (if q ∈ U then wm ΩP q else 1) := by
    exact (Finset.prod_subtype P (fun _ => Iff.rfl) (fun q => if q ∈ U then wm ΩP q else (1 : ℝ))).symm
  rw [heq]
  rw [← Finset.prod_filter_mul_prod_filter_not P (· ∈ U)]
  have h1 : (P.filter (· ∈ U)) = U := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hU h, h⟩⟩
  have h2 : ∏ q ∈ P.filter (fun x => ¬x ∈ U), (if q ∈ U then wm ΩP q else (1 : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    rw [Finset.mem_filter] at hq
    exact if_neg hq.2
  rw [h2, mul_one, h1]
  apply Finset.prod_congr rfl
  intro q hq
  exact if_pos hq
noncomputable def wZ (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P) (D : ℕ) (B : ℝ) : ℝ :=
  ∑ U ∈ wbQ i t D,
    a B (∏ q ∈ U, q) * ∏ q ∈ U, wm ΩP q
noncomputable def wbr (D : ℕ) (B : ℝ) (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P) : ℝ :=
  wZ ΩP i t D B * wx (ι := {j : ι // j ≠ i}) (P := P) B t
noncomputable def wfd
    (D : ℕ) (B : ℝ) (i : ι)
    (x : (q : Subtype (· ∈ P)) → ΩP q) : ℝ :=
  wba ΩP (fun q ⟨j, _⟩ => root q j)
    (wt (ι := {j : ι // j ≠ i}) (P := P) D)
    (wbr ΩP D B i) x
noncomputable def wga
    (D : ℕ) (B : ℝ) (i : ι)
    (x : (q : Subtype (· ∈ P)) → ΩP q) : ℝ :=
  ∑ t : wa {j : ι // j ≠ i} ℕ P,
    wbr ΩP D B i t * wf ΩP (fun q ⟨j, _⟩ => root q j) t x ℝ
theorem wxZ (D : ℕ) (B : ℝ) (i : ι)
    (hP : ∀ q ∈ P, 0 < q)
    (x : (q : Subtype (· ∈ P)) → ΩP q) :
    wfd ΩP root D B i x = wga ΩP root D B i x := by
  dsimp [wfd, wga, wba]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : wa {j : ι // j ≠ i} ℕ P => t.wcd D)]
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : wa {j : ι // j ≠ i} ℕ P => ¬ t.wcd D),
      wbr ΩP D B i t * wf ΩP (fun q ⟨j, _⟩ => root q j) t x ℝ = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_filter] at ht
    have he : wZ ΩP i t D B = 0 := by
      dsimp [wZ]
      rw [wmX hP ht.2]
      exact Finset.sum_empty
    dsimp [wbr]
    rw [he, zero_mul, zero_mul]
  rw [hzero, add_zero]
  rfl
theorem wzT (D : ℕ) (B : ℝ) (i : ι)
    (x : (q : Subtype (· ∈ P)) → ΩP q)
    (hx : ∀ q : Subtype (· ∈ P), x q ≠ root q i) :
    wee ΩP root D B x = wga ΩP root D B i x := by
  dsimp [wee, wba, wga]
  rw [wzq D i]
  apply Finset.sum_congr rfl
  intro t _
  have hsum : ∑ U ∈ wbQ i t D,
      wx (ι := ι) (P := P) B (wbp i t U) *
        wf ΩP root (wbp i t U) x ℝ =
      (∑ U ∈ wbQ i t D, a B (∏ q ∈ U, q) * ∏ q ∈ U, wm ΩP q) *
        (wx (ι := {j // j ≠ i}) (P := P) B t *
          wf ΩP (fun q ⟨j, _⟩ => root q j) t x ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U hU
    rw [wdc] at hU
    rw [wzQ B i t U hU.1 hU.2.1]
    rw [wzY ΩP root i t U hU.1 hU.2.1 x hx]
    ring
  rw [hsum]
  dsimp [wbr, wZ]
  ring
theorem wzU (D : ℕ) (B : ℝ) (i : ι)
    (hP : ∀ q ∈ P, 0 < q)
    (x : (q : Subtype (· ∈ P)) → ΩP q)
    (hx : ∀ q : Subtype (· ∈ P), x q ≠ root q i) :
    wee ΩP root D B x = wfd ΩP root D B i x := by
  rw [wxZ ΩP root D B i hP x]
  exact wzT ΩP root D B i x hx
omit [(q : ↥P) → DecidableEq (ΩP q)] in
theorem wmw (D : ℕ) (B : ℝ) (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P)
    (whh : 0 ≤ wZ ΩP i t D B)
    (whg : wZ ΩP i t D B ≤ 1) :
    |wbr ΩP D B i t| ≤
      ∏ j : {j : ι // j ≠ i}, |a B (t.wo j)| := by
  dsimp [wbr]
  rw [abs_mul]
  rw [abs_of_nonneg whh]
  rw [wgi]
  calc wZ ΩP i t D B * ∏ j : {j : ι // j ≠ i}, |a B (t.wo j)|
    _ ≤ 1 * ∏ j : {j : ι // j ≠ i}, |a B (t.wo j)| := by
      apply mul_le_mul_of_nonneg_right whg
      exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    _ = ∏ j : {j : ι // j ≠ i}, |a B (t.wo j)| := by ring
end Residual
end Erdos1059
end

-- CRT
section
namespace Erdos1059
open scoped BigOperators Classical
section Positivity
instance wBC {ι : Type*} [Fintype ι] (a : ι → ℕ) [h : ∀ i, NeZero (a i)] :
    NeZero (∏ i, a i) := by
  refine ⟨?_⟩
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact (h i).out
theorem wxv : (∏ q ∈ (∅ : Finset ℕ), q) = 1 :=
  Finset.prod_empty
instance wBD : Subsingleton (ZMod 1)ˣ :=
  inferInstance
instance wBE : Unique (ZMod 1)ˣ :=
  inferInstance
end Positivity
section Coprimality
theorem wcJ (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q) :
    Pairwise (Function.onFun Nat.Coprime (fun q : Subtype (· ∈ P) => q.val)) := by
  intro q₁ q₂ hne
  dsimp [Function.onFun]
  have wuo : q₁.val ≠ q₂.val := Subtype.val_injective.ne hne
  exact (Nat.coprime_primes (hP q₁.val q₁.2) (hP q₂.val q₂.2)).2 wuo
theorem wnN (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) (hlt : ∀ q ∈ P, q < p) :
    Nat.Coprime p (∏ q ∈ P, q) := by
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  have wK := hP q hq
  have weU := hlt q hq
  exact Nat.coprime_of_lt_prime (ne_of_gt wK.pos) weU hp
theorem wiv (P : Finset ℕ) :
    (∏ q : Subtype (· ∈ P), q.val) = ∏ q ∈ P, q :=
  Finset.prod_coe_sort (s := P) (fun x => x)
end Coprimality
section CRT
variable {ι : Type*} [Fintype ι]
variable (a : ι → ℕ)
variable (coprime : Pairwise (Function.onFun Nat.Coprime a))
noncomputable def wgq :
    ZMod (∏ i, a i) ≃+* ((i : ι) → ZMod (a i)) :=
  ZMod.prodEquivPi a coprime
theorem wnO (b : ZMod (∏ i, a i)) (i : ι) :
    wgq a coprime b i =
      ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (ZMod (a i)) b :=
  ZMod.prodEquivPi_apply a coprime b i
noncomputable def wbn :
    (ZMod (∏ i, a i))ˣ ≃* ((i : ι) → (ZMod (a i))ˣ) :=
  (Units.mapEquiv (wgq a coprime).toMulEquiv).trans MulEquiv.piUnits
theorem wgr (u : (ZMod (∏ i, a i))ˣ) (i : ι) :
    ((wbn a coprime u i : (ZMod (a i))ˣ) : ZMod (a i)) =
      ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (ZMod (a i)) (u : ZMod (∏ i, a i)) := by
  change (wgq a coprime (u : ZMod (∏ i, a i))) i = _
  exact wnO a coprime (u : ZMod (∏ i, a i)) i
theorem wnP (u : (ZMod (∏ i, a i))ˣ) (n : ℕ)
    (hu : (u : ZMod (∏ i, a i)) = (n : ZMod (∏ i, a i))) (i : ι) :
    ((wbn a coprime u i : (ZMod (a i))ˣ) : ZMod (a i)) = (n : ZMod (a i)) := by
  rw [wgr, hu, map_natCast]
end CRT
section Averages
variable {Ω Γ 𝕜 : Type*} [Fintype Ω] [Fintype Γ] [Field 𝕜]
theorem wgj (e : Ω ≃ Γ) (f : Γ → 𝕜) :
    Local.wc (fun x => f (e x)) = Local.wc f := by
  dsimp [Local.wc]
  rw [e.sum_comp f]
  rw [Fintype.card_congr e]
end Averages
section CRTAverages
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (a : ι → ℕ) [ha : ∀ i, NeZero (a i)]
variable (coprime : Pairwise (Function.onFun Nat.Coprime a))
variable {𝕜 : Type*} [Field 𝕜]
end CRTAverages
section TupleBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Finset ℕ}
variable (a : Subtype (· ∈ P) → ℕ) [ha : ∀ q, NeZero (a q)]
variable (coprime : Pairwise (Function.onFun Nat.Coprime a))
noncomputable def wlS
    (root : (q : Subtype (· ∈ P)) → ι → (ZMod (a q))ˣ)
    (s : wa ι ℕ P)
    (u : (ZMod (∏ q, a q))ˣ) : ℝ :=
  wf (fun q => (ZMod (a q))ˣ) root s (wbn a coprime u) ℝ
end TupleBridge
section PrimeSpecialization
def wle (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) (hlt : ∀ q ∈ P, q < p) :
    (ZMod (∏ q ∈ P, q))ˣ :=
  ZMod.unitOfCoprime p (wnN P hP p hp hlt)
theorem wni (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) (hlt : ∀ q ∈ P, q < p) :
    (wle P hP p hp hlt : ZMod (∏ q ∈ P, q)) = (p : ZMod (∏ q ∈ P, q)) :=
  ZMod.coe_unitOfCoprime p _
end PrimeSpecialization
end Erdos1059
end

-- TwistedBounds
section
namespace Erdos1059
open scoped BigOperators
section ElementaryInequalities
theorem wwX (q : ℝ) (hq : 4 ≤ q) :
    1 / (q - 2) ≤ 2 / q := by
  apply (div_le_div_iff₀ (by linarith : 0 < q - 2) (by linarith : 0 < q)).2
  linarith
theorem wyO (q : ℝ) (hq : 4 ≤ q) :
    (q - 3) / (q - 2) ^ 2 ≤ 2 / q := by
  have hden : 0 < (q - 2) ^ 2 := sq_pos_of_pos (by linarith)
  apply (div_le_div_iff₀ hden (by linarith : 0 < q)).2
  have hp : 0 ≤ (q - 4) * (q - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith
theorem wAu (q : ℝ) (hq : 4 ≤ q) :
    2 / (q - 2) ^ 2 ≤ 2 / q := by
  have hden : 0 < (q - 2) ^ 2 := sq_pos_of_pos (by linarith)
  apply (div_le_div_iff₀ hden (by linarith : 0 < q)).2
  have hp : 0 ≤ (q - 4) * (q - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith
theorem wfW (q : ℕ) (d : ℕ) (hd : d ≤ q) :
    ‖(q : ℂ) - (d : ℂ)‖ = (q : ℝ) - (d : ℝ) := by
  have hc : (q : ℂ) - (d : ℂ) = (((q : ℝ) - (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_of_nonneg]
  exact sub_nonneg.mpr (by exact_mod_cast hd)
end ElementaryInequalities
section ActualTwistedExpectations
theorem wlb {q : ℕ} [NeZero q] (hq : q.Prime) (hlarge : 5 ≤ q)
    (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖Local.wc (fun x => PrimeCoordinate.psi a x * star (χ (x : ZMod q)))‖ ≤ 2 / (q : ℝ) := by
  have h3 : 3 ≤ q := by omega
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
  rw [PrimeCoordinate.wmN hq h3 a χ hχ]
  have hd : ‖(q : ℂ) - 2‖ = (q : ℝ) - 2 := by
    simpa using wfW q 2 (by omega)
  rw [norm_div, norm_neg, hd]
  have hunit : ‖star (χ (a : ZMod q))‖ = 1 := by simp [DirichletCharacter.unit_norm_eq_one]
  rw [hunit]
  exact wwX (q : ℝ) hq4
theorem wwP {q : ℕ} [NeZero q] (hq : q.Prime) (hlarge : 5 ≤ q)
    (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖Local.wc (fun x => PrimeCoordinate.psi a x ^ 2 * star (χ (x : ZMod q)))‖ ≤ 2 / (q : ℝ) := by
  have h3 : 3 ≤ q := by omega
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
  rw [PrimeCoordinate.wmP hq h3 a χ hχ]
  have hd : ‖(q : ℂ) - 2‖ = (q : ℝ) - 2 := by
    simpa using wfW q 2 (by omega)
  have hn : ‖(q : ℂ) - 3‖ = (q : ℝ) - 3 := by
    simpa using wfW q 3 (by omega)
  rw [norm_div, norm_mul, norm_pow, hd, hn]
  have hunit : ‖star (χ (a : ZMod q))‖ = 1 := by simp [DirichletCharacter.unit_norm_eq_one]
  rw [hunit, mul_one]
  exact wyO (q : ℝ) hq4
theorem wwO {q : ℕ} [NeZero q] (hq : q.Prime) (hlarge : 5 ≤ q)
    {a b : (ZMod q)ˣ} (hab : a ≠ b) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖Local.wc (fun x => PrimeCoordinate.psi a x * PrimeCoordinate.psi b x * star (χ (x : ZMod q)))‖ ≤
      2 / (q : ℝ) := by
  have h3 : 3 ≤ q := by omega
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
  rw [PrimeCoordinate.wmO hq h3 hab χ hχ]
  have hd : ‖(q : ℂ) - 2‖ = (q : ℝ) - 2 := by
    simpa using wfW q 2 (by omega)
  rw [norm_div, norm_neg, norm_pow, hd]
  have wvO : ‖star (χ (a : ZMod q))‖ = 1 := by simp [DirichletCharacter.unit_norm_eq_one]
  have wvP : ‖star (χ (b : ZMod q))‖ = 1 := by simp [DirichletCharacter.unit_norm_eq_one]
  have hsum : ‖star (χ (a : ZMod q)) + star (χ (b : ZMod q))‖ ≤ 2 := by
    calc
      ‖star (χ (a : ZMod q)) + star (χ (b : ZMod q))‖
        ≤ ‖star (χ (a : ZMod q))‖ + ‖star (χ (b : ZMod q))‖ := norm_add_le _ _
      _ = 1 + 1 := by rw [wvO, wvP]
      _ = 2 := by norm_num
  have wtp : 0 ≤ ((q : ℝ) - 2) ^ 2 := sq_nonneg _
  calc
    ‖star (χ (a : ZMod q)) + star (χ (b : ZMod q))‖ / ((q : ℝ) - 2) ^ 2
      ≤ 2 / ((q : ℝ) - 2) ^ 2 := div_le_div_of_nonneg_right hsum wtp
    _ ≤ 2 / (q : ℝ) := wAu (q : ℝ) hq4
end ActualTwistedExpectations
section ConcreteOptionKernel
noncomputable def wbO {ι : Type*} {q : ℕ} [NeZero q] (roots : ι → (ZMod q)ˣ) (a : Option ι) :
    (ZMod q)ˣ → ℂ :=
  match a with
  | none => fun _ => 1
  | some i => PrimeCoordinate.psi (roots i)
noncomputable def wbi {ι : Type*} {q : ℕ} [NeZero q]
    (roots : ι → (ZMod q)ˣ) (χ : DirichletCharacter ℂ q)
    (a b : Option ι) : ℂ :=
  Local.wc (fun x => wbO roots a x * wbO roots b x * star (χ (x : ZMod q)))
theorem wkP {ι : Type*} {q : ℕ} [NeZero q]
    (roots : ι → (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    wbi roots χ none none = 0 := by
  dsimp [wbi, wbO, Local.wc]
  simp only [mul_one, one_mul]
  change (∑ x : (ZMod q)ˣ, star (χ (x : ZMod q))) / (Fintype.card (ZMod q)ˣ : ℂ) = 0
  rw [PrimeCoordinate.wgc χ hχ, zero_div]
theorem wwu {ι : Type*} [DecidableEq ι] {q : ℕ} [NeZero q]
    (hq : q.Prime) (hlarge : 5 ≤ q) (roots : ι → (ZMod q)ˣ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (a b : Option ι) (hab : a ≠ none ∨ b ≠ none) :
    ‖wbi roots χ a b‖ ≤ 2 / (q : ℝ) := by
  cases a with
  | none =>
    cases b with
    | none =>
      exfalso
      cases hab with
      | inl h => exact h rfl
      | inr h => exact h rfl
    | some j =>
      change ‖Local.wc (fun x => 1 * PrimeCoordinate.psi (roots j) x * star (χ (x : ZMod q)))‖ ≤ 2 / (q : ℝ)
      simp only [one_mul]
      exact wlb hq hlarge (roots j) χ hχ
  | some i =>
    cases b with
    | none =>
      change ‖Local.wc (fun x => PrimeCoordinate.psi (roots i) x * 1 * star (χ (x : ZMod q)))‖ ≤ 2 / (q : ℝ)
      simp only [mul_one]
      exact wlb hq hlarge (roots i) χ hχ
    | some j =>
      change ‖Local.wc (fun x => PrimeCoordinate.psi (roots i) x * PrimeCoordinate.psi (roots j) x * star (χ (x : ZMod q)))‖ ≤ 2 / (q : ℝ)
      by_cases hroot : roots i = roots j
      · rw [hroot]
        have heq : (fun x => PrimeCoordinate.psi (roots j) x * PrimeCoordinate.psi (roots j) x * star (χ (x : ZMod q))) =
            (fun x => PrimeCoordinate.psi (roots j) x ^ 2 * star (χ (x : ZMod q))) := by
          funext x; ring
        rw [heq]
        exact wwP hq hlarge (roots j) χ hχ
      · exact wwO hq hlarge hroot χ hχ
end ConcreteOptionKernel
end Erdos1059
end

-- TwistedTupleAverages
section
namespace Erdos1059
open scoped BigOperators Classical
section ComplexificationBridge
variable {ι : Type*}
theorem wwA {Ω : Type*} [DecidableEq Ω] (a x : Ω) :
    ((Local.delta a x : ℝ) : ℂ) = (Local.delta a x : ℂ) := by
  dsimp [Local.delta]
  split_ifs <;> simp
theorem wwB {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (a x : Ω) :
    ((Local.wX a x (𝕜 := ℝ) : ℂ)) = Local.wX a x (𝕜 := ℂ) := by
  dsimp [Local.wX]
  push_cast
  rw [wwA]
theorem wkI {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (root : ι → Ω) (u : Option ι) (x : Ω) :
    ((wD root u x ℝ : ℂ)) = wD root u x ℂ := by
  cases u with
  | none => simp [wD]
  | some i =>
    simp only [wiq]
    exact wwB (root i) x
theorem wkK {q : ℕ} [NeZero q]
    (root : ι → (ZMod q)ˣ) (u : Option ι) (x : (ZMod q)ˣ) :
    wD root u x ℂ = wbO root u x := by
  cases u with
  | none => rfl
  | some i => rfl
theorem wkJ {q : ℕ} [NeZero q]
    (root : ι → (ZMod q)ˣ) (u : Option ι) (x : (ZMod q)ˣ) :
    ((wD root u x ℝ : ℂ)) = wbO root u x := by
  rw [wkI, wkK]
theorem wzX {α : Type*} [DecidableEq α] {P : Finset α}
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q) (s : wa ι α P)
    (x : (q : Subtype (· ∈ P)) → ΩP q) :
    ((wf ΩP root s x ℝ : ℂ)) = wf ΩP root s x ℂ := by
  dsimp [wf]
  push_cast
  apply Finset.prod_congr rfl
  intro q _
  exact wkI (root q) (s.wg q.val) (x q)
theorem wlT {P : Finset ℕ}
    [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ) (s : wa ι ℕ P)
    (x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ) :
    ((wf (fun q => (ZMod q.val)ˣ) roots s x ℝ : ℂ)) =
      ∏ q, wbO (roots q) (s.wg q.val) (x q) := by
  rw [wzX]
  dsimp [wf]
  apply Finset.prod_congr rfl
  intro q _
  exact wkK (roots q) (s.wg q.val) (x q)
end ComplexificationBridge
section ProductCharacters
variable {ι : Type*} {P : Finset ℕ}
noncomputable def wbY
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ) : ℂ :=
  ∏ q, χ q (x q : ZMod q.val)
theorem wyN
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ) :
    star (wbY χ x) = ∏ q, star (χ q (x q : ZMod q.val)) := by
  dsimp [wbY]
  exact star_prod (Finset.univ : Finset (Subtype (· ∈ P))) (fun q => χ q (x q : ZMod q.val))
noncomputable def wbm [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (s t : wa ι ℕ P) : ℂ :=
  Local.wc (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
    (wf (fun q => (ZMod q.val)ˣ) roots s x ℝ : ℂ) *
    (wf (fun q => (ZMod q.val)ˣ) roots t x ℝ : ℂ) *
    star (wbY χ x))
theorem wmb [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (s t : wa ι ℕ P) :
    wbm roots χ s t =
    ∏ q : Subtype (· ∈ P), wbi (roots q) (χ q) (s.wg q.val) (t.wg q.val) := by
  have heq : (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
      (wf (fun q => (ZMod q.val)ˣ) roots s x ℝ : ℂ) *
      (wf (fun q => (ZMod q.val)ˣ) roots t x ℝ : ℂ) *
      star (wbY χ x)) =
      (fun x => ∏ q, (wbO (roots q) (s.wg q.val) (x q) *
            wbO (roots q) (t.wg q.val) (x q) *
            star (χ q (x q : ZMod q.val)))) := by
    funext x
    rw [wlT, wlT, wyN]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [wbm, heq]
  exact wiU (fun q => (ZMod q.val)ˣ)
    (fun q y => wbO (roots q) (s.wg q.val) y *
                wbO (roots q) (t.wg q.val) y *
                star (χ q (y : ZMod q.val)))
end ProductCharacters
section VanishingAndConductorSupport
variable {ι : Type*} {P : Finset ℕ}
theorem wmc [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (s t : wa ι ℕ P)
    (q₀ : Subtype (· ∈ P)) (hχ : χ q₀ ≠ 1)
    (hs : s.wg q₀.val = none) (ht : t.wg q₀.val = none) :
    wbm roots χ s t = 0 := by
  rw [wmb]
  apply Finset.prod_eq_zero (Finset.mem_univ q₀)
  rw [hs, ht]
  exact wkP (roots q₀) (χ q₀) hχ
noncomputable def wbR (P : Finset ℕ) [∀ q : Subtype (· ∈ P), NeZero q.val]
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val) : Finset ℕ :=
  P.filter (fun q => ∃ hq : q ∈ P, χ ⟨q, hq⟩ ≠ 1)
theorem wnd
    [Fintype ι] [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (s t : wa ι ℕ P)
    (hne : wbm roots χ s t ≠ 0) :
    wbR P χ ⊆ s.wd ∪ t.wd := by
  intro q hq
  rw [wbR, Finset.mem_filter] at hq
  obtain ⟨hqP, ⟨hqP', wwm⟩⟩ := hq
  let q₀ : Subtype (· ∈ P) := ⟨q, hqP⟩
  have hχ₀ : χ q₀ ≠ 1 := wwm
  by_contra wjS
  rw [Finset.mem_union] at wjS
  have hnot := not_or.mp wjS
  have weX : s.wg q₀.val = none := by
    rw [wa.wcn]
    exact hnot.1
  have wfa : t.wg q₀.val = none := by
    rw [wa.wcn]
    exact hnot.2
  have hzero := wmc roots χ s t q₀ hχ₀ weX wfa
  exact hne hzero
theorem prod_dvd_prod_of_subset {α : Type*} [DecidableEq α] {s t : Finset α} (hst : s ⊆ t)
    (f : α → ℕ) :
    (∏ x ∈ s, f x) ∣ ∏ x ∈ t, f x :=
  Finset.prod_dvd_prod_of_subset _ _ f hst
theorem wxD {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    (∏ x ∈ s ∪ t, f x) ∣ (∏ x ∈ s, f x) * (∏ x ∈ t, f x) := by
  have h := Finset.prod_union_inter (s₁ := s) (s₂ := t) (f := f)
  rw [← h]
  exact dvd_mul_right _ _
theorem wnD [Fintype ι]
    (s t : wa ι ℕ P) (D : ℕ)
    (hsD : s.wcd D) (htD : t.wcd D)
    (R : Finset ℕ) (hR : R ⊆ s.wd ∪ t.wd)
    (hpos : 0 < s.wh * t.wh) :
    ∏ q ∈ R, q ≤ D ^ 2 := by
  have wtD : (∏ q ∈ R, q) ∣ ∏ q ∈ s.wd ∪ t.wd, q :=
    prod_dvd_prod_of_subset hR (fun q => q)
  have wty : (∏ q ∈ s.wd ∪ t.wd, q) ∣ (∏ q ∈ s.wd, q) * (∏ q ∈ t.wd, q) :=
    wxD s.wd t.wd (fun q => q)
  have wtC : (∏ q ∈ R, q) ∣ s.wh * t.wh := by
    dsimp [wa.wh]
    exact dvd_trans wtD wty
  have wuf : ∏ q ∈ R, q ≤ s.wh * t.wh :=
    Nat.le_of_dvd hpos wtC
  have wcF : s.wh * t.wh ≤ D * D :=
    Nat.mul_le_mul hsD htD
  rw [sq]
  exact wuf.trans wcF
theorem wnE [Fintype ι]
    [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (s t : wa ι ℕ P) (D : ℕ)
    (hsD : s.wcd D) (htD : t.wcd D)
    (hne : wbm roots χ s t ≠ 0)
    (hpos : 0 < s.wh * t.wh) :
    ∏ q ∈ wbR P χ, q ≤ D ^ 2 := by
  have hcov := wnd roots χ s t hne
  exact wnD s t D hsD htD (wbR P χ) hcov hpos
end VanishingAndConductorSupport
section ConductorComplementSplit
variable {ι : Type*} {P : Finset ℕ}
theorem wjb {α : Type*} [DecidableEq α] {P : Finset α}
    (s : wa ι α P) (R : Finset α) {x : α} (hx : x ∉ R) :
    (s.wi R).wg x = s.wg x := by
  cases h : s.wg x with
  | none =>
    rw [wa.wgn] at h ⊢
    intro i
    rw [wa.wei, Finset.mem_sdiff]
    intro hi
    exact h i hi.1
  | some i =>
    rw [wa.wcx] at h ⊢
    rw [wa.wei, Finset.mem_sdiff]
    exact ⟨h, hx⟩
theorem wja {α : Type*} [DecidableEq α] {P : Finset α}
    (s : wa ι α P) (R : Finset α) {x : α} (hx : x ∈ R) :
    (s.wi R).wg x = none := by
  rw [wa.wgn]
  intro i hi
  rw [wa.wei, Finset.mem_sdiff] at hi
  exact hi.2 hx
theorem wwv {q : ℕ} [NeZero q]
    (root : ι → (ZMod q)ˣ) (a b : Option ι) :
    wbi root (1 : DirichletCharacter ℂ q) a b =
      ((Local.wc (fun x : (ZMod q)ˣ =>
        wD root a x ℝ * wD root b x ℝ) : ℝ) : ℂ) := by
  rw [wbi]
  have heq : Local.wc (fun x : (ZMod q)ˣ =>
        wbO root a x * wbO root b x * star ((1 : DirichletCharacter ℂ q) (x : ZMod q))) =
      Local.wc (fun x => wbO root a x * wbO root b x) := by
    congr 1
    funext x
    have : (1 : DirichletCharacter ℂ q) (x : ZMod q) = 1 := by
      change (1 : MulChar (ZMod q) ℂ) (x : ZMod q) = 1
      exact MulChar.one_apply_coe x
    rw [this, star_one, mul_one]
  rw [heq]
  dsimp [Local.wc]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← wkJ, ← wkJ]
noncomputable def wcc [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (q : Subtype (· ∈ P)) (a b : Option ι) : ℝ :=
  Local.wc (fun y => wD (roots q) a y ℝ * wD (roots q) b y ℝ)
theorem wAx [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (R : Finset ℕ) (s t : wa ι ℕ P) :
    (∏ q : Subtype (· ∈ P), wcc roots q ((s.wi R).wg q.val) ((t.wi R).wg q.val)) =
    ∏ q : {q : Subtype (· ∈ P) // q.val ∉ R}, wcc roots q.1 (s.wg q.1.val) (t.wg q.1.val) := by
  classical
  let p : Subtype (· ∈ P) → Prop := fun q => q.val ∈ R
  have hsplit : (∏ q : Subtype (· ∈ P), wcc roots q ((s.wi R).wg q.val) ((t.wi R).wg q.val)) =
      (∏ q : Subtype p, wcc roots q.1 ((s.wi R).wg q.1.val) ((t.wi R).wg q.1.val)) *
      (∏ q : Subtype (fun x => ¬ p x), wcc roots q.1 ((s.wi R).wg q.1.val) ((t.wi R).wg q.1.val)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
  have hinside : (∏ q : Subtype p, wcc roots q.1 ((s.wi R).wg q.1.val) ((t.wi R).wg q.1.val)) = 1 := by
    apply Finset.prod_eq_one
    intro ⟨q, hq⟩ _
    dsimp [p] at hq
    dsimp [wcc]
    rw [wja s R hq, wja t R hq]
    exact wkQ (roots q) ℝ
  have houtside : (∏ q : Subtype (fun x => ¬ p x), wcc roots q.1 ((s.wi R).wg q.1.val) ((t.wi R).wg q.1.val)) =
      ∏ q : {q : Subtype (· ∈ P) // q.val ∉ R}, wcc roots q.1 (s.wg q.1.val) (t.wg q.1.val) := by
    apply Finset.prod_congr rfl
    intro ⟨q, hq⟩ _
    dsimp [p] at hq
    rw [wjb s R hq, wjb t R hq]
  rw [hsplit, hinside, one_mul, houtside]
theorem wxw [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (R : Finset ℕ) (wbI : ∀ q : Subtype (· ∈ P), q.val ∉ R → χ q = 1)
    (s t : wa ι ℕ P) :
    (∏ q : Subtype (· ∈ P), wbi (roots q) (χ q) (s.wg q.val) (t.wg q.val)) =
      (∏ q : {q : Subtype (· ∈ P) // q.val ∈ R}, wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val)) *
        ((Local.wc (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
          wf (fun q => (ZMod q.val)ˣ) roots (s.wi R) x ℝ *
          wf (fun q => (ZMod q.val)ˣ) roots (t.wi R) x ℝ) : ℝ) : ℂ) := by
  classical
  let p : Subtype (· ∈ P) → Prop := fun q => q.val ∈ R
  have hsplit : (∏ q : Subtype (· ∈ P), wbi (roots q) (χ q) (s.wg q.val) (t.wg q.val)) =
      (∏ q : Subtype p, wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val)) *
      (∏ q : Subtype (fun x => ¬ p x), wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
  have houtside : (∏ q : Subtype (fun x => ¬ p x), wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val)) =
      ((Local.wc (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
        wf (fun q => (ZMod q.val)ˣ) roots (s.wi R) x ℝ *
        wf (fun q => (ZMod q.val)ˣ) roots (t.wi R) x ℝ) : ℝ) : ℂ) := by
    have h1 : (∏ q : Subtype (fun x => ¬ p x), wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val)) =
        ∏ q : Subtype (fun x => ¬ p x), ((wcc roots q.1 (s.wg q.1.val) (t.wg q.1.val) : ℝ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro ⟨q, hq⟩ _
      dsimp [p] at hq
      rw [wbI q hq]
      exact wwv (roots q) (s.wg q.val) (t.wg q.val)
    rw [h1]
    have h2 : (∏ q : Subtype (fun x => ¬ p x), ((wcc roots q.1 (s.wg q.1.val) (t.wg q.1.val) : ℝ) : ℂ)) =
        (((∏ q : Subtype (fun x => ¬ p x), wcc roots q.1 (s.wg q.1.val) (t.wg q.1.val)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h2]
    congr 1
    rw [wiG]
    exact (wAx roots R s t).symm
  rw [hsplit, houtside]
theorem wAt [∀ q : Subtype (· ∈ P), NeZero q.val]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (R : Finset ℕ) (wbI : ∀ q : Subtype (· ∈ P), q.val ∉ R → χ q = 1)
    (s t : wa ι ℕ P) :
    wbm roots χ s t =
      (∏ q : {q : Subtype (· ∈ P) // q.val ∈ R}, wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val)) *
        ((Local.wc (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
          wf (fun q => (ZMod q.val)ˣ) roots (s.wi R) x ℝ *
          wf (fun q => (ZMod q.val)ˣ) roots (t.wi R) x ℝ) : ℝ) : ℂ) := by
  rw [wmb]
  exact wxw roots χ R wbI s t
end ConductorComplementSplit
end Erdos1059
end

-- ConductorBounds
section
namespace Erdos1059
open scoped BigOperators
section NonnegativeEnlargement
theorem wkY {ι κ : Type*} [Fintype ι] [Fintype κ]
    (enc : ι → κ) (hinj : Function.Injective enc) (w : κ → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ i, w (enc i)) ≤ ∑ x, w x := by
  classical
  calc
    _ = ∑ x ∈ Finset.univ.image enc, w x :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ x, w x := Finset.sum_le_univ_sum_of_nonneg hw
theorem wwL {ι κ : Type*} [Fintype ι] [Fintype κ]
    (enc : ι → κ) (hinj : Function.Injective enc) (w : κ → κ → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) :
    (∑ i, ∑ j, w (enc i) (enc j)) ≤ ∑ x, ∑ y, w x y := by
  calc
    _ ≤ ∑ i, ∑ y, w (enc i) y := Finset.sum_le_sum fun i _ =>
      wkY enc hinj (w (enc i)) (hw (enc i))
    _ ≤ ∑ x, ∑ y, w x y := wkY enc hinj
      (fun x => ∑ y, w x y) (fun x => Finset.sum_nonneg fun y _ => hw x y)
theorem wny
    {ι υ α : Type*} [Fintype ι] [Fintype υ] [Fintype α]
    (enc : ι → υ × α) (hinj : Function.Injective enc)
    (c : ι → ℝ) (a : υ → ℝ) (gram : υ → υ → ℝ)
    (twist : α → α → ℝ) (kernel : ι → ι → ℝ)
    (ha : ∀ u, 0 ≤ a u) (hc : ∀ i, |c i| ≤ a (enc i).1)
    (hfactor : ∀ i j,
      kernel i j = gram (enc i).1 (enc j).1 * twist (enc i).2 (enc j).2) :
    (∑ i, ∑ j, |c i * c j * kernel i j|) ≤
      (∑ u, ∑ v, a u * a v * |gram u v|) *
        (∑ A, ∑ B, |twist A B|) := by
  classical
  let w : (υ × α) → (υ × α) → ℝ := fun x y =>
    a x.1 * a y.1 * |gram x.1 y.1| * |twist x.2 y.2|
  have hw (x y : υ × α) : 0 ≤ w x y := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (ha x.1) (ha y.1))
      (abs_nonneg _)) (abs_nonneg _)
  have hlocal (i j : ι) : |c i * c j * kernel i j| ≤ w (enc i) (enc j) := by
    have hp := mul_le_mul (hc i) (hc j) (abs_nonneg (c j)) (ha (enc i).1)
    have hm := mul_le_mul_of_nonneg_right hp
      (mul_nonneg (abs_nonneg (gram (enc i).1 (enc j).1))
        (abs_nonneg (twist (enc i).2 (enc j).2)))
    simpa only [w, hfactor, abs_mul, mul_assoc] using hm
  have hseparate : (∑ x, ∑ y, w x y) =
      (∑ u, ∑ v, a u * a v * |gram u v|) *
        (∑ A, ∑ B, |twist A B|) := by
    simp only [Fintype.sum_prod_type, w]
    calc
      (∑ u, ∑ A, ∑ v, ∑ B, a u * a v * |gram u v| * |twist A B|) =
          ∑ u, ∑ v, ∑ A, ∑ B, a u * a v * |gram u v| * |twist A B| := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
      _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  calc
    _ ≤ ∑ i, ∑ j, w (enc i) (enc j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlocal i j
    _ ≤ ∑ x, ∑ y, w x y := wwL enc hinj w hw
    _ = _ := hseparate
theorem wnz
    {ι υ α : Type*} [Fintype ι] [Fintype υ] [Fintype α]
    (enc : ι → υ × α) (hinj : Function.Injective enc)
    (c : ι → ℝ) (a : υ → ℝ) (gram : υ → υ → ℝ)
    (twist : α → α → ℂ) (kernel : ι → ι → ℂ)
    (ha : ∀ u, 0 ≤ a u) (hc : ∀ i, |c i| ≤ a (enc i).1)
    (hfactor : ∀ i j,
      kernel i j = (gram (enc i).1 (enc j).1 : ℂ) * twist (enc i).2 (enc j).2) :
    (∑ i, ∑ j, ‖(c i : ℂ) * (c j : ℂ) * kernel i j‖) ≤
      (∑ u, ∑ v, a u * a v * |gram u v|) *
        (∑ A, ∑ B, ‖twist A B‖) := by
  have hf (i j : ι) : ‖kernel i j‖ =
      |gram (enc i).1 (enc j).1| * ‖twist (enc i).2 (enc j).2‖ := by
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := wny enc hinj c a
    (fun u v => |gram u v|) (fun A B => ‖twist A B‖)
    (fun i j => ‖kernel i j‖) ha hc hf
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)] using h
end NonnegativeEnlargement
section AssignmentCost
theorem www {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : Fintype.card ι ≤ k) (q : ℝ) (hq : 0 < q)
    (T : Option ι → Option ι → ℂ)
    (hzero : T none none = 0)
    (hlocal : ∀ a b, a ≠ none ∨ b ≠ none → ‖T a b‖ ≤ 2 / q) :
    (∑ a, ∑ b, ‖T a b‖) ≤ 6 * (k : ℝ) ^ 2 / q := by
  classical
  have hprod : (∑ a, ∑ b, ‖T a b‖) = ∑ p : Option ι × Option ι, ‖T p.1 p.2‖ := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun p : Option ι × Option ι => ‖T p.1 p.2‖)
    ((none, none) : Option ι × Option ι)]
  have hzero' : ‖T (none : Option ι) (none : Option ι)‖ = 0 := by
    simp [hzero]
  rw [hzero', zero_add]
  have hterm (p : { p : Option ι × Option ι // p ≠ (none, none) }) :
      ‖T p.1.1 p.1.2‖ ≤ 2 / q := by
    apply hlocal
    have hp := p.2
    contrapose! hp
    rcases hp with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  have wdU : (∑ p : { p : Option ι × Option ι // p ≠ (none, none) }, ‖T p.1.1 p.1.2‖) ≤
      (Fintype.card (wa.wcM ι) : ℝ) * (2 / q) := by
    calc
      (∑ p : { p : Option ι × Option ι // p ≠ (none, none) }, ‖T p.1.1 p.1.2‖)
        ≤ ∑ p : { p : Option ι × Option ι // p ≠ (none, none) }, (2 / q) :=
        Finset.sum_le_sum fun p _ => hterm p
      _ = (Fintype.card (wa.wcM ι) : ℝ) * (2 / q) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rfl
  have wsZ : (Fintype.card (wa.wcM ι) : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by
    exact_mod_cast wa.wmZ hk
  have whE : 0 ≤ 2 / q := by positivity
  calc
    (∑ p : { p : Option ι × Option ι // p ≠ (none, none) }, ‖T p.1.1 p.1.2‖)
      ≤ (Fintype.card (wa.wcM ι) : ℝ) * (2 / q) := wdU
    _ ≤ (3 * (k : ℝ) ^ 2) * (2 / q) := mul_le_mul_of_nonneg_right wsZ whE
    _ = 6 * (k : ℝ) ^ 2 / q := by ring
theorem wxM
    {Q I : Type*} [Fintype Q] [Fintype I] [DecidableEq Q]
    (T : Q → I → I → ℂ) :
    (∑ A : Q → I, ∑ B : Q → I, ‖∏ q, T q (A q) (B q)‖) =
      ∏ q, ∑ a, ∑ b, ‖T q a b‖ := by
  classical
  simp_rw [norm_prod]
  calc
    (∑ A : Q → I, ∑ B : Q → I, ∏ q, ‖T q (A q) (B q)‖) =
        ∑ A : Q → I, ∏ q, ∑ b, ‖T q (A q) b‖ := by
      apply Finset.sum_congr rfl
      intro A _
      exact (Fintype.prod_sum (fun q b => ‖T q (A q) b‖)).symm
    _ = _ := (Fintype.prod_sum (fun q a => ∑ b, ‖T q a b‖)).symm
theorem wmD
    {Q : Type*} [Fintype Q] (k : ℕ) (qvalue : Q → ℝ) :
    (∏ q, 6 * (k : ℝ) ^ 2 / qvalue q) =
      (6 * (k : ℝ) ^ 2) ^ Fintype.card Q / ∏ q, qvalue q := by
  rw [Finset.prod_div_distrib]
  simp
theorem wxL
    {Q κ : Type*} [Fintype Q] [DecidableEq Q] [Fintype κ] [DecidableEq κ]
    (k : ℕ) (hk : Fintype.card κ ≤ k) (qvalue : Q → ℝ) (hq : ∀ q, 0 < qvalue q)
    (T : Q → Option κ → Option κ → ℂ)
    (hzero : ∀ q, T q none none = 0)
    (hlocal : ∀ q a b, a ≠ none ∨ b ≠ none → ‖T q a b‖ ≤ 2 / qvalue q) :
    (∑ A : Q → Option κ, ∑ B : Q → Option κ,
      ‖∏ q, T q (A q) (B q)‖) ≤ ∏ q, 6 * (k : ℝ) ^ 2 / qvalue q := by
  rw [wxM]
  apply Finset.prod_le_prod
  · intro q _
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
  · intro q _
    exact www k hk (qvalue q) (hq q) (T q) (hzero q) (hlocal q)
end AssignmentCost
section CombinedBounds
end CombinedBounds
end Erdos1059
end

-- ConductorAssembly
section
namespace Erdos1059
open scoped BigOperators Classical
section SubtypeSums
theorem wlC {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (∑ x : {x // x ∈ s}, f x.val) = ∑ x ∈ s, f x := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach]
theorem wlD {α M : Type*} [AddCommMonoid M] (s : Finset α) (F : α → α → M) :
    (∑ x : {x // x ∈ s}, ∑ y : {y // y ∈ s}, F x.val y.val) =
      ∑ x ∈ s, ∑ y ∈ s, F x y := by
  simp_rw [wlC]
  exact wlC s (fun x => ∑ y ∈ s, F x y)
end SubtypeSums
section ConductorTwist
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
noncomputable def weh (R : Finset ℕ) (hRP : R ⊆ P)
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (A B : Subtype (· ∈ R) → Option ι) : ℂ :=
  ∏ r : Subtype (· ∈ R),
    wbi (roots ⟨r.val, hRP r.2⟩) (χ ⟨r.val, hRP r.2⟩) (A r) (B r)
omit [Fintype ι] [DecidableEq ι] in
theorem wAs {R : Finset ℕ} (hRP : R ⊆ P)
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (s t : wa ι ℕ P) :
    (∏ q : {q : Subtype (· ∈ P) // q.val ∈ R},
      wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val)) =
    weh R hRP roots χ
      (fun r => s.wg r.val) (fun r => t.wg r.val) := by
  dsimp [weh]
  let e := wlt hRP
  exact (Fintype.prod_equiv e
    (fun r : Subtype (· ∈ R) =>
      wbi (roots ⟨r.val, hRP r.2⟩) (χ ⟨r.val, hRP r.2⟩) (s.wg r.val) (t.wg r.val))
    (fun q : {q : Subtype (· ∈ P) // q.val ∈ R} =>
      wbi (roots q.1) (χ q.1) (s.wg q.1.val) (t.wg q.1.val))
    (fun q => rfl)).symm
theorem wmC {R : Finset ℕ} (hRP : R ⊆ P)
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (wK : ∀ r : Subtype (· ∈ R), (r.val).Prime)
    (wbB : ∀ r : Subtype (· ∈ R), 5 ≤ r.val)
    (hχ_R : ∀ r : Subtype (· ∈ R), χ ⟨r.val, hRP r.2⟩ ≠ 1) :
    (∑ A : Subtype (· ∈ R) → Option ι, ∑ B : Subtype (· ∈ R) → Option ι,
      ‖weh R hRP roots χ A B‖) ≤
      (6 * (k : ℝ) ^ 2) ^ R.card / ∏ q ∈ R, (q : ℝ) := by
  have (r : Subtype (· ∈ R)) : NeZero r.val := ⟨(wK r).ne_zero⟩
  have wby : ∀ r : Subtype (· ∈ R), 0 < (r.val : ℝ) := by
    intro r
    have : (5 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast wbB r
    linarith
  have hzero : ∀ r : Subtype (· ∈ R),
      wbi (roots ⟨r.val, hRP r.2⟩) (χ ⟨r.val, hRP r.2⟩) none none = 0 :=
    fun r => wkP _ _ (hχ_R r)
  have hlocal : ∀ (r : Subtype (· ∈ R)) (a b : Option ι),
      a ≠ none ∨ b ≠ none →
      ‖wbi (roots ⟨r.val, hRP r.2⟩) (χ ⟨r.val, hRP r.2⟩) a b‖ ≤ 2 / (r.val : ℝ) :=
    fun r a b hab => wwu (wK r) (wbB r) _ _ (hχ_R r) a b hab
  let T : Subtype (· ∈ R) → Option ι → Option ι → ℂ :=
    fun r => wbi (roots ⟨r.val, hRP r.2⟩) (χ ⟨r.val, hRP r.2⟩)
  change (∑ A : Subtype (· ∈ R) → Option ι, ∑ B : Subtype (· ∈ R) → Option ι,
    ‖∏ r : Subtype (· ∈ R), T r (A r) (B r)‖) ≤ _
  have hbound := wxL k hk (fun r => (r.val : ℝ))
    wby T hzero hlocal
  have heq := wmD (Q := Subtype (· ∈ R)) k (fun r => (r.val : ℝ))
  rw [heq] at hbound
  rw [Fintype.card_coe] at hbound
  have wuL : (∏ q : Subtype (· ∈ R), (q.val : ℝ)) = ∏ q ∈ R, (q : ℝ) :=
    Finset.prod_coe_sort (s := R) (fun (x : ℕ) => (x : ℝ))
  rwa [wuL] at hbound
noncomputable def encT (R : Finset ℕ) (T : Finset (wa ι ℕ P))
    (s : {s : wa ι ℕ P // s ∈ T}) :
    {u : wa ι ℕ P // u ∈ T.image (fun s => s.wi R)} × (Subtype (· ∈ R) → Option ι) :=
  (⟨s.val.wi R, Finset.mem_image_of_mem _ s.2⟩, fun r => s.val.wg r.val)
omit [Fintype ι] [DecidableEq ι] [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wod (R : Finset ℕ) (T : Finset (wa ι ℕ P)) :
    Function.Injective (encT R T) := by
  intro s₁ s₂ heq
  rcases s₁ with ⟨s₁, hs₁⟩
  rcases s₂ with ⟨s₂, hs₂⟩
  injection heq with hdel hcoord
  have wto : s₁.wi R = s₂.wi R := congrArg Subtype.val hdel
  have wtb : ∀ q ∈ R, s₁.wg q = s₂.wg q := fun q hq => by
    have := congrFun hcoord ⟨q, hq⟩
    exact this
  have hval : s₁ = s₂ := wa.wyI s₁ s₂ R wto wtb
  exact Subtype.ext hval
noncomputable def wcL
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ) : ℂ :=
  Local.wc (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
    ((wba (fun q => (ZMod q.val)ˣ) roots T c x : ℂ) ^ 2) *
    star (wbY χ x))
omit [Fintype ι] [DecidableEq ι] in
theorem wiI
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ) :
    wcL roots χ T c =
      ∑ s ∈ T, ∑ t ∈ T, (c s : ℂ) * (c t : ℂ) * wbm roots χ s t := by
  have hsq (x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ) :
      ((wba (fun q => (ZMod q.val)ˣ) roots T c x : ℂ) ^ 2) * star (wbY χ x) =
      ∑ s ∈ T, ∑ t ∈ T, (c s : ℂ) * (c t : ℂ) *
        ((wf (fun q => (ZMod q.val)ˣ) roots s x ℝ : ℂ) *
         (wf (fun q => (ZMod q.val)ˣ) roots t x ℝ : ℂ) *
         star (wbY χ x)) := by
    dsimp [wba]
    push_cast
    rw [sq, Finset.sum_mul]
    have h1 : (∑ s ∈ T, (c s : ℂ) * (wf (fun q => (ZMod q.val)ˣ) roots s x ℝ : ℂ) *
        ∑ t ∈ T, (c t : ℂ) * (wf (fun q => (ZMod q.val)ˣ) roots t x ℝ : ℂ)) * star (wbY χ x) =
      ∑ s ∈ T, ∑ t ∈ T, (c s : ℂ) * (c t : ℂ) *
        ((wf (fun q => (ZMod q.val)ˣ) roots s x ℝ : ℂ) *
         (wf (fun q => (ZMod q.val)ˣ) roots t x ℝ : ℂ) *
         star (wbY χ x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      ring
    exact h1
  have h2 : Local.wc (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
      ((wba (fun q => (ZMod q.val)ˣ) roots T c x : ℂ) ^ 2) * star (wbY χ x)) =
      Local.wc (fun x => ∑ s ∈ T, ∑ t ∈ T, (c s : ℂ) * (c t : ℂ) *
        ((wf (fun q => (ZMod q.val)ˣ) roots s x ℝ : ℂ) *
         (wf (fun q => (ZMod q.val)ˣ) roots t x ℝ : ℂ) *
         star (wbY χ x))) := by
    congr 1
    funext x
    exact hsq x
  rw [wcL, h2]
  rw [wfn]
  apply Finset.sum_congr rfl
  intro s _
  rw [wfn]
  apply Finset.sum_congr rfl
  intro t _
  dsimp [wbm]
  rw [wiT]
theorem wAe
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (hroot : ∀ q, Function.Injective (roots q))
    (hcard : ∀ (q : Subtype (· ∈ P)), 1 < Fintype.card ((ZMod q.val)ˣ))
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (R : Finset ℕ) (hRP : R ⊆ P)
    (wK : ∀ r : Subtype (· ∈ R), (r.val).Prime)
    (wbB : ∀ r : Subtype (· ∈ R), 5 ≤ r.val)
    (hχ_R : ∀ r : Subtype (· ∈ R), χ ⟨r.val, hRP r.2⟩ ≠ 1)
    (wbI : ∀ q : Subtype (· ∈ P), q.val ∉ R → χ q = 1)
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (a : wa ι ℕ P → ℝ) (ha : ∀ u, 0 ≤ a u)
    (hc : ∀ s ∈ T, |c s| ≤ a (s.wi R))
    (B : ℝ)
    (hB : ∀ (S : Finset ℕ) (hS : S ∈ (T.image (fun s => s.wi R)).image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho ((ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P)).val)ˣ) ℝ) ≤ B) :
    ‖wcL roots χ T c‖ ≤
      (B * wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) a) *
        ((6 * (k : ℝ) ^ 2) ^ R.card / ∏ q ∈ R, (q : ℝ)) := by
  rw [wiI]
  have hnorm : ‖∑ s ∈ T, ∑ t ∈ T, (c s : ℂ) * (c t : ℂ) * wbm roots χ s t‖ ≤
      ∑ s ∈ T, ∑ t ∈ T, ‖(c s : ℂ) * (c t : ℂ) * wbm roots χ s t‖ := by
    calc
      ‖∑ s ∈ T, ∑ t ∈ T, (c s : ℂ) * (c t : ℂ) * wbm roots χ s t‖ ≤
          ∑ s ∈ T, ‖∑ t ∈ T, (c s : ℂ) * (c t : ℂ) * wbm roots χ s t‖ :=
        norm_sum_le _ _
      _ ≤ ∑ s ∈ T, ∑ t ∈ T, ‖(c s : ℂ) * (c t : ℂ) * wbm roots χ s t‖ :=
        Finset.sum_le_sum (fun s _ => norm_sum_le _ _)
  let T_del : Finset (wa ι ℕ P) := T.image (fun s => s.wi R)
  have wvu : (∑ s ∈ T, ∑ t ∈ T, ‖(c s : ℂ) * (c t : ℂ) * wbm roots χ s t‖) =
      ∑ s : {s // s ∈ T}, ∑ t : {s // s ∈ T},
        ‖(c s.val : ℂ) * (c t.val : ℂ) * wbm roots χ s.val t.val‖ := by
    exact (wlD T (fun s t =>
      ‖(c s : ℂ) * (c t : ℂ) * wbm roots χ s t‖)).symm
  rw [wvu] at hnorm
  have hfactor (s t : {s // s ∈ T}) :
      wbm roots χ s.val t.val =
        ((Local.wc (fun x : (q : Subtype (· ∈ P)) → (ZMod q.val)ˣ =>
          wf (fun q => (ZMod q.val)ˣ) roots (s.val.wi R) x ℝ *
          wf (fun q => (ZMod q.val)ˣ) roots (t.val.wi R) x ℝ) : ℝ) : ℂ) *
          weh R hRP roots χ
            (fun r => s.val.wg r.val) (fun r => t.val.wg r.val) := by
    have hf := wAt roots χ R wbI s.val t.val
    have hr := wAs hRP roots χ s.val t.val
    rw [hr] at hf
    rw [hf, mul_comm]
  have hdel := wnz
    (encT R T) (wod R T)
    (fun s => c s.val) (fun u => a u.val)
    (fun u v => Local.wc (fun x =>
      wf (fun q => (ZMod q.val)ˣ) roots u.val x ℝ *
      wf (fun q => (ZMod q.val)ˣ) roots v.val x ℝ))
    (weh R hRP roots χ)
    (fun s t => wbm roots χ s.val t.val)
    (fun u => ha u.val)
    (fun s => hc s.val s.2)
    hfactor
  have wvv : (∑ u : {u // u ∈ T_del}, ∑ v : {u // u ∈ T_del},
      a u.val * a v.val * |Local.wc (fun x =>
        wf (fun q => (ZMod q.val)ˣ) roots u.val x ℝ *
        wf (fun q => (ZMod q.val)ˣ) roots v.val x ℝ)|) =
      ∑ u ∈ T_del, ∑ v ∈ T_del,
        |a u * a v * Local.wc (fun x =>
          wf (fun q => (ZMod q.val)ˣ) roots u x ℝ *
          wf (fun q => (ZMod q.val)ˣ) roots v x ℝ)| := by
    have hterm (u v : wa ι ℕ P) :
        a u * a v * |Local.wc (fun x =>
          wf (fun q => (ZMod q.val)ˣ) roots u x ℝ *
          wf (fun q => (ZMod q.val)ˣ) roots v x ℝ)| =
        |a u * a v * Local.wc (fun x =>
          wf (fun q => (ZMod q.val)ˣ) roots u x ℝ *
          wf (fun q => (ZMod q.val)ˣ) roots v x ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (ha u), abs_of_nonneg (ha v)]
    have hsub := wlD T_del (fun u v =>
      a u * a v * |Local.wc (fun x =>
        wf (fun q => (ZMod q.val)ˣ) roots u x ℝ *
        wf (fun q => (ZMod q.val)ˣ) roots v x ℝ)|)
    rw [hsub]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact hterm u v
  rw [wvv] at hdel
  have hnonempty (q : Subtype (· ∈ P)) : Nonempty ((ZMod q.val)ˣ) :=
    Fintype.card_pos_iff.mp (by linarith [hcard q])
  have hresidual := woV
    (fun q => (ZMod q.val)ˣ)
    roots hroot hcard
    hnonempty T_del a B hB
  have wvK := wmC hRP roots χ k hk wK wbB hχ_R
  have wbG := mul_le_mul hresidual wvK
    (Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => norm_nonneg _)
    (by
      have : 0 ≤ ∑ u ∈ T_del, ∑ v ∈ T_del,
          |a u * a v * Local.wc (fun x =>
            wf (fun q => (ZMod q.val)ˣ) roots u x ℝ *
            wf (fun q => (ZMod q.val)ˣ) roots v x ℝ)| := by
        apply Finset.sum_nonneg
        intro u _
        apply Finset.sum_nonneg
        intro v _
        exact abs_nonneg _
      exact this.trans hresidual)
  exact hnorm.trans (hdel.trans wbG)
end ConductorTwist
end Erdos1059
end

-- CRTCharacters
section
namespace Erdos1059
open scoped BigOperators Classical
section LocalDef
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (a : ι → ℕ) (coprime : Pairwise (Function.onFun Nat.Coprime a))
variable {R : Type*} [CommMonoidWithZero R]
noncomputable def wP
    (χ : DirichletCharacter R (∏ i, a i)) (i : ι) :
    DirichletCharacter R (a i) :=
  MulChar.ofUnitHom
    (χ.toUnitHom.comp
      ((wbn a coprime).symm.toMonoidHom.comp
        (MonoidHom.mulSingle (fun j => (ZMod (a j))ˣ) i)))
theorem wkN
    (χ : DirichletCharacter R (∏ i, a i)) (i : ι) :
    (wP a coprime χ i).toUnitHom =
      χ.toUnitHom.comp
        ((wbn a coprime).symm.toMonoidHom.comp
          (MonoidHom.mulSingle (fun j => (ZMod (a j))ˣ) i)) := by
  dsimp [wP]
  exact MulChar.equivToUnitHom.apply_symm_apply _
theorem wkM
    (χ : DirichletCharacter R (∏ i, a i)) (i : ι) (u : (ZMod (a i))ˣ) :
    (wP a coprime χ i) (u : ZMod (a i)) =
      ↑(χ.toUnitHom ((wbn a coprime).symm (Pi.mulSingle i u))) := by
  rw [← MulChar.coe_toUnitHom, wkN]
  rfl
theorem wwt
    (χ : DirichletCharacter R (∏ i, a i)) (i : ι) :
    wP a coprime χ i = 1 ↔
      ∀ u : (ZMod (a i))ˣ,
        χ.toUnitHom ((wbn a coprime).symm (Pi.mulSingle i u)) = 1 := by
  constructor
  · intro h u
    have hu : (wP a coprime χ i) (u : ZMod (a i)) = 1 := by
      rw [h, MulChar.one_apply_coe]
    rw [wkM] at hu
    exact Units.ext hu
  · intro h
    apply MulChar.ext
    intro u
    rw [MulChar.one_apply_coe, wkM, h u, Units.val_one]
theorem wjf
    (χ : DirichletCharacter R (∏ i, a i)) (u : (ZMod (∏ i, a i))ˣ) :
    χ (u : ZMod (∏ i, a i)) =
      ∏ i, (wP a coprime χ i) ((wbn a coprime u i : (ZMod (a i))ˣ) : ZMod (a i)) := by
  let x : (i : ι) → (ZMod (a i))ˣ := wbn a coprime u
  have hx : (wbn a coprime).symm x = u :=
    (wbn a coprime).symm_apply_apply u
  rw [← MulChar.coe_toUnitHom]
  have hprod : (∏ i, (wP a coprime χ i) ((x i : (ZMod (a i))ˣ) : ZMod (a i))) =
      ↑(∏ i, (wP a coprime χ i).toUnitHom (x i)) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact (MulChar.coe_toUnitHom (wP a coprime χ i) (x i)).symm
  rw [hprod]
  congr 1
  let g : ((j : ι) → (ZMod (a j))ˣ) →* Rˣ :=
    χ.toUnitHom.comp (wbn a coprime).symm.toMonoidHom
  have hmap : (∏ i, (wP a coprime χ i).toUnitHom (x i)) =
      g (∏ i, Pi.mulSingle i (x i)) := by
    rw [map_prod g]
    apply Finset.prod_congr rfl
    intro i _
    rw [wkN]
    rfl
  rw [hmap, Finset.univ_prod_mulSingle x]
  dsimp [g]
  exact congr_arg χ.toUnitHom hx.symm
end LocalDef
section ConductorDegenerate
end ConductorDegenerate
section ProductTwistAverages
variable {P : Finset ℕ}
variable (coprime : Pairwise (Function.onFun Nat.Coprime (fun (q : Subtype (· ∈ P)) => q.val)))
variable (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P), q.val))
theorem wnT
    (u : (ZMod (∏ q : Subtype (· ∈ P), q.val))ˣ) :
    χ (u : ZMod (∏ q : Subtype (· ∈ P), q.val)) =
      wbY (wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ)
        (wbn (fun (q : Subtype (· ∈ P)) => q.val) coprime u) :=
  wjf (fun (q : Subtype (· ∈ P)) => q.val) coprime χ u
end ProductTwistAverages
end Erdos1059
end

-- FiniteFourier
section
namespace Erdos1059
open scoped BigOperators
open scoped Classical
open Erdos1059
section CharacterUnitIdentities
lemma wAw {N : ℕ} (x : (ZMod N)ˣ) :
    (x : ZMod N)⁻¹ = ((x⁻¹ : (ZMod N)ˣ) : ZMod N) :=
  ZMod.inv_eq_of_mul_eq_one N (x : ZMod N) (x⁻¹ : (ZMod N)ˣ)
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
lemma wnf {N : ℕ} (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    χ (u⁻¹ : (ZMod N)ˣ) = (χ (u : (ZMod N)ˣ))⁻¹ := by
  have hmul : χ (u⁻¹ : (ZMod N)ˣ) * χ (u : (ZMod N)ˣ) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  exact (inv_eq_of_mul_eq_one_left hmul).symm
lemma wng {N : ℕ} (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    star (χ (u : (ZMod N)ˣ)) = χ (u⁻¹ : (ZMod N)ˣ) := by
  rw [wnf]
  have hnorm : ‖χ (u : (ZMod N)ˣ)‖ = 1 := DirichletCharacter.unit_norm_eq_one χ u
  have hnz : χ (u : (ZMod N)ˣ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hnz
  rw [inv_mul_cancel₀ hnz]
  have hconj : star (χ (u : (ZMod N)ˣ)) * χ (u : (ZMod N)ˣ) =
      (Complex.normSq (χ (u : (ZMod N)ˣ)) : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj _
  rw [hconj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
end CharacterUnitIdentities
section Cardinality
theorem card_units_eq_totient (N : ℕ) [NeZero N] :
    Fintype.card (ZMod N)ˣ = Nat.totient N :=
  ZMod.card_units_eq_totient N
end Cardinality
section FourierInversion
noncomputable def wr {N : ℕ} [NeZero N] (f : (ZMod N)ˣ → ℂ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  Local.wc (fun u => f u * star (χ (u : ZMod N)))
theorem woM {N : ℕ} [NeZero N] (f : (ZMod N)ˣ → ℂ) :
    wr f 1 = Local.wc f := by
  dsimp [wr, Local.wc]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have h1 : (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1 := MulChar.one_apply_coe u
  rw [h1, map_one, mul_one]
theorem woP {N : ℕ} [NeZero N] (f : (ZMod N)ˣ → ℂ) (x : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, wr f χ * χ (x : ZMod N)) = f x := by
  have : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent (ZMod N)ˣ : ℂ)) := inferInstance
  have hcard : (Fintype.card (ZMod N)ˣ : ℂ) = (Nat.totient N : ℂ) := by
    rw [card_units_eq_totient]
  have wkw : (Nat.totient N : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have wBh : (Fintype.card (ZMod N)ˣ : ℂ) ≠ 0 := by
    rw [hcard]
    exact wkw
  dsimp [wr, Local.wc]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hinner (u : (ZMod N)ˣ) :
      (∑ χ : DirichletCharacter ℂ N, (starRingEnd ℂ) (χ (u : ZMod N)) * χ (x : ZMod N)) =
        if u = x then (Nat.totient N : ℂ) else 0 := by
    have hstar (χ : DirichletCharacter ℂ N) :
        (starRingEnd ℂ) (χ (u : ZMod N)) = χ (u⁻¹ : (ZMod N)ˣ) :=
      wng χ u
    simp_rw [hstar]
    rw [← wAw]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (x : ZMod N)]
    have hext : ((u : ZMod N) = (x : ZMod N)) ↔ u = x := Units.ext_iff.symm
    by_cases hu : u = x
    · subst hu
      simp
    · have hu' : (u : ZMod N) ≠ (x : ZMod N) := hext.not.mpr hu
      simp [hu, hu']
  have wvx : (∑ u : (ZMod N)ˣ, f u * (∑ χ : DirichletCharacter ℂ N, (starRingEnd ℂ) (χ (u : ZMod N)) * χ (x : ZMod N))) =
      ∑ u : (ZMod N)ˣ, f u * (if u = x then (Nat.totient N : ℂ) else 0) :=
    Finset.sum_congr rfl (fun u _ => by rw [hinner u])
  rw [wvx]
  have hsum : (∑ u : (ZMod N)ˣ, f u * (if u = x then (Nat.totient N : ℂ) else 0)) =
      f x * (Nat.totient N : ℂ) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu
      simp [hu]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  rw [hsum, hcard, mul_div_cancel_right₀ _ wkw]
theorem woO {N : ℕ} [NeZero N]
    (f : (ZMod N)ˣ → ℂ) (x : (ZMod N)ˣ) :
    f x = Local.wc f +
      ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ N)), wr f χ * χ (x : ZMod N) := by
  classical
  rw [← woP f x]
  have hsplit := Fintype.sum_eq_add_sum_compl 1
    (fun χ : DirichletCharacter ℂ N => wr f χ * χ (x : ZMod N))
  rw [hsplit]
  congr 1
  · rw [woM]
    have h1 : (1 : DirichletCharacter ℂ N) (x : ZMod N) = 1 := MulChar.one_apply_coe x
    rw [h1, mul_one]
end FourierInversion
section WeightedExpansion
noncomputable def wfV {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (f : (ZMod N)ˣ → ℂ) (w : ι → ℂ) (p : ι → (ZMod N)ˣ) : ℂ :=
  ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ N)),
    wr f χ * (∑ i, w i * χ (p i : ZMod N))
theorem wAy {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (f : (ZMod N)ˣ → ℂ) (w : ι → ℂ) (p : ι → (ZMod N)ˣ) :
    (∑ i, w i * f (p i)) =
      Local.wc f * (∑ i, w i) + wfV f w p := by
  classical
  dsimp [wfV]
  simp_rw [woO f (p _)]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [mul_comm (w _) (Local.wc f)]
    rw [← Finset.mul_sum]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro i _
    ring
end WeightedExpansion
end Erdos1059
end

-- CutoffBounds
section
open scoped BigOperators
namespace Erdos1059.CutoffBounds
section ReciprocalSum
theorem wkE {q : ℝ} (hq : 4 ≤ q) :
    1 / (q - 2) ≤ 2 / q := by
  have wby : 0 < q := by linarith
  have wvd : 0 < q - 2 := by linarith
  rw [div_le_div_iff₀ wvd wby]
  linarith
theorem wwp {q z : ℝ} (hz : 0 < z) (hzq : z ≤ q)
    (hq : 4 ≤ q) (hlog : 1 ≤ Real.log q) :
    1 / (q - 2) ≤ 2 * Real.log q / z := by
  have h1 : 1 / (q - 2) ≤ 2 / q := wkE hq
  have h2 : 2 / q ≤ 2 / z := by
    have wby : 0 < q := by linarith
    exact div_le_div_of_nonneg_left (by norm_num) hz hzq
  have h3 : 2 / z ≤ 2 * Real.log q / z := by
    have : (2 : ℝ) * 1 ≤ 2 * Real.log q := mul_le_mul_of_nonneg_left hlog (by norm_num)
    rw [mul_one] at this
    exact div_le_div_of_nonneg_right this (le_of_lt hz)
  linarith
theorem wfU {q : ℝ} (hq : Real.exp 1 ≤ q) : 1 ≤ Real.log q := by
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog := Real.log_le_log hpos hq
  rw [Real.log_exp] at hlog
  exact hlog
theorem wge {α : Type*} (S : Finset α) (q : α → ℝ)
    (z D : ℝ) (hz : 0 < z) (hD : 1 ≤ D)
    (hzq : ∀ a ∈ S, z ≤ q a)
    (hq4 : ∀ a ∈ S, 4 ≤ q a)
    (hlog : ∀ a ∈ S, 1 ≤ Real.log (q a))
    (hprod : ∏ a ∈ S, q a ≤ D) :
    ∑ a ∈ S, 1 / (q a - 2) ≤ 2 * Real.log D / z := by
  by_cases hS : S.Nonempty
  · have wdA : ∀ a ∈ S, 1 / (q a - 2) ≤ 2 * Real.log (q a) / z := fun a ha =>
      wwp hz (hzq a ha) (hq4 a ha) (hlog a ha)
    have wdU : (∑ a ∈ S, 1 / (q a - 2)) ≤ ∑ a ∈ S, (2 * Real.log (q a) / z) :=
      Finset.sum_le_sum fun a ha => wdA a ha
    have hfactor : (∑ a ∈ S, (2 * Real.log (q a) / z)) = (2 / z) * ∑ a ∈ S, Real.log (q a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have wby : ∀ a ∈ S, 0 < q a := fun a ha => by
      have : 4 ≤ q a := hq4 a ha
      linarith
    have wuh : Real.log (∏ a ∈ S, q a) = ∑ a ∈ S, Real.log (q a) := by
      apply Real.log_prod
      intro a ha
      exact ne_of_gt (wby a ha)
    have wkq : 0 < ∏ a ∈ S, q a := Finset.prod_pos wby
    have wch : Real.log (∏ a ∈ S, q a) ≤ Real.log D :=
      Real.log_le_log wkq hprod
    have wcF : (2 / z) * ∑ a ∈ S, Real.log (q a) ≤ (2 / z) * Real.log D := by
      rw [← wuh]
      exact mul_le_mul_of_nonneg_left wch (by positivity)
    calc
      ∑ a ∈ S, 1 / (q a - 2) ≤ ∑ a ∈ S, (2 * Real.log (q a) / z) := wdU
      _ = (2 / z) * ∑ a ∈ S, Real.log (q a) := hfactor
      _ ≤ (2 / z) * Real.log D := wcF
      _ = 2 * Real.log D / z := by ring
  · rw [Finset.nonempty_iff_ne_empty, not_not] at hS
    subst hS
    simp only [Finset.sum_empty]
    have wkp : 0 ≤ Real.log D := by
      rw [← Real.log_one]
      exact Real.log_le_log zero_lt_one hD
    positivity
end ReciprocalSum
section DiagonalRowBounds
theorem wxx {α : Type*} (S : Finset α) (ρ : α → ℝ)
    (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (hρ : ∀ a ∈ S, 0 ≤ ρ a)
    (z D : ℝ) (hsum : ∑ a ∈ S, ρ a ≤ 2 * Real.log D / z) :
    ∏ a ∈ S, (1 + ((j : ℝ) - 1) * ρ a) ≤ Real.exp (2 * (k : ℝ) * Real.log D / z) := by
  have wdA : ∀ a ∈ S, 1 + ((j : ℝ) - 1) * ρ a ≤ Real.exp (((j : ℝ) - 1) * ρ a) := by
    intro a _
    rw [add_comm]
    exact Real.add_one_le_exp (((j : ℝ) - 1) * ρ a)
  have wdB : ∀ a ∈ S, 0 ≤ 1 + ((j : ℝ) - 1) * ρ a := by
    intro a ha
    have : 0 ≤ ((j : ℝ) - 1) * ρ a := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hj1 : 0 ≤ (j : ℝ) - 1 := by linarith
      exact mul_nonneg hj1 (hρ a ha)
    linarith
  have wbG : ∏ a ∈ S, (1 + ((j : ℝ) - 1) * ρ a) ≤
      ∏ a ∈ S, Real.exp (((j : ℝ) - 1) * ρ a) :=
    Finset.prod_le_prod wdB wdA
  have wtN : (∏ a ∈ S, Real.exp (((j : ℝ) - 1) * ρ a)) =
      Real.exp (∑ a ∈ S, ((j : ℝ) - 1) * ρ a) := by
    rw [← Real.exp_sum]
  rw [wtN, ← Finset.mul_sum] at wbG
  have wfO : 0 ≤ ∑ a ∈ S, ρ a := Finset.sum_nonneg hρ
  have wuc : (j : ℝ) - 1 ≤ (k : ℝ) := by
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    linarith
  have wik : ((j : ℝ) - 1) * ∑ a ∈ S, ρ a ≤ 2 * (k : ℝ) * Real.log D / z := by
    calc
      ((j : ℝ) - 1) * ∑ a ∈ S, ρ a ≤ (k : ℝ) * ∑ a ∈ S, ρ a :=
        mul_le_mul_of_nonneg_right wuc wfO
      _ ≤ (k : ℝ) * (2 * Real.log D / z) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)
      _ = 2 * (k : ℝ) * Real.log D / z := by ring
  exact le_trans wbG (Real.exp_le_exp.mpr wik)
theorem wxy {α : Type*} (S : Finset α) (ρ : α → ℝ)
    (k : ℕ) (wdD : ∀ a ∈ S, ρ a ≤ 1) (wdb : ∀ a ∈ S, 0 ≤ ρ a)
    (z D : ℝ) (hz : 0 < z) (hlogD : 0 ≤ Real.log D) :
    ∏ a ∈ S, (1 + ((0 : ℝ) - 1) * ρ a) ≤ Real.exp (2 * (k : ℝ) * Real.log D / z) := by
  have wdA : ∀ a ∈ S, 1 + ((0 : ℝ) - 1) * ρ a ≤ 1 := by
    intro a ha
    have : ((0 : ℝ) - 1) * ρ a = -ρ a := by ring
    rw [this]
    have : 0 ≤ ρ a := wdb a ha
    linarith
  have wdB : ∀ a ∈ S, 0 ≤ 1 + ((0 : ℝ) - 1) * ρ a := by
    intro a ha
    have : ((0 : ℝ) - 1) * ρ a = -ρ a := by ring
    rw [this]
    have : ρ a ≤ 1 := wdD a ha
    linarith
  have wbG : ∏ a ∈ S, (1 + ((0 : ℝ) - 1) * ρ a) ≤ ∏ a ∈ S, (1 : ℝ) :=
    Finset.prod_le_prod wdB wdA
  rw [Finset.prod_const_one] at wbG
  have wtM : 0 ≤ 2 * (k : ℝ) * Real.log D / z := by
    have : 0 ≤ 2 * (k : ℝ) := by positivity
    exact div_nonneg (mul_nonneg this hlogD) (le_of_lt hz)
  have wut : (1 : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log D / z) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr wtM
  exact le_trans wbG wut
theorem wje {α : Type*} (S : Finset α) (ρ : α → ℝ)
    (j k : ℕ) (hjk : j ≤ k) (wdb : ∀ a ∈ S, 0 ≤ ρ a) (wdD : ∀ a ∈ S, ρ a ≤ 1)
    (z D : ℝ) (hz : 0 < z) (hlogD : 0 ≤ Real.log D)
    (hsum : ∑ a ∈ S, ρ a ≤ 2 * Real.log D / z) :
    ∏ a ∈ S, (1 + ((j : ℝ) - 1) * ρ a) ≤ Real.exp (2 * (k : ℝ) * Real.log D / z) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · push_cast
    exact wxy S ρ k wdD wdb z D hz hlogD
  · exact wxx S ρ j k hj hjk wdb z D hsum
theorem wxH {Q I : Type*} [Fintype Q] [Fintype I]
    (ρ : Q → ℝ) (k : ℕ) (hk : Fintype.card I ≤ k)
    (hI : 1 ≤ Fintype.card I) (hρ : ∀ q, 0 ≤ ρ q)
    (z D : ℝ) (hsum : ∑ q, ρ q ≤ 2 * Real.log D / z) :
    wu (I := I) ρ ≤ Real.exp (2 * (k : ℝ) * Real.log D / z) := by
  have hsharp := Erdos1059.wxG ρ hρ hI
  have wfO : 0 ≤ ∑ q, ρ q := Finset.sum_nonneg fun q _ => hρ q
  have wpD : ((Fintype.card I : ℝ) - 1) ≤ (k : ℝ) := by
    have : (Fintype.card I : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have wik : ((Fintype.card I : ℝ) - 1) * ∑ q, ρ q ≤ 2 * (k : ℝ) * Real.log D / z := by
    calc
      ((Fintype.card I : ℝ) - 1) * ∑ q, ρ q ≤ (k : ℝ) * ∑ q, ρ q :=
        mul_le_mul_of_nonneg_right wpD wfO
      _ ≤ (k : ℝ) * (2 * Real.log D / z) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)
      _ = 2 * (k : ℝ) * Real.log D / z := by ring
  exact le_trans hsharp (Real.exp_le_exp.mpr wik)
end DiagonalRowBounds
section ConductorCost
theorem wxB {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a ^ r) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_cons_of_mem hx)
    have wcW : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg hfs
    rw [Real.mul_rpow hfa wcW, ih hfs]
theorem wyt {q : ℝ} (hq : 0 < q) :
    q ^ (1 / 10 : ℝ) / q = q ^ (-9 / 10 : ℝ) := by
  have hq1 : q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
  nth_rw 2 [hq1]
  rw [← Real.rpow_sub hq]
  congr 1
  norm_num
theorem wnx {α : Type*} (R : Finset α) (q : α → ℝ) (k : ℕ)
    (wby : ∀ a ∈ R, 0 < q a)
    (hcost : ∀ a ∈ R, 6 * (k : ℝ) ^ 2 ≤ (q a) ^ (1 / 10 : ℝ)) :
    (6 * (k : ℝ) ^ 2) ^ R.card / ∏ a ∈ R, q a ≤ (∏ a ∈ R, q a) ^ (-9 / 10 : ℝ) := by
  have wdA : ∀ a ∈ R, 6 * (k : ℝ) ^ 2 / q a ≤ (q a) ^ (-9 / 10 : ℝ) := by
    intro a ha
    have hdiv := div_le_div_of_nonneg_right (hcost a ha) (le_of_lt (wby a ha))
    rw [wyt (wby a ha)] at hdiv
    exact hdiv
  have wdB : ∀ a ∈ R, 0 ≤ 6 * (k : ℝ) ^ 2 / q a := by
    intro a ha
    have hnum : 0 ≤ 6 * (k : ℝ) ^ 2 := by positivity
    exact div_nonneg hnum (le_of_lt (wby a ha))
  have wbG : (∏ a ∈ R, (6 * (k : ℝ) ^ 2 / q a)) ≤ ∏ a ∈ R, (q a) ^ (-9 / 10 : ℝ) :=
    Finset.prod_le_prod wdB wdA
  rw [Finset.prod_div_distrib, Finset.prod_const] at wbG
  rw [← wxB R q (-9 / 10 : ℝ) (fun a ha => le_of_lt (wby a ha))] at wbG
  exact wbG
end ConductorCost
end Erdos1059.CutoffBounds
end

-- FourierCoefficientBounds
section
namespace Erdos1059
open scoped BigOperators Classical
section CRTBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
variable (coprime : Pairwise (Function.onFun Nat.Coprime (fun (q : Subtype (· ∈ P)) => q.val)))
variable [NeZero (∏ q : Subtype (· ∈ P), q.val)]
noncomputable def wcm
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (u : (ZMod (∏ q : Subtype (· ∈ P), q.val))ˣ) : ℝ :=
  ∑ s ∈ T, c s * wlS (fun (q : Subtype (· ∈ P)) => q.val) coprime roots s u
omit [Fintype ι] [DecidableEq ι] [NeZero (∏ q : Subtype (· ∈ P), q.val)] in
theorem wAb
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (u : (ZMod (∏ q : Subtype (· ∈ P), q.val))ˣ) :
    wcm coprime roots T c u =
      wba (fun q => (ZMod q.val)ˣ) roots T c
        (wbn (fun (q : Subtype (· ∈ P)) => q.val) coprime u) := by
  dsimp [wcm, wba, wlS]
omit [Fintype ι] [DecidableEq ι] in
theorem wgC
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P), q.val))
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ) :
    wr (fun u => ((wcm coprime roots T c u : ℂ) ^ 2)) χ =
      wcL roots
        (wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ) T c := by
  let aP : Subtype (· ∈ P) → ℕ := fun q => q.val
  let e := wbn aP coprime
  let F : ((q : Subtype (· ∈ P)) → (ZMod q.val)ˣ) → ℂ := fun x =>
    ((wba (fun q => (ZMod q.val)ˣ) roots T c x : ℂ) ^ 2) *
      star (wbY (wP aP coprime χ) x)
  have hcomp : (fun u : (ZMod (∏ q : Subtype (· ∈ P), q.val))ˣ =>
      ((wcm coprime roots T c u : ℂ) ^ 2) * star (χ (u : ZMod (∏ q : Subtype (· ∈ P), q.val)))) =
      fun u => F (e u) := by
    funext u
    dsimp [F]
    rw [wAb]
    congr 1
    exact congr_arg star (wnT coprime χ u)
  have hav : Local.wc (fun u => F (e u)) = Local.wc F :=
    wgj e.toEquiv F
  change Local.wc (fun u => ((wcm coprime roots T c u : ℂ) ^ 2) *
    star (χ (u : ZMod (∏ q : Subtype (· ∈ P), q.val)))) = _
  rw [hcomp]
  exact hav
end CRTBridge
section Vanishing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
omit [DecidableEq ι] in
theorem wAc
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (wI : ∀ q ∈ P, 0 < q)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (D : ℕ)
    (wcQ : ∀ s ∈ T, s.wh ≤ D)
    (wbf : D ^ 2 < ∏ q ∈ wbR P χ, q) :
    wcL roots χ T c = 0 := by
  rw [wiI]
  have hpos (s t : wa ι ℕ P) : 0 < s.wh * t.wh := by
    have wdT : 0 < s.wh := Finset.prod_pos (fun q hq => wI q (s.wN hq))
    have wcZ : 0 < t.wh := Finset.prod_pos (fun q hq => wI q (t.wN hq))
    exact mul_pos wdT wcZ
  have hzero (s : wa ι ℕ P) (hs : s ∈ T) (t : wa ι ℕ P) (ht : t ∈ T) :
      wbm roots χ s t = 0 := by
    by_contra hne
    have hle := wnE roots χ s t D
      (wcQ s hs) (wcQ t ht) hne (hpos s t)
    exact (lt_irrefl _ (wbf.trans_le hle)).elim
  have wvz : ∑ s ∈ T, ∑ t ∈ T, (c s : ℂ) * (c t : ℂ) * wbm roots χ s t = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    apply Finset.sum_eq_zero
    intro t ht
    rw [hzero s hs t ht, mul_zero]
  exact wvz
omit [DecidableEq ι] in
theorem wjv
    (coprime : Pairwise (Function.onFun Nat.Coprime (fun (q : Subtype (· ∈ P)) => q.val)))
    [NeZero (∏ q : Subtype (· ∈ P), q.val)]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P), q.val))
    (wI : ∀ q ∈ P, 0 < q)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (D : ℕ)
    (wcQ : ∀ s ∈ T, s.wh ≤ D)
    (wbf : D ^ 2 < ∏ q ∈ wbR P (wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ), q) :
    wr (fun u => ((wcm coprime roots T c u : ℂ) ^ 2)) χ = 0 := by
  rw [wgC]
  exact wAc roots
    (wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ)
    wI T c D wcQ wbf
omit [Fintype ι] [DecidableEq ι] in
theorem wAd [IsEmpty ι]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (q₀ : Subtype (· ∈ P)) (hχ : χ q₀ ≠ 1) :
    wcL roots χ T c = 0 := by
  rw [wiI]
  have hzero (s t : wa ι ℕ P) : wbm roots χ s t = 0 := by
    have weX : s.wg q₀.val = none := by
      dsimp [wa.wg]
      split_ifs with h
      · exact (IsEmpty.false (Classical.choose h)).elim
      · rfl
    have wfa : t.wg q₀.val = none := by
      dsimp [wa.wg]
      split_ifs with h
      · exact (IsEmpty.false (Classical.choose h)).elim
      · rfl
    exact wmc roots χ s t q₀ hχ weX wfa
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  rw [hzero s t, mul_zero]
end Vanishing
section MajorantBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
noncomputable def wS (B : ℝ) (u : wa ι ℕ P) : ℝ :=
  ∏ i : ι, |a B (u.wo i)|
omit [DecidableEq ι] [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wlW (B : ℝ) (u : wa ι ℕ P) :
    0 ≤ wS B u :=
  Finset.prod_nonneg (fun _ _ => abs_nonneg _)
omit [DecidableEq ι] [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wnk (T : Finset (wa ι ℕ P))
    (s : wa ι ℕ P) (R : Finset ℕ)
    (B : ℝ) (hB : 0 < B)
    {L : ℝ} (hL : 1 < L) (hBL : 1 ≤ B * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ))
    (c : wa ι ℕ P → ℝ)
    (hc : ∀ s ∈ T, |c s| ≤ wS B s)
    (hs : s ∈ T) :
    |c s| ≤ wS B (s.wi R) :=
  woS s R B hB hL hBL wI we (c s) (hc s hs)
theorem wAh
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (hroot : ∀ q, Function.Injective (roots q))
    (hcard : ∀ (q : Subtype (· ∈ P)), 1 < Fintype.card ((ZMod q.val)ˣ))
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (R : Finset ℕ) (hRP : R ⊆ P)
    (wK : ∀ r : Subtype (· ∈ R), (r.val).Prime)
    (wbB : ∀ r : Subtype (· ∈ R), 5 ≤ r.val)
    (hχ_R : ∀ r : Subtype (· ∈ R), χ ⟨r.val, hRP r.2⟩ ≠ 1)
    (wbI : ∀ q : Subtype (· ∈ P), q.val ∉ R → χ q = 1)
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (B_coeff : ℝ) (wdm : 0 < B_coeff)
    (L : ℝ) (hL : 1 < L) (hBL : 1 ≤ B_coeff * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ))
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (hc : ∀ s ∈ T, |c s| ≤ wS B_coeff s)
    (B_row : ℝ)
    (wcf : ∀ (S : Finset ℕ) (hS : S ∈ (T.image (fun s => s.wi R)).image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho ((ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P)).val)ˣ) ℝ) ≤ B_row) :
    ‖wcL roots χ T c‖ ≤
      (B_row * wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff)) *
        ((6 * (k : ℝ) ^ 2) ^ R.card / ∏ q ∈ R, (q : ℝ)) := by
  have wkg (u : wa ι ℕ P) : 0 ≤ wS B_coeff u :=
    wlW B_coeff u
  have hhc (s : wa ι ℕ P) (hs : s ∈ T) :
      |c s| ≤ wS B_coeff (s.wi R) :=
    wnk T s R B_coeff wdm hL hBL wI we c hc hs
  exact wAe roots hroot hcard χ R hRP wK wbB hχ_R wbI
    k hk T c (wS B_coeff) wkg hhc B_row wcf
theorem wAf
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (hroot : ∀ q, Function.Injective (roots q))
    (hcard : ∀ (q : Subtype (· ∈ P)), 1 < Fintype.card ((ZMod q.val)ˣ))
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (R : Finset ℕ) (hRP : R ⊆ P)
    (wK : ∀ r : Subtype (· ∈ R), (r.val).Prime)
    (wbB : ∀ r : Subtype (· ∈ R), 5 ≤ r.val)
    (hχ_R : ∀ r : Subtype (· ∈ R), χ ⟨r.val, hRP r.2⟩ ≠ 1)
    (wbI : ∀ q : Subtype (· ∈ P), q.val ∉ R → χ q = 1)
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (B_coeff : ℝ) (wdm : 0 < B_coeff)
    (L : ℝ) (hL : 1 < L) (hBL : 1 ≤ B_coeff * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ))
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (hc : ∀ s ∈ T, |c s| ≤ wS B_coeff s)
    (B_row : ℝ) (_hB_row_nonneg : 0 ≤ B_row) (wen : B_row ≤ 2)
    (wcf : ∀ (S : Finset ℕ) (hS : S ∈ (T.image (fun s => s.wi R)).image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho ((ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P)).val)ˣ) ℝ) ≤ B_row)
    (A : ℝ) (_hA_nonneg : 0 ≤ A)
    (hmass : wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) ≤ A ^ Fintype.card ι) :
    ‖wcL roots χ T c‖ ≤
      2 * A ^ Fintype.card ι * ((6 * (k : ℝ) ^ 2) ^ R.card / ∏ q ∈ R, (q : ℝ)) := by
  have hmain := wAh roots hroot hcard χ R hRP wK wbB
    hχ_R wbI k hk B_coeff wdm L hL hBL wI we T c hc B_row wcf
  have whE : 0 ≤ (6 * (k : ℝ) ^ 2) ^ R.card / ∏ q ∈ R, (q : ℝ) := by
    apply div_nonneg
    · positivity
    · apply Finset.prod_nonneg
      intro q hq
      have : 5 ≤ q := wbB ⟨q, hq⟩
      have : 0 < q := by linarith
      positivity
  have whY : 0 ≤ wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) := by
    dsimp [wE]
    apply Finset.sum_nonneg
    intro u _
    apply mul_nonneg (sq_nonneg _)
    dsimp [wn]
    apply Finset.prod_nonneg
    intro q _
    dsimp [rho]
    apply div_nonneg (by norm_num)
    have : (2 : ℝ) ≤ (Fintype.card ((ZMod (⟨q.val, u.wN q.2⟩ : Subtype (· ∈ P)).val)ˣ) : ℝ) := by
      exact_mod_cast (hcard ⟨q.val, u.wN q.2⟩)
    linarith
  have wbG : B_row * wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) ≤
      2 * A ^ Fintype.card ι := by
    have h1 : B_row * wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) ≤
        2 * wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) :=
      mul_le_mul_of_nonneg_right wen whY
    have h2 : 2 * wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) ≤
        2 * A ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_left hmass (by norm_num)
    exact h1.trans h2
  have hbound := mul_le_mul_of_nonneg_right wbG whE
  exact hmain.trans hbound
theorem wAg
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (hroot : ∀ q, Function.Injective (roots q))
    (hcard : ∀ (q : Subtype (· ∈ P)), 1 < Fintype.card ((ZMod q.val)ˣ))
    (χ : (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val)
    (R : Finset ℕ) (hRP : R ⊆ P)
    (wK : ∀ r : Subtype (· ∈ R), (r.val).Prime)
    (wbB : ∀ r : Subtype (· ∈ R), 5 ≤ r.val)
    (hχ_R : ∀ r : Subtype (· ∈ R), χ ⟨r.val, hRP r.2⟩ ≠ 1)
    (wbI : ∀ q : Subtype (· ∈ P), q.val ∉ R → χ q = 1)
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (B_coeff : ℝ) (wdm : 0 < B_coeff)
    (L : ℝ) (hL : 1 < L) (hBL : 1 ≤ B_coeff * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ))
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (hc : ∀ s ∈ T, |c s| ≤ wS B_coeff s)
    (B_row : ℝ) (_hB_row_nonneg : 0 ≤ B_row) (wen : B_row ≤ 2)
    (wcf : ∀ (S : Finset ℕ) (hS : S ∈ (T.image (fun s => s.wi R)).image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho ((ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P)).val)ˣ) ℝ) ≤ B_row)
    (A : ℝ) (_hA_nonneg : 0 ≤ A)
    (hmass : wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) ≤ A ^ Fintype.card ι)
    (weJ : ∀ q ∈ R, 6 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ)) :
    ‖wcL roots χ T c‖ ≤
      2 * A ^ Fintype.card ι * (∏ q ∈ R, (q : ℝ)) ^ (-9 / 10 : ℝ) := by
  have wqb := wAf roots hroot hcard χ R hRP wK wbB
    hχ_R wbI k hk B_coeff wdm L hL hBL wI we T c hc B_row _hB_row_nonneg wen wcf A _hA_nonneg hmass
  have wby : ∀ a ∈ R, 0 < (a : ℝ) := fun a ha => by
    have : 5 ≤ a := wbB ⟨a, ha⟩
    have : 0 < a := by linarith
    positivity
  have hcost := CutoffBounds.wnx R (fun q => (q : ℝ)) k wby weJ
  have woZ : 0 ≤ 2 * A ^ Fintype.card ι := by
    apply mul_nonneg (by norm_num)
    exact pow_nonneg _hA_nonneg _
  have hmult := mul_le_mul_of_nonneg_left hcost woZ
  exact wqb.trans hmult
theorem woN
    (coprime : Pairwise (Function.onFun Nat.Coprime (fun (q : Subtype (· ∈ P)) => q.val)))
    [NeZero (∏ q : Subtype (· ∈ P), q.val)]
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (hroot : ∀ q, Function.Injective (roots q))
    (hcard : ∀ (q : Subtype (· ∈ P)), 1 < Fintype.card ((ZMod q.val)ˣ))
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P), q.val))
    (R : Finset ℕ) (hRP : R ⊆ P)
    (wK : ∀ r : Subtype (· ∈ R), (r.val).Prime)
    (wbB : ∀ r : Subtype (· ∈ R), 5 ≤ r.val)
    (hχ_R : ∀ r : Subtype (· ∈ R), wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ ⟨r.val, hRP r.2⟩ ≠ 1)
    (wbI : ∀ q : Subtype (· ∈ P), q.val ∉ R → wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ q = 1)
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (B_coeff : ℝ) (wdm : 0 < B_coeff)
    (L : ℝ) (hL : 1 < L) (hBL : 1 ≤ B_coeff * Real.log L)
    (wI : ∀ q ∈ P, 0 < q) (we : ∀ q ∈ P, L ≤ (q : ℝ))
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (hc : ∀ s ∈ T, |c s| ≤ wS B_coeff s)
    (B_row : ℝ) (_hB_row_nonneg : 0 ≤ B_row) (wen : B_row ≤ 2)
    (wcf : ∀ (S : Finset ℕ) (hS : S ∈ (T.image (fun s => s.wi R)).image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho ((ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P)).val)ˣ) ℝ) ≤ B_row)
    (A : ℝ) (_hA_nonneg : 0 ≤ A)
    (hmass : wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B_coeff) ≤ A ^ Fintype.card ι)
    (weJ : ∀ q ∈ R, 6 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ)) :
    ‖wr (fun u => ((wcm coprime roots T c u : ℂ) ^ 2)) χ‖ ≤
      2 * A ^ Fintype.card ι * (∏ q ∈ R, (q : ℝ)) ^ (-9 / 10 : ℝ) := by
  rw [wgC]
  exact wAg roots hroot hcard
    (wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ)
    R hRP wK wbB hχ_R wbI k hk B_coeff wdm L hL hBL wI we
    T c hc B_row _hB_row_nonneg wen wcf A _hA_nonneg hmass weJ
end MajorantBounds
end Erdos1059
end

namespace Erdos1059
noncomputable def Brho (P : Finset ℕ) : ℝ :=
  wl (∏ p ∈ P, p).divisors PrimeProducts.rho
namespace NormalizerParameters
open Erdos1059.Parameters Filter
noncomputable def wbs : ℝ := 1 / (3200 * Real.exp 6)
theorem wcw : 0 < wbs := by
  dsimp [wbs]
  positivity
theorem wgz [Fact H2] :
    ∀ᶠ X in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      wbs ≤ Brho (OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h)) :=
  (Fact.out : H2).2
theorem woo [Fact H2] :
    ∀ᶠ X in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      1 ≤ Brho (OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h)) * Real.log (z X) := by
  have wG := wgz
  have wrz : ∀ᶠ X in atTop, 1 / wbs ≤ Real.log (z X) := by
    have wcq := (Real.tendsto_log_atTop.comp wcK).eventually_ge_atTop (1 / wbs)
    exact wcq
  filter_upwards [wG, wrz] with X hB hlogz
  intro k h h_ge hinj h_le hk
  have wfy := hB k h h_ge hinj h_le hk
  have h1 : 1 = wbs * (1 / wbs) := by
    rw [one_div, mul_inv_cancel₀ wcw.ne']
  rw [h1]
  have wA : 0 ≤ Brho (OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h)) :=
    wcw.le.trans wfy
  have whV : 0 ≤ 1 / wbs := one_div_nonneg.mpr wcw.le
  exact mul_le_mul wfy hlogz whV wA

end NormalizerParameters
namespace EulerBounds
noncomputable def wdK : ℝ :=
  Real.exp (1 / 2 + 16 * Real.exp 2 + 12)
theorem wiQ : 0 < wdK :=
  Real.exp_pos _
theorem wza [Fact H2] {z y : ℝ} (hz : 4 ≤ z) (hzy : z ≤ y)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / Real.log y)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ y) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, PrimeProducts.rho d * (d : ℝ) ^ γ ≤
      wdK * (Real.log y / Real.log z) :=
  (Fact.out : H2).1 hz hzy hγ0 hγ hP
end EulerBounds
end Erdos1059

-- SieveConstruction
section
open scoped BigOperators Classical
namespace Erdos1059.SieveConstruction
noncomputable def P {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : Finset ℕ :=
  OmittedPrimes.wbC (Parameters.z X) (Parameters.y X) (AuxiliaryPrimes.Delta h)
noncomputable def N {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : ℕ :=
  ∏ q ∈ P X h, q
noncomputable def B {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : ℝ :=
  Erdos1059.Brho (P X h)
noncomputable def A {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : ℝ :=
  wj (B X h) (N X h).divisors PrimeProducts.rho
noncomputable def Dn (X : ℝ) : ℕ :=
  Nat.floor (Parameters.D X)
theorem wW {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {q : ℕ} (hq : q ∈ P X h) : q.Prime := by
  rw [P, OmittedPrimes.wbC, Finset.mem_filter] at hq
  rw [OmittedPrimes.wfv, Finset.mem_filter] at hq
  exact hq.1.2.1
theorem wdZ {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {q : ℕ} (hq : q ∈ P X h) :
    ¬(q ∣ AuxiliaryPrimes.Delta h) := by
  rw [P, OmittedPrimes.wbC, Finset.mem_filter] at hq
  exact hq.2
theorem N_pos {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : 0 < N X h := by
  dsimp [N]
  apply Finset.prod_pos
  intro q hq
  exact (wW X h hq).pos
instance wdW {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : NeZero (N X h) :=
  ⟨(N_pos X h).ne'⟩
theorem wcI {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    Pairwise (Function.onFun Nat.Coprime (fun (q : Subtype (· ∈ P X h)) => q.val)) :=
  wcJ (P X h) (fun _ hq => wW X h hq)
instance wwn {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (q : Subtype (· ∈ P X h)) :
    NeZero q.val :=
  ⟨(wW X h q.2).ne_zero⟩
def root {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (q : Subtype (· ∈ P X h)) (i : Fin k) : (ZMod q.val)ˣ :=
  AuxiliaryPrimes.weg h q.val (wW X h q.2) (wdZ X h q.2) i
theorem wnj {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (q : Subtype (· ∈ P X h)) (i : Fin k) :
    (root X h q i : ZMod q.val) = (h i : ZMod q.val) :=
  AuxiliaryPrimes.wgl h q.val (wW X h q.2) (wdZ X h q.2) i
theorem wfg {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (q : Subtype (· ∈ P X h)) :
    Function.Injective (root X h q) :=
  AuxiliaryPrimes.wmd h q.val (wW X h q.2) (wdZ X h q.2)
theorem wcu {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    (∏ q : Subtype (· ∈ P X h), q.val) = N X h :=
  wiv (P X h)
instance wfR {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    NeZero (∏ q : Subtype (· ∈ P X h), q.val) := by
  rw [wcu]
  exact wdW X h
noncomputable def wlo {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    ZMod (∏ q : Subtype (· ∈ P X h), q.val) ≃+* ZMod (N X h) :=
  ZMod.ringEquivCongr (wcu X h)
noncomputable def wcb {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ ≃* (ZMod (N X h))ˣ :=
  Units.mapEquiv (wlo X h).toMulEquiv
noncomputable def crtP {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ ≃* ((q : Subtype (· ∈ P X h)) → (ZMod q.val)ˣ) :=
  wbn (fun (q : Subtype (· ∈ P X h)) => q.val) (wcI X h)
noncomputable def crtN {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    (ZMod (N X h))ˣ ≃* ((q : Subtype (· ∈ P X h)) → (ZMod q.val)ˣ) :=
  (wcb X h).symm.trans (crtP X h)
noncomputable def wdJ {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (x : (q : Subtype (· ∈ P X h)) → (ZMod q.val)ˣ) : ℝ :=
  wee (fun q => (ZMod q.val)ˣ) (root X h) (Dn X) (B X h) x
noncomputable def wbv {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (u : (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ) : ℝ :=
  wcm (wcI X h) (root X h)
    (wt (Dn X)) (wx (B X h)) u
noncomputable def R {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (u : (ZMod (N X h))ˣ) : ℝ :=
  wbv X h ((wcb X h).symm u)
noncomputable def wiK {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (x : (q : Subtype (· ∈ P X h)) → (ZMod q.val)ˣ) : ℝ :=
  wfd (fun q => (ZMod q.val)ˣ) (root X h) (Dn X) (B X h) i x
noncomputable def wbw {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (u : (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ) : ℝ :=
  wcm (wcI X h) (fun q ⟨j, _⟩ => root X h q j)
    (wt (Dn X)) (wbr (fun q => (ZMod q.val)ˣ) (Dn X) (B X h) i) u
noncomputable def Ri {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (u : (ZMod (N X h))ˣ) : ℝ :=
  wbw X h i ((wcb X h).symm u)
theorem wms {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (t : wa {j : Fin k // j ≠ i} ℕ (P X h))
    (whh : 0 ≤ wZ (fun q => (ZMod q.val)ˣ) i t (Dn X) (B X h))
    (whg : wZ (fun q => (ZMod q.val)ˣ) i t (Dn X) (B X h) ≤ 1) :
    |wbr (fun q => (ZMod q.val)ˣ) (Dn X) (B X h) i t| ≤
      wS (B X h) t :=
  wmw (fun q => (ZMod q.val)ˣ) (Dn X) (B X h) i t whh whg
theorem wxn {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {p : ℕ}
    (wV : Parameters.y X < (p : ℝ)) {q : ℕ} (hq : q ∈ P X h) :
    q < p := by
  have hy : 0 ≤ Parameters.y X := (Real.exp_pos _).le
  rw [P, OmittedPrimes.wbN hy] at hq
  have wdS : (q : ℝ) ≤ Parameters.y X := hq.2.2.1
  have weU : (q : ℝ) < (p : ℝ) := wdS.trans_lt wV
  exact Nat.cast_lt.mp weU
noncomputable def wbj {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {p : ℕ}
    (hp : p.Prime) (wV : Parameters.y X < (p : ℝ)) :
    (ZMod (N X h))ˣ :=
  wle (P X h) (fun _ hq => wW X h hq) p hp
    (fun _ hq => wxn X h wV hq)
theorem wgk {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {p : ℕ}
    (hp : p.Prime) (wV : Parameters.y X < (p : ℝ)) :
    (wbj X h hp wV : ZMod (N X h)) = (p : ZMod (N X h)) :=
  wni (P X h) (fun _ hq => wW X h hq) p hp _
theorem wnh {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {p : ℕ}
    (hp : p.Prime) (wV : Parameters.y X < (p : ℝ))
    (q : Subtype (· ∈ P X h)) :
    (crtN X h (wbj X h hp wV) q : ZMod q.val) = (p : ZMod q.val) := by
  let u := (wcb X h).symm (wbj X h hp wV)
  have hu : (u : ZMod (∏ q' : Subtype (· ∈ P X h), q'.val)) = (p : ZMod (∏ q' : Subtype (· ∈ P X h), q'.val)) := by
    change (wlo X h).symm (wbj X h hp wV : ZMod (N X h)) = (p : ZMod _)
    rw [wgk, map_natCast]
  exact wnP (fun (q' : Subtype (· ∈ P X h)) => q'.val) (wcI X h) u p hu q
theorem wwD {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k) {p : ℕ}
    (hp : p.Prime) (wV : Parameters.y X < (p : ℝ)) (h_le : h i ≤ p)
    (q : Subtype (· ∈ P X h)) (hnd : ¬(q.val ∣ (p - h i))) :
    crtN X h (wbj X h hp wV) q ≠ root X h q i := by
  intro heq
  have hcoe : (crtN X h (wbj X h hp wV) q : ZMod q.val) =
      (root X h q i : ZMod q.val) := by rw [heq]
  rw [wnh, wnj] at hcoe
  have hsub : (p : ZMod q.val) - (h i : ZMod q.val) = 0 := sub_eq_zero.mpr hcoe
  have hnat : ((p - h i : ℕ) : ZMod q.val) = (p : ZMod q.val) - (h i : ZMod q.val) := by
    exact Nat.cast_sub h_le
  rw [← hnat] at hsub
  rw [CharP.cast_eq_zero_iff (ZMod q.val) q.val] at hsub
  exact hnd hsub
theorem wmg {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    {p : ℕ} (hp : p.Prime) (wV : Parameters.y X < (p : ℝ)) (h_le : h i ≤ p)
    (weP : ∀ q ∈ P X h, ¬(q ∣ (p - h i))) :
    R X h (wbj X h hp wV) = Ri X h i (wbj X h hp wV) := by
  have wI : ∀ q ∈ P X h, 0 < q := fun q hq => (wW X h hq).pos
  have hne : ∀ q : Subtype (· ∈ P X h), crtN X h (wbj X h hp wV) q ≠ root X h q i := by
    intro q
    exact wwD X h i hp wV h_le q (weP q.val q.2)
  exact wzU (fun q => (ZMod q.val)ˣ) (root X h) (Dn X) (B X h) i wI _ hne
theorem wmk {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    {p : ℕ} (hp : p.Prime) (wV : Parameters.y X < (p : ℝ)) (h_le : h i ≤ p)
    (weP : ∀ q ∈ P X h, ¬(q ∣ (p - h i))) :
    (R X h (wbj X h hp wV)) ^ 2 ≤ (Ri X h i (wbj X h hp wV)) ^ 2 := by
  rw [wmg X h i hp wV h_le weP]
theorem wfs [Fact H2] :
    ∀ᶠ X in Filter.atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      (∀ q ∈ P X h, 5 ≤ q) ∧
      (∀ q ∈ P X h, (q : ℝ) < X) ∧
      0 < B X h ∧
      1 ≤ B X h * Real.log (Parameters.z X) := by
  have hz4 : ∀ᶠ X in Filter.atTop, 4 ≤ Parameters.z X :=
    Parameters.wcK.eventually_ge_atTop 4
  have hyX : ∀ᶠ X in Filter.atTop, Parameters.y X < X :=
    Parameters.wjn
  have hB := NormalizerParameters.wgz
  have hBz := NormalizerParameters.woo
  filter_upwards [hz4, hyX, hB, hBz] with X wwb wvX hB_X wpt
  intro k h h1 hinj hle hk
  have wfy := hB_X k h h1 hinj hle hk
  have wpu := wpt k h h1 hinj hle hk
  have wA : 0 < B X h := by
    dsimp [B]
    exact NormalizerParameters.wcw.trans_le wfy
  refine ⟨?_, ?_, wA, wpu⟩
  · intro q hq
    have hy : 0 ≤ Parameters.y X := (Real.exp_pos _).le
    rw [P, OmittedPrimes.wbN hy] at hq
    have wwd : Parameters.z X < (q : ℝ) := hq.2.1
    have wpe : 4 < (q : ℝ) := wwb.trans_lt wwd
    have wAL : 4 < q := by exact_mod_cast wpe
    omega
  · intro q hq
    have hy : 0 ≤ Parameters.y X := (Real.exp_pos _).le
    rw [P, OmittedPrimes.wbN hy] at hq
    have wdS : (q : ℝ) ≤ Parameters.y X := hq.2.2.1
    exact wdS.trans_lt wvX
theorem wos [Fact H2] :
    ∀ᶠ X in Filter.atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      ∀ q ∈ P X h, (q : ℝ) < X := by
  filter_upwards [wfs] with X hX k h h1 hinj hle hk
  exact (hX k h h1 hinj hle hk).2.1
end Erdos1059.SieveConstruction
end

-- Elementary
section
namespace Erdos1059
theorem wns {n d : ℕ} (hd : 2 ≤ d) (hdn : d ∣ n)
    (hlt : d < n) : Nat.Composite n :=
  ⟨by omega, Nat.not_prime_of_dvd_of_lt hdn hd hlt⟩
end Erdos1059
end

-- WeightedCover
section
namespace Erdos1059
open scoped BigOperators
theorem woz {α ι : Type*}
    (s : Finset α) (I : Finset ι) (w : α → ℝ) (bad : α → ι → Prop)
    [∀ a i, Decidable (bad a i)]
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hlt : (∑ a ∈ s, w a * ∑ i ∈ I, if bad a i then (1 : ℝ) else 0) <
      ∑ a ∈ s, w a) :
    ∃ a ∈ s, 0 < w a ∧ ∀ i ∈ I, ¬ bad a i := by
  classical
  by_contra h
  push Not at h
  have hle : (∑ a ∈ s, w a) ≤
      ∑ a ∈ s, w a * ∑ i ∈ I, if bad a i then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro a ha
    by_cases hpos : 0 < w a
    · obtain ⟨i, hi, hbad⟩ := h a ha hpos
      have hcount : (1 : ℝ) ≤ ∑ i ∈ I, if bad a i then (1 : ℝ) else 0 := by
        calc
          1 = (if bad a i then (1 : ℝ) else 0) := by simp [hbad]
          _ ≤ ∑ i ∈ I, if bad a i then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun i => if bad a i then (1 : ℝ) else 0) (fun j _ => by split_ifs <;> positivity) hi
      simpa using mul_le_mul_of_nonneg_left hcount (hw a ha)
    · have hz : w a = 0 := le_antisymm (le_of_not_gt hpos) (hw a ha)
      simp [hz]
  exact (not_lt_of_ge hle) hlt
end Erdos1059
end

-- PrimeCover
section
open scoped BigOperators
open Finset
namespace Erdos1059
noncomputable def wz (X : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime
theorem wkV {X : ℝ} (hX : 0 ≤ X) (p : ℕ) :
    p ∈ wz X ↔ Nat.Prime p ∧ 2 * X < (p : ℝ) ∧ (p : ℝ) ≤ 3 * X := by
  rw [wz, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    refine ⟨hp, ?_, ?_⟩
    · have h1 : (⌊2 * X⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlo
      have h2 : 2 * X < (⌊2 * X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * X)
      linarith
    · exact (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))
  · rintro ⟨hp, hlo, hhi⟩
    refine ⟨⟨?_, ?_⟩, hp⟩
    · have h_le : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
      exact_mod_cast (Nat.floor_lt (by linarith)).mpr hlo
    · exact Nat.le_floor hhi
theorem wlh {X : ℝ} {p : ℕ} (hp : p ∈ wz X) :
    Nat.Prime p :=
  (Finset.mem_filter.mp hp).2
theorem wef {X : ℝ} (hX : 0 ≤ X) {p : ℕ}
    (hp : p ∈ wz X) : 2 * X < (p : ℝ) :=
  ((wkV hX p).mp hp).2.1
theorem wwr {X : ℝ} (hX : 0 ≤ X) {p : ℕ}
    (hp : p ∈ wz X) : (p : ℝ) ≤ 3 * X :=
  ((wkV hX p).mp hp).2.2
def bad (P : Finset ℕ) (p h : ℕ) : Prop :=
  ∀ q ∈ P, ¬ (q ∣ p - h)
instance (P : Finset ℕ) (p h : ℕ) : Decidable (bad P p h) :=
  inferInstanceAs (Decidable (∀ q ∈ P, ¬ (q ∣ p - h)))
theorem wwF {X : ℝ} {p h q : ℕ}
    (hp : 2 * X < (p : ℝ)) (hh : (h : ℝ) ≤ X) (hq : (q : ℝ) < X) :
    q < p - h := by
  have wsl : (h : ℝ) < (p : ℝ) := by linarith
  have h_le : h ≤ p := by exact_mod_cast wsl.le
  have wqx : ((p - h : ℕ) : ℝ) = (p : ℝ) - (h : ℝ) := Nat.cast_sub h_le
  have wdQ : X < (p : ℝ) - (h : ℝ) := by linarith
  have h_lt : (q : ℝ) < ((p - h : ℕ) : ℝ) := by
    rw [wqx]
    linarith
  exact_mod_cast h_lt
theorem wnr {X : ℝ} {p h q : ℕ}
    (hp : 2 * X < (p : ℝ)) (hh : (h : ℝ) ≤ X)
    (hq2 : 2 ≤ q) (hqX : (q : ℝ) < X) (hdiv : q ∣ p - h) :
    Nat.Composite (p - h) := by
  have h_lt := wwF hp hh hqX
  exact wns hq2 hdiv h_lt
end Erdos1059
end

-- SparseShiftAssembly
section
namespace Erdos1059
open scoped BigOperators
open Finset
theorem wwJ {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    C * (a / (C + 1)) < a := by
  have hC1 : 0 < C + 1 := by linarith
  rw [show C * (a / (C + 1)) = (C * a) / (C + 1) by ring]
  rw [div_lt_iff₀ hC1]
  calc
    C * a < C * a + a := lt_add_of_pos_right (C * a) ha
    _ = a * (C + 1) := by ring
theorem wyG
    {X a C A : ℝ} {k : ℕ}
    (hX : 0 < X) (ha : 0 < a) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (wcU : (k : ℝ) * Parameters.wM X < a / (C + 1)) :
    C * X * A ^ k * ((k : ℝ) * Parameters.wM X) < a * X * A ^ k := by
  have wfx : 0 < A := by linarith
  have wpm : 0 < A ^ k := pow_pos wfx k
  have wpQ : 0 < X * A ^ k := mul_pos hX wpm
  by_cases hC0 : C = 0
  · subst hC0
    simp only [MulZeroClass.zero_mul]
    positivity
  · have wdN : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have wcB : C * ((k : ℝ) * Parameters.wM X) < a := by
      calc
        C * ((k : ℝ) * Parameters.wM X) < C * (a / (C + 1)) :=
          mul_lt_mul_of_pos_left wcU wdN
        _ < a := wwJ ha hC
    calc
      C * X * A ^ k * ((k : ℝ) * Parameters.wM X) =
          (X * A ^ k) * (C * ((k : ℝ) * Parameters.wM X)) := by ring
      _ < (X * A ^ k) * a := mul_lt_mul_of_pos_left wcB wpQ
      _ = a * X * A ^ k := by ring
structure wAC (X : ℝ) (H : Finset ℕ) (a C A : ℝ) where
  P : Finset ℕ
  wb : ∀ q ∈ P, Nat.Prime q
  wcz : ∀ q ∈ P, (q : ℝ) < X
  R : ℕ → ℝ
  Ri : ℕ → ℕ → ℝ
  pointwise : ∀ p ∈ wz X, ∀ h ∈ H,
    (R p) ^ 2 * (if bad P p h then (1 : ℝ) else 0) ≤ (Ri h p) ^ 2
  lower_bound : a * X * A ^ H.card ≤ ∑ p ∈ wz X, Real.log (p : ℝ) * (R p) ^ 2
  upper_bound : ∀ h ∈ H, ∑ p ∈ wz X, Real.log (p : ℝ) * (Ri h p) ^ 2 ≤
    C * X * A ^ H.card * Parameters.wM X
structure wiL (X : ℝ) {k : ℕ} (h : Fin k → ℕ) (a C A : ℝ) where
  P : Finset ℕ
  wb : ∀ q ∈ P, Nat.Prime q
  wcz : ∀ q ∈ P, (q : ℝ) < X
  R : ℕ → ℝ
  Ri : Fin k → ℕ → ℝ
  pointwise : ∀ p ∈ wz X, ∀ i : Fin k,
    (R p) ^ 2 * (if bad P p (h i) then (1 : ℝ) else 0) ≤ (Ri i p) ^ 2
  lower_bound : a * X * A ^ k ≤ ∑ p ∈ wz X, Real.log (p : ℝ) * (R p) ^ 2
  upper_bound : ∀ i : Fin k, ∑ p ∈ wz X, Real.log (p : ℝ) * (Ri i p) ^ 2 ≤
    C * X * A ^ k * Parameters.wM X
theorem woy
    {X : ℝ} (hX : 1 < X) {k : ℕ} (h : Fin k → ℕ)
    (wcp : ∀ i : Fin k, (h i : ℝ) ≤ X)
    {P : Finset ℕ} (wb : ∀ q ∈ P, Nat.Prime q) (wcz : ∀ q ∈ P, (q : ℝ) < X)
    (R : ℕ → ℝ) (Ri : Fin k → ℕ → ℝ)
    (wrO : ∀ p ∈ wz X, ∀ i : Fin k,
      (R p) ^ 2 * (if bad P p (h i) then (1 : ℝ) else 0) ≤ (Ri i p) ^ 2)
    {a C A : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (wrA : a * X * A ^ k ≤ ∑ p ∈ wz X, Real.log (p : ℝ) * (R p) ^ 2)
    (wsL : ∀ i : Fin k, ∑ p ∈ wz X, Real.log (p : ℝ) * (Ri i p) ^ 2 ≤
      C * X * A ^ k * Parameters.wM X)
    (wcU : (k : ℝ) * Parameters.wM X < a / (C + 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * X < (p : ℝ) ∧ (p : ℝ) ≤ 3 * X ∧
      ∀ i : Fin k, Nat.Composite (p - h i) := by
  have hX0 : 0 ≤ X := by linarith
  have wpU : 0 < X := by linarith
  let w : ℕ → ℝ := fun p ↦ Real.log (p : ℝ) * (R p) ^ 2
  have hw : ∀ p ∈ wz X, 0 ≤ w p := by
    intro p hp
    have wV : 2 * X < (p : ℝ) := wef (by linarith) hp
    have wic : 1 ≤ (p : ℝ) := by linarith
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg wic
    have hsq : 0 ≤ (R p) ^ 2 := sq_nonneg _
    exact mul_nonneg hlog hsq
  have wkc :
      (∑ i : Fin k, ∑ p ∈ wz X, Real.log (p : ℝ) * (Ri i p) ^ 2) ≤
        (k : ℝ) * (C * X * A ^ k * Parameters.wM X) := by
    calc
      (∑ i : Fin k, ∑ p ∈ wz X, Real.log (p : ℝ) * (Ri i p) ^ 2) ≤
          ∑ i : Fin k, (C * X * A ^ k * Parameters.wM X) :=
        Finset.sum_le_sum (fun i _ => wsL i)
      _ = (k : ℝ) * (C * X * A ^ k * Parameters.wM X) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have wrZ :
      (k : ℝ) * (C * X * A ^ k * Parameters.wM X) =
        C * X * A ^ k * ((k : ℝ) * Parameters.wM X) := by ring
  rw [wrZ] at wkc
  have wsk :
      C * X * A ^ k * ((k : ℝ) * Parameters.wM X) < a * X * A ^ k :=
    wyG wpU ha hC hA wcU
  have wul :
      (∑ p ∈ wz X, w p * ∑ i : Fin k, if bad P p (h i) then (1 : ℝ) else 0) <
        ∑ p ∈ wz X, w p := by
    have wqj :
        (∑ p ∈ wz X, w p * ∑ i : Fin k, if bad P p (h i) then (1 : ℝ) else 0) ≤
          ∑ i : Fin k, ∑ p ∈ wz X, Real.log (p : ℝ) * (Ri i p) ^ 2 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro p hp
      dsimp [w]
      have wV : 2 * X < (p : ℝ) := wef (by linarith) hp
      have wic : 1 ≤ (p : ℝ) := by linarith
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg wic
      have hpt := wrO p hp i
      calc
        Real.log (p : ℝ) * (R p) ^ 2 * (if bad P p (h i) then (1 : ℝ) else 0) =
            Real.log (p : ℝ) * ((R p) ^ 2 * (if bad P p (h i) then (1 : ℝ) else 0)) := by ring
        _ ≤ Real.log (p : ℝ) * (Ri i p) ^ 2 := mul_le_mul_of_nonneg_left hpt hlog
    calc
      _ ≤ ∑ i : Fin k, ∑ p ∈ wz X, Real.log (p : ℝ) * (Ri i p) ^ 2 := wqj
      _ ≤ C * X * A ^ k * ((k : ℝ) * Parameters.wM X) := wkc
      _ < a * X * A ^ k := wsk
      _ ≤ ∑ p ∈ wz X, w p := wrA
  obtain ⟨p, hp, _, wuq⟩ :=
    woz (wz X) Finset.univ w (fun p i => bad P p (h i)) hw wul
  refine ⟨p, wlh hp, wef hX0 hp,
    wwr hX0 hp, ?_⟩
  intro i
  have h_nb := wuq i (Finset.mem_univ i)
  unfold bad at h_nb
  push Not at h_nb
  obtain ⟨q, hq, hdvd⟩ := h_nb
  have wV : 2 * X < (p : ℝ) := wef (by linarith) hp
  have wK := wb q hq
  have weU := wcz q hq
  have wtT := wcp i
  exact wnr wV wtT wK.two_le weU hdvd
end Erdos1059
end
namespace LongGapsBetweenPrimes
lemma woC (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith
lemma wys {v γ : ℝ} (hv : 0 < v) :
    v ^ γ - 1 ≤ γ * v ^ γ * Real.log v := by
  rw [Real.rpow_def_of_pos hv]
  nlinarith [woC (Real.log v * γ)]
theorem wkW {α : Type*} (s : Finset α) (f v : α → ℝ) (D β : ℝ)
    (hD : 0 < D) (hβ : 0 ≤ β) (hf : ∀ a ∈ s, 0 ≤ f a)
    (hv : ∀ a ∈ s, 0 ≤ v a) :
    (∑ a ∈ s.filter (fun a => D < v a), f a) ≤
      D ^ (-β) * ∑ a ∈ s, f a * (v a) ^ β := by
  rw [Real.rpow_neg hD.le, ← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hD β)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ a ∈ s.filter (fun a => D < v a), f a * (v a) ^ β := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨has, hav⟩ := Finset.mem_filter.mp ha
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hD.le hav.le hβ) (hf a has)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a ha _ => mul_nonneg (hf a ha) (Real.rpow_nonneg (hv a ha) _))
lemma wxb {A B t : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hBA : B ≤ A + t) (k : ℕ) :
    B ^ k ≤ A ^ k * Real.exp ((k : ℝ) * t) := by
  have hbase : B ≤ A * Real.exp t := by
    have he := Real.add_one_le_exp t
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) ht,
      mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ A)]
  calc
    B ^ k ≤ (A * Real.exp t) ^ k := pow_le_pow_left₀ hB hbase k
    _ = A ^ k * Real.exp ((k : ℝ) * t) := by rw [mul_pow, Real.exp_nat_mul]
end LongGapsBetweenPrimes

-- CoefficientEstimates
section
namespace Erdos1059
open scoped BigOperators
noncomputable section
lemma wmr {B : ℝ} {d : ℕ} (hB : 0 < B) (hd : 1 < d) :
    (a B d) ^ 2 * Real.log (d : ℝ) = |a B d| / B := by
  have whH : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos whH
  have wBw : Real.log (d : ℝ) ≠ 0 := ne_of_gt hlog
  have wjy : B ≠ 0 := ne_of_gt hB
  rw [wdh hB hd]
  rw [wfm (ne_of_gt hd)]
  field_simp
def wbe (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ) : ℝ :=
  ∑ d ∈ S.erase 1, |a B d| * rho d * Real.rpow (d : ℝ) gamma
def wco (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ) : ℝ :=
  ∑ d ∈ S, rho d * Real.rpow (d : ℝ) gamma
@[simp]
lemma wyr (gamma : ℝ) : Real.rpow 1 gamma = 1 := by
  change (1 : ℝ) ^ gamma = 1
  exact Real.one_rpow gamma
theorem wyx (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ)
    (hB : 0 < B) (h1 : 1 ∈ S)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d) :
    wL B S rho gamma - wj B S rho ≤
      (gamma / B) * wbe B S rho gamma := by
  rw [wL, wj, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase S _ h1]
  have woY : a B 1 ^ 2 * rho 1 * Real.rpow (1 : ℝ) gamma - a B 1 ^ 2 * rho 1 = 0 := by
    rw [a_one, wyr]
    ring
  rw [Nat.cast_one, woY, zero_add]
  unfold wbe
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have wbx : d ∈ S := Finset.mem_of_mem_erase hd
  have wBk : d ≠ 1 := Finset.ne_of_mem_erase hd
  have wBi : 1 ≤ d := wC d wbx
  have wdR : 1 < d := by omega
  have wbd : 0 < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans wdR)
  have wve : 0 ≤ rho d := wp d wbx
  have hnonneg : 0 ≤ a B d ^ 2 * rho d := mul_nonneg (sq_nonneg _) wve
  have hlog := wmr hB wdR
  calc
    a B d ^ 2 * rho d * Real.rpow (d : ℝ) gamma - a B d ^ 2 * rho d
      = a B d ^ 2 * rho d * (Real.rpow (d : ℝ) gamma - 1) := by ring
    _ ≤ a B d ^ 2 * rho d * (gamma * Real.rpow (d : ℝ) gamma * Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (LongGapsBetweenPrimes.wys wbd) hnonneg
    _ = ((a B d) ^ 2 * Real.log (d : ℝ)) * (gamma * Real.rpow (d : ℝ) gamma * rho d) := by ring
    _ = (|a B d| / B) * (gamma * Real.rpow (d : ℝ) gamma * rho d) := by rw [hlog]
    _ = (gamma / B) * (|a B d| * rho d * Real.rpow (d : ℝ) gamma) := by ring
theorem wyv (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ)
    (hB : 0 < B) (h1 : 1 ∈ S)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d) :
    wL B S rho gamma ≤
      wj B S rho + (gamma / B) * wbe B S rho gamma := by
  have h := wyx B S rho gamma hB h1 wC wp
  linarith
lemma wlw (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ)
    (hB : 0 < B) (wC : ∀ d ∈ S, 1 ≤ d) :
    ∑ d ∈ S.erase 1, |a B d| * rho d = wl S rho / B := by
  unfold wl
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have wbx : d ∈ S := Finset.mem_of_mem_erase hd
  have wbc : d ≠ 1 := Finset.ne_of_mem_erase hd
  have wcr : 1 < d := by
    have := wC d wbx
    omega
  rw [wdh hB wcr]
  ring
theorem wmy (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ)
    (Y : ℝ) (hB : 0 < B) (hgamma : 0 ≤ gamma) (hY : 1 < Y)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d) :
    wbe B S rho gamma ≤
      Real.rpow Y gamma * (wl S rho / B) +
        (1 / (B * Real.log Y)) * wco S rho gamma := by
  unfold wbe
  let S_le : Finset ℕ := (S.erase 1).filter (fun (d : ℕ) => (d : ℝ) ≤ Y)
  let S_gt : Finset ℕ := (S.erase 1).filter (fun (d : ℕ) => ¬((d : ℝ) ≤ Y))
  have hsplit : ∑ d ∈ S.erase 1, |a B d| * rho d * Real.rpow (d : ℝ) gamma =
      (∑ d ∈ S_le, |a B d| * rho d * Real.rpow (d : ℝ) gamma) +
       ∑ d ∈ S_gt, |a B d| * rho d * Real.rpow (d : ℝ) gamma := by
    exact (Finset.sum_filter_add_sum_filter_not (S.erase 1) (fun (d : ℕ) => (d : ℝ) ≤ Y) _).symm
  rw [hsplit]
  have whU : 0 < Real.log Y := Real.log_pos hY
  have wgS : 0 < Y := zero_lt_one.trans hY
  have wpW : 0 ≤ Y := le_of_lt wgS
  have wfz : 0 < B * Real.log Y := mul_pos hB whU
  have wtW : 0 ≤ 1 / (B * Real.log Y) := one_div_nonneg.mpr (le_of_lt wfz)
  have wvl : 0 ≤ Real.rpow Y gamma := by
    change 0 ≤ Y ^ gamma
    exact Real.rpow_nonneg wpW gamma
  have wAW : (∑ d ∈ S_le, |a B d| * rho d * Real.rpow (d : ℝ) gamma) ≤
      Real.rpow Y gamma * (wl S rho / B) := by
    have h1 : (∑ d ∈ S_le, |a B d| * rho d * Real.rpow (d : ℝ) gamma) ≤
        ∑ d ∈ S_le, |a B d| * rho d * Real.rpow Y gamma := by
      apply Finset.sum_le_sum
      intro d hd
      have wcD : d ∈ S.erase 1 := (Finset.mem_filter.mp hd).1
      have whF : (d : ℝ) ≤ Y := (Finset.mem_filter.mp hd).2
      have wcr : 1 < d := by
        have := wC d (Finset.mem_of_mem_erase wcD)
        have := Finset.ne_of_mem_erase wcD
        omega
      have wbd : 0 ≤ (d : ℝ) := by positivity
      have wuI : Real.rpow (d : ℝ) gamma ≤ Real.rpow Y gamma := by
        change (d : ℝ) ^ gamma ≤ Y ^ gamma
        exact Real.rpow_le_rpow wbd whF hgamma
      have whY : 0 ≤ |a B d| * rho d :=
        mul_nonneg (abs_nonneg _) (wp d (Finset.mem_of_mem_erase wcD))
      exact mul_le_mul_of_nonneg_left wuI whY
    have h2 : (∑ d ∈ S_le, |a B d| * rho d * Real.rpow Y gamma) ≤
        ∑ d ∈ S.erase 1, |a B d| * rho d * Real.rpow Y gamma := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro d wcD _
      have hmass : 0 ≤ |a B d| * rho d :=
        mul_nonneg (abs_nonneg _) (wp d (Finset.mem_of_mem_erase wcD))
      exact mul_nonneg hmass wvl
    have h3 : (∑ d ∈ S.erase 1, |a B d| * rho d * Real.rpow Y gamma) =
        (wl S rho / B) * Real.rpow Y gamma := by
      rw [← Finset.sum_mul, wlw B S rho hB wC]
    linarith
  have wAU : (∑ d ∈ S_gt, |a B d| * rho d * Real.rpow (d : ℝ) gamma) ≤
      (1 / (B * Real.log Y)) * wco S rho gamma := by
    have h1 : (∑ d ∈ S_gt, |a B d| * rho d * Real.rpow (d : ℝ) gamma) ≤
        ∑ d ∈ S_gt, (1 / (B * Real.log Y)) * (rho d * Real.rpow (d : ℝ) gamma) := by
      apply Finset.sum_le_sum
      intro d hd
      have wcD : d ∈ S.erase 1 := (Finset.mem_filter.mp hd).1
      have wtf : Y < (d : ℝ) := not_le.mp (Finset.mem_filter.mp hd).2
      have wdR : 1 < d := by
        have := wC d (Finset.mem_of_mem_erase wcD)
        have := Finset.ne_of_mem_erase wcD
        omega
      have wsP : |a B d| = 1 / (B * Real.log (d : ℝ)) := wdh hB wdR
      have wch : Real.log Y ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by positivity) (le_of_lt wtf)
      have wcF : B * Real.log Y ≤ B * Real.log (d : ℝ) :=
        mul_le_mul_of_nonneg_left wch (le_of_lt hB)
      have wkf : |a B d| ≤ 1 / (B * Real.log Y) := by
        rw [wsP]
        exact one_div_le_one_div_of_le wfz wcF
      have weL : 0 ≤ (d : ℝ) := by positivity
      have wij : 0 ≤ Real.rpow (d : ℝ) gamma := by
        change 0 ≤ (d : ℝ) ^ gamma
        exact Real.rpow_nonneg weL gamma
      have wdB : 0 ≤ rho d * Real.rpow (d : ℝ) gamma :=
        mul_nonneg (wp d (Finset.mem_of_mem_erase wcD)) wij
      calc
        |a B d| * rho d * Real.rpow (d : ℝ) gamma
          = |a B d| * (rho d * Real.rpow (d : ℝ) gamma) := by ring
        _ ≤ (1 / (B * Real.log Y)) * (rho d * Real.rpow (d : ℝ) gamma) :=
            mul_le_mul_of_nonneg_right wkf wdB
    have h2 : (∑ d ∈ S_gt, (1 / (B * Real.log Y)) * (rho d * Real.rpow (d : ℝ) gamma)) ≤
        ∑ d ∈ S, (1 / (B * Real.log Y)) * (rho d * Real.rpow (d : ℝ) gamma) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hd).1
      · intro d wbx _
        have weL : 0 ≤ (d : ℝ) := by positivity
        have wij : 0 ≤ Real.rpow (d : ℝ) gamma := by
          change 0 ≤ (d : ℝ) ^ gamma
          exact Real.rpow_nonneg weL gamma
        have h2 : 0 ≤ rho d * Real.rpow (d : ℝ) gamma :=
          mul_nonneg (wp d wbx) wij
        exact mul_nonneg wtW h2
    have h3 : (∑ d ∈ S, (1 / (B * Real.log Y)) * (rho d * Real.rpow (d : ℝ) gamma)) =
        (1 / (B * Real.log Y)) * wco S rho gamma := by
      unfold wco
      rw [← Finset.mul_sum]
    linarith
  linarith
theorem wmz (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ)
    (Y : ℝ) (U : ℝ) (hB : 0 < B) (hgamma : 0 ≤ gamma) (hY : 1 < Y)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hU : wco S rho gamma ≤ U) :
    wbe B S rho gamma ≤
      Real.rpow Y gamma * (wl S rho / B) + U / (B * Real.log Y) := by
  have h := wmy B S rho gamma Y hB hgamma hY wC wp
  have whU : 0 < Real.log Y := Real.log_pos hY
  have wfz : 0 < B * Real.log Y := mul_pos hB whU
  have whJ : (1 / (B * Real.log Y)) * wco S rho gamma ≤ U / (B * Real.log Y) := by
    calc
      (1 / (B * Real.log Y)) * wco S rho gamma
        ≤ (1 / (B * Real.log Y)) * U :=
          mul_le_mul_of_nonneg_left hU (one_div_nonneg.mpr (le_of_lt wfz))
      _ = U / (B * Real.log Y) := by ring
  linarith
theorem wmA (S : Finset ℕ) (rho : ℕ → ℝ) (gamma : ℝ)
    (Y : ℝ) (U : ℝ) (hB : 0 < wl S rho) (hgamma : 0 ≤ gamma) (hY : 1 < Y)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hU : wco S rho gamma ≤ U) :
    wbe (wl S rho) S rho gamma ≤
      Real.rpow Y gamma + U / (wl S rho * Real.log Y) := by
  have h := wmz (wl S rho) S rho gamma Y U
    hB hgamma hY wC wp hU
  rw [div_self (ne_of_gt hB), mul_one] at h
  exact h
theorem wmv (S : Finset ℕ) (rho : ℕ → ℝ) (B : ℝ)
    {Y β : ℝ} (hY : 1 ≤ Y) (hβ : 0 ≤ β)
    (wp : ∀ d ∈ S, 0 ≤ rho d) :
    (∑ d ∈ S.filter (fun (d : ℕ) => Y < (d : ℝ)), |a B d| * rho d) ≤
      Real.rpow Y (-β) * wbe B S rho β := by
  have wgS : 0 < Y := zero_lt_one.trans_le hY
  have h_eq : S.filter (fun (d : ℕ) => Y < (d : ℝ)) =
      (S.erase 1).filter (fun (d : ℕ) => Y < (d : ℝ)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hdS, hYd⟩
      have wbc : d ≠ 1 := by
        rintro rfl
        rw [Nat.cast_one] at hYd
        have : (1 : ℝ) < (1 : ℝ) := hY.trans_lt hYd
        exact lt_irrefl _ this
      exact ⟨⟨wbc, hdS⟩, hYd⟩
    · rintro ⟨⟨_, hdS⟩, hYd⟩
      exact ⟨hdS, hYd⟩
  rw [h_eq]
  have hrankin := LongGapsBetweenPrimes.wkW (S.erase 1)
    (fun d => |a B d| * rho d) (fun d => (d : ℝ)) Y β wgS hβ
    (fun d hd => mul_nonneg (abs_nonneg _) (wp d (Finset.mem_of_mem_erase hd)))
    (fun d _ => Nat.cast_nonneg d)
  unfold wbe
  exact hrankin
abbrev wF (S : Finset ℕ) (ι : Type*) := ι → Subtype (· ∈ S)
def wbb {S : Finset ℕ} {ι : Type*} [Fintype ι] (r : wF S ι) : ℕ :=
  ∏ i, (r i).val
def ws {S : Finset ℕ} {ι : Type*} [Fintype ι] (B : ℝ) (rho : ℕ → ℝ) (r : wF S ι) : ℝ :=
  ∏ i, (a B (r i).val) ^ 2 * rho (r i).val
lemma wdf {S : Finset ℕ} {ι : Type*} [Fintype ι] (B : ℝ) (rho : ℕ → ℝ)
    (wp : ∀ d ∈ S, 0 ≤ rho d) (r : wF S ι) :
    0 ≤ ws B rho r := by
  unfold ws
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (sq_nonneg _) (wp (r i).val (r i).property)
lemma wiF (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ) :
    (∑ r : wF S ι, ws B rho r * (wbb r : ℝ) ^ γ) =
      (wL B S rho γ) ^ Fintype.card ι := by
  classical
  unfold ws wbb
  simp_rw [Nat.cast_prod,
    ← Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _),
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : ι) (d : Subtype (· ∈ S)) =>
    (a B d.val) ^ 2 * rho d.val * (d.val : ℝ) ^ γ)]
  have hsum : (∑ d : Subtype (· ∈ S), (a B d.val) ^ 2 * rho d.val * (d.val : ℝ) ^ γ) =
      wL B S rho γ := by
    unfold wL
    exact Finset.sum_attach S (fun d => (a B d) ^ 2 * rho d * (d : ℝ) ^ γ)
  rw [hsum]
  exact Finset.prod_const (wL B S rho γ)
theorem wAo (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D β : ℝ} (hD : 0 < D) (hβ : 0 ≤ β)
    (wp : ∀ d ∈ S, 0 ≤ rho d) :
    (∑ r ∈ (Finset.univ : Finset (wF S ι)).filter
        (fun r => D < (wbb r : ℝ)), ws B rho r) ≤
      Real.rpow D (-β) * (wL B S rho β) ^ Fintype.card ι := by
  classical
  have hrankin := LongGapsBetweenPrimes.wkW Finset.univ
    (fun r : wF S ι => ws B rho r)
    (fun r => (wbb r : ℝ)) D β hD hβ
    (fun r _ => wdf B rho wp r)
    (fun r _ => Nat.cast_nonneg _)
  rw [wiF] at hrankin
  exact hrankin
theorem wlq (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ)
    {ι : Type*} [Fintype ι] {C β : ℝ}
    (hA : 1 ≤ wj B S rho) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hbound : wL B S rho β ≤ wj B S rho + C * β) :
    (wL B S rho β) ^ Fintype.card ι ≤
      (wj B S rho) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * C * β) := by
  have wup : 0 ≤ wL B S rho β := by
    unfold wL
    apply Finset.sum_nonneg
    intro d hd
    have wbd : 0 ≤ (d : ℝ) := by positivity
    have hrpow : 0 ≤ Real.rpow (d : ℝ) β := by
      change 0 ≤ (d : ℝ) ^ β
      exact Real.rpow_nonneg wbd β
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (wp d hd)) hrpow
  have wvE : 0 ≤ C * β := mul_nonneg hC hβ
  have hpow := LongGapsBetweenPrimes.wxb hA wup wvE hbound (Fintype.card ι)
  calc
    (wL B S rho β) ^ Fintype.card ι
      ≤ (wj B S rho) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * (C * β)) := hpow
    _ = (wj B S rho) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * C * β) := by ring_nf
theorem wAr (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D C β : ℝ}
    (hD : 0 < D) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hA : 1 ≤ wj B S rho) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (hbound : wL B S rho β ≤ wj B S rho + C * β) :
    (∑ r ∈ (Finset.univ : Finset (wF S ι)).filter
        (fun r => D < (wbb r : ℝ)), ws B rho r) ≤
      Real.rpow D (-β) * (wj B S rho) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * C * β) := by
  have htail := wAo B S rho hD hβ wp (ι := ι)
  have hscale := wlq B S rho hA hC hβ wp hbound (ι := ι)
  have wpz : 0 ≤ Real.rpow D (-β) := by
    change 0 ≤ D ^ (-β)
    exact Real.rpow_nonneg (le_of_lt hD) (-β)
  calc
    (∑ r ∈ (Finset.univ : Finset (wF S ι)).filter
        (fun r => D < (wbb r : ℝ)), ws B rho r)
      ≤ Real.rpow D (-β) * (wL B S rho β) ^ Fintype.card ι := htail
    _ ≤ Real.rpow D (-β) * ((wj B S rho) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * C * β)) :=
        mul_le_mul_of_nonneg_left hscale wpz
    _ = Real.rpow D (-β) * (wj B S rho) ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * C * β) := by ring
lemma wnW (q : ℕ) {d₁ d₂ : ℕ}
    (h₁ : q ∣ d₁) (h₂ : q ∣ d₂) (heq : d₁ / q = d₂ / q) : d₁ = d₂ := by
  have hd₁ : d₁ = q * (d₁ / q) := (Nat.mul_div_cancel' h₁).symm
  have hd₂ : d₂ = q * (d₂ / q) := (Nat.mul_div_cancel' h₂).symm
  rw [hd₁, hd₂, heq]
theorem wyV (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) (q : ℕ)
    (hB : 0 < B) (hq : 1 < q) (wfN : 0 ≤ rho q)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (weM : ∀ d ∈ S, q ∣ d → d ≠ q → d / q ∈ S.erase 1)
    (weW : ∀ d ∈ S, q ∣ d → d ≠ q → rho d ≤ rho q * rho (d / q)) :
    (∑ d ∈ S.filter (fun (d : ℕ) => q ∣ d), |a B d| * rho d) ≤
      (rho q / B) * (1 / Real.log (q : ℝ)) + rho q * (wl S rho / B) := by
  classical
  let S_q := S.filter (fun (d : ℕ) => q ∣ d)
  let S_q_ne := S_q.erase q
  have wuj : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hsplit : (∑ d ∈ S_q, |a B d| * rho d) ≤
      (if q ∈ S then |a B q| * rho q else 0) + (∑ d ∈ S_q_ne, |a B d| * rho d) := by
    by_cases hqS : q ∈ S
    · have wih : q ∈ S_q := Finset.mem_filter.mpr ⟨hqS, dvd_refl q⟩
      rw [← Finset.add_sum_erase S_q _ wih]
      split_ifs
      rfl
    · have wuZ : q ∉ S_q := fun h => hqS (Finset.mem_filter.mp h).1
      have wqV : S_q_ne = S_q := Finset.erase_eq_of_notMem wuZ
      have wcg : (if q ∈ S then |a B q| * rho q else 0) = 0 := by
        split_ifs
        rfl
      rw [wcg, zero_add, wqV]
  have wBd : (if q ∈ S then |a B q| * rho q else 0) ≤ (rho q / B) * (1 / Real.log (q : ℝ)) := by
    split_ifs
    · rw [wdh hB hq]
      ring_nf
      rfl
    · have h1 : 0 ≤ rho q / B := div_nonneg wfN (le_of_lt hB)
      have h2 : 0 ≤ 1 / Real.log (q : ℝ) := one_div_nonneg.mpr (le_of_lt wuj)
      exact mul_nonneg h1 h2
  have wAY : (∑ d ∈ S_q_ne, |a B d| * rho d) ≤ rho q * (wl S rho / B) := by
    have wrp : ∀ d ∈ S_q_ne, |a B d| * rho d ≤ rho q * (|a B (d / q)| * rho (d / q)) := by
      intro d hd
      have wkk : d ∈ S_q := Finset.mem_of_mem_erase hd
      have whG : d ≠ q := Finset.ne_of_mem_erase hd
      have wbx : d ∈ S := (Finset.mem_filter.mp wkk).1
      have wH : q ∣ d := (Finset.mem_filter.mp wkk).2
      have wBj : q < d := by
        have wte := Nat.le_of_dvd (by
          have := wC d wbx
          omega) wH
        exact lt_of_le_of_ne wte whG.symm
      have wts : 1 < d / q := by
        obtain ⟨c, rfl⟩ := wH
        have hc0 : c ≠ 0 := by
          rintro rfl
          have := wC 0 wbx
          omega
        have hc1 : c ≠ 1 := by
          rintro rfl
          exact whG (by ring)
        have : 1 < c := by omega
        rw [Nat.mul_div_cancel_left c (by omega : 0 < q)]
        exact this
      have wtt : d / q ≤ d := Nat.div_le_self d q
      have wkf : |a B d| ≤ |a B (d / q)| := wiO hB wts wtt
      have wBz := weW d wbx wH whG
      have wkg : 0 ≤ |a B d| := abs_nonneg _
      have wvg : 0 ≤ rho d := wp d wbx
      calc
        |a B d| * rho d ≤ |a B (d / q)| * (rho q * rho (d / q)) := by
          nlinarith [abs_nonneg (a B (d / q)), wvg]
        _ = rho q * (|a B (d / q)| * rho (d / q)) := by ring
    have h1 : (∑ d ∈ S_q_ne, |a B d| * rho d) ≤
        ∑ d ∈ S_q_ne, rho q * (|a B (d / q)| * rho (d / q)) :=
      Finset.sum_le_sum wrp
    have hinj : ∀ x ∈ S_q_ne, ∀ y ∈ S_q_ne, x / q = y / q → x = y := by
      intro x hx y hy heq
      have win : q ∣ x := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
      have wvY : q ∣ y := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
      exact wnW q win wvY heq
    have wcS : (∑ d ∈ S_q_ne, rho q * (|a B (d / q)| * rho (d / q))) =
        ∑ e ∈ S_q_ne.image (fun d => d / q), rho q * (|a B e| * rho e) := by
      rw [Finset.sum_image hinj]
    have wbh : S_q_ne.image (fun d => d / q) ⊆ S.erase 1 := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      have wbx : d ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).1
      have wH : q ∣ d := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).2
      have wbc : d ≠ q := Finset.ne_of_mem_erase hd
      exact weM d wbx wH wbc
    have h2 : (∑ e ∈ S_q_ne.image (fun d => d / q), rho q * (|a B e| * rho e)) ≤
        rho q * (wl S rho / B) := by
      calc
        (∑ e ∈ S_q_ne.image (fun d => d / q), rho q * (|a B e| * rho e))
          ≤ ∑ e ∈ S.erase 1, rho q * (|a B e| * rho e) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg wbh
            intro e he _
            have wtG : e ∈ S := Finset.mem_of_mem_erase he
            exact mul_nonneg wfN (mul_nonneg (abs_nonneg _) (wp e wtG))
        _ = rho q * ∑ e ∈ S.erase 1, |a B e| * rho e := by rw [← Finset.mul_sum]
        _ = rho q * (wl S rho / B) := by rw [wlw B S rho hB wC]
    linarith
  linarith
theorem wyW (S : Finset ℕ) (rho : ℕ → ℝ) (q : ℕ)
    (hB : 0 < wl S rho) (hq : 1 < q) (wfN : 0 ≤ rho q)
    (wC : ∀ d ∈ S, 1 ≤ d) (wp : ∀ d ∈ S, 0 ≤ rho d)
    (weM : ∀ d ∈ S, q ∣ d → d ≠ q → d / q ∈ S.erase 1)
    (weW : ∀ d ∈ S, q ∣ d → d ≠ q → rho d ≤ rho q * rho (d / q)) :
    (∑ d ∈ S.filter (fun (d : ℕ) => q ∣ d), |a (wl S rho) d| * rho d) ≤
      rho q * (1 / (wl S rho * Real.log (q : ℝ)) + 1) := by
  have h := wyV (wl S rho) S rho q hB hq wfN wC wp weM weW
  rw [div_self (ne_of_gt hB)] at h
  calc
    (∑ d ∈ S.filter (fun (d : ℕ) => q ∣ d), |a (wl S rho) d| * rho d)
      ≤ (rho q / wl S rho) * (1 / Real.log (q : ℝ)) + rho q * 1 := h
    _ = rho q * (1 / (wl S rho * Real.log (q : ℝ)) + 1) := by ring
end
end Erdos1059
end

-- CoefficientParameters
section
open Erdos1059
open Erdos1059.Parameters
open Filter Topology
namespace Erdos1059.CoefficientParameters
lemma wyp {y γ : ℝ} (hy : 1 < y) (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / Real.log y) :
    Real.rpow y γ ≤ Real.exp 2 := by
  have wwa : 0 < y := zero_lt_one.trans hy
  change y ^ γ ≤ Real.exp 2
  rw [Real.rpow_def_of_pos wwa]
  have whX : 0 < Real.log y := Real.log_pos hy
  have hmul : Real.log y * γ ≤ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ whX).mp hγ
  exact Real.exp_le_exp_of_le hmul
lemma wnY {CU b B y z : ℝ} (hCU : 0 ≤ CU) (hb : 0 < b)
    (hB : b ≤ B) (hz : 1 ≤ Real.log z) (hlogy : 0 < Real.log y) :
    (CU * (Real.log y / Real.log z)) / (B * Real.log y) ≤ CU / b := by
  have wA : 0 < B := hb.trans_le hB
  have wuk : 0 < Real.log z := zero_lt_one.trans_le hz
  have wgV : (CU * (Real.log y / Real.log z)) / (B * Real.log y) =
      CU / (B * Real.log z) := by
    have h1 : Real.log y ≠ 0 := hlogy.ne'
    have h2 : Real.log z ≠ 0 := wuk.ne'
    have h3 : B ≠ 0 := wA.ne'
    field_simp
  rw [wgV]
  have wqH : b ≤ B * Real.log z := by
    calc
      b = b * 1 := (mul_one b).symm
      _ ≤ B * Real.log z := mul_le_mul hB hz zero_le_one wA.le
  exact div_le_div_of_nonneg_left hCU hb wqH
noncomputable def cTilt : ℝ :=
  Real.exp 2 + EulerBounds.wdK / NormalizerParameters.wbs
theorem wmV : 0 < cTilt := by
  dsimp [cTilt]
  have h1 := EulerBounds.wiQ
  have h2 := NormalizerParameters.wcw
  have hdiv : 0 < EulerBounds.wdK / NormalizerParameters.wbs := div_pos h1 h2
  exact add_pos (Real.exp_pos 2) hdiv
noncomputable def wdi : ℝ :=
  cTilt / NormalizerParameters.wbs
noncomputable def wdL : ℝ :=
  max cTilt wdi
theorem wmS : 0 < wdL :=
  lt_max_of_lt_left wmV
theorem wmU : cTilt ≤ wdL :=
  le_max_left _ _
theorem wmT : wdi ≤ wdL :=
  le_max_right _ _
lemma wkU {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∀ d ∈ (∏ p ∈ P, p).divisors, 1 ≤ d := by
  intro d hd
  have wkq : 0 < ∏ p ∈ P, p :=
    Finset.prod_pos (fun p hp => (hP p hp).pos)
  have wbd := Nat.pos_of_mem_divisors hd
  omega
lemma wiy {P : Finset ℕ} (wb : ∀ p ∈ P, p.Prime)
    (wT : ∀ p ∈ P, 3 ≤ p) :
    ∀ d ∈ (∏ p ∈ P, p).divisors, 0 ≤ PrimeProducts.rho d := by
  intro d hd
  have wtk : ∀ q ∈ d.primeFactors, 3 ≤ q := by
    intro q hq
    have wcX : q ∣ d := Nat.dvd_of_mem_primeFactors hq
    have weS : q ∣ ∏ p ∈ P, p := wcX.trans (Nat.dvd_of_mem_divisors hd)
    have wbA : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (wb p hp).pos)
    have weV : q ∈ P := by
      rw [← Nat.primeFactors_prod wb]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, weS, ne_of_gt wbA⟩
    exact wT q weV
  exact PrimeProducts.wix wtk
theorem wiR [Fact H2] {P : Finset ℕ} (z y : ℝ)
    (hz4 : 4 ≤ z) (hzy : z ≤ y) (hy1 : 1 < y) (wfc : 1 ≤ Real.log z)
    (wJ : ∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ y)
    {B : ℝ} (hB : NormalizerParameters.wbs ≤ B)
    (wdn : B = Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / Real.log y) :
    wbe B (∏ p ∈ P, p).divisors PrimeProducts.rho γ ≤ cTilt := by
  let S := (∏ p ∈ P, p).divisors
  let ρ := PrimeProducts.rho
  have wb : ∀ p ∈ P, p.Prime := fun p hp => (wJ p hp).1
  have wT : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    have : (4 : ℝ) < (p : ℝ) := hz4.trans_lt (wJ p hp).2.1
    have : 4 < p := by exact_mod_cast this
    omega
  have wC : ∀ d ∈ S, 1 ≤ d := wkU wb
  have wp : ∀ d ∈ S, 0 ≤ ρ d := wiy wb wT
  have wA : 0 < B := NormalizerParameters.wcw.trans_le hB
  have wpq : 0 < wl S ρ := by rwa [← wdn]
  have wpN := EulerBounds.wza hz4 hzy hγ0 hγ wJ
  have wpO : wco S ρ γ ≤ EulerBounds.wdK * (Real.log y / Real.log z) := by
    dsimp [wco]
    exact wpN
  have hsplit := wmA S ρ γ y
    (EulerBounds.wdK * (Real.log y / Real.log z))
    wpq hγ0 hy1 wC wp wpO
  rw [← wdn] at hsplit
  have wbq := wyp hy1 hγ0 hγ
  have whX : 0 < Real.log y := Real.log_pos hy1
  have whe := wnY EulerBounds.wiQ.le
    NormalizerParameters.wcw hB wfc whX
  dsimp [cTilt]
  linarith [hsplit, wbq, whe]
theorem wyw [Fact H2] {P : Finset ℕ} (z y : ℝ)
    (hz4 : 4 ≤ z) (hzy : z ≤ y) (hy1 : 1 < y) (wfc : 1 ≤ Real.log z)
    (wJ : ∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ y)
    {B : ℝ} (hB : NormalizerParameters.wbs ≤ B)
    (wdn : B = Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / Real.log y) :
    wL B (∏ p ∈ P, p).divisors PrimeProducts.rho γ ≤
      wj B (∏ p ∈ P, p).divisors PrimeProducts.rho + wdi * γ := by
  let S := (∏ p ∈ P, p).divisors
  let ρ := PrimeProducts.rho
  have wb : ∀ p ∈ P, p.Prime := fun p hp => (wJ p hp).1
  have wT : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    have : (4 : ℝ) < (p : ℝ) := hz4.trans_lt (wJ p hp).2.1
    have : 4 < p := by exact_mod_cast this
    omega
  have wC : ∀ d ∈ S, 1 ≤ d := wkU wb
  have wp : ∀ d ∈ S, 0 ≤ ρ d := wiy wb wT
  have wA : 0 < B := NormalizerParameters.wcw.trans_le hB
  have wgD : 1 ∈ S := PrimeProducts.wea wb
  have wsf := wyv B S ρ γ wA wgD wC wp
  have whx := wiR z y hz4 hzy hy1 wfc wJ hB wdn hγ0 hγ
  have whi : (γ / B) * wbe B S ρ γ ≤ wdi * γ := by
    have wsU : 0 < NormalizerParameters.wbs := NormalizerParameters.wcw
    have wqO : γ / B ≤ γ / NormalizerParameters.wbs :=
      div_le_div_of_nonneg_left hγ0 wsU hB
    have wsA : 0 ≤ wbe B S ρ γ := by
      unfold wbe
      apply Finset.sum_nonneg
      intro d hd
      have wbx := Finset.mem_of_mem_erase hd
      have : 0 ≤ Real.rpow (d : ℝ) γ := Real.rpow_nonneg (by positivity) γ
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (wp d wbx)) this
    calc
      (γ / B) * wbe B S ρ γ ≤ (γ / NormalizerParameters.wbs) * cTilt :=
        mul_le_mul wqO whx wsA (by positivity)
      _ = (cTilt / NormalizerParameters.wbs) * γ := by ring
      _ = wdi * γ := rfl
  linarith [wsf, whi]
theorem wiB {P : Finset ℕ} (wb : ∀ p ∈ P, p.Prime)
    (wT : ∀ p ∈ P, 3 ≤ p) (B : ℝ) :
    1 ≤ wj B (∏ p ∈ P, p).divisors PrimeProducts.rho := by
  let S := (∏ p ∈ P, p).divisors
  let ρ := PrimeProducts.rho
  have h1 : 1 ∈ S := PrimeProducts.wea wb
  have hrho1 : ρ 1 = 1 := PrimeProducts.wfe
  have wp : ∀ d ∈ S, 0 ≤ ρ d := wiy wb wT
  exact wlr S ρ B h1 hrho1 wp
theorem wjp [Fact H2] :
    ∃ C > 0, ∀ᶠ X in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      ∀ γ, 0 ≤ γ → γ ≤ 2 * beta X →
      let P := OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h)
      let S := (∏ p ∈ P, p).divisors
      let B := Brho P
      let A := wj B S PrimeProducts.rho
      wbe B S PrimeProducts.rho γ ≤ C ∧
      wL B S PrimeProducts.rho γ ≤ A + C * γ := by
  refine ⟨wdL, wmS, ?_⟩
  have wpo := NormalizerParameters.wgz
  have hz4 : ∀ᶠ X in atTop, 4 ≤ z X := wcK.eventually_ge_atTop 4
  have hzy : ∀ᶠ X in atTop, z X ≤ y X := by
    filter_upwards [wjo] with X h; exact h.le
  have hy1 : ∀ᶠ X in atTop, 1 < y X := wzE.eventually_gt_atTop 1
  have wfc : ∀ᶠ X in atTop, 1 ≤ Real.log (z X) := by
    have := (Real.tendsto_log_atTop.comp wcK).eventually_ge_atTop 1
    exact this
  have hy0 : ∀ᶠ X in atTop, 0 ≤ y X := by
    filter_upwards with X; unfold y; positivity
  filter_upwards [wpo, hz4, hzy, hy1, wfc, hy0] with X hB wfQ wkz wky wkA wdV
  intro k h wU hinj h_le hk γ hγ0 hγ
  dsimp
  let P := OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h)
  let S := (∏ p ∈ P, p).divisors
  let B := Brho P
  let A := wj B S PrimeProducts.rho
  have wJ : ∀ p ∈ P, p.Prime ∧ z X < (p : ℝ) ∧ (p : ℝ) ≤ y X := by
    intro p hp
    rw [OmittedPrimes.wbN wdV] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have wjx : NormalizerParameters.wbs ≤ B := hB k h wU hinj h_le hk
  have wdn : B = Erdos1059.wl S PrimeProducts.rho := rfl
  have wsV : 2 * beta X = 2 / Real.log (y X) := by
    unfold beta
    ring
  rw [wsV] at hγ
  have whx := wiR (z X) (y X) wfQ wkz wky wkA wJ wjx wdn hγ0 hγ
  have wcA := wyw (z X) (y X) wfQ wkz wky wkA wJ wjx wdn hγ0 hγ
  refine ⟨whx.trans wmU, ?_⟩
  calc
    wL B S PrimeProducts.rho γ ≤ A + wdi * γ := wcA
    _ ≤ A + wdL * γ := by
      have : wdi * γ ≤ wdL * γ := mul_le_mul_of_nonneg_right wmT hγ0
      linarith
theorem wov :
    ∀ᶠ X in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      1 ≤ wj (Brho (OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h)))
        (∏ p ∈ OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h), p).divisors PrimeProducts.rho := by
  have hz4 : ∀ᶠ X in atTop, 4 ≤ z X := wcK.eventually_ge_atTop 4
  have hy0 : ∀ᶠ X in atTop, 0 ≤ y X := by
    filter_upwards with X; unfold y; positivity
  filter_upwards [hz4, hy0] with X wfQ wdV
  intro k h _ _ _ _
  let P := OmittedPrimes.wbC (z X) (y X) (AuxiliaryPrimes.Delta h)
  let B := Brho P
  have wb : ∀ p ∈ P, p.Prime := by
    intro p hp
    rw [OmittedPrimes.wbN wdV] at hp
    exact hp.1
  have wT : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    rw [OmittedPrimes.wbN wdV] at hp
    have : (4 : ℝ) < (p : ℝ) := wfQ.trans_lt hp.2.1
    have : 4 < p := by exact_mod_cast this
    omega
  exact wiB wb wT B
end Erdos1059.CoefficientParameters
end

-- SievePrimeEvaluation
section
open scoped BigOperators Classical
namespace Erdos1059.SieveConstruction
noncomputable def R_nat {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (p : ℕ) : ℝ :=
  if hp : p.Prime ∧ Parameters.y X < (p : ℝ) then
    R X h (wbj X h hp.1 hp.2)
  else 0
noncomputable def wbz {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k) (p : ℕ) : ℝ :=
  if hp : p.Prime ∧ Parameters.y X < (p : ℝ) then
    Ri X h i (wbj X h hp.1 hp.2)
  else 0
@[simp]
theorem wmh {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {p : ℕ}
    (hp : p.Prime) (hgt : Parameters.y X < (p : ℝ)) :
    R_nat X h p = R X h (wbj X h hp hgt) := by
  dsimp [R_nat]
  rw [dif_pos ⟨hp, hgt⟩]
@[simp]
theorem wmm {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k) {p : ℕ}
    (hp : p.Prime) (hgt : Parameters.y X < (p : ℝ)) :
    wbz X h i p = Ri X h i (wbj X h hp hgt) := by
  dsimp [wbz]
  rw [dif_pos ⟨hp, hgt⟩]
theorem wfZ {X : ℝ} (hX2 : 2 ≤ X) (hyX : Parameters.y X < X)
    {p : ℕ} (hp : p ∈ wz X) :
    p.Prime ∧ Parameters.y X < (p : ℝ) := by
  have hX0 : 0 ≤ X := by linarith
  have wY := wlh hp
  have wpa := wef hX0 hp
  have wvZ : Parameters.y X < (p : ℝ) := by
    calc Parameters.y X < X := hyX
      _ < 2 * X := by linarith
      _ < (p : ℝ) := wpa
  exact ⟨wY, wvZ⟩
theorem wmi {k : ℕ} {X : ℝ} (hX2 : 2 ≤ X) (hyX : Parameters.y X < X)
    (h : Fin k → ℕ) {p : ℕ} (hp : p ∈ wz X) :
    let wbf := wfZ hX2 hyX hp
    R_nat X h p = R X h (wbj X h wbf.1 wbf.2) := by
  intro wbf
  exact wmh X h wbf.1 wbf.2
theorem wmn {k : ℕ} {X : ℝ} (hX2 : 2 ≤ X) (hyX : Parameters.y X < X)
    (h : Fin k → ℕ) (i : Fin k) {p : ℕ} (hp : p ∈ wz X) :
    let wbf := wfZ hX2 hyX hp
    wbz X h i p = Ri X h i (wbj X h wbf.1 wbf.2) := by
  intro wbf
  exact wmm X h i wbf.1 wbf.2
theorem wmE {k : ℕ} (X : ℝ) (h : Fin k → ℕ) :
    Local.wc (fun u : (ZMod (N X h))ˣ => (R X h u) ^ 2) =
      Local.wc (fun x => (wdJ X h x) ^ 2) := by
  exact wgj (crtN X h).toEquiv (fun x => (wdJ X h x) ^ 2)
theorem wmF {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k) :
    Local.wc (fun u : (ZMod (N X h))ˣ => (Ri X h i u) ^ 2) =
      Local.wc (fun x => (wiK X h i x) ^ 2) := by
  exact wgj (crtN X h).toEquiv (fun x => (wiK X h i x) ^ 2)
theorem wjh :
    ∀ᶠ X in Filter.atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      1 ≤ A X h :=
  CoefficientParameters.wov
end Erdos1059.SieveConstruction
end

-- TupleDiagonal
section
namespace Erdos1059
open scoped BigOperators Classical
section Bridge
variable {ι : Type*} {P : Finset ℕ}
lemma wnH (s : wa ι ℕ P) (i : ι) :
    s.wo i ∣ ∏ q ∈ P, q := by
  dsimp [wa.wo]
  exact Finset.prod_dvd_prod_of_subset (s.supp i) P (fun q => q) (s.subset_aux i)
lemma wiH (hP : ∀ p ∈ P, p.Prime) : 0 < ∏ q ∈ P, q :=
  Finset.prod_pos (fun p hp => (hP p hp).pos)
lemma wnL (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime) (i : ι) :
    s.wo i ∈ (∏ q ∈ P, q).divisors :=
  Nat.mem_divisors.mpr ⟨wnH s i, ne_of_gt (wiH hP)⟩
def wB (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime) :
    wF (∏ q ∈ P, q).divisors ι :=
  fun i => ⟨s.wo i, wnL s hP i⟩
@[simp]
lemma wBG (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime) (i : ι) :
    (wB s hP i).val = s.wo i := rfl
theorem wgf (hP : ∀ p ∈ P, p.Prime) :
    Function.Injective (fun s : wa ι ℕ P => wB s hP) := by
  intro s t heq
  apply wa.ext
  intro i
  ext x
  have hi : s.wo i = t.wo i := by
    have whc := congr_fun heq i
    exact Subtype.ext_iff.mp whc
  have wbM : ∀ p ∈ s.supp i, p.Prime := fun p hp => hP p (s.subset_aux i hp)
  have wdz : ∀ p ∈ t.supp i, p.Prime := fun p hp => hP p (t.subset_aux i hp)
  have wvp := PrimeProducts.wcl wbM
  have wvC := PrimeProducts.wcl wdz
  dsimp [wa.wo] at hi
  have wss : s.supp i = t.supp i := by
    rw [← wvp, ← wvC, hi]
  rw [wss]
variable [Fintype ι]
theorem wma (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime) :
    wbb (wB s hP) = s.wh := by
  dsimp [wbb, wB]
  exact s.wzL.symm
end Bridge
section Coprimality
variable {ι : Type*} {P : Finset ℕ}
lemma wnU {a b : ℕ} (hcop : Nat.Coprime a b) :
    Disjoint a.primeFactors b.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have wY := Nat.prime_of_mem_primeFactors hpa
  have wid := Nat.dvd_of_mem_primeFactors hpa
  have wie := Nat.dvd_of_mem_primeFactors hpb
  have wbL := Nat.dvd_gcd wid wie
  rw [hcop.gcd_eq_one] at wbL
  exact Nat.Prime.not_dvd_one wY wbL
def wfl {S : Finset ℕ} (r : wF S ι) : Prop :=
  ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → Nat.Coprime (r i₁).val (r i₂).val
def wit (r : wF (∏ q ∈ P, q).divisors ι)
    (hcop : wfl r) (hP : ∀ p ∈ P, p.Prime) :
    wa ι ℕ P where
  supp i := (r i).val.primeFactors
  pairwise_disjoint := fun _ _ hne => wnU (hcop hne)
  subset_aux := by
    intro i p hp
    have hdvd : (r i).val ∣ ∏ q ∈ P, q := Nat.dvd_of_mem_divisors (r i).property
    have wbA : 0 < ∏ q ∈ P, q := wiH hP
    have hp_P : p ∈ (∏ q ∈ P, q).primeFactors :=
      Nat.primeFactors_mono hdvd (ne_of_gt wbA) hp
    rwa [PrimeProducts.wcl hP] at hp_P
theorem wlM (r : wF (∏ q ∈ P, q).divisors ι)
    (hcop : wfl r) (hP : ∀ p ∈ P, p.Prime) :
    wB (wit r hcop hP) hP = r := by
  ext i
  dsimp [wB, wit, wa.wo]
  have hsq : Squarefree (r i).val :=
    PrimeProducts.wls hP (r i).property
  exact Nat.prod_primeFactors_of_squarefree hsq
end Coprimality
section VarianceBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
def wO (P : Finset ℕ) (q : Subtype (· ∈ P)) : Type :=
  (ZMod q.val)ˣ
instance (q : Subtype (· ∈ P)) : Fintype (wO P q) := by
  dsimp [wO]
  infer_instance
instance (q : Subtype (· ∈ P)) : DecidableEq (wO P q) := by
  dsimp [wO]
  infer_instance
lemma wiA (hP : ∀ p ∈ P, p.Prime) (q : Subtype (· ∈ P)) :
    rho (wO P q) ℝ = PrimeProducts.wm q.val := by
  dsimp [wO]
  rw [wgb (hP q.val q.2)]
  rfl
theorem wlZ (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime) :
    wn (wO P) s = ∏ j : ι, PrimeProducts.rho (s.wo j) := by
  dsimp [wn]
  have whj : (∏ q ∈ s.wd.attach,
      rho (wO P ⟨q.val, s.wN q.2⟩) ℝ) =
      ∏ q ∈ s.wd.attach, PrimeProducts.wm q.val := by
    apply Finset.prod_congr rfl
    intro q _
    exact wiA hP ⟨q.val, s.wN q.2⟩
  rw [whj]
  have wgW : (∏ q ∈ s.wd.attach, PrimeProducts.wm q.val) =
      ∏ q ∈ s.wd, PrimeProducts.wm q := Finset.prod_attach s.wd PrimeProducts.wm
  rw [wgW]
  have wbM : ∀ p ∈ s.wd, p.Prime := fun p hp => hP p (s.wN hp)
  rw [← PrimeProducts.wff wbM]
  change PrimeProducts.rho s.wh = _
  exact PrimeProducts.wln s hP
theorem wlP (B : ℝ) (s : wa ι ℕ P)
    (hP : ∀ p ∈ P, p.Prime) :
    (wx B s) ^ 2 * wn (wO P) s =
      ws B PrimeProducts.rho (wB s hP) := by
  rw [wlZ s hP]
  dsimp [wx, ws]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
theorem wzS (D : ℕ) (B : ℝ)
    (hP : ∀ p ∈ P, p.Prime) :
    wcv (ι := ι) (wO P) D B =
      ∑ s ∈ wt (ι := ι) (P := P) D,
        ws B PrimeProducts.rho (wB s hP) := by
  dsimp [wcv, wE]
  apply Finset.sum_congr rfl
  intro s _
  exact wlP B s hP
theorem wzR (D : ℕ) (B : ℝ)
    (hP : ∀ p ∈ P, p.Prime) :
    wcv (ι := ι) (wO P) D B =
      ∑ r ∈ (wt (ι := ι) (P := P) D).image (wB · hP),
        ws B PrimeProducts.rho r := by
  rw [wzS D B hP]
  exact (Finset.sum_image (fun s _ t _ heq => wgf hP heq)).symm
end VarianceBridge
section UpperBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
lemma wyy (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) :
    wL B S rho 0 = wj B S rho := by
  dsimp [wL, wj]
  apply Finset.sum_congr rfl
  intro d _
  rw [Real.rpow_zero, mul_one]
theorem wiE (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) :
    (∑ r : wF S ι, ws B rho r) =
      (wj B S rho) ^ Fintype.card ι := by
  have h := wiF B S rho (ι := ι) 0
  have wbq (r : wF S ι) : (wbb r : ℝ) ^ (0 : ℝ) = 1 :=
    Real.rpow_zero (wbb r : ℝ)
  simp_rw [wbq, mul_one] at h
  rw [wyy] at h
  exact h
theorem wnS
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ) (B : ℝ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (hc : ∀ s ∈ T, |c s| ≤ |wx B s|) :
    wE (wO P) T c ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι := by
  dsimp [wE]
  have wdr (s : wa ι ℕ P) (hs : s ∈ T) :
      (c s) ^ 2 * wn (wO P) s ≤
        ws B PrimeProducts.rho (wB s wb) := by
    rw [← wlP B s wb]
    have wgZ : (c s) ^ 2 ≤ (wx B s) ^ 2 := by
      rw [← sq_abs (c s), ← sq_abs (wx B s)]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hc s hs)
    have wbg : 0 ≤ wn (wO P) s := by
      rw [wlZ s wb]
      apply Finset.prod_nonneg
      intro j _
      apply PrimeProducts.wix
      intro q hq
      have wbM : ∀ p ∈ s.supp j, p.Prime := fun p hp => wb p (s.subset_aux j hp)
      dsimp [wa.wo] at hq
      rw [PrimeProducts.wcl wbM] at hq
      exact we q (s.subset_aux j hq)
    exact mul_le_mul_of_nonneg_right wgZ wbg
  have wbW : (∑ s ∈ T, (c s) ^ 2 * wn (wO P) s) ≤
      ∑ s ∈ T, ws B PrimeProducts.rho (wB s wb) :=
    Finset.sum_le_sum (fun s hs => wdr s hs)
  have wcS : (∑ s ∈ T, ws B PrimeProducts.rho (wB s wb)) =
      ∑ r ∈ T.image (wB · wb), ws B PrimeProducts.rho r := by
    exact (Finset.sum_image (fun s _ t _ heq => wgf wb heq)).symm
  rw [wcS] at wbW
  have wbh : T.image (wB · wb) ⊆ Finset.univ := Finset.subset_univ _
  have wbg (d : ℕ) (hd : d ∈ (∏ q ∈ P, q).divisors) : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we hd
  have weG := Finset.sum_le_sum_of_subset_of_nonneg wbh (fun r _ _ =>
    wdf B PrimeProducts.rho wbg r)
  have wcC := wiE (ι := ι) B (∏ q ∈ P, q).divisors PrimeProducts.rho
  exact wbW.trans (weG.trans (le_of_eq wcC))
end UpperBounds
section LowerBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
lemma wlF {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ t, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have hdisj : Disjoint s (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hx htx
    exact (Finset.mem_sdiff.mp htx).2 hx
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hdisj]
  have : (∑ x ∈ t \ s, f x) ≤ ∑ x ∈ t, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x hx _ => hf x hx)
  linarith
lemma wlx {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ y ∈ s.biUnion t, f y) ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have whz := wlF (t a) (s'.biUnion t) f (fun y _ => hf y)
    linarith [whz, ih]
def wej (D : ℕ) : Finset (wF (∏ q ∈ P, q).divisors ι) :=
  (Finset.univ : Finset (wF (∏ q ∈ P, q).divisors ι)).filter
    (fun r => D < wbb r)
noncomputable def wdM : Finset (wF (∏ q ∈ P, q).divisors ι) :=
  (Finset.univ : Finset (wF (∏ q ∈ P, q).divisors ι)).filter
    (fun r => ¬ wfl r)
noncomputable def web (B : ℝ) (P : Finset ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) : ℝ :=
  ∑ r ∈ wej (ι := ι) (P := P) D, ws B PrimeProducts.rho r
noncomputable def wbZ (B : ℝ) (P : Finset ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  ∑ r ∈ wdM (ι := ι) (P := P), ws B PrimeProducts.rho r
omit [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wyu (D : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((Finset.univ : Finset (wF (∏ q ∈ P, q).divisors ι)) \
      (wt (ι := ι) (P := P) D).image (wB · hP)) ⊆
      wej D ∪ wdM := by
  intro r hr
  rw [Finset.mem_sdiff] at hr
  rw [Finset.mem_union, wej, wdM, Finset.mem_filter, Finset.mem_filter]
  by_cases hcop : wfl r
  · have wAZ : ¬ wbb r ≤ D := by
      intro hle
      have wri : r ∈ (wt (ι := ι) (P := P) D).image (wB · hP) := by
        let s := wit r hcop hP
        have wvr : s.wh ≤ D := by
          rw [← wma s hP]
          rw [wlM r hcop hP]
          exact hle
        have wdx : s ∈ wt (ι := ι) (P := P) D :=
          wck.mpr wvr
        rw [Finset.mem_image]
        exact ⟨s, wdx, wlM r hcop hP⟩
      exact hr.2 wri
    have h_gt : D < wbb r := by omega
    left
    exact ⟨Finset.mem_univ r, h_gt⟩
  · right
    exact ⟨Finset.mem_univ r, hcop⟩
theorem wyA (D : ℕ) (B : ℝ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p) :
    (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι -
      wcv (ι := ι) (wO P) D B ≤
      web B P ι D + wbZ B P ι := by
  classical
  let S := (∏ q ∈ P, q).divisors
  let U : Finset (wF S ι) := Finset.univ
  let I := (wt (ι := ι) (P := P) D).image (wB · wb)
  have wbg (d : ℕ) (hd : d ∈ S) : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we hd
  have wsm : I ⊆ U := Finset.subset_univ _
  have whu : (∑ r ∈ U, ws B PrimeProducts.rho r) =
      (∑ r ∈ I, ws B PrimeProducts.rho r) +
        ∑ r ∈ U \ I, ws B PrimeProducts.rho r := by
    rw [← Finset.sum_sdiff wsm]
    ring
  have wcC : (∑ r ∈ U, ws B PrimeProducts.rho r) =
      (wj B S PrimeProducts.rho) ^ Fintype.card ι :=
    wiE (ι := ι) B S PrimeProducts.rho
  have wdP : (∑ r ∈ I, ws B PrimeProducts.rho r) =
      wcv (ι := ι) (wO P) D B :=
    (wzR D B wb).symm
  have wqK : (wj B S PrimeProducts.rho) ^ Fintype.card ι -
      wcv (ι := ι) (wO P) D B =
      ∑ r ∈ U \ I, ws B PrimeProducts.rho r := by
    linarith [whu, wcC, wdP]
  rw [wqK]
  have wsn := wyu (ι := ι) D wb
  have wsI := Finset.sum_le_sum_of_subset_of_nonneg wsn (fun r _ _ =>
    wdf B PrimeProducts.rho wbg r)
  have wqg := wlF (α := wF (∏ q ∈ P, q).divisors ι)
    (wej D) (wdM)
    (fun r => ws B PrimeProducts.rho r) (fun r _ => wdf B PrimeProducts.rho wbg r)
  dsimp [web, wbZ]
  exact wsI.trans wqg
omit [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wxK (B : ℝ) {D C β : ℝ}
    (hD : 0 < D) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hA : 1 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (hbound : wL B (∏ q ∈ P, q).divisors PrimeProducts.rho β ≤
      wj B (∏ q ∈ P, q).divisors PrimeProducts.rho + C * β)
    (D_nat : ℕ) (wgF : (D_nat : ℝ) = D) :
    web B P ι D_nat ≤
      Real.rpow D (-β) * (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι *
        Real.exp ((Fintype.card ι : ℝ) * C * β) := by
  dsimp [web, wej]
  have wsg : (Finset.univ : Finset (wF (∏ q ∈ P, q).divisors ι)).filter
      (fun r => D_nat < wbb r) =
      (Finset.univ : Finset (wF (∏ q ∈ P, q).divisors ι)).filter
      (fun r => D < (wbb r : ℝ)) := by
    apply Finset.filter_congr
    intro r _
    rw [← wgF]
    exact (Nat.cast_lt (α := ℝ)).symm
  rw [wsg]
  have wbg (d : ℕ) (hd : d ∈ (∏ q ∈ P, q).divisors) : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we hd
  exact wAr B (∏ q ∈ P, q).divisors PrimeProducts.rho
    hD hβ hC hA wbg hbound
omit [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wwR {a b : ℕ}
    (ha : a ∣ ∏ p ∈ P, p) (_hb : b ∣ ∏ p ∈ P, p) (hP : ∀ p ∈ P, p.Prime) :
    ¬ Nat.Coprime a b ↔ ∃ q ∈ P, q ∣ a ∧ q ∣ b := by
  constructor
  · intro hnc
    have wbA : 0 < ∏ p ∈ P, p := wiH hP
    have wsQ : a ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd ha
      exact (ne_of_gt wbA) this
    have wBp : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero wsQ)
    have wBo : Nat.gcd a b ≠ 1 := by
      intro hg1
      exact hnc (Nat.coprime_iff_gcd_eq_one.mpr hg1)
    have wtS : 1 < Nat.gcd a b := by omega
    obtain ⟨q, wK, wcX⟩ := Nat.exists_prime_and_dvd (ne_of_gt wtS)
    have hqa : q ∣ a := wcX.trans (Nat.gcd_dvd_left a b)
    have hqb : q ∣ b := wcX.trans (Nat.gcd_dvd_right a b)
    have hq_N : q ∣ ∏ p ∈ P, p := hqa.trans ha
    have hq_P : q ∈ P := by
      have hfac : q ∈ (∏ p ∈ P, p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨wK, hq_N, ne_of_gt wbA⟩
      rwa [PrimeProducts.wcl hP] at hfac
    exact ⟨q, hq_P, hqa, hqb⟩
  · rintro ⟨q, hq_P, hqa, hqb⟩ hcop
    have wK := hP q hq_P
    have wbL : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at wbL
    exact Nat.Prime.not_dvd_one wK wbL
def wbD (P : Finset ℕ) (i₁ i₂ : ι) (q : ℕ) :
    Finset (wF (∏ q ∈ P, q).divisors ι) :=
  (Finset.univ : Finset (wF (∏ q ∈ P, q).divisors ι)).filter
    (fun r => q ∣ (r i₁).val ∧ q ∣ (r i₂).val)
def wbt (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)
omit [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wnZ (hP : ∀ p ∈ P, p.Prime) :
    (wdM (ι := ι) (P := P)) ⊆
      (wbt ι).biUnion (fun p =>
        P.biUnion (fun q => wbD P p.1 p.2 q)) := by
  intro r hr
  rw [wdM, Finset.mem_filter] at hr
  obtain ⟨_, wur⟩ := hr
  have wus : ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ ¬ Nat.Coprime (r i₁).val (r i₂).val := by
    by_contra wfF
    push Not at wfF
    exact wur (fun i₁ i₂ hne => wfF i₁ i₂ hne)
  obtain ⟨i₁, i₂, hne, hnc⟩ := wus
  have ha : (r i₁).val ∣ ∏ q ∈ P, q := Nat.dvd_of_mem_divisors (r i₁).property
  have hb : (r i₂).val ∣ ∏ q ∈ P, q := Nat.dvd_of_mem_divisors (r i₂).property
  rw [wwR ha hb hP] at hnc
  obtain ⟨q, hq_P, hqa, hqb⟩ := hnc
  rw [Finset.mem_biUnion]
  refine ⟨(i₁, i₂), ?_, ?_⟩
  · rw [wbt, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hne⟩
  · rw [Finset.mem_biUnion]
    refine ⟨q, hq_P, ?_⟩
    rw [wbD, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨hqa, hqb⟩⟩
omit [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wno (B : ℝ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p) :
    wbZ B P ι ≤
      ∑ p ∈ wbt ι, ∑ q ∈ P,
        ∑ r ∈ wbD P p.1 p.2 q, ws B PrimeProducts.rho r := by
  dsimp [wbZ]
  have wbg (d : ℕ) (hd : d ∈ (∏ q ∈ P, q).divisors) : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we hd
  have wbh := wnZ (ι := ι) wb
  have wsq := Finset.sum_le_sum_of_subset_of_nonneg wbh (fun r _ _ =>
    wdf B PrimeProducts.rho wbg r)
  have wjX (r : wF (∏ q ∈ P, q).divisors ι) : 0 ≤ ws B PrimeProducts.rho r :=
    wdf B PrimeProducts.rho wbg r
  have wql := wlx (α := ι × ι)
    (β := wF (∏ q ∈ P, q).divisors ι)
    (wbt ι)
    (fun p => P.biUnion (fun q => wbD P p.1 p.2 q))
    (fun r => ws B PrimeProducts.rho r) (fun r => wjX r)
  have wqm (p : ι × ι) := wlx (α := ℕ)
    (β := wF (∏ q ∈ P, q).divisors ι)
    P
    (fun q => wbD P p.1 p.2 q)
    (fun r => ws B PrimeProducts.rho r) (fun r => wjX r)
  have wsp : (∑ p ∈ wbt ι,
        ∑ r ∈ P.biUnion (fun q => wbD P p.1 p.2 q),
          ws B PrimeProducts.rho r) ≤
      ∑ p ∈ wbt ι, ∑ q ∈ P,
        ∑ r ∈ wbD P p.1 p.2 q,
          ws B PrimeProducts.rho r :=
    Finset.sum_le_sum (fun p _ => wqm p)
  exact wsq.trans (wql.trans wsp)
omit [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wnl (B : ℝ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (δ : ℕ → ℝ) (hδ : ∀ q ∈ P, 0 ≤ δ q)
    (wG : ∀ p ∈ wbt ι, ∀ q ∈ P,
      ∑ r ∈ wbD P p.1 p.2 q, ws B PrimeProducts.rho r ≤ δ q) :
    wbZ B P ι ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ q ∈ P, δ q := by
  have h1 := wno B wb we (ι := ι)
  have h2 : (∑ p ∈ wbt ι, ∑ q ∈ P,
      ∑ r ∈ wbD P p.1 p.2 q, ws B PrimeProducts.rho r) ≤
      ∑ p ∈ wbt ι, ∑ q ∈ P, δ q := by
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro q hq
    exact wG p hp q hq
  have wqw : ((wbt ι).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have wbh : wbt ι ⊆ (Finset.univ : Finset (ι × ι)) := Finset.filter_subset _ _
    have wjL := Finset.card_le_card wbh
    rw [Finset.card_univ, Fintype.card_prod] at wjL
    have : ((wbt ι).card : ℝ) ≤ ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by
      exact_mod_cast wjL
    push_cast at this
    linarith [sq (Fintype.card ι : ℝ)]
  have wjM : (∑ p ∈ wbt ι, ∑ q ∈ P, δ q) =
      ((wbt ι).card : ℝ) * ∑ q ∈ P, δ q := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have wqF : 0 ≤ ∑ q ∈ P, δ q := Finset.sum_nonneg (fun q hq => hδ q hq)
  have h3 : ((wbt ι).card : ℝ) * (∑ q ∈ P, δ q) ≤
      (Fintype.card ι : ℝ) ^ 2 * ∑ q ∈ P, δ q :=
    mul_le_mul_of_nonneg_right wqw wqF
  linarith
omit [∀ q : Subtype (· ∈ P), NeZero q.val] in
theorem wnm (B : ℝ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (C_recip : ℝ) (hC : 0 ≤ C_recip)
    (wG : ∀ p ∈ wbt ι, ∀ q ∈ P,
      ∑ r ∈ wbD P p.1 p.2 q, ws B PrimeProducts.rho r ≤ C_recip / (q : ℝ) ^ 2) :
    wbZ B P ι ≤ (Fintype.card ι : ℝ) ^ 2 * C_recip * ∑ q ∈ P, 1 / (q : ℝ) ^ 2 := by
  have hδ (q : ℕ) (_ : q ∈ P) : 0 ≤ C_recip / (q : ℝ) ^ 2 := by
    apply div_nonneg hC (sq_nonneg _)
  have h := wnl (ι := ι) (P := P) B wb we
    (fun q => C_recip / (q : ℝ) ^ 2) hδ wG
  have wva (q : ℕ) : C_recip / (q : ℝ) ^ 2 = C_recip * (1 / (q : ℝ) ^ 2) := by ring
  simp_rw [wva] at h
  rw [← Finset.mul_sum] at h
  linarith
end LowerBounds
end Erdos1059
end

-- ScaleMargins
section
open Real Filter Asymptotics Topology
open Erdos1059.Parameters
namespace Erdos1059.ScaleMargins
noncomputable def Dn (X : ℝ) : ℕ := ⌊D X⌋₊
theorem wek : ∀ᶠ X in atTop, 1 ≤ Dn X := by
  have hD := wlH.eventually_ge_atTop (1 : ℝ)
  filter_upwards [hD] with X hX
  unfold Dn
  have : ((1 : ℕ) : ℝ) ≤ D X := by exact_mod_cast hX
  exact Nat.le_floor this
theorem wjk : ∀ᶠ X in atTop, (Dn X : ℝ) ≤ D X := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  unfold Dn D
  exact Nat.floor_le (by positivity)
theorem wjj : ∀ᶠ X in atTop, D X / 2 ≤ (Dn X : ℝ) := by
  have hD := wlH.eventually_ge_atTop (2 : ℝ)
  filter_upwards [hD] with X hX
  unfold Dn
  have h1 : D X - 1 < (⌊D X⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (D X)]
  have h2 : D X / 2 ≤ D X - 1 := by linarith
  linarith
theorem wgv : ∀ᶠ X in atTop, 0 < (Dn X : ℝ) := by
  filter_upwards [wek] with X hX
  exact_mod_cast (by omega : 0 < Dn X)
theorem wjm :
    ∀ᶠ X in atTop, 4 * Real.log 2 ≤ Real.log (D X) := by
  have h_x := wbl.eventually_ge_atTop (400 * Real.log 2)
  filter_upwards [h_x, eventually_gt_atTop (0 : ℝ)] with X hx hX
  rw [wkR hX]
  linarith
theorem woh {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X in atTop, ∀ k ≤ K X,
      (Dn X : ℝ) ^ (-beta X) * Real.exp (C * (k : ℝ) * beta X) ≤ Real.exp (-u X / 2) := by
  have wgY := wji hK (2 * C) (by linarith)
  have whl := wjm
  have whk := wjj
  have weu := wgv
  have wes := wgu
  have wcR := wfr
  filter_upwards [wgY, whl, whk, weu, wes, wcR] with X hbudget hlogD hhalf weo wfB hbeta
  intro k hk
  have wgG : Real.log (D X / 2) ≤ Real.log (Dn X : ℝ) :=
    Real.log_le_log (by positivity) hhalf
  rw [Real.log_div wfB.ne' (by norm_num)] at wgG
  have whZ : -Real.log (Dn X : ℝ) ≤ -Real.log (D X) + Real.log 2 := by linarith
  have wif : (Dn X : ℝ) ^ (-beta X) = Real.exp (-beta X * Real.log (Dn X : ℝ)) := by
    rw [Real.rpow_def_of_pos weo]
    congr 1
    ring
  rw [wif, ← Real.exp_add]
  apply Real.exp_le_exp_of_le
  have wim : -Real.log (D X) * beta X = -u X := by
    rw [wfj X]; ring
  have h1 : -beta X * Real.log (Dn X : ℝ) ≤ -u X + beta X * Real.log 2 := by
    have : beta X * (-Real.log (Dn X : ℝ)) ≤ beta X * (-Real.log (D X) + Real.log 2) :=
      mul_le_mul_of_nonneg_left whZ hbeta.le
    calc
      -beta X * Real.log (Dn X : ℝ) = beta X * (-Real.log (Dn X : ℝ)) := by ring
      _ ≤ beta X * (-Real.log (D X) + Real.log 2) := this
      _ = -Real.log (D X) * beta X + beta X * Real.log 2 := by ring
      _ = -u X + beta X * Real.log 2 := by rw [wim]
  have h2 : beta X * Real.log 2 ≤ u X / 4 := by
    have whS : Real.log 2 ≤ Real.log (D X) / 4 := by linarith
    have : beta X * Real.log 2 ≤ beta X * (Real.log (D X) / 4) :=
      mul_le_mul_of_nonneg_left whS hbeta.le
    have wew : beta X * (Real.log (D X) / 4) = u X / 4 := by
      rw [wfj X]; ring
    linarith
  have h3 : C * (k : ℝ) * beta X ≤ u X / 4 := by
    have := hbudget k hk
    linarith
  linarith
theorem woi {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X in atTop, ∀ k ≤ K X,
      (Dn X : ℝ) ^ (-2 * beta X) * Real.exp (2 * C * (k : ℝ) * beta X) ≤ Real.exp (-u X) := by
  have wgY := wji hK (4 * C) (by linarith)
  have whl := wjm
  have whk := wjj
  have weu := wgv
  have wes := wgu
  have wcR := wfr
  filter_upwards [wgY, whl, whk, weu, wes, wcR] with X hbudget hlogD hhalf weo wfB hbeta
  intro k hk
  have wgG : Real.log (D X / 2) ≤ Real.log (Dn X : ℝ) :=
    Real.log_le_log (by positivity) hhalf
  rw [Real.log_div wfB.ne' (by norm_num)] at wgG
  have whZ : -Real.log (Dn X : ℝ) ≤ -Real.log (D X) + Real.log 2 := by linarith
  have wif : (Dn X : ℝ) ^ (-2 * beta X) = Real.exp (-2 * beta X * Real.log (Dn X : ℝ)) := by
    rw [Real.rpow_def_of_pos weo]
    congr 1
    ring
  rw [wif, ← Real.exp_add]
  apply Real.exp_le_exp_of_le
  have wim : -2 * (Real.log (D X) * beta X) = -2 * u X := by
    rw [wfj X]
  have h1 : -2 * beta X * Real.log (Dn X : ℝ) ≤ -2 * u X + 2 * beta X * Real.log 2 := by
    have : 2 * beta X * (-Real.log (Dn X : ℝ)) ≤ 2 * beta X * (-Real.log (D X) + Real.log 2) :=
      mul_le_mul_of_nonneg_left whZ (by positivity)
    calc
      -2 * beta X * Real.log (Dn X : ℝ) = 2 * beta X * (-Real.log (Dn X : ℝ)) := by ring
      _ ≤ 2 * beta X * (-Real.log (D X) + Real.log 2) := this
      _ = -2 * (Real.log (D X) * beta X) + 2 * beta X * Real.log 2 := by ring
      _ = -2 * u X + 2 * beta X * Real.log 2 := by rw [wim]
  have h2 : 2 * beta X * Real.log 2 ≤ u X / 2 := by
    have whS : Real.log 2 ≤ Real.log (D X) / 4 := by linarith
    have : 2 * beta X * Real.log 2 ≤ 2 * beta X * (Real.log (D X) / 4) :=
      mul_le_mul_of_nonneg_left whS (by positivity : 0 ≤ 2 * beta X)
    have wew : 2 * beta X * (Real.log (D X) / 4) = u X / 2 := by
      rw [wfj X]; ring
    linarith
  have h3 : 2 * C * (k : ℝ) * beta X ≤ u X / 4 := by
    have := hbudget k hk
    linarith
  have wBu : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have wvN : 0 ≤ u X := by
    have : 0 ≤ Real.log (D X) := by linarith
    have : 0 ≤ Real.log (D X) * beta X := mul_nonneg this hbeta.le
    rwa [← wfj X] at this
  linarith
theorem wgw {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k ≤ K X, Real.exp (2 * (k : ℝ) * Real.log (Dn X : ℝ) / z X) ≤ 1 + ε := by
  have weB := wzy hK
  have wrv : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have h_ev := (tendsto_order.mp weB).2 (Real.log (1 + ε)) wrv
  have wqc := wjk
  have wet := wek
  have weI := wft
  have wes := wgu
  filter_upwards [h_ev, wqc, wet, weI, wes] with X hX wgI wdo hz wfB
  intro k hk
  have wbS : 0 < (Dn X : ℝ) := by exact_mod_cast (by omega : 0 < Dn X)
  have wBv : Real.log (Dn X : ℝ) ≤ Real.log (D X) :=
    Real.log_le_log wbS wgI
  have wcE : (k : ℝ) ≤ (K X : ℝ) := Nat.cast_le.mpr hk
  have wvk : 2 * (k : ℝ) * Real.log (Dn X : ℝ) / z X ≤ 2 * (K X : ℝ) * Real.log (D X) / z X := by
    have : 2 * (k : ℝ) * Real.log (Dn X : ℝ) ≤ 2 * (K X : ℝ) * Real.log (D X) := by
      gcongr
    exact div_le_div_of_nonneg_right this hz.le
  have wrq : 2 * (k : ℝ) * Real.log (Dn X : ℝ) / z X ≤ Real.log (1 + ε) :=
    wvk.trans hX.le
  calc
    Real.exp (2 * (k : ℝ) * Real.log (Dn X : ℝ) / z X) ≤ Real.exp (Real.log (1 + ε)) :=
      Real.exp_le_exp_of_le wrq
    _ = 1 + ε := Real.exp_log (by linarith)
theorem wzv {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    Tendsto (fun X ↦ (K X : ℝ) ^ 2 / z X) atTop (𝓝 0) := by
  have h_eq : (fun X ↦ (K X : ℝ) ^ 2 / z X) =ᶠ[atTop]
      (fun X ↦ ((K X : ℝ) / x X) ^ 2 * (x X) ^ (-(98 : ℝ))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), wbl.eventually_gt_atTop (0 : ℝ)] with X hX hx
    unfold z
    have h100 : (x X) ^ 100 = (x X) ^ (100 : ℝ) := (Real.rpow_natCast (x X) 100).symm
    rw [h100]
    have h2 : ((K X : ℝ) / x X) ^ 2 = (K X : ℝ) ^ 2 / (x X) ^ (2 : ℝ) := by
      have : (x X) ^ (2 : ℝ) = (x X) ^ 2 := (Real.rpow_natCast (x X) 2)
      rw [this, div_pow]
    rw [h2]
    have wcB : (K X : ℝ) ^ 2 / (x X) ^ (2 : ℝ) * (x X) ^ (-(98 : ℝ)) =
        (K X : ℝ) ^ 2 * ((x X) ^ (-(98 : ℝ)) / (x X) ^ (2 : ℝ)) := by ring
    rw [wcB]
    have wbh : (x X) ^ (-(98 : ℝ)) / (x X) ^ (2 : ℝ) = (x X) ^ (-(100 : ℝ)) := by
      rw [← Real.rpow_sub hx]
      congr 1
      norm_num
    rw [wbh, Real.rpow_neg hx.le]
    have : (100 : ℝ) = ((100 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
    ring
  refine Tendsto.congr' h_eq.symm ?_
  have wgT : Tendsto (fun X ↦ (K X : ℝ) / x X) atTop (𝓝 0) := by
    rw [← isLittleO_iff_tendsto']
    · exact hK
    · filter_upwards [wbl.eventually_gt_atTop (0 : ℝ)] with X hx wcg
      exact False.elim (hx.ne' wcg)
  have h_sq : Tendsto (fun X ↦ ((K X : ℝ) / x X) ^ 2) atTop (𝓝 0) := by
    have : (0 : ℝ) = (0 : ℝ) ^ 2 := by norm_num
    rw [this]
    exact wgT.pow 2
  have wbq : Tendsto (fun X ↦ (x X) ^ (-(98 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 98)).comp wbl
  simpa using h_sq.mul wbq
theorem wok {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ k ≤ K X, (k : ℝ) ^ 2 / z X < ε := by
  have weB := wzv hK
  have h_ev := (tendsto_order.mp weB).2 ε hε
  have h_z := wft
  filter_upwards [h_ev, h_z] with X hX hz
  intro k hk
  have wcE : (k : ℝ) ≤ (K X : ℝ) := Nat.cast_le.mpr hk
  have : (k : ℝ) ^ 2 / z X ≤ (K X : ℝ) ^ 2 / z X := by
    gcongr
  exact this.trans_lt hX
end Erdos1059.ScaleMargins
end

-- ArithmeticCoefficientBounds
section
namespace Erdos1059
open scoped BigOperators
noncomputable section
lemma wnV {q d N : ℕ} (hqd : q ∣ d) (hdN : d ∣ N) :
    d / q ∣ N := by
  obtain ⟨b, rfl⟩ := hqd
  obtain ⟨c, rfl⟩ := hdN
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero hq)]
    exact ⟨q * c, by ring⟩
lemma wnX {P : Finset ℕ} {q d : ℕ}
    (wb : ∀ p ∈ P, p.Prime)
    (hd : d ∈ (∏ p ∈ P, p).divisors) (hqd : q ∣ d) (wbc : d ≠ q) :
    d / q ∈ (∏ p ∈ P, p).divisors.erase 1 := by
  have wbA : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (wb p hp).pos)
  have wH : d ∣ ∏ p ∈ P, p := Nat.dvd_of_mem_divisors hd
  have wtr : d / q ∣ ∏ p ∈ P, p := wnV hqd wH
  have wtu : d / q ∈ (∏ p ∈ P, p).divisors :=
    Nat.mem_divisors.mpr ⟨wtr, ne_of_gt wbA⟩
  rw [Finset.mem_erase]
  refine ⟨?_, wtu⟩
  intro wtw
  have wtd : d = q := by
    have wbd : 0 < d := Nat.pos_of_mem_divisors hd
    have wby : 0 < q := Nat.pos_of_dvd_of_pos hqd wbd
    calc
      d = q * (d / q) := (Nat.mul_div_cancel' hqd).symm
      _ = q * 1 := by rw [wtw]
      _ = q := mul_one q
  exact wbc wtd
lemma wnM {q d : ℕ} (hq : q.Prime)
    (hsq : Squarefree d) (hqd : q ∣ d) :
    Nat.Coprime q (d / q) := by
  have wbc : d ≠ 0 := hsq.ne_zero
  rw [Nat.Coprime]
  by_contra hg
  obtain ⟨p, wY, hpdvd⟩ := Nat.exists_prime_and_dvd hg
  have hpq : p ∣ q := hpdvd.trans (Nat.gcd_dvd_left q (d / q))
  have hpe : p ∣ d / q := hpdvd.trans (Nat.gcd_dvd_right q (d / q))
  have wuA : p = q := (hq.eq_one_or_self_of_dvd p hpq).resolve_left wY.ne_one
  have wvb : q ∣ d / q := by
    rw [wuA] at hpe
    exact hpe
  have wuN : q * q ∣ d := by
    obtain ⟨k, hk⟩ := wvb
    have weK : d = q * (d / q) := (Nat.mul_div_cancel' hqd).symm
    rw [weK, hk]
    exact ⟨k, by ring⟩
  have hu : IsUnit q := hsq q wuN
  have : q = 1 := Nat.isUnit_iff.mp hu
  exact hq.ne_one this
lemma wyk {q d : ℕ} (hq : q.Prime)
    (hsq : Squarefree d) (wbc : d ≠ 0) (hqd : q ∣ d) :
    PrimeProducts.rho d = PrimeProducts.rho q * PrimeProducts.rho (d / q) := by
  have wuY : q ≠ 0 := hq.ne_zero
  have wtv : d / q ≠ 0 := by
    intro hz
    have := Nat.div_eq_zero_iff.mp hz
    have wbd : 0 < d := Nat.pos_of_ne_zero wbc
    have wdS : q ≤ d := Nat.le_of_dvd wbd hqd
    omega
  have hcop : Nat.Coprime q (d / q) := wnM hq hsq hqd
  have hmul := PrimeProducts.wyl wuY wtv hcop
  have weK : d = q * (d / q) := (Nat.mul_div_cancel' hqd).symm
  conv_lhs => rw [weK]
  exact hmul
theorem wyU (P : Finset ℕ) (q : ℕ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p) (hqP : q ∈ P)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d),
        |a (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) d| * PrimeProducts.rho d) ≤
      PrimeProducts.rho q * (1 / (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log (q : ℝ)) + 1) := by
  let S := (∏ p ∈ P, p).divisors
  have wK : q.Prime := wb q hqP
  have weT : 3 ≤ q := we q hqP
  have wuT : 1 < q := by omega
  have wvi : 0 < PrimeProducts.rho q := by
    rw [PrimeProducts.wiz wK]
    exact PrimeProducts.wfT weT
  have wvh : 0 ≤ PrimeProducts.rho q := le_of_lt wvi
  have wC : ∀ d ∈ S, 1 ≤ d := fun d hd => Nat.pos_of_mem_divisors hd
  have wp : ∀ d ∈ S, 0 ≤ PrimeProducts.rho d :=
    fun d hd => PrimeProducts.wbP wb we hd
  have weM : ∀ d ∈ S, q ∣ d → d ≠ q → d / q ∈ S.erase 1 :=
    fun d hd hqd wbc => wnX wb hd hqd wbc
  have weW : ∀ d ∈ S, q ∣ d → d ≠ q →
      PrimeProducts.rho d ≤ PrimeProducts.rho q * PrimeProducts.rho (d / q) := by
    intro d hd hqd _
    have hsq : Squarefree d := PrimeProducts.wls wb hd
    have wbc : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
    rw [wyk wK hsq wbc hqd]
  exact wyW S PrimeProducts.rho q wA wuT wvh
    wC wp weM weW
theorem wyT (P : Finset ℕ) (q : ℕ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p) (hqP : q ∈ P)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 1 < z) (hzq : z ≤ (q : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d),
        |a (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) d| * PrimeProducts.rho d) ≤
      2 * PrimeProducts.rho q := by
  let B := Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho
  have hbase := wyU P q wb we hqP wA
  have wBx : 0 < Real.log z := Real.log_pos hz
  have wch : Real.log z ≤ Real.log (q : ℝ) := Real.log_le_log (by linarith) hzq
  have wps : 1 ≤ B * Real.log (q : ℝ) := by
    calc
      1 ≤ B * Real.log z := hBz
      _ ≤ B * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left wch (le_of_lt wA)
  have wBr : 1 / (B * Real.log (q : ℝ)) ≤ 1 := by
    have hpos : 0 < B * Real.log (q : ℝ) := by positivity
    exact (div_le_one hpos).mpr wps
  have wtP : 1 / (B * Real.log (q : ℝ)) + 1 ≤ 2 := by linarith
  have wK : q.Prime := wb q hqP
  have weT : 3 ≤ q := we q hqP
  have wp : 0 ≤ PrimeProducts.rho q := by
    rw [PrimeProducts.wiz wK]
    exact PrimeProducts.wir weT
  calc
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d), |a B d| * PrimeProducts.rho d)
      ≤ PrimeProducts.rho q * (1 / (B * Real.log (q : ℝ)) + 1) := hbase
    _ ≤ PrimeProducts.rho q * 2 := mul_le_mul_of_nonneg_left wtP wp
    _ = 2 * PrimeProducts.rho q := by ring
theorem wlv (P : Finset ℕ) (q : ℕ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p) (hqP : q ∈ P)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 1 < z) (hzq : z ≤ (q : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z)
    (hq4 : 4 ≤ q) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d),
        |a (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) d| * PrimeProducts.rho d) ≤
      4 / (q : ℝ) := by
  have h2rho := wyT P q wb we hqP wA hz hzq hBz
  have wK : q.Prime := wb q hqP
  have wvf : PrimeProducts.rho q = 1 / ((q : ℝ) - 2) := by
    rw [PrimeProducts.wiz wK, PrimeProducts.wm]
  have wuO : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
  have wrm : 1 / ((q : ℝ) - 2) ≤ 2 / (q : ℝ) :=
    Erdos1059.CutoffBounds.wkE wuO
  calc
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d),
        |a (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) d| * PrimeProducts.rho d)
      ≤ 2 * PrimeProducts.rho q := h2rho
    _ = 2 * (1 / ((q : ℝ) - 2)) := by rw [wvf]
    _ ≤ 2 * (2 / (q : ℝ)) := mul_le_mul_of_nonneg_left wrm (by norm_num)
    _ = 4 / (q : ℝ) := by ring
lemma wyJ {B : ℝ} {d : ℕ} (hB : 0 < B)
    {z : ℝ} (hz : 1 < z) (hBz : 1 ≤ B * Real.log z) (hzd : z ≤ (d : ℝ)) :
    a B d ^ 2 ≤ |a B d| := by
  have wsT : |a B d| ≤ 1 := wiN hB hz hBz hzd
  have wvt : a B d ^ 2 = |a B d| ^ 2 := by rw [sq_abs]
  rw [wvt, sq]
  have hnonneg : 0 ≤ |a B d| := abs_nonneg _
  calc
    |a B d| * |a B d| ≤ |a B d| * 1 := mul_le_mul_of_nonneg_left wsT hnonneg
    _ = |a B d| := mul_one _
theorem wzk (P : Finset ℕ) (q : ℕ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p) (_hqP : q ∈ P)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 1 < z) (hzq : z ≤ (q : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d),
        a (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) d ^ 2 * PrimeProducts.rho d) ≤
      ∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d),
        |a (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) d| * PrimeProducts.rho d := by
  let B := Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho
  apply Finset.sum_le_sum
  intro d hd
  have wkh : d ∈ (∏ p ∈ P, p).divisors := (Finset.mem_filter.mp hd).1
  have wH : q ∣ d := (Finset.mem_filter.mp hd).2
  have wbd : 0 < d := Nat.pos_of_mem_divisors wkh
  have wvc : q ≤ d := Nat.le_of_dvd wbd wH
  have hzd : z ≤ (d : ℝ) := by
    have : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast wvc
    exact hzq.trans this
  have wil := wyJ wA hz hBz hzd
  have wp : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we wkh
  exact mul_le_mul_of_nonneg_right wil wp
theorem wzl (P : Finset ℕ) (q : ℕ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p) (hqP : q ∈ P)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 1 < z) (hzq : z ≤ (q : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z)
    (hq4 : 4 ≤ q) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d),
        a (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) d ^ 2 * PrimeProducts.rho d) ≤
      4 / (q : ℝ) := by
  have wue := wzk P q wb we hqP wA hz hzq hBz
  have wsS := wlv P q wb we hqP wA hz hzq hBz hq4
  exact wue.trans wsS
lemma wwW {i : ℕ} (hi : 1 ≤ i) :
    1 / (((i + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) := by
  have wtV : 0 < (i : ℝ) := by exact_mod_cast hi
  have wtX : 0 < ((i + 1 : ℕ) : ℝ) := by positivity
  have wkl : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; rfl
  have h_id : 1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) = 1 / ((i : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
    rw [wkl]
    field_simp; ring
  rw [h_id]
  have h_sq : (i : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 2 := by
    rw [wkl]
    nlinarith
  have wqG : 0 < (i : ℝ) * ((i + 1 : ℕ) : ℝ) := mul_pos wtV wtX
  exact one_div_le_one_div_of_le wqG h_sq
lemma wyP (Z Y : ℕ) (hZY : Z ≤ Y) :
    ∑ i ∈ Finset.Ico Z Y, (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) =
      1 / (Z : ℝ) - 1 / (Y : ℝ) := by
  let f : ℕ → ℝ := fun n => -(1 / (n : ℝ))
  have wbh (i : ℕ) : 1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) = f (i + 1) - f i := by
    dsimp [f]
    ring
  simp_rw [wbh]
  rw [Finset.sum_Ico_sub f hZY]
  dsimp [f]
  ring
lemma wyQ (f : ℕ → ℝ) (Z Y : ℕ) :
    ∑ q ∈ Finset.Ioc Z Y, f q = ∑ i ∈ Finset.Ico Z Y, f (i + 1) := by
  refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_Ioc] at hq
    rw [Finset.mem_Ico]
    omega
  · intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_Ioc] at hq1 hq2
    omega
  · intro i hi
    rw [Finset.mem_Ico] at hi
    refine ⟨i + 1, ?_, by omega⟩
    rw [Finset.mem_Ioc]
    omega
  · intro q hq
    rw [Finset.mem_Ioc] at hq
    have : (q - 1) + 1 = q := by omega
    rw [this]
theorem wyR (Z Y : ℕ) (hZY : Z ≤ Y) (hZ : 1 ≤ Z) :
    ∑ q ∈ Finset.Ioc Z Y, 1 / ((q : ℝ) ^ 2) ≤ 1 / (Z : ℝ) - 1 / (Y : ℝ) := by
  rw [wyQ (fun q => 1 / ((q : ℝ) ^ 2)) Z Y]
  have h_le : ∀ i ∈ Finset.Ico Z Y, 1 / (((i + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact wwW (hZ.trans hi.1)
  have wdU := Finset.sum_le_sum h_le
  rw [wyP Z Y hZY] at wdU
  exact wdU
theorem wzc {P : Finset ℕ} {Z Y : ℕ} (hP : P ⊆ Finset.Ioc Z Y)
    (hZY : Z ≤ Y) (hZ : 1 ≤ Z) :
    ∑ q ∈ P, 1 / ((q : ℝ) ^ 2) ≤ 1 / (Z : ℝ) := by
  have hsub : ∑ q ∈ P, 1 / ((q : ℝ) ^ 2) ≤ ∑ q ∈ Finset.Ioc Z Y, 1 / ((q : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hP (fun q _ _ => by positivity)
  have htot := wyR Z Y hZY hZ
  have : 0 ≤ 1 / (Y : ℝ) := by positivity
  linarith
theorem wzd {P : Finset ℕ} {Z Y : ℕ} (hP : P ⊆ Finset.Ioc Z Y)
    (hZY : Z ≤ Y) (hZ : 1 ≤ Z) {z : ℝ} (hz : 0 < z) (hzZ : z ≤ (Z + 1 : ℝ)) :
    ∑ q ∈ P, 1 / ((q : ℝ) ^ 2) ≤ 2 / z := by
  have h1 := wzc hP hZY hZ
  have wpZ : 0 < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
  have wpX : 0 < (Z + 1 : ℝ) := by exact_mod_cast (by omega : 0 < Z + 1)
  have wAR : 1 / (Z : ℝ) ≤ 2 / (Z + 1 : ℝ) := by
    rw [div_le_div_iff₀ wpZ wpX]
    have : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
    linarith
  have h2z : 2 / (Z + 1 : ℝ) ≤ 2 / z :=
    div_le_div_of_nonneg_left (by norm_num) hz hzZ
  linarith
end
end Erdos1059
end

-- ResidualBounds
section
namespace Erdos1059
open scoped BigOperators Classical
section LocalRhoBridge
theorem wjc {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) :
    Nat.Coprime (∏ p ∈ s, p) (∏ p ∈ t, p) ↔ Disjoint s t := by
  constructor
  · intro hcop
    rw [Finset.disjoint_left]
    intro p hp_s hp_t
    have wY : p.Prime := hs p hp_s
    have wtz : p ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem (fun q => q) hp_s
    have wtB : p ∣ ∏ q ∈ t, q := Finset.dvd_prod_of_mem (fun q => q) hp_t
    have wbL : p ∣ Nat.gcd (∏ q ∈ s, q) (∏ q ∈ t, q) := Nat.dvd_gcd wtz wtB
    rw [hcop.gcd_eq_one] at wbL
    exact wY.not_dvd_one wbL
  · intro hdisj
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, wY, weQ⟩ := Nat.exists_prime_and_dvd hgcd
    have wuy : p ∣ ∏ q ∈ s, q := weQ.trans (Nat.gcd_dvd_left _ _)
    have wuz : p ∣ ∏ q ∈ t, q := weQ.trans (Nat.gcd_dvd_right _ _)
    have wuE : p ∈ s := by
      rw [← PrimeProducts.wcl hs]
      exact (Nat.mem_primeFactors.mpr ⟨wY, wuy, (Finset.prod_pos (fun q hq => (hs q hq).pos)).ne'⟩)
    have wuF : p ∈ t := by
      rw [← PrimeProducts.wcl ht]
      exact (Nat.mem_primeFactors.mpr ⟨wY, wuz, (Finset.prod_pos (fun q hq => (ht q hq).pos)).ne'⟩)
    exact Finset.disjoint_left.mp hdisj wuE wuF
theorem wlc {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (d : ℕ) :
    ¬ Nat.Coprime d (∏ p ∈ s, p) ↔ ∃ p ∈ s, p ∣ d := by
  constructor
  · intro hnot
    rw [Nat.coprime_iff_gcd_eq_one] at hnot
    obtain ⟨p, wY, weQ⟩ := Nat.exists_prime_and_dvd hnot
    have wia : p ∣ d := weQ.trans (Nat.gcd_dvd_left _ _)
    have wib : p ∣ ∏ q ∈ s, q := weQ.trans (Nat.gcd_dvd_right _ _)
    have hp_s : p ∈ s := by
      rw [← PrimeProducts.wcl hs]
      have hpos : 0 < ∏ q ∈ s, q := Finset.prod_pos (fun q hq => (hs q hq).pos)
      exact Nat.mem_primeFactors.mpr ⟨wY, wib, ne_of_gt hpos⟩
    exact ⟨p, hp_s, wia⟩
  · rintro ⟨p, hp_s, wia⟩ hcop
    have wY : p.Prime := hs p hp_s
    have wib : p ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem (fun q => q) hp_s
    have wbL : p ∣ Nat.gcd d (∏ q ∈ s, q) := Nat.dvd_gcd wia wib
    rw [hcop.gcd_eq_one] at wbL
    exact wY.not_dvd_one wbL
lemma wkX {d m D : ℕ} (hm : 0 < m) :
    (d : ℝ) ≤ (D : ℝ) / (m : ℝ) ↔ d * m ≤ D := by
  have weO : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [le_div_iff₀ weO]
  rw [← Nat.cast_mul]
  exact Nat.cast_le
end LocalRhoBridge
section ArithmeticBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
theorem wll (P : Finset ℕ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P) (D : ℕ) (B : ℝ) :
    wZ ΩP i t D B =
      Erdos1059.wdj B (∏ p ∈ P, p).divisors PrimeProducts.rho (D : ℝ) t.wh := by
  dsimp [wZ, Erdos1059.wdj]
  have wcZ : 0 < t.wh := by
    dsimp [wa.wh]
    apply Finset.prod_pos
    intro q hq
    have hqP := t.wN hq
    have := we q hqP
    omega
  let f : Finset ℕ → ℕ := fun U => ∏ q ∈ U, q
  let S := (∏ p ∈ P, p).divisors
  let T := S.filter (fun (d : ℕ) => (d : ℝ) ≤ (D : ℝ) / (t.wh : ℝ) ∧ Nat.Coprime d t.wh)
  have wcS : (wbQ i t D).image f = T := by
    ext d
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨U, hU, rfl⟩
      rw [wdc] at hU
      refine ⟨?_, ?_, ?_⟩
      · change (∏ q ∈ U, q) ∈ (∏ p ∈ P, p).divisors
        rw [PrimeProducts.wjg wb]
        rw [Finset.mem_image]
        exact ⟨U, Finset.mem_powerset.mpr hU.1, rfl⟩
      · rw [wkX wcZ]
        exact hU.2.2
      · have wgR : ∀ p ∈ U, p.Prime := fun p hp => wb p (hU.1 hp)
        have wdz : ∀ p ∈ t.wd, p.Prime := fun p hp => wb p (t.wN hp)
        dsimp [wa.wh]
        rw [wjc wgR wdz]
        exact hU.2.1
    · rintro ⟨hdS, hle, hcop⟩
      change d ∈ (∏ p ∈ P, p).divisors at hdS
      rw [PrimeProducts.wjg wb] at hdS
      rw [Finset.mem_image] at hdS
      obtain ⟨U, wgQ, rfl⟩ := hdS
      rw [Finset.mem_powerset] at wgQ
      refine ⟨U, ?_, rfl⟩
      rw [wdc]
      refine ⟨wgQ, ?_, ?_⟩
      · have wgR : ∀ p ∈ U, p.Prime := fun p hp => wb p (wgQ hp)
        have wdz : ∀ p ∈ t.wd, p.Prime := fun p hp => wb p (t.wN hp)
        dsimp [wa.wh] at hcop
        rwa [wjc wgR wdz] at hcop
      · rwa [wkX wcZ] at hle
  have hinj : Set.InjOn f (wbQ i t D : Set (Finset ℕ)) := by
    apply Set.InjOn.mono _ (PrimeProducts.wxA P wb)
    intro U hU
    rw [Finset.mem_coe, wdc] at hU
    exact Finset.mem_powerset.mpr hU.1
  change (∑ U ∈ wbQ i t D, a B (f U) * ∏ q ∈ U, wm ΩP q) = ∑ d ∈ T, a B d * PrimeProducts.rho d
  rw [← wcS]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro U hU
  rw [wdc] at hU
  have hlocal (q : ℕ) (hq : q ∈ U) :
      wm ΩP q = PrimeProducts.wm q := by
    have hqP : q ∈ P := hU.1 hq
    rw [wkO ΩP hqP]
    exact wy ⟨q, hqP⟩
  have wuM : (∏ q ∈ U, wm ΩP q) =
      PrimeProducts.rho (∏ q ∈ U, q) := by
    rw [PrimeProducts.wff (fun p hp => wb p (hU.1 hp))]
    apply Finset.prod_congr rfl
    exact hlocal
  rw [wuM]
theorem wlk (P : Finset ℕ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P) (D : ℕ)
    (weZ : t.wh ≤ D) (B : ℝ) (hB : 0 < B)
    (hcancel : ∑ d ∈ (∏ p ∈ P, p).divisors, a B d * PrimeProducts.rho d = 0) :
    0 ≤ wZ ΩP i t D B ∧ wZ ΩP i t D B ≤ 1 := by
  rw [wll P wb we ΩP wy i t D B]
  have wcZ : 0 < t.wh := by
    dsimp [wa.wh]
    apply Finset.prod_pos
    intro q hq
    have hqP := t.wN hq
    have := we q hqP
    omega
  have hcutoff : 1 ≤ (D : ℝ) / (t.wh : ℝ) := by
    rw [one_le_div₀ (by positivity)]
    exact Nat.cast_le.mpr weZ
  exact Erdos1059.woe B (∏ p ∈ P, p).divisors PrimeProducts.rho (D : ℝ) t.wh
    (PrimeProducts.wea wb)
    hcutoff hB
    (fun d hd => Nat.pos_of_mem_divisors hd)
    (fun d hd => PrimeProducts.wbP wb we hd)
    PrimeProducts.wfe
    hcancel
end ArithmeticBridge
section OmittedMass
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
theorem wze {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset β) (A : β → Finset α) (f : α → ℝ) (hf : ∀ b ∈ s, ∀ x ∈ A b, 0 ≤ f x) :
    (∑ x ∈ s.biUnion A, f x) ≤ ∑ b ∈ s, ∑ x ∈ A b, f x := by
  classical
  induction' s using Finset.induction_on with b s hbs ih
  · simp
  · rw [Finset.biUnion_insert, Finset.sum_insert hbs]
    have hsub : (A b ∪ s.biUnion A) \ s.biUnion A ⊆ A b := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx
      tauto
    rw [← Finset.sum_sdiff (Finset.subset_union_right (s₁ := A b) (s₂ := s.biUnion A))]
    have h1 : (∑ x ∈ (A b ∪ s.biUnion A) \ s.biUnion A, f x) ≤ ∑ x ∈ A b, f x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x hx _
      exact hf b (Finset.mem_insert_self b s) x hx
    have h2 : (∑ x ∈ s.biUnion A, f x) ≤ ∑ b' ∈ s, ∑ x ∈ A b', f x :=
      ih (fun b' hb' x hx => hf b' (Finset.mem_insert_of_mem hb') x hx)
    linarith
lemma wya {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ B, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have hd : Disjoint A (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hxA hxBA
    simp only [Finset.mem_sdiff] at hxBA
    exact hxBA.2 hxA
  have hu : A ∪ B = A ∪ (B \ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hu, Finset.sum_union hd]
  have hsub : (∑ x ∈ B \ A, f x) ≤ ∑ x ∈ B, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x hx _ => hf x hx)
  linarith
theorem wyX (S : Finset ℕ) (rho : ℕ → ℝ) (B : ℝ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (wp : ∀ d ∈ S, 0 ≤ rho d) :
    (∑ d ∈ S.filter (fun (d : ℕ) => ¬ Nat.Coprime d (∏ p ∈ s, p)), |a B d| * rho d) ≤
      ∑ p ∈ s, ∑ d ∈ S.filter (fun (d : ℕ) => p ∣ d), |a B d| * rho d := by
  have heq : S.filter (fun (d : ℕ) => ¬ Nat.Coprime d (∏ p ∈ s, p)) =
      s.biUnion (fun p => S.filter (fun (d : ℕ) => p ∣ d)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hdS, hnot⟩
      rw [wlc hs d] at hnot
      obtain ⟨p, hp_s, wdv⟩ := hnot
      exact ⟨p, hp_s, hdS, wdv⟩
    · rintro ⟨p, hp_s, hdS, wdv⟩
      refine ⟨hdS, ?_⟩
      rw [wlc hs d]
      exact ⟨p, hp_s, wdv⟩
  rw [heq]
  apply wze
  intro p hp d hd
  rw [Finset.mem_filter] at hd
  exact mul_nonneg (abs_nonneg _) (wp d hd.1)
theorem wxY
    (P : Finset ℕ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P) (D : ℕ)
    (weZ : t.wh ≤ D) (B : ℝ) (hB : 0 < B)
    (hcancel : ∑ d ∈ (∏ p ∈ P, p).divisors, a B d * PrimeProducts.rho d = 0)
    {β : ℝ} (hβ : 0 ≤ β) :
    wZ ΩP i t D B ≤
      Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) *
        wbe B (∏ p ∈ P, p).divisors PrimeProducts.rho β +
      ∑ p ∈ t.wd, ∑ d ∈ (∏ q ∈ P, q).divisors.filter (fun (d : ℕ) => p ∣ d),
        |a B d| * PrimeProducts.rho d := by
  rw [wll P wb we ΩP wy i t D B]
  let S := (∏ p ∈ P, p).divisors
  let rho := PrimeProducts.rho
  let cutoff := (D : ℝ)
  let m := t.wh
  have wcZ : 0 < t.wh := by
    dsimp [wa.wh]
    apply Finset.prod_pos
    intro q hq
    have hqP := t.wN hq
    have := we q hqP
    omega
  have hcutoff : 1 ≤ cutoff / (m : ℝ) := by
    rw [one_le_div₀ (by positivity)]
    exact Nat.cast_le.mpr weZ
  have h1 : 1 ∈ S := PrimeProducts.wea wb
  have wC : ∀ d ∈ S, 1 ≤ d := fun d hd => Nat.pos_of_mem_divisors hd
  have wp : ∀ d ∈ S, 0 ≤ rho d :=
    fun d hd => PrimeProducts.wbP wb we hd
  rw [wof B S rho cutoff m h1 hcutoff hB wC wp hcancel]
  let T := S.filter (fun (d : ℕ) => (d : ℝ) ≤ cutoff / (m : ℝ) ∧ Nat.Coprime d m)
  let A := S.filter (fun (d : ℕ) => cutoff / (m : ℝ) < (d : ℝ))
  let B_set := S.filter (fun (d : ℕ) => ¬ Nat.Coprime d m)
  have hsub : S \ T ⊆ A ∪ B_set := by
    intro d hd
    rw [Finset.mem_sdiff] at hd
    rw [Finset.mem_union]
    have hdS := hd.1
    by_cases hle : (d : ℝ) ≤ cutoff / (m : ℝ)
    · have hcop : ¬ Nat.Coprime d m := by
        intro hc
        have : d ∈ T := by
          rw [Finset.mem_filter]
          exact ⟨hdS, hle, hc⟩
        exact hd.2 this
      right
      rw [Finset.mem_filter]
      exact ⟨hdS, hcop⟩
    · left
      rw [Finset.mem_filter]
      exact ⟨hdS, not_le.mp hle⟩
  have wjJ (d : ℕ) (hd : d ∈ S) : |a B d * rho d| = |a B d| * rho d := by
    rw [abs_mul, abs_of_nonneg (wp d hd)]
  have wbW : (∑ d ∈ S \ T, |a B d * rho d|) ≤
      (∑ d ∈ A, |a B d| * rho d) + ∑ d ∈ B_set, |a B d| * rho d := by
    have wAJ : (∑ d ∈ S \ T, |a B d * rho d|) ≤ ∑ d ∈ A ∪ B_set, |a B d * rho d| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d _ _
      exact abs_nonneg _
    have wpc : (∑ d ∈ A ∪ B_set, |a B d * rho d|) ≤
        (∑ d ∈ A, |a B d * rho d|) + ∑ d ∈ B_set, |a B d * rho d| := by
      apply wya
      intro d _
      exact abs_nonneg _
    have wel : (∑ d ∈ A, |a B d * rho d|) = ∑ d ∈ A, |a B d| * rho d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact wjJ d (Finset.mem_filter.mp hd).1
    have wpp : (∑ d ∈ B_set, |a B d * rho d|) = ∑ d ∈ B_set, |a B d| * rho d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact wjJ d (Finset.mem_filter.mp hd).1
    rw [wel, wpp] at wpc
    linarith
  have wAM : (∑ d ∈ A, |a B d| * rho d) ≤
      Real.rpow (cutoff / (m : ℝ)) (-β) * wbe B S rho β := by
    exact wmv S rho B hcutoff hβ wp
  have wAN : (∑ d ∈ B_set, |a B d| * rho d) ≤
      ∑ p ∈ t.wd, ∑ d ∈ S.filter (fun (d : ℕ) => p ∣ d), |a B d| * rho d := by
    have wvJ : ∀ p ∈ t.wd, p.Prime :=
      fun p hp => wb p (t.wN hp)
    dsimp [m, wa.wh]
    exact wyX S rho B t.wd wvJ wp
  linarith
theorem wxX
    (P : Finset ℕ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (i : ι)
    (t : wa {j : ι // j ≠ i} ℕ P) (D : ℕ)
    (weZ : t.wh ≤ D) (B : ℝ) (hB : 0 < B)
    (hcancel : ∑ d ∈ (∏ p ∈ P, p).divisors, a B d * PrimeProducts.rho d = 0)
    {β : ℝ} (hβ : 0 ≤ β)
    (wez : ∀ p ∈ t.wd,
      (∑ d ∈ (∏ q ∈ P, q).divisors.filter (fun (d : ℕ) => p ∣ d), |a B d| * PrimeProducts.rho d) ≤ 4 / (p : ℝ)) :
    wZ ΩP i t D B ≤
      Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) *
        wbe B (∏ p ∈ P, p).divisors PrimeProducts.rho β +
      4 * ∑ p ∈ t.wd, (1 / (p : ℝ)) := by
  have hbase := wxY P wb we ΩP wy i t D weZ B hB hcancel hβ
  have wBq : (∑ p ∈ t.wd, ∑ d ∈ (∏ q ∈ P, q).divisors.filter (fun (d : ℕ) => p ∣ d),
      |a B d| * PrimeProducts.rho d) ≤ 4 * ∑ p ∈ t.wd, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have h1 := wez p hp
    have h2 : 4 / (p : ℝ) = 4 * (1 / (p : ℝ)) := by ring
    linarith
  linarith
end OmittedMass
section SquaringAndLemma2
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
lemma wmB (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  linarith
lemma wyK {e x y : ℝ} (wBm : 0 ≤ e) (he : e ≤ x + y) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    e ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have h1 : e ^ 2 ≤ (x + y) ^ 2 := by nlinarith
  have h2 := wmB x y
  exact h1.trans h2
lemma wyo (D m : ℕ) (hD : 0 < D) (hm : 0 < m) (_hmD : m ≤ D) (β : ℝ) (_hβ : 0 ≤ β) :
    (Real.rpow ((D : ℝ) / (m : ℝ)) (-β)) ^ 2 ≤
      Real.exp (-2 * β * Real.log (D : ℝ)) * Real.rpow (m : ℝ) (2 * β) := by
  have wjz : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have weO : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have wtq : 0 < (D : ℝ) / (m : ℝ) := div_pos wjz weO
  change (((D : ℝ) / (m : ℝ)) ^ (-β)) ^ 2 ≤ _
  rw [Real.rpow_def_of_pos wtq (-β)]
  rw [Real.log_div (ne_of_gt wjz) (ne_of_gt weO)]
  have h_sq : (Real.exp ((Real.log (D : ℝ) - Real.log (m : ℝ)) * (-β))) ^ 2 =
      Real.exp (2 * ((Real.log (D : ℝ) - Real.log (m : ℝ)) * (-β))) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h_sq]
  have wfI : 2 * ((Real.log (D : ℝ) - Real.log (m : ℝ)) * (-β)) =
      -2 * β * Real.log (D : ℝ) + (Real.log (m : ℝ) * (2 * β)) := by ring
  rw [wfI, Real.exp_add]
  change Real.exp (-2 * β * Real.log (D : ℝ)) * Real.exp (Real.log (m : ℝ) * (2 * β)) ≤
    Real.exp (-2 * β * Real.log (D : ℝ)) * ((m : ℝ) ^ (2 * β))
  rw [← Real.rpow_def_of_pos weO (2 * β)]
noncomputable def wde
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (D : ℕ) (B : ℝ) (i : ι) : ℝ :=
  wE ΩP (wt (ι := {j : ι // j ≠ i}) (P := P) D)
    (wbr ΩP D B i)
theorem wxU
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (D : ℕ) (B : ℝ) (i : ι) :
    wde ΩP D B i =
      ∑ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
        (wbr ΩP D B i t) ^ 2 * wn ΩP t :=
  rfl
theorem wxT
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (D : ℕ) (B : ℝ) (i : ι) (t : wa {j : ι // j ≠ i} ℕ P) :
    (wbr ΩP D B i t) ^ 2 =
      (wZ ΩP i t D B) ^ 2 *
        (wx (ι := {j : ι // j ≠ i}) (P := P) B t) ^ 2 := by
  dsimp [wbr]
  ring
theorem wxV
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (D : ℕ) (B : ℝ) (i : ι) :
    wde ΩP D B i =
      ∑ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
        (wZ ΩP i t D B) ^ 2 *
          ((wx (ι := {j : ι // j ≠ i}) (P := P) B t) ^ 2 * wn ΩP t) := by
  rw [wxU]
  apply Finset.sum_congr rfl
  intro t _
  rw [wxT]
  ring
lemma wAl
    (P : Finset ℕ) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : wa ι ℕ P) :
    0 ≤ wn ΩP s := by
  dsimp [wn]
  apply Finset.prod_nonneg
  intro q _
  have hqP : q.val ∈ P := s.wN q.2
  have wfJ := wy ⟨q.val, hqP⟩
  dsimp at wfJ
  rw [wfJ]
  have weT : 3 ≤ q.val := we q.val hqP
  exact le_of_lt (PrimeProducts.wfT weT)
theorem wxW
    (P : Finset ℕ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (i : ι) (D : ℕ) (hD : 0 < D) (B : ℝ) (hB : 0 < B)
    (hcancel : ∑ d ∈ (∏ p ∈ P, p).divisors, a B d * PrimeProducts.rho d = 0)
    {β : ℝ} (hβ : 0 ≤ β) {z : ℝ} (hz : 0 < z)
    {A C M_abs : ℝ} (wbK : 0 ≤ A) (_hC_nonneg : 0 ≤ C) (wgM : 0 ≤ M_abs)
    (wgU : wbe B (∏ p ∈ P, p).divisors PrimeProducts.rho β ≤ M_abs)
    (wez : ∀ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D, ∀ p ∈ t.wd,
      (∑ d ∈ (∏ q ∈ P, q).divisors.filter (fun (d : ℕ) => p ∣ d), |a B d| * PrimeProducts.rho d) ≤ 4 / (p : ℝ))
    (weD : ∀ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
      (∑ p ∈ t.wd, (1 / (p : ℝ))) ≤ 2 * Real.log (D : ℝ) / z)
    (whA : (∑ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
      (wx (ι := {j // j ≠ i}) (P := P) B t) ^ 2 * wn ΩP t) ≤
        A ^ Fintype.card {j : ι // j ≠ i})
    (why : (∑ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
      Real.rpow (t.wh : ℝ) (2 * β) *
        ((wx (ι := {j // j ≠ i}) (P := P) B t) ^ 2 * wn ΩP t)) ≤
        A ^ Fintype.card {j : ι // j ≠ i} * Real.exp ((Fintype.card {j : ι // j ≠ i} : ℝ) * (2 * C) * β)) :
    wde ΩP D B i ≤
      (2 * M_abs ^ 2 + 128) * (A ^ Fintype.card {j : ι // j ≠ i}) *
        (Real.exp (-2 * β * Real.log (D : ℝ) + (Fintype.card {j : ι // j ≠ i} : ℝ) * (2 * C) * β) +
          (Real.log (D : ℝ) / z) ^ 2) := by
  rw [wxV]
  let R := wt (ι := {j : ι // j ≠ i}) (P := P) D
  let j_card := Fintype.card {j : ι // j ≠ i}
  let w : wa {j : ι // j ≠ i} ℕ P → ℝ :=
    fun t => (wx (ι := {j // j ≠ i}) (P := P) B t) ^ 2 * wn ΩP t
  have wvQ (t : wa {j : ι // j ≠ i} ℕ P) : 0 ≤ w t :=
    mul_nonneg (sq_nonneg _) (wAl P we ΩP wy t)
  have wrP : ∀ t ∈ R,
      (wZ ΩP i t D B) ^ 2 ≤
        2 * M_abs ^ 2 * (Real.exp (-2 * β * Real.log (D : ℝ)) * Real.rpow (t.wh : ℝ) (2 * β)) +
        128 * (Real.log (D : ℝ) / z) ^ 2 := by
    intro t ht
    have wfb : t.wh ≤ D := wck.mp ht
    have wcZ : 0 < t.wh := by
      dsimp [wa.wh]
      apply Finset.prod_pos
      intro q hq
      have hqP := t.wN hq
      have := we q hqP
      omega
    have wfH := wlk P wb we ΩP wy i t D wfb B hB hcancel
    have wrf := wxX P wb we ΩP wy i t D wfb B hB hcancel hβ (wez t ht)
    have wrg : 4 * (∑ p ∈ t.wd, (1 / (p : ℝ))) ≤ 8 * Real.log (D : ℝ) / z := by
      have h1 := weD t ht
      have h2 : 4 * (∑ p ∈ t.wd, (1 / (p : ℝ))) ≤ 4 * (2 * Real.log (D : ℝ) / z) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h3 : 4 * (2 * Real.log (D : ℝ) / z) = 8 * Real.log (D : ℝ) / z := by ring
      linarith
    have wjY : 0 ≤ Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg t.wh)) (-β)
    have wsx : Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) *
        wbe B (∏ p ∈ P, p).divisors PrimeProducts.rho β ≤
        Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) * M_abs :=
      mul_le_mul_of_nonneg_left wgU wjY
    have wtH : wZ ΩP i t D B ≤
        Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) * M_abs + 8 * Real.log (D : ℝ) / z := by
      linarith [wrf, wsx, wrg]
    have wvV : 0 ≤ Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) * M_abs :=
      mul_nonneg wjY wgM
    have wdV : 0 ≤ 8 * Real.log (D : ℝ) / z := by
      have wpy : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      have whV : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg wpy
      exact div_nonneg (mul_nonneg (by norm_num) whV) (le_of_lt hz)
    have h_sq := wyK wfH.1 wtH wvV wdV
    have wsv : (Real.rpow ((D : ℝ) / (t.wh : ℝ)) (-β) * M_abs) ^ 2 ≤
        M_abs ^ 2 * (Real.exp (-2 * β * Real.log (D : ℝ)) * Real.rpow (t.wh : ℝ) (2 * β)) := by
      rw [mul_pow]
      have wbq := wyo D t.wh hD wcZ wfb β hβ
      nlinarith [sq_nonneg M_abs]
    have wsh : (8 * Real.log (D : ℝ) / z) ^ 2 = 64 * (Real.log (D : ℝ) / z) ^ 2 := by
      have : 8 * Real.log (D : ℝ) / z = 8 * (Real.log (D : ℝ) / z) := by ring
      rw [this, mul_pow]
      norm_num
    linarith [h_sq, wsv, wsh]
  have wdr (t : wa {j : ι // j ≠ i} ℕ P) (ht : t ∈ R) :
      (wZ ΩP i t D B) ^ 2 * w t ≤
        (2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ)) * (Real.rpow (t.wh : ℝ) (2 * β) * w t)) +
        (128 * (Real.log (D : ℝ) / z) ^ 2 * w t) := by
    have h1 := wrP t ht
    have hw := wvQ t
    nlinarith
  have wbW : (∑ t ∈ R, (wZ ΩP i t D B) ^ 2 * w t) ≤
      ∑ t ∈ R, ((2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ)) * (Real.rpow (t.wh : ℝ) (2 * β) * w t)) +
        (128 * (Real.log (D : ℝ) / z) ^ 2 * w t)) :=
    Finset.sum_le_sum wdr
  rw [Finset.sum_add_distrib] at wbW
  rw [← Finset.mul_sum, ← Finset.mul_sum] at wbW
  have wqX : Real.exp (-2 * β * Real.log (D : ℝ)) * Real.exp ((j_card : ℝ) * (2 * C) * β) =
      Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) := by
    rw [← Real.exp_add]
  have wrM : 2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ)) * (∑ t ∈ R, Real.rpow (t.wh : ℝ) (2 * β) * w t) ≤
      2 * M_abs ^ 2 * (A ^ j_card) * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) := by
    have whn : 0 ≤ 2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ)) := by positivity
    calc 2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ)) * (∑ t ∈ R, Real.rpow (t.wh : ℝ) (2 * β) * w t)
      _ ≤ 2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ)) * (A ^ j_card * Real.exp ((j_card : ℝ) * (2 * C) * β)) :=
          mul_le_mul_of_nonneg_left why whn
      _ = (2 * M_abs ^ 2 * A ^ j_card) * (Real.exp (-2 * β * Real.log (D : ℝ)) * Real.exp ((j_card : ℝ) * (2 * C) * β)) := by ring
      _ = 2 * M_abs ^ 2 * (A ^ j_card) * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) := by
          rw [wqX]
  have wrN : 128 * (Real.log (D : ℝ) / z) ^ 2 * (∑ t ∈ R, w t) ≤
      128 * (A ^ j_card) * (Real.log (D : ℝ) / z) ^ 2 := by
    have whn : 0 ≤ 128 * (Real.log (D : ℝ) / z) ^ 2 := by positivity
    calc 128 * (Real.log (D : ℝ) / z) ^ 2 * (∑ t ∈ R, w t)
      _ ≤ 128 * (Real.log (D : ℝ) / z) ^ 2 * (A ^ j_card) :=
          mul_le_mul_of_nonneg_left whA whn
      _ = 128 * (A ^ j_card) * (Real.log (D : ℝ) / z) ^ 2 := by ring
  have wcC : (∑ t ∈ R, (wZ ΩP i t D B) ^ 2 * w t) ≤
      (2 * M_abs ^ 2 + 128) * (A ^ j_card) *
        (Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
          (Real.log (D : ℝ) / z) ^ 2) := by
    calc (∑ t ∈ R, (wZ ΩP i t D B) ^ 2 * w t)
      _ ≤ 2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ)) * (∑ t ∈ R, Real.rpow (t.wh : ℝ) (2 * β) * w t) +
          128 * (Real.log (D : ℝ) / z) ^ 2 * (∑ t ∈ R, w t) := wbW
      _ ≤ 2 * M_abs ^ 2 * (A ^ j_card) * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
          128 * (A ^ j_card) * (Real.log (D : ℝ) / z) ^ 2 := add_le_add wrM wrN
      _ = (2 * M_abs ^ 2 * (A ^ j_card)) * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
          (128 * (A ^ j_card)) * (Real.log (D : ℝ) / z) ^ 2 := by ring
      _ ≤ (2 * M_abs ^ 2 + 128) * (A ^ j_card) *
            (Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
              (Real.log (D : ℝ) / z) ^ 2) := by
        have wqZ : 0 ≤ Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) :=
          le_of_lt (Real.exp_pos _)
        have wsj : 0 ≤ (Real.log (D : ℝ) / z) ^ 2 := sq_nonneg _
        have wem : 0 ≤ A ^ j_card := pow_nonneg wbK j_card
        have wdQ : 2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
            128 * (Real.log (D : ℝ) / z) ^ 2 ≤
          (2 * M_abs ^ 2 + 128) *
            (Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
              (Real.log (D : ℝ) / z) ^ 2) := by
          have wrb : (2 * M_abs ^ 2 + 128) *
              (Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
                (Real.log (D : ℝ) / z) ^ 2) =
            (2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
              128 * (Real.log (D : ℝ) / z) ^ 2) +
            (2 * M_abs ^ 2 * (Real.log (D : ℝ) / z) ^ 2 +
              128 * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β)) := by ring
          rw [wrb]
          have h1 : 0 ≤ 2 * M_abs ^ 2 * (Real.log (D : ℝ) / z) ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M_abs)) wsj
          have h2 : 0 ≤ 128 * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) :=
            mul_nonneg (by norm_num) wqZ
          linarith
        calc (2 * M_abs ^ 2 * (A ^ j_card)) * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
            (128 * (A ^ j_card)) * (Real.log (D : ℝ) / z) ^ 2
          _ = (A ^ j_card) * (2 * M_abs ^ 2 * Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
                128 * (Real.log (D : ℝ) / z) ^ 2) := by ring
          _ ≤ (A ^ j_card) * ((2 * M_abs ^ 2 + 128) *
                (Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
                  (Real.log (D : ℝ) / z) ^ 2)) :=
              mul_le_mul_of_nonneg_left wdQ wem
          _ = (2 * M_abs ^ 2 + 128) * (A ^ j_card) *
                (Real.exp (-2 * β * Real.log (D : ℝ) + (j_card : ℝ) * (2 * C) * β) +
                  (Real.log (D : ℝ) / z) ^ 2) := by ring
  exact wcC
end SquaringAndLemma2
end Erdos1059
end

-- TiltedTupleMass
section
namespace Erdos1059
open scoped BigOperators Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
theorem wlY (s : wa ι ℕ P) (hP : ∀ p ∈ P, p.Prime)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val) :
    wn ΩP s = ∏ j : ι, PrimeProducts.rho (s.wo j) := by
  dsimp [wn]
  have whj : (∏ q ∈ s.wd.attach,
      rho (ΩP ⟨q.val, s.wN q.2⟩) ℝ) =
      ∏ q ∈ s.wd.attach, PrimeProducts.wm q.val := by
    apply Finset.prod_congr rfl
    intro q _
    exact wy ⟨q.val, s.wN q.2⟩
  rw [whj]
  have wgW : (∏ q ∈ s.wd.attach, PrimeProducts.wm q.val) =
      ∏ q ∈ s.wd, PrimeProducts.wm q := Finset.prod_attach s.wd PrimeProducts.wm
  rw [wgW]
  have wbM : ∀ p ∈ s.wd, p.Prime := fun p hp => hP p (s.wN hp)
  rw [← PrimeProducts.wff wbM]
  change PrimeProducts.rho s.wh = _
  exact PrimeProducts.wln s hP
theorem wlQ (B : ℝ) (s : wa ι ℕ P)
    (hP : ∀ p ∈ P, p.Prime)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val) :
    (wx B s) ^ 2 * wn ΩP s =
      ws B PrimeProducts.rho (wB s hP) := by
  rw [wlY s hP ΩP wy]
  dsimp [wx, ws]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
lemma wzF (B : ℝ) (s : wa ι ℕ P)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (γ : ℝ) (c : wa ι ℕ P → ℝ)
    (hc : |c s| ≤ |wx B s|) :
    (s.wh : ℝ) ^ γ * ((c s) ^ 2 * wn ΩP s) ≤
      ws B PrimeProducts.rho (wB s wb) *
        (wbb (wB s wb) : ℝ) ^ γ := by
  have wbg : 0 ≤ wn ΩP s := by
    rw [wlY s wb ΩP wy]
    apply Finset.prod_nonneg
    intro j _
    apply PrimeProducts.wix
    intro q hq
    have wbM : ∀ p ∈ s.supp j, p.Prime := fun p hp => wb p (s.subset_aux j hp)
    dsimp [wa.wo] at hq
    rw [PrimeProducts.wcl wbM] at hq
    exact we q (s.subset_aux j hq)
  have wgZ : (c s) ^ 2 ≤ (wx B s) ^ 2 := by
    rw [← sq_abs (c s), ← sq_abs (wx B s)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hc)
  have wsM : (c s) ^ 2 * wn ΩP s ≤
      ws B PrimeProducts.rho (wB s wb) := by
    have := mul_le_mul_of_nonneg_right wgZ wbg
    rwa [wlQ B s wb ΩP wy] at this
  have wdT : 0 ≤ (s.wh : ℝ) := Nat.cast_nonneg _
  have wvm : 0 ≤ (s.wh : ℝ) ^ γ := Real.rpow_nonneg wdT γ
  have weC := mul_le_mul_of_nonneg_left wsM wvm
  rw [wma s wb]
  linarith
theorem wzp
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (γ : ℝ)
    (T : Finset (wa ι ℕ P))
    (c : wa ι ℕ P → ℝ)
    (hc : ∀ s ∈ T, |c s| ≤ |wx B s|) :
    (∑ s ∈ T, (s.wh : ℝ) ^ γ * ((c s) ^ 2 * wn ΩP s)) ≤
      (wL B (∏ q ∈ P, q).divisors PrimeProducts.rho γ) ^ Fintype.card ι := by
  have whw (s : wa ι ℕ P) (hs : s ∈ T) :
      (s.wh : ℝ) ^ γ * ((c s) ^ 2 * wn ΩP s) ≤
        ws B PrimeProducts.rho (wB s wb) *
          (wbb (wB s wb) : ℝ) ^ γ :=
    wzF B s wb we ΩP wy γ c (hc s hs)
  have wcT : (∑ s ∈ T, (s.wh : ℝ) ^ γ * ((c s) ^ 2 * wn ΩP s)) ≤
      ∑ s ∈ T, ws B PrimeProducts.rho (wB s wb) *
        (wbb (wB s wb) : ℝ) ^ γ :=
    Finset.sum_le_sum whw
  have wbU : ∀ s ∈ T, ∀ t ∈ T, wB s wb = wB t wb → s = t :=
    fun s _ t _ heq => wgf wb heq
  have wcS : (∑ s ∈ T, ws B PrimeProducts.rho (wB s wb) *
        (wbb (wB s wb) : ℝ) ^ γ) =
      ∑ r ∈ T.image (wB · wb),
        ws B PrimeProducts.rho r * (wbb r : ℝ) ^ γ :=
    (Finset.sum_image (f := fun r => ws B PrimeProducts.rho r * (wbb r : ℝ) ^ γ) wbU).symm
  rw [wcS] at wcT
  have wbh : (T.image (wB · wb) : Finset (wF (∏ q ∈ P, q).divisors ι)) ⊆
      Finset.univ := Finset.subset_univ _
  have wbg (d : ℕ) (hd : d ∈ (∏ q ∈ P, q).divisors) : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we hd
  have wsy (r : wF (∏ q ∈ P, q).divisors ι) :
      0 ≤ ws B PrimeProducts.rho r * (wbb r : ℝ) ^ γ := by
    have h1 := wdf B PrimeProducts.rho wbg r
    have h2 : 0 ≤ (wbb r : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg _) γ
    exact mul_nonneg h1 h2
  have weG := Finset.sum_le_sum_of_subset_of_nonneg wbh (fun r _ _ => wsy r)
  have wcC := wiF B (∏ q ∈ P, q).divisors PrimeProducts.rho (ι := ι) γ
  exact wcT.trans (weG.trans (le_of_eq wcC))
theorem wzo
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hA : 1 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho)
    (hbound : wL B (∏ q ∈ P, q).divisors PrimeProducts.rho (2 * β) ≤
      wj B (∏ q ∈ P, q).divisors PrimeProducts.rho + C * (2 * β))
    (T : Finset (wa ι ℕ P))
    (c : wa ι ℕ P → ℝ)
    (hc : ∀ s ∈ T, |c s| ≤ |wx B s|) :
    (∑ s ∈ T, (s.wh : ℝ) ^ (2 * β) * ((c s) ^ 2 * wn ΩP s)) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι *
        Real.exp ((Fintype.card ι : ℝ) * (2 * C) * β) := by
  have wcA := wzp
    B wb we ΩP wy (2 * β) T c hc
  have wsD : 0 ≤ 2 * β := by linarith
  have wbg (d : ℕ) (hd : d ∈ (∏ q ∈ P, q).divisors) : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we hd
  have wjZ := wlq B (∏ q ∈ P, q).divisors PrimeProducts.rho
    (ι := ι) hA hC wsD wbg hbound
  have wqY : (Fintype.card ι : ℝ) * C * (2 * β) = (Fintype.card ι : ℝ) * (2 * C) * β := by ring
  rw [wqY] at wjZ
  exact wcA.trans wjZ
theorem wzn
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hA : 1 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho)
    (hbound : wL B (∏ q ∈ P, q).divisors PrimeProducts.rho (2 * β) ≤
      wj B (∏ q ∈ P, q).divisors PrimeProducts.rho + C * (2 * β))
    (T : Finset (wa ι ℕ P)) :
    (∑ s ∈ T, (s.wh : ℝ) ^ (2 * β) * ((wx B s) ^ 2 * wn ΩP s)) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι *
        Real.exp ((Fintype.card ι : ℝ) * (2 * C) * β) :=
  wzo B wb we ΩP wy hC hβ hA hbound T
    (wx B) (fun _ _ => le_refl _)
theorem wzW
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hA : 1 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho)
    (hbound : wL B (∏ q ∈ P, q).divisors PrimeProducts.rho (2 * β) ≤
      wj B (∏ q ∈ P, q).divisors PrimeProducts.rho + C * (2 * β))
    (D : ℕ) :
    (∑ s ∈ wt (ι := ι) (P := P) D,
      (s.wh : ℝ) ^ (2 * β) * ((wx B s) ^ 2 * wn ΩP s)) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι *
        Real.exp ((Fintype.card ι : ℝ) * (2 * C) * β) :=
  wzn B wb we ΩP wy hC hβ hA hbound
    (wt D)
theorem wyc
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hA : 1 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho)
    (hbound : wL B (∏ q ∈ P, q).divisors PrimeProducts.rho (2 * β) ≤
      wj B (∏ q ∈ P, q).divisors PrimeProducts.rho + C * (2 * β))
    (D : ℕ) (i : ι) :
    (∑ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
      Real.rpow (t.wh : ℝ) (2 * β) *
        ((wx (ι := {j // j ≠ i}) (P := P) B t) ^ 2 * wn ΩP t)) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card {j : ι // j ≠ i} *
        Real.exp ((Fintype.card {j : ι // j ≠ i} : ℝ) * (2 * C) * β) :=
  wzW (ι := {j : ι // j ≠ i})
    B wb we ΩP wy hC hβ hA hbound D
theorem wyd
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hA : 1 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho)
    (hbound : wL B (∏ q ∈ P, q).divisors PrimeProducts.rho (2 * β) ≤
      wj B (∏ q ∈ P, q).divisors PrimeProducts.rho + (2 * C) * β)
    (D : ℕ) (i : ι) :
    (∑ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
      Real.rpow (t.wh : ℝ) (2 * β) *
        ((wx (ι := {j // j ≠ i}) (P := P) B t) ^ 2 * wn ΩP t)) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card {j : ι // j ≠ i} *
        Real.exp ((Fintype.card {j : ι // j ≠ i} : ℝ) * (2 * C) * β) := by
  have hbound' : wL B (∏ q ∈ P, q).divisors PrimeProducts.rho (2 * β) ≤
      wj B (∏ q ∈ P, q).divisors PrimeProducts.rho + C * (2 * β) := by
    have : (2 * C) * β = C * (2 * β) := by ring
    rwa [this] at hbound
  exact wyc B wb we ΩP wy hC hβ hA hbound' D i
theorem wzs
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (T : Finset (wa ι ℕ P)) :
    (∑ s ∈ T, (wx B s) ^ 2 * wn ΩP s) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι := by
  have whw (s : wa ι ℕ P) (_ : s ∈ T) :
      (wx B s) ^ 2 * wn ΩP s =
        ws B PrimeProducts.rho (wB s wb) :=
    wlQ B s wb ΩP wy
  have wcT : (∑ s ∈ T, (wx B s) ^ 2 * wn ΩP s) =
      ∑ s ∈ T, ws B PrimeProducts.rho (wB s wb) :=
    Finset.sum_congr rfl whw
  rw [wcT]
  have wbU : ∀ s ∈ T, ∀ t ∈ T, wB s wb = wB t wb → s = t :=
    fun s _ t _ heq => wgf wb heq
  have wcS : (∑ s ∈ T, ws B PrimeProducts.rho (wB s wb)) =
      ∑ r ∈ T.image (wB · wb), ws B PrimeProducts.rho r :=
    (Finset.sum_image (f := fun r => ws B PrimeProducts.rho r) wbU).symm
  rw [wcS]
  have wbh : (T.image (wB · wb) : Finset (wF (∏ q ∈ P, q).divisors ι)) ⊆
      Finset.univ := Finset.subset_univ _
  have wbg (d : ℕ) (hd : d ∈ (∏ q ∈ P, q).divisors) : 0 ≤ PrimeProducts.rho d :=
    PrimeProducts.wbP wb we hd
  have weG := Finset.sum_le_sum_of_subset_of_nonneg wbh (fun r _ _ =>
    wdf B PrimeProducts.rho wbg r)
  have wcC := wiE (ι := ι) B (∏ q ∈ P, q).divisors PrimeProducts.rho
  exact weG.trans (le_of_eq wcC)
theorem wye
    (B : ℝ) (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 3 ≤ p)
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)]
    (wy : ∀ q : Subtype (· ∈ P), Erdos1059.rho (ΩP q) ℝ = PrimeProducts.wm q.val)
    (D : ℕ) (i : ι) :
    (∑ t ∈ wt (ι := {j : ι // j ≠ i}) (P := P) D,
      (wx (ι := {j // j ≠ i}) (P := P) B t) ^ 2 * wn ΩP t) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card {j : ι // j ≠ i} :=
  wzs (ι := {j : ι // j ≠ i})
    B wb we ΩP wy (wt D)
end Erdos1059
end

-- ResidualMoment
section
open scoped BigOperators Classical
open Erdos1059
open Erdos1059.Parameters
open Filter Topology
namespace Erdos1059.ResidualMoment
noncomputable def P {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : Finset ℕ :=
  OmittedPrimes.wbC (Parameters.z X) (Parameters.y X) (AuxiliaryPrimes.Delta h)
noncomputable def N {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : ℕ :=
  ∏ q ∈ P X h, q
noncomputable def B {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : ℝ :=
  Erdos1059.Brho (P X h)
noncomputable def A {k : ℕ} (X : ℝ) (h : Fin k → ℕ) : ℝ :=
  wj (B X h) (N X h).divisors PrimeProducts.rho
noncomputable def Dn (X : ℝ) : ℕ :=
  ⌊Parameters.D X⌋₊
theorem wW {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {q : ℕ} (hq : q ∈ P X h) : q.Prime := by
  have hy0 : 0 ≤ Parameters.y X := (Real.exp_pos _).le
  rw [P, OmittedPrimes.wbN hy0] at hq
  exact hq.1
theorem wdZ {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {q : ℕ} (hq : q ∈ P X h) :
    ¬(q ∣ AuxiliaryPrimes.Delta h) := by
  have hy0 : 0 ≤ Parameters.y X := (Real.exp_pos _).le
  rw [P, OmittedPrimes.wbN hy0] at hq
  exact hq.2.2.2
instance wwn {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (q : Subtype (· ∈ P X h)) :
    NeZero q.val :=
  ⟨(wW X h q.2).ne_zero⟩
def root {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (q : Subtype (· ∈ P X h)) (i : Fin k) : (ZMod q.val)ˣ :=
  AuxiliaryPrimes.weg h q.val (wW X h q.2) (wdZ X h q.2) i
theorem wfg {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (q : Subtype (· ∈ P X h)) :
    Function.Injective (root X h q) :=
  AuxiliaryPrimes.wmd h q.val (wW X h q.2) (wdZ X h q.2)
noncomputable def Ri {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (x : (q : Subtype (· ∈ P X h)) → (ZMod q.val)ˣ) : ℝ :=
  wfd (fun q => (ZMod q.val)ˣ) (root X h) (Dn X) (B X h) i x
noncomputable def wde {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k) : ℝ :=
  wE (fun q => (ZMod q.val)ˣ)
    (wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X))
    (wbr (fun q => (ZMod q.val)ˣ) (Dn X) (B X h) i)
theorem wmG {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hcard : ∀ q : Subtype (· ∈ P X h), 1 < Fintype.card (ZMod q.val)ˣ)
    (wdq : ∀ (S : Finset ℕ) (hS : S ∈ (wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X)).image wa.wd),
      wu (I := {j : Fin k // j ≠ i}) (fun q : Subtype (· ∈ S) =>
        rho (ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P X h)).val)ˣ ℝ) ≤ 2) :
    Local.wc (fun x : (q : Subtype (· ∈ P X h)) → (ZMod q.val)ˣ =>
      (Ri X h i x) ^ 2) ≤
      2 * wde X h i := by
  let ΩP := fun (q : Subtype (· ∈ P X h)) => (ZMod q.val)ˣ
  let ι' := {j : Fin k // j ≠ i}
  let root' : (q : Subtype (· ∈ P X h)) → ι' → ΩP q :=
    fun q j => root X h q j.val
  have hroot' : ∀ q, Function.Injective (root' q) := by
    intro q j₁ j₂ heq
    exact Subtype.ext (wfg X h q heq)
  have hnonempty : ∀ q, Nonempty (ΩP q) := by
    intro q
    exact Fintype.card_pos_iff.mp (by linarith [hcard q])
  let T := wt (ι := ι') (P := P X h) (Dn X)
  let c := wbr ΩP (Dn X) (B X h) i
  have wfK := wjw ΩP root' hroot' hcard hnonempty T c 2 wdq
  exact wfK.2
lemma wiV (k : ℕ) (i : Fin k) :
    Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
  classical
  have : Fintype.card {j : Fin k // j ≠ i} = (Finset.univ.filter (· ≠ i)).card := by
    rw [Fintype.card_subtype]
  rw [this]
  have : (Finset.univ.filter (· ≠ i) : Finset (Fin k)) = Finset.univ.erase i := by
    ext x; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
lemma wxI
    {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (wJ : ∀ p ∈ P X h, p.Prime)
    (wbF : ∀ p ∈ P X h, 5 ≤ p)
    (wcP : ∀ p ∈ P X h, Parameters.z X < (p : ℝ))
    (wcG : 0 < Parameters.z X)
    (wgH : 1 ≤ Dn X)
    (hrow : Real.exp (2 * (k : ℝ) * Real.log (Dn X : ℝ) / Parameters.z X) ≤ 2)
    (S : Finset ℕ)
    (hS : S ∈ (wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X)).image wa.wd) :
    wu (I := {j : Fin k // j ≠ i}) (fun q : Subtype (· ∈ S) =>
      rho (ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P X h)).val)ˣ ℝ) ≤ 2 := by
  have wbT : S ⊆ P X h := wR hS
  have wfM : ∀ q ∈ S, q.Prime := fun q hq => wJ q (wbT hq)
  have wcY : ∀ q ∈ S, 5 ≤ q := fun q hq => wbF q (wbT hq)
  have wig : ∀ q ∈ S, Parameters.z X < (q : ℝ) := fun q hq => wcP q (wbT hq)
  have wep : ∀ a ∈ S, 4 ≤ (a : ℝ) := fun a ha => by
    have : 5 ≤ a := wcY a ha
    exact_mod_cast (by omega : 4 ≤ a)
  have weq : ∀ a ∈ S, 1 ≤ Real.log (a : ℝ) := by
    intro a ha
    have wds : (3 : ℝ) ≤ (a : ℝ) := by
      have : 5 ≤ a := wcY a ha
      exact_mod_cast (by omega : 3 ≤ a)
    have hexp : Real.exp 1 ≤ (a : ℝ) := Real.exp_one_lt_three.le.trans wds
    exact CutoffBounds.wfU hexp
  have wer : ∀ a ∈ S, Parameters.z X ≤ (a : ℝ) := fun a ha =>
    (wig a ha).le
  obtain ⟨s, wdx, wdy⟩ := Finset.mem_image.mp hS
  have weY : (∏ a ∈ S, (a : ℝ)) ≤ (Dn X : ℝ) := by
    rw [wck] at wdx
    have weR : ∏ a ∈ S, a = s.wh := by
      rw [← wdy]
      rfl
    rw [← Nat.cast_prod, weR]
    exact_mod_cast wdx
  have wbS : (1 : ℝ) ≤ (Dn X : ℝ) := by exact_mod_cast wgH
  have whT : 0 ≤ Real.log (Dn X : ℝ) := Real.log_nonneg wbS
  have whq := CutoffBounds.wge S (fun a => (a : ℝ))
    (Parameters.z X) (Dn X : ℝ) wcG wbS wer wep weq weY
  have whs (q : Subtype (· ∈ S)) :
      rho (ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P X h)).val)ˣ ℝ =
        PrimeProducts.wm q.val := by
    have : NeZero q.val := ⟨(wfM q.val q.2).ne_zero⟩
    rw [wgb (wfM q.val q.2)]
    rfl
  have whb : (fun q : Subtype (· ∈ S) =>
      rho (ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P X h)).val)ˣ ℝ) =
      (fun q : Subtype (· ∈ S) => PrimeProducts.wm q.val) := by
    ext q
    exact whs q
  rw [whb]
  dsimp [wu]
  let j := Fintype.card {j : Fin k // j ≠ i}
  have wua : j ≤ k := by
    dsimp [j]
    rw [wiV]
    exact Nat.sub_le k 1
  have wdb : ∀ a ∈ S, 0 ≤ PrimeProducts.wm a := by
    intro a ha
    have : 3 ≤ a := by have := wcY a ha; omega
    exact PrimeProducts.wir this
  have wdD : ∀ a ∈ S, PrimeProducts.wm a ≤ 1 := by
    intro a ha
    have : 3 ≤ a := by have := wcY a ha; omega
    have h1 : 0 < (a : ℝ) - 2 := by
      have : (2 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 2 < a)
      linarith
    have h2 : 1 ≤ (a : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    dsimp [PrimeProducts.wm]
    rw [div_le_iff₀ h1]
    linarith
  have wbW : (∑ a ∈ S, PrimeProducts.wm a) ≤ 2 * Real.log (Dn X : ℝ) / Parameters.z X := by
    dsimp [PrimeProducts.wm]
    exact whq
  have wjV := CutoffBounds.wje S PrimeProducts.wm j k
    wua wdb wdD (Parameters.z X) (Dn X : ℝ) wcG whT wbW
  have wgX : (∏ q : Subtype (· ∈ S), (1 + ((j : ℝ) - 1) * PrimeProducts.wm q.val)) =
      ∏ a ∈ S, (1 + ((j : ℝ) - 1) * PrimeProducts.wm a) :=
    Finset.prod_attach S (fun a => 1 + ((j : ℝ) - 1) * PrimeProducts.wm a)
  exact (le_of_eq wgX).trans (wjV.trans hrow)
lemma woA {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ Real.exp (-u / 2) := by
  apply Real.exp_le_exp.mpr
  linarith
lemma wwE {Dn D z : ℝ} (hDn1 : 1 ≤ Dn) (hDnD : Dn ≤ D) (hz : 0 < z) :
    (Real.log Dn / z) ^ 2 ≤ (Real.log D / z) ^ 2 := by
  have wbS : 0 < Dn := zero_lt_one.trans_le hDn1
  have whT : 0 ≤ Real.log Dn := Real.log_nonneg hDn1
  have wch : Real.log Dn ≤ Real.log D := Real.log_le_log wbS hDnD
  have wBl : 0 ≤ Real.log Dn / z := div_nonneg whT (le_of_lt hz)
  have whJ : Real.log Dn / z ≤ Real.log D / z := div_le_div_of_nonneg_right wch (le_of_lt hz)
  nlinarith
lemma woB {Dn : ℕ} (hDn : 0 < Dn) (β C k : ℝ) :
    Real.exp (-2 * β * Real.log (Dn : ℝ) + 2 * C * k * β) =
      (Dn : ℝ) ^ (-2 * β) * Real.exp (2 * C * k * β) := by
  have wbS : 0 < (Dn : ℝ) := Nat.cast_pos.mpr hDn
  rw [Real.exp_add]
  congr 1
  rw [Real.rpow_def_of_pos wbS]
  congr 1
  ring
lemma wgx {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∀ᶠ X in atTop, ∀ k ≤ K X, (k : ℝ) ≤ Real.log X := by
  have h := hK.bound zero_lt_one
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX hX1 k hk
  have wgK : (K X : ℝ) ≤ Real.log X := by
    have h1 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have h2 : 0 ≤ (K X : ℝ) := Nat.cast_nonneg (K X)
    rw [Real.norm_eq_abs, abs_of_nonneg h2, Real.norm_eq_abs, abs_of_nonneg h1, one_mul] at hX
    exact hX
  have wcE : (k : ℝ) ≤ (K X : ℝ) := Nat.cast_le.mpr hk
  exact wcE.trans wgK
theorem wot [Fact H2]
    {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∃ C > 0, ∀ᶠ X in atTop, ∀ (k : ℕ) (_hk : k ≤ K X)
      (h : Fin k → ℕ) (_h_pos : ∀ j, 1 ≤ h j) (_h_inj : Function.Injective h) (_h_le : ∀ j, (h j : ℝ) ≤ X)
      (i : Fin k),
      Local.wc (fun x : (q : Subtype (· ∈ P X h)) → (ZMod q.val)ˣ =>
        (Ri X h i x) ^ 2) ≤
        C * (A X h) ^ k * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := by
  obtain ⟨C_coeff, wfA, wex⟩ := CoefficientParameters.wjp
  let C_abs := 2 * (2 * C_coeff ^ 2 + 128)
  have wpv : 0 < C_abs := by
    dsimp [C_abs]
    positivity
  refine ⟨C_abs, wpv, ?_⟩
  have wht := SieveConstruction.wfs
  have weA := wgx hK
  have wdq := ScaleMargins.wgw hK 1 zero_lt_one
  have wrB := ScaleMargins.woi hK C_coeff wfA.le
  have wet := ScaleMargins.wek
  have wqd := ScaleMargins.wjk
  have wsH : ∀ᶠ X in atTop, 0 ≤ u X := wlK.eventually_ge_atTop 0
  have weI := Parameters.wft
  have wcR := Parameters.wfr
  have whB : ∀ᶠ X in atTop, 1 < Parameters.z X := Parameters.wcK.eventually_gt_atTop 1
  filter_upwards [wex, wht, weA, wdq, wrB, wet, wqd,
    wsH, weI, wcR, whB]
    with X hcoeff hsieve hklog hrow hmargin wdo wgI hunonneg hzpos hbetapos hzgt1
  intro k hk h wU wbU h_le i
  have wkn : 0 < k := Fin.pos i
  have wca : (k : ℝ) ≤ Real.log X := hklog k hk
  have wJ : ∀ p ∈ P X h, p.Prime := fun p hp => wW X h hp
  have wbF : ∀ p ∈ P X h, 5 ≤ p := (hsieve k h wU wbU h_le wca).1
  have wT : ∀ p ∈ P X h, 3 ≤ p := fun p hp => by have := wbF p hp; omega
  have wjF : ∀ p ∈ P X h, 4 ≤ p := fun p hp => by have := wbF p hp; omega
  have wA : 0 < B X h := (hsieve k h wU wbU h_le wca).2.2.1
  have hBz : 1 ≤ B X h * Real.log (z X) := (hsieve k h wU wbU h_le wca).2.2.2
  have wcy : 1 ≤ A X h := CoefficientParameters.wiB wJ wT (B X h)
  have wbK : 0 ≤ A X h := by linarith
  have wbS : 0 < Dn X := by have : 1 ≤ Dn X := wdo; omega
  have wjB : (1 : ℝ) ≤ (Dn X : ℝ) := by exact_mod_cast wdo
  have wcP : ∀ p ∈ P X h, z X < (p : ℝ) := by
    intro p hp
    have hy0 : 0 ≤ Parameters.y X := (Real.exp_pos _).le
    rw [P, OmittedPrimes.wbN hy0] at hp
    exact hp.2.1
  have whD : ∀ q : Subtype (· ∈ P X h), 1 < Fintype.card (ZMod q.val)ˣ := by
    intro q
    have : NeZero q.val := ⟨(wJ q.val q.2).ne_zero⟩
    have : Fact q.val.Prime := ⟨wJ q.val q.2⟩
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (wJ q.val q.2)]
    have := wbF q.val q.2
    omega
  have wsc : ∀ (S : Finset ℕ) (hS : S ∈ (wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X)).image wa.wd),
      wu (I := {j : Fin k // j ≠ i}) (fun q : Subtype (· ∈ S) =>
        rho (ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P X h)).val)ˣ ℝ) ≤ 2 :=
    fun S hS => wxI X h i wJ wbF wcP hzpos wdo
      (by have := hrow k hk; norm_num at this; exact this) S hS
  have wqf := wmG X h i whD wsc
  have wew : ∑ d ∈ (N X h).divisors, a (B X h) d * PrimeProducts.rho d = 0 := by
    have h1 : 1 ∈ (N X h).divisors := PrimeProducts.wea wJ
    exact wlu (N X h).divisors PrimeProducts.rho h1 PrimeProducts.wfe wA.ne'
  have wgU : wbe (B X h) (N X h).divisors PrimeProducts.rho (beta X) ≤ C_coeff :=
    (hcoeff k h wU wbU h_le wca (beta X) (by positivity) (by linarith [hbetapos])).1
  have wqp := (hcoeff k h wU wbU h_le wca (2 * beta X) (by positivity) (by linarith [hbetapos])).2
  have wqq : wL (B X h) (∏ q ∈ P X h, q).divisors PrimeProducts.rho (2 * beta X) ≤
      wj (B X h) (∏ q ∈ P X h, q).divisors PrimeProducts.rho + (2 * C_coeff) * beta X := by
    have wbV : (2 * C_coeff) * beta X = C_coeff * (2 * beta X) := by ring
    rw [wbV]
    exact wqp
  have wez : ∀ t ∈ wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X), ∀ p ∈ t.wd,
      (∑ d ∈ (N X h).divisors.filter (fun d => p ∣ d), |a (B X h) d| * PrimeProducts.rho d) ≤ 4 / (p : ℝ) := by
    intro t ht p hp
    have hpP := t.wN hp
    have wY := wJ p hpP
    have wBy := wT p hpP
    have wuC := wjF p hpP
    have wuD := wcP p hpP
    exact wlv (P X h) p
      wJ wT hpP wA hzgt1 wuD.le hBz wuC
  have weD : ∀ t ∈ wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X),
      (∑ p ∈ t.wd, (1 / (p : ℝ))) ≤ 2 * Real.log (Dn X : ℝ) / z X := by
    intro t ht
    let S := t.wd
    have wbT : S ⊆ P X h := t.wN
    have wep : ∀ a ∈ S, 4 ≤ (a : ℝ) := fun a ha => by
      have : 5 ≤ a := wbF a (wbT ha)
      exact_mod_cast (by omega : 4 ≤ a)
    have weq : ∀ a ∈ S, 1 ≤ Real.log (a : ℝ) := by
      intro a ha
      have wds : (3 : ℝ) ≤ (a : ℝ) := by
        have : 5 ≤ a := wbF a (wbT ha)
        exact_mod_cast (by omega : 3 ≤ a)
      have hexp : Real.exp 1 ≤ (a : ℝ) := Real.exp_one_lt_three.le.trans wds
      exact CutoffBounds.wfU hexp
    have wer : ∀ a ∈ S, z X ≤ (a : ℝ) := fun a ha =>
      (wcP a (wbT ha)).le
    have wfb : t.wh ≤ Dn X := wck.mp ht
    have weY : (∏ a ∈ S, (a : ℝ)) ≤ (Dn X : ℝ) := by
      have weR : ∏ a ∈ S, a = t.wh := rfl
      rw [← Nat.cast_prod, weR]
      exact_mod_cast wfb
    have wrY := CutoffBounds.wge S (fun a => (a : ℝ))
      (z X) (Dn X : ℝ) hzpos wjB wer wep weq weY
    have wdr : ∀ p ∈ S, 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 2) := by
      intro p hp
      have : 5 ≤ p := wbF p (wbT hp)
      have h1 : 0 < (p : ℝ) - 2 := by
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
        linarith
      have h2 : (p : ℝ) - 2 ≤ (p : ℝ) := by linarith
      exact one_div_le_one_div_of_le h1 h2
    have wbW : (∑ p ∈ S, 1 / (p : ℝ)) ≤ ∑ p ∈ S, 1 / ((p : ℝ) - 2) :=
      Finset.sum_le_sum wdr
    exact wbW.trans wrY
  have wy : ∀ q : Subtype (· ∈ P X h), Erdos1059.rho (ZMod q.val)ˣ ℝ = PrimeProducts.wm q.val := by
    intro q
    rw [wgb (wJ q.val q.2)]
    rfl
  have whA := wye
    (B X h) wJ wT (fun q => (ZMod q.val)ˣ) wy (Dn X) i
  have why := wyd
    (B X h) wJ wT (fun q => (ZMod q.val)ˣ) wy
    (C := C_coeff) (β := beta X)
    wfA.le (le_of_lt hbetapos) wcy wqq (Dn X) i
  have wqI := wxW
    (P X h) wJ wT (fun q => (ZMod q.val)ˣ) wy i (Dn X) wbS (B X h) wA
    wew (by positivity) hzpos wbK wfA.le wfA.le
    wgU wez weD whA why
  let j_card := Fintype.card {j : Fin k // j ≠ i}
  have wtY : j_card = k - 1 := wiV k i
  have wkm : j_card ≤ k := by rw [wtY]; exact Nat.sub_le k 1
  have wgE : (A X h) ^ j_card ≤ (A X h) ^ k := pow_le_pow_right₀ wcy wkm
  have wtZ : (j_card : ℝ) ≤ (k : ℝ) := by exact_mod_cast wkm
  have wAT : (j_card : ℝ) * (2 * C_coeff) * beta X ≤
      2 * C_coeff * (k : ℝ) * beta X := by
    have : 0 ≤ (2 * C_coeff) * beta X := by positivity
    calc (j_card : ℝ) * (2 * C_coeff) * beta X
      _ = (j_card : ℝ) * ((2 * C_coeff) * beta X) := by ring
      _ ≤ (k : ℝ) * ((2 * C_coeff) * beta X) := mul_le_mul_of_nonneg_right wtZ this
      _ = 2 * C_coeff * (k : ℝ) * beta X := by ring
  have wqW : -2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X ≤
      -2 * beta X * Real.log (Dn X : ℝ) + 2 * C_coeff * (k : ℝ) * beta X := by linarith
  have wjR : Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X) ≤
      Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + 2 * C_coeff * (k : ℝ) * beta X) :=
    Real.exp_le_exp.mpr wqW
  have wra : Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + 2 * C_coeff * (k : ℝ) * beta X) =
      (Dn X : ℝ) ^ (-2 * beta X) * Real.exp (2 * C_coeff * (k : ℝ) * beta X) :=
    woB wbS (beta X) C_coeff (k : ℝ)
  rw [wra] at wjR
  have wrC := hmargin k hk
  have wsG : Real.exp (-u X) ≤ Real.exp (-u X / 2) := woA hunonneg
  have whv : Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X) ≤
      Real.exp (-u X / 2) := wjR.trans (wrC.trans wsG)
  have wrx : (Real.log (Dn X : ℝ) / z X) ^ 2 ≤ (Real.log (D X) / z X) ^ 2 :=
    wwE wjB wgI hzpos
  have wqr : Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X) +
      (Real.log (Dn X : ℝ) / z X) ^ 2 ≤ Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2 :=
    add_le_add whv wrx
  have wrk : (A X h ^ j_card) * (Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X) +
      (Real.log (Dn X : ℝ) / z X) ^ 2) ≤ (A X h ^ k) * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := by
    have wqs : 0 ≤ Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2 := by positivity
    have wpj : 0 ≤ (A X h) ^ j_card := by positivity
    calc (A X h ^ j_card) * (Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X) + (Real.log (Dn X : ℝ) / z X) ^ 2)
      _ ≤ (A X h ^ j_card) * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := mul_le_mul_of_nonneg_left wqr wpj
      _ ≤ (A X h ^ k) * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := mul_le_mul_of_nonneg_right wgE wqs
  have wrE : wde X h i ≤
      (2 * C_coeff ^ 2 + 128) * (A X h ^ k) * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := by
    calc wde X h i
      _ ≤ (2 * C_coeff ^ 2 + 128) * (A X h ^ j_card) *
          (Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X) +
            (Real.log (Dn X : ℝ) / z X) ^ 2) := wqI
      _ = (2 * C_coeff ^ 2 + 128) * ((A X h ^ j_card) *
          (Real.exp (-2 * beta X * Real.log (Dn X : ℝ) + (j_card : ℝ) * (2 * C_coeff) * beta X) +
            (Real.log (Dn X : ℝ) / z X) ^ 2)) := by ring
      _ ≤ (2 * C_coeff ^ 2 + 128) * ((A X h ^ k) *
          (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2)) :=
          mul_le_mul_of_nonneg_left wrk (by positivity)
      _ = (2 * C_coeff ^ 2 + 128) * (A X h ^ k) * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := by ring
  calc Local.wc (fun x => (Ri X h i x) ^ 2)
    _ ≤ 2 * wde X h i := wqf
    _ ≤ 2 * ((2 * C_coeff ^ 2 + 128) * (A X h ^ k) * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2)) :=
        mul_le_mul_of_nonneg_left wrE (by norm_num)
    _ = C_abs * (A X h) ^ k * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := by ring
theorem wou [Fact H2]
    {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∃ C > 0, ∀ᶠ X in atTop, ∀ (k : ℕ) (_hk : k ≤ K X)
      (h : Fin k → ℕ) (_h_pos : ∀ j, 1 ≤ h j) (_h_inj : Function.Injective h) (_h_le : ∀ j, (h j : ℝ) ≤ X)
      (i : Fin k),
      Local.wc (fun u : (ZMod (SieveConstruction.N X h))ˣ =>
        (SieveConstruction.Ri X h i u) ^ 2) ≤
        C * (A X h) ^ k * (Real.exp (-u X / 2) + (Real.log (D X) / z X) ^ 2) := by
  obtain ⟨C, wdN, h_ev⟩ := wot hK
  refine ⟨C, wdN, ?_⟩
  filter_upwards [h_ev] with X hX k hk h wU wbU h_le i
  rw [SieveConstruction.wmF]
  exact hX k hk h wU wbU h_le i
end Erdos1059.ResidualMoment
end

-- CompleteAverages
section
open scoped BigOperators Classical
open Erdos1059
open Erdos1059.Parameters
open Erdos1059.ScaleMargins
namespace Erdos1059.CompleteAverages
theorem wmQ
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (F : Ω → ℝ) (mass A err ε δ : ℝ)
    (wfK : (2 - (1 + ε)) * mass ≤ Local.wc (fun x => (F x) ^ 2))
    (wrD : A - err ≤ mass)
    (herr : err ≤ δ * A)
    (hA : 0 < A)
    (hε : ε < 1)
    (hδ : δ < 1) :
    0 < (1 - ε) * (1 - δ) * A ∧
    (1 - ε) * (1 - δ) * A ≤ Local.wc (fun x => (F x) ^ 2) := by
  have wbh : (1 - δ) * A ≤ A - err := by linarith
  have wjT : 0 < 1 - ε := by linarith
  have wBa : 0 < 1 - δ := by linarith
  have wU : 0 < (1 - ε) * (1 - δ) * A := by positivity
  refine ⟨wU, ?_⟩
  have h1 : 2 - (1 + ε) = 1 - ε := by ring
  rw [h1] at wfK
  calc
    (1 - ε) * (1 - δ) * A = (1 - ε) * ((1 - δ) * A) := by ring
    _ ≤ (1 - ε) * (A - err) := mul_le_mul_of_nonneg_left wbh wjT.le
    _ ≤ (1 - ε) * mass := mul_le_mul_of_nonneg_left wrD wjT.le
    _ ≤ Local.wc (fun x => (F x) ^ 2) := wfK
theorem wAk
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    (ε : ℝ)
    (hB : ∀ (S : Finset α) (hS : S ∈ T.image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho (ΩP ⟨q.val, wR hS q.2⟩) ℝ) ≤ 1 + ε) :
    (1 - ε) * wE ΩP T c ≤
      Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q => (wba ΩP root T c x) ^ 2) ∧
      Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q => (wba ΩP root T c x) ^ 2) ≤
        (1 + ε) * wE ΩP T c := by
  have h2s := wjw ΩP root hroot hcard hnonempty T c (1 + ε) hB
  have wrr : (1 - ε) * wE ΩP T c ≤ (2 - (1 + ε)) * wE ΩP T c := by
    have : 2 - (1 + ε) = 1 - ε := by ring
    rw [this]
  exact ⟨wrr.trans h2s.1, h2s.2⟩
theorem wAj
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {P : Finset α}
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (root : (q : Subtype (· ∈ P)) → ι → ΩP q)
    (hroot : ∀ q, Function.Injective (root q))
    (hcard : ∀ q, 1 < Fintype.card (ΩP q))
    (hnonempty : ∀ q, Nonempty (ΩP q))
    (T : Finset (wa ι α P)) (c : wa ι α P → ℝ)
    (ε : ℝ) (hε1 : ε < 1)
    (hB : ∀ (S : Finset α) (hS : S ∈ T.image wa.wd),
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho (ΩP ⟨q.val, wR hS q.2⟩) ℝ) ≤ 1 + ε)
    (A err δ : ℝ) (wdP : A - err ≤ wE ΩP T c)
    (herr : err ≤ δ * A) (hA : 0 < A) (hδ : δ < 1) :
    0 < (1 - ε) * (1 - δ) * A ∧
    (1 - ε) * (1 - δ) * A ≤
      Local.wc (fun x : (q : Subtype (· ∈ P)) → ΩP q => (wba ΩP root T c x) ^ 2) := by
  have h2s := wAk ΩP root hroot hcard hnonempty T c ε hB
  exact wmQ
    (fun x => wba ΩP root T c x)
    (wE ΩP T c) A err ε δ
    (by
      have : 2 - (1 + ε) = 1 - ε := by ring
      rw [this]; exact h2s.1)
    wdP herr hA hε1 hδ
end Erdos1059.CompleteAverages
end

-- PrincipalMoment
section
open scoped BigOperators Classical
open Filter Topology Asymptotics
open Erdos1059
open Erdos1059.Parameters
open Erdos1059.ScaleMargins
open Erdos1059.SieveConstruction
namespace Erdos1059.PrincipalMoment
section CollisionLoss
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
noncomputable def wcN (B : ℝ) (P : Finset ℕ) (q : ℕ) (i₁ i₂ : ι) (k : ι)
    (d : Subtype (· ∈ (∏ p ∈ P, p).divisors)) : ℝ :=
  if (k = i₁ ∨ k = i₂) → q ∣ d.val then
    (a B d.val) ^ 2 * PrimeProducts.rho d.val
  else
    0
lemma wxu (B : ℝ) (P : Finset ℕ) (q : ℕ) (i₁ i₂ : ι)
    (r : wF (∏ p ∈ P, p).divisors ι) :
    (∏ k, wcN B P q i₁ i₂ k (r k)) =
      if q ∣ (r i₁).val ∧ q ∣ (r i₂).val then ws B PrimeProducts.rho r else 0 := by
  dsimp [wcN, ws]
  by_cases h : q ∣ (r i₁).val ∧ q ∣ (r i₂).val
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro k _
    have hk : (k = i₁ ∨ k = i₂) → q ∣ (r k).val := by
      rintro (rfl | rfl)
      · exact h.1
      · exact h.2
    rw [if_pos hk]
  · rw [if_neg h]
    by_cases h1 : q ∣ (r i₁).val
    · have h2 : ¬ q ∣ (r i₂).val := fun h2 => h ⟨h1, h2⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i₂)
      have : ¬ ((i₂ = i₁ ∨ i₂ = i₂) → q ∣ (r i₂).val) := by
        intro hc
        exact h2 (hc (Or.inr rfl))
      rw [if_neg this]
    · apply Finset.prod_eq_zero (Finset.mem_univ i₁)
      have : ¬ ((i₁ = i₁ ∨ i₁ = i₂) → q ∣ (r i₁).val) := by
        intro hc
        exact h1 (hc (Or.inl rfl))
      rw [if_neg this]
lemma wyZ (B : ℝ) (P : Finset ℕ) (q : ℕ) (i₁ i₂ : ι) (k : ι) :
    (∑ d : Subtype (· ∈ (∏ p ∈ P, p).divisors), wcN B P q i₁ i₂ k d) =
      if k = i₁ ∨ k = i₂ then
        ∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d), (a B d) ^ 2 * PrimeProducts.rho d
      else
        wj B (∏ p ∈ P, p).divisors PrimeProducts.rho := by
  let S := (∏ p ∈ P, p).divisors
  dsimp [wcN]
  split_ifs with hk
  · have weF : ∀ d : Subtype (· ∈ S),
        (if (k = i₁ ∨ k = i₂) → q ∣ d.val then a B d.val ^ 2 * PrimeProducts.rho d.val else 0) =
        (if q ∣ d.val then a B d.val ^ 2 * PrimeProducts.rho d.val else 0) := by
      intro d
      have : ((k = i₁ ∨ k = i₂) → q ∣ d.val) ↔ q ∣ d.val := by simp [hk]
      rw [if_congr this rfl rfl]
    rw [Finset.sum_congr rfl (fun d _ => weF d)]
    have wqi := Finset.sum_attach S (fun d => if q ∣ d then a B d ^ 2 * PrimeProducts.rho d else 0)
    rw [wqi, Finset.sum_filter]
  · have weF : ∀ d : Subtype (· ∈ S),
        (if (k = i₁ ∨ k = i₂) → q ∣ d.val then a B d.val ^ 2 * PrimeProducts.rho d.val else 0) =
        a B d.val ^ 2 * PrimeProducts.rho d.val := by
      intro d
      have : (k = i₁ ∨ k = i₂) → q ∣ d.val := fun h => (hk h).elim
      rw [if_pos this]
    rw [Finset.sum_congr rfl (fun d _ => weF d)]
    unfold wj
    exact Finset.sum_attach S (fun d => a B d ^ 2 * PrimeProducts.rho d)
theorem wzr (B : ℝ) (P : Finset ℕ) (q : ℕ)
    (i₁ i₂ : ι) (hne : i₁ ≠ i₂) :
    (∑ r ∈ wbD P i₁ i₂ q, ws B PrimeProducts.rho r) =
      (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => q ∣ d), a B d ^ 2 * PrimeProducts.rho d) ^ 2 *
        (wj B (∏ p ∈ P, p).divisors PrimeProducts.rho) ^ (Fintype.card ι - 2) := by
  let S := (∏ p ∈ P, p).divisors
  let M_q := ∑ d ∈ S.filter (fun d => q ∣ d), a B d ^ 2 * PrimeProducts.rho d
  let A := wj B S PrimeProducts.rho
  have whp := (Fintype.prod_sum (fun (k : ι) (d : Subtype (· ∈ S)) =>
    wcN B P q i₁ i₂ k d)).symm
  have wrs : (∑ r : wF S ι, ∏ k, wcN B P q i₁ i₂ k (r k)) =
      ∑ r ∈ wbD P i₁ i₂ q, ws B PrimeProducts.rho r := by
    rw [wbD]
    have weF : ∀ r : wF S ι,
        (∏ k, wcN B P q i₁ i₂ k (r k)) =
        if q ∣ (r i₁).val ∧ q ∣ (r i₂).val then ws B PrimeProducts.rho r else 0 :=
      fun r => wxu B P q i₁ i₂ r
    simp_rw [weF]
    rw [Finset.sum_filter]
  rw [wrs] at whp
  have whi (k : ι) : (∑ d : Subtype (· ∈ S), wcN B P q i₁ i₂ k d) =
      if k = i₁ ∨ k = i₂ then M_q else A :=
    wyZ B P q i₁ i₂ k
  simp_rw [whi] at whp
  rw [whp]
  let s : Finset ι := {i₁, i₂}
  have wvn : s.card = 2 := Finset.card_pair hne
  have wkv : s ⊆ Finset.univ := Finset.subset_univ s
  have wqM : Disjoint s (Finset.univ \ s) := Finset.disjoint_sdiff
  have whz : s ∪ (Finset.univ \ s) = Finset.univ := Finset.union_sdiff_of_subset wkv
  have wsi : (∏ k ∈ Finset.univ, (if k = i₁ ∨ k = i₂ then M_q else A)) =
      (∏ k ∈ s, (if k = i₁ ∨ k = i₂ then M_q else A)) *
        ∏ k ∈ Finset.univ \ s, (if k = i₁ ∨ k = i₂ then M_q else A) := by
    conv_lhs => rw [← whz]
    rw [Finset.prod_union wqM]
  rw [wsi]
  have h_s : (∏ k ∈ s, (if k = i₁ ∨ k = i₂ then M_q else A)) = M_q ^ 2 := by
    rw [Finset.prod_pair hne]
    have h_i1 : (if i₁ = i₁ ∨ i₁ = i₂ then M_q else A) = M_q := by rw [if_pos (Or.inl rfl)]
    have h_i2 : (if i₂ = i₁ ∨ i₂ = i₂ then M_q else A) = M_q := by rw [if_pos (Or.inr rfl)]
    rw [h_i1, h_i2, sq]
  have whr : (∏ k ∈ Finset.univ \ s, (if k = i₁ ∨ k = i₂ then M_q else A)) =
      A ^ (Fintype.card ι - 2) := by
    have wqQ : ∀ k ∈ Finset.univ \ s, (if k = i₁ ∨ k = i₂ then M_q else A) = A := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hk
      have hnot : ¬ (k = i₁ ∨ k = i₂) := by
        intro hc
        rcases hc with rfl | rfl
        · exact hk.2 (Or.inl rfl)
        · exact hk.2 (Or.inr rfl)
      rw [if_neg hnot]
    rw [Finset.prod_congr rfl wqQ, Finset.prod_const]
    rw [Finset.card_sdiff_of_subset wkv, Finset.card_univ, wvn]
  rw [h_s, whr]
theorem wnq (P : Finset ℕ) (p : ι × ι) (hp : p ∈ wbt ι)
    (q : ℕ) (hqP : q ∈ P)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 1 < z) (hzq : z ≤ (q : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z) :
    (∑ r ∈ wbD P p.1 p.2 q,
        ws (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) PrimeProducts.rho r) ≤
      (16 * (wj (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
        (∏ p ∈ P, p).divisors PrimeProducts.rho) ^ Fintype.card ι) / (q : ℝ) ^ 2 := by
  let B := Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho
  let S := (∏ p ∈ P, p).divisors
  let A := wj B S PrimeProducts.rho
  have wT : ∀ p ∈ P, 3 ≤ p := fun p hp => by have := we p hp; omega
  have hq4 : 4 ≤ q := by have := we q hqP; omega
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  have heq := wzr B P q p.1 p.2 hne
  rw [heq]
  have wAP := wzl P q wb wT hqP wA hz hzq hBz hq4
  have wby : 0 < (q : ℝ) := by positivity
  have wpF : (∑ d ∈ S.filter (fun d => q ∣ d), a B d ^ 2 * PrimeProducts.rho d) ^ 2 ≤
      (4 / (q : ℝ)) ^ 2 := by
    have wAQ : 0 ≤ ∑ d ∈ S.filter (fun d => q ∣ d), a B d ^ 2 * PrimeProducts.rho d := by
      apply Finset.sum_nonneg
      intro d hd
      have hd_S : d ∈ S := (Finset.mem_filter.mp hd).1
      exact mul_nonneg (sq_nonneg _) (PrimeProducts.wbP wb wT hd_S)
    nlinarith
  have wpf : (4 / (q : ℝ)) ^ 2 = 16 / (q : ℝ) ^ 2 := by ring
  rw [wpf] at wpF
  have wfw : 1 ≤ A := PrimeProducts.wec wb we B
  have wbK : 0 ≤ A := by linarith
  have wBb : A ^ (Fintype.card ι - 2) ≤ A ^ Fintype.card ι := pow_le_pow_right₀ wfw (by omega)
  have wjV : (∑ d ∈ S.filter (fun d => q ∣ d), a B d ^ 2 * PrimeProducts.rho d) ^ 2 *
      A ^ (Fintype.card ι - 2) ≤ (16 / (q : ℝ) ^ 2) * A ^ Fintype.card ι := by
    have wBc : 0 ≤ A ^ (Fintype.card ι - 2) := pow_nonneg wbK _
    nlinarith
  have wBe : (16 / (q : ℝ) ^ 2) * A ^ Fintype.card ι = (16 * A ^ Fintype.card ι) / (q : ℝ) ^ 2 := by
    ring
  linarith
theorem wnn (P : Finset ℕ)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 1 < z) (hzP : ∀ q ∈ P, z ≤ (q : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z) :
    wbZ (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) P ι ≤
      16 * (Fintype.card ι : ℝ) ^ 2 *
        (wj (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
          (∏ p ∈ P, p).divisors PrimeProducts.rho) ^ Fintype.card ι *
        ∑ q ∈ P, 1 / (q : ℝ) ^ 2 := by
  let B := Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho
  let S := (∏ p ∈ P, p).divisors
  let A := wj B S PrimeProducts.rho
  have wT : ∀ p ∈ P, 3 ≤ p := fun p hp => by have := we p hp; omega
  let C_recip := 16 * A ^ Fintype.card ι
  have wfw : 1 ≤ A := PrimeProducts.wec wb we B
  have wbK : 0 ≤ A := by linarith
  have wpw : 0 ≤ C_recip := mul_nonneg (by norm_num) (pow_nonneg wbK _)
  have wG : ∀ p ∈ wbt ι, ∀ q ∈ P,
      ∑ r ∈ wbD P p.1 p.2 q, ws B PrimeProducts.rho r ≤
        C_recip / (q : ℝ) ^ 2 := by
    intro p hp q hq
    exact wnq P p hp q hq wb we wA hz (hzP q hq) hBz
  have wrh := wnm B wb wT C_recip wpw wG
  calc
    wbZ B P ι ≤ (Fintype.card ι : ℝ) ^ 2 * C_recip * ∑ q ∈ P, 1 / (q : ℝ) ^ 2 := wrh
    _ = 16 * (Fintype.card ι : ℝ) ^ 2 * A ^ Fintype.card ι * ∑ q ∈ P, 1 / (q : ℝ) ^ 2 := by
      dsimp [C_recip]; ring
theorem wnp (P : Finset ℕ) {Z Y : ℕ} (wgP : P ⊆ Finset.Ioc Z Y)
    (hZY : Z ≤ Y) (hZ : 1 ≤ Z)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 0 < z) (hz1 : 1 < z) (hzP : ∀ q ∈ P, z ≤ (q : ℝ)) (hzZ : z ≤ (Z + 1 : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z) :
    wbZ (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho) P ι ≤
      32 * (Fintype.card ι : ℝ) ^ 2 *
        (wj (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
          (∏ p ∈ P, p).divisors PrimeProducts.rho) ^ Fintype.card ι / z := by
  let B := Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho
  let S := (∏ p ∈ P, p).divisors
  let A := wj B S PrimeProducts.rho
  have whm := wnn P wb we wA hz1 hzP hBz (ι := ι)
  have weD := wzd wgP hZY hZ hz hzZ
  have wfw : 1 ≤ A := PrimeProducts.wec wb we B
  have wbK : 0 ≤ A := by linarith
  have wrd : 0 ≤ 16 * (Fintype.card ι : ℝ) ^ 2 * A ^ Fintype.card ι :=
    mul_nonneg (by positivity) (pow_nonneg wbK _)
  calc
    wbZ B P ι ≤ 16 * (Fintype.card ι : ℝ) ^ 2 * A ^ Fintype.card ι * ∑ q ∈ P, 1 / (q : ℝ) ^ 2 := whm
    _ ≤ 16 * (Fintype.card ι : ℝ) ^ 2 * A ^ Fintype.card ι * (2 / z) :=
      mul_le_mul_of_nonneg_left weD wrd
    _ = 32 * (Fintype.card ι : ℝ) ^ 2 * A ^ Fintype.card ι / z := by ring
theorem wyB (P : Finset ℕ) [∀ q : Subtype (· ∈ P), NeZero q.val]
    {Z Y : ℕ}
    (wgP : P ⊆ Finset.Ioc Z Y) (hZY : Z ≤ Y) (hZ : 1 ≤ Z)
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p)
    (wA : 0 < Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    {z : ℝ} (hz : 0 < z) (hz1 : 1 < z) (hzP : ∀ q ∈ P, z ≤ (q : ℝ)) (hzZ : z ≤ (Z + 1 : ℝ))
    (hBz : 1 ≤ Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho * Real.log z)
    {D C β : ℝ} (hD : 0 < D) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hbound : wL (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
        (∏ p ∈ P, p).divisors PrimeProducts.rho β ≤
      wj (Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
        (∏ p ∈ P, p).divisors PrimeProducts.rho + C * β)
    (D_nat : ℕ) (wgF : (D_nat : ℝ) = D)
    (B : ℝ) (hB : B = Erdos1059.wl (∏ p ∈ P, p).divisors PrimeProducts.rho)
    (A : ℝ) (hA : A = wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) :
    A ^ Fintype.card ι -
      wcv (ι := ι) (wO P) D_nat B ≤
      D ^ (-β) * A ^ Fintype.card ι *
        Real.exp ((Fintype.card ι : ℝ) * C * β) +
      32 * (Fintype.card ι : ℝ) ^ 2 * A ^ Fintype.card ι / z := by
  have wT : ∀ p ∈ P, 3 ≤ p := fun p hp => by have := we p hp; omega
  have whu := wyA (ι := ι) D_nat B wb wT
  have wfw : 1 ≤ A := by
    subst hA
    exact PrimeProducts.wec wb we B
  have wqn : wL B (∏ p ∈ P, p).divisors PrimeProducts.rho β ≤
      wj B (∏ p ∈ P, p).divisors PrimeProducts.rho + C * β := by
    subst hB; exact hbound
  have wpi : 1 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho :=
    PrimeProducts.wec wb we B
  have wcU := wxK (ι := ι) B hD hβ hC wpi wb wT wqn D_nat wgF
  have whm := wnp (ι := ι) P wgP hZY hZ wb we wA hz hz1 hzP hzZ hBz
  have wAX : wbZ B P ι ≤ 32 * (Fintype.card ι : ℝ) ^ 2 * A ^ Fintype.card ι / z := by
    subst hB
    subst hA
    exact whm
  have wBg : web B P ι D_nat ≤ D ^ (-β) * A ^ Fintype.card ι * Real.exp ((Fintype.card ι : ℝ) * C * β) := by
    subst hA
    exact wcU
  have wBf : A ^ Fintype.card ι - wcv (ι := ι) (wO P) D_nat B ≤
      web B P ι D_nat + wbZ B P ι := by
    subst hA
    exact whu
  linarith
end CollisionLoss
lemma wiW {q : ℕ} [NeZero q] (hq : q.Prime) (hge : 3 ≤ q) :
    1 < Fintype.card (ZMod q)ˣ := by
  rw [ZMod.card_units_eq_totient q, Nat.totient_prime hq]
  omega
lemma wnF {α : Type*} {P : Finset α} (s : wa (Fin 0) α P) (x : α) :
    s.wg x = none := by
  dsimp [wa.wg]
  have : ¬ ∃ i : Fin 0, x ∈ s.supp i := by
    rintro ⟨i, _⟩
    exact i.elim0
  exact dif_neg this
lemma wzZ {α : Type*} {P : Finset α}
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (root : (q : Subtype (· ∈ P)) → Fin 0 → ΩP q)
    (s : wa (Fin 0) α P) (x : (q : Subtype (· ∈ P)) → ΩP q) :
    wf ΩP root s x ℝ = 1 := by
  dsimp [wf]
  simp_rw [wnF, wip, Finset.prod_const_one]
lemma wzV {P : Finset ℕ}
    (ΩP : Subtype (· ∈ P) → Type*) [∀ q, Fintype (ΩP q)] [∀ q, DecidableEq (ΩP q)]
    (root : (q : Subtype (· ∈ P)) → Fin 0 → ΩP q)
    (D : ℕ) (B : ℝ) (hD : 1 ≤ D) (x : (q : Subtype (· ∈ P)) → ΩP q) :
    wee ΩP root D B x = 1 := by
  dsimp [wee, wba]
  have hT : wt (ι := Fin 0) (P := P) D = {wa.empty} := by
    ext s
    simp only [Finset.mem_singleton]
    constructor
    · intro _
      apply wa.ext
      intro i
      exact i.elim0
    · rintro rfl
      rw [wck]
      have : (wa.empty (ι := Fin 0) (P := P)).wh = 1 := by
        dsimp [wa.wh, wa.wd, wa.empty]
        have wsK : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
        rw [wsK, Finset.biUnion_empty, Finset.prod_empty]
      rw [this]
      exact hD
  rw [hT, Finset.sum_singleton, wzP, one_mul]
  exact wzZ ΩP root wa.empty x
theorem wxJ
    {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (hk : 1 ≤ k)
    (wcG : 0 < Parameters.z X)
    (wgH : 1 ≤ SieveConstruction.Dn X)
    (wfM : ∀ q ∈ SieveConstruction.P X h, q.Prime)
    (wcY : ∀ q ∈ SieveConstruction.P X h, 5 ≤ q)
    (wig : ∀ q ∈ SieveConstruction.P X h, Parameters.z X < (q : ℝ))
    (S : Finset ℕ)
    (hS : S ∈ (wt (ι := Fin k) (P := SieveConstruction.P X h) (SieveConstruction.Dn X)).image wa.wd) :
    wu (I := Fin k)
      (fun q : Subtype (· ∈ S) =>
        rho (wO (SieveConstruction.P X h) ⟨q.val, wR hS q.2⟩) ℝ) ≤
      Real.exp (2 * (k : ℝ) * Real.log (SieveConstruction.Dn X : ℝ) / Parameters.z X) := by
  let P := SieveConstruction.P X h
  let Dn := SieveConstruction.Dn X
  have wbT : S ⊆ P := wR hS
  have wep : ∀ a ∈ S, 4 ≤ (a : ℝ) := by
    intro a ha
    have : 5 ≤ a := wcY a (wbT ha)
    exact_mod_cast (by omega : 4 ≤ a)
  have weq : ∀ a ∈ S, 1 ≤ Real.log (a : ℝ) := by
    intro a ha
    have wds : (3 : ℝ) ≤ (a : ℝ) := by
      have : 5 ≤ a := wcY a (wbT ha)
      exact_mod_cast (by omega : 3 ≤ a)
    have hexp : Real.exp 1 ≤ (a : ℝ) := Real.exp_one_lt_three.le.trans wds
    exact CutoffBounds.wfU hexp
  have wer : ∀ a ∈ S, Parameters.z X ≤ (a : ℝ) := fun a ha =>
    (wig a (wbT ha)).le
  obtain ⟨s, wdx, wdy⟩ := Finset.mem_image.mp hS
  have weY : (∏ a ∈ S, (a : ℝ)) ≤ (Dn : ℝ) := by
    rw [wck] at wdx
    have weR : ∏ a ∈ S, a = s.wh := by
      rw [← wdy]
      rfl
    rw [← Nat.cast_prod, weR]
    exact_mod_cast wdx
  have wbS : (1 : ℝ) ≤ (Dn : ℝ) := by exact_mod_cast wgH
  have whq := CutoffBounds.wge S (fun a => (a : ℝ))
    (Parameters.z X) (Dn : ℝ) wcG wbS wer wep weq weY
  have whs (q : Subtype (· ∈ S)) :
      rho (wO P ⟨q.val, wR hS q.2⟩) ℝ =
        PrimeProducts.wm q.val := by
    exact wiA wfM ⟨q.val, wR hS q.2⟩
  have whb : (fun q : Subtype (· ∈ S) =>
      rho (wO P ⟨q.val, wR hS q.2⟩) ℝ) =
      (fun q : Subtype (· ∈ S) => PrimeProducts.wm q.val) := by
    ext q
    exact whs q
  rw [whb]
  have wsr : (∑ q : Subtype (· ∈ S), PrimeProducts.wm q.val) =
      ∑ a ∈ S, 1 / ((a : ℝ) - 2) := by
    rw [← Finset.attach_eq_univ, Finset.sum_attach]
    rfl
  have wbW : (∑ q : Subtype (· ∈ S), PrimeProducts.wm q.val) ≤
      2 * Real.log (Dn : ℝ) / Parameters.z X := by
    rw [wsr]
    exact whq
  have wbg (q : Subtype (· ∈ S)) : 0 ≤ PrimeProducts.wm q.val := by
    have wuS : 3 ≤ q.val := by
      have : 5 ≤ q.val := wcY q.val (wbT q.2)
      omega
    exact PrimeProducts.wir wuS
  have wqu : 1 ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    exact hk
  have wqv : Fintype.card (Fin k) ≤ k := by
    rw [Fintype.card_fin]
  exact CutoffBounds.wxH
    (fun q : Subtype (· ∈ S) => PrimeProducts.wm q.val)
    k wqv wqu wbg (Parameters.z X) (Dn : ℝ) wbW
lemma wol :
    ∀ᶠ X in atTop, Real.exp (-u X / 2) ≤ 1 / 8 := by
  have hu : ∀ᶠ X in atTop, 2 * Real.log 8 ≤ u X :=
    wlK.eventually_ge_atTop (2 * Real.log 8)
  filter_upwards [hu] with X hX
  have h2 : -u X / 2 ≤ -Real.log 8 := by linarith
  have h3 : Real.exp (-u X / 2) ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr h2
  have h4 : Real.exp (-Real.log 8) = 1 / 8 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    norm_num
  linarith
lemma wgx {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∀ᶠ X in atTop, ∀ k ≤ K X, (k : ℝ) ≤ Real.log X := by
  have h := hK.bound zero_lt_one
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX hX1 k hk
  have wgK : (K X : ℝ) ≤ Real.log X := by
    have h1 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have h2 : 0 ≤ (K X : ℝ) := Nat.cast_nonneg (K X)
    rw [Real.norm_eq_abs, abs_of_nonneg h2, Real.norm_eq_abs, abs_of_nonneg h1, one_mul] at hX
    exact hX
  have wcE : (k : ℝ) ≤ (K X : ℝ) := Nat.cast_le.mpr hk
  exact wcE.trans wgK
theorem wor [Fact H2]
    {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∀ᶠ X in atTop, ∀ (k : ℕ), k ≤ K X →
      ∀ (h : Fin k → ℕ), (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      (1 / 2 : ℝ) * (SieveConstruction.A X h) ^ k ≤
        Local.wc (fun x : (q : Subtype (· ∈ SieveConstruction.P X h)) → (ZMod q.val)ˣ =>
          (SieveConstruction.wdJ X h x) ^ 2) := by
  obtain ⟨C, wdN, wex⟩ := CoefficientParameters.wjp
  have wht := SieveConstruction.wfs
  have weA := wgx hK
  have wdq := ScaleMargins.wgw hK (1 / 4) (by norm_num)
  have wqz := ScaleMargins.wok hK (1 / 256) (by norm_num)
  have wqe := ScaleMargins.woh hK C wdN.le
  have wsE := wol
  have wet := ScaleMargins.wek
  have weu := ScaleMargins.wgv
  have wcR := Parameters.wfr
  have weI := Parameters.wft
  have whB : ∀ᶠ X in atTop, 1 < Parameters.z X := Parameters.wcK.eventually_gt_atTop 1
  have wsO : ∀ᶠ X in atTop, 4 ≤ Parameters.z X := Parameters.wcK.eventually_ge_atTop 4
  have h_zy : ∀ᶠ X in atTop, Parameters.z X ≤ Parameters.y X := by
    filter_upwards [Parameters.wjo] with X h; exact h.le
  have wsN : ∀ᶠ X in atTop, 0 ≤ Parameters.y X := by
    filter_upwards with X; unfold Parameters.y; positivity
  filter_upwards [wex, wht, weA, wdq, wqz, wqe, wsE,
    wet, weu, wcR, weI, whB, wsO, h_zy, wsN]
    with X hcoeff hsieve hklog hrow hcoll wpA hueighth
      wdo weo hbetapos hzpos hzgt1 hzge4 hzy hy0
  intro k hk h wU hinj h_le
  rcases Nat.eq_zero_or_pos k with rfl | wkn
  · 
    have wpl : (SieveConstruction.A X h) ^ 0 = 1 := pow_zero _
    rw [wpl, mul_one]
    have wpK (x : (q : Subtype (· ∈ SieveConstruction.P X h)) → (ZMod q.val)ˣ) :
        SieveConstruction.wdJ X h x = 1 := by
      exact wzV (wO (SieveConstruction.P X h)) (SieveConstruction.root X h)
        (SieveConstruction.Dn X) (SieveConstruction.B X h) wdo x
    have wpL (x : (q : Subtype (· ∈ SieveConstruction.P X h)) → (ZMod q.val)ˣ) :
        (SieveConstruction.wdJ X h x) ^ 2 = 1 := by
      rw [wpK x, one_pow]
    simp_rw [wpL]
    have wev : Local.wc (fun _ : ((q : Subtype (· ∈ SieveConstruction.P X h)) → (ZMod q.val)ˣ) => (1 : ℝ)) = 1 := by
      dsimp [Local.wc]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have wta : 0 < (Fintype.card ((q : Subtype (· ∈ SieveConstruction.P X h)) → (ZMod q.val)ˣ) : ℝ) := by
        exact Nat.cast_pos.mpr Fintype.card_pos
      exact div_self wta.ne'
    rw [wev]
    norm_num
  · 
    let P := SieveConstruction.P X h
    let B := SieveConstruction.B X h
    let A := SieveConstruction.A X h
    let Dn := SieveConstruction.Dn X
    have wca : (k : ℝ) ≤ Real.log X := hklog k hk
    have wJ : ∀ p ∈ P, p.Prime := fun p hp => SieveConstruction.wW X h hp
    have wbF : ∀ p ∈ P, 5 ≤ p := (hsieve k h wU hinj h_le wca).1
    have wcy : 1 ≤ A := PrimeProducts.wec wJ wbF B
    have wbK : 0 ≤ A := by linarith
    have wpk : 0 < A := by linarith
    have wT : ∀ p ∈ P, 3 ≤ p := fun p hp => by
      have := wbF p hp; omega
    have wjF : ∀ p ∈ P, 4 ≤ p := fun p hp => by
      have := wbF p hp; omega
    have wcP : ∀ p ∈ P, Parameters.z X < (p : ℝ) := by
      intro p hp
      have hp_P : p ∈ SieveConstruction.P X h := hp
      rw [SieveConstruction.P, OmittedPrimes.wbN hy0] at hp_P
      exact hp_P.2.1
    have wpI : ∀ p ∈ P, Parameters.z X ≤ (p : ℝ) := fun p hp => (wcP p hp).le
    have wA : 0 < B := (hsieve k h wU hinj h_le wca).2.2.1
    have hBz : 1 ≤ B * Real.log (Parameters.z X) := (hsieve k h wU hinj h_le wca).2.2.2
    have wvj (q : Subtype (· ∈ P)) : Function.Injective (SieveConstruction.root X h q) :=
      SieveConstruction.wfg X h q
    haveI : ∀ q : Subtype (· ∈ P), NeZero q.val := fun q => ⟨(wJ q.1 q.2).ne_zero⟩
    have whD (q : Subtype (· ∈ P)) : 1 < Fintype.card (wO P q) :=
      @wiW q.val ⟨(wJ q.val q.2).ne_zero⟩ (wJ q.val q.2) (wT q.val q.2)
    have hnonempty (q : Subtype (· ∈ P)) : Nonempty (wO P q) := by
      dsimp [wO]
      infer_instance
    have wcf : ∀ (S : Finset ℕ) (hS : S ∈ (wt (ι := Fin k) (P := P) Dn).image wa.wd),
        wu (I := Fin k) (fun q : Subtype (· ∈ S) =>
          rho (wO P ⟨q.val, wR hS q.2⟩) ℝ) ≤ 1 + (1 / 4 : ℝ) := by
      intro S hS
      have wsd := wxJ X h wkn hzpos wdo
        wJ wbF wcP S hS
      have wse := hrow k hk
      exact wsd.trans wse
    let Z := ⌊Parameters.z X⌋₊
    let Y := ⌊Parameters.y X⌋₊
    have wpJ : P ⊆ Finset.Ioc Z Y := by
      intro q hq
      have hq_P : q ∈ SieveConstruction.P X h := hq
      rw [SieveConstruction.P, OmittedPrimes.wbN hy0] at hq_P
      rw [Finset.mem_Ioc]
      refine ⟨?_, Nat.le_floor hq_P.2.2.1⟩
      have hZ : (Z : ℝ) ≤ Parameters.z X := Nat.floor_le hzpos.le
      have hZq : (Z : ℝ) < (q : ℝ) := hZ.trans_lt hq_P.2.1
      exact_mod_cast hZq
    have hZY : Z ≤ Y := Nat.floor_le_floor hzy
    have wpY : 1 ≤ Z := by
      have : (4 : ℝ) ≤ Parameters.z X := hzge4
      have : 4 ≤ Z := Nat.le_floor this
      omega
    have hzZ : Parameters.z X ≤ (Z + 1 : ℝ) := (Nat.lt_floor_add_one (Parameters.z X)).le
    have wsW : beta X ≤ 2 * beta X := by linarith [hbetapos.le]
    have hbound := (hcoeff k h wU hinj h_le wca (beta X) hbetapos.le wsW).2
    have wjO := wyB (ι := Fin k) P
      wpJ hZY wpY wJ wbF wA hzpos hzgt1 wpI hzZ hBz
      weo hbetapos.le wdN.le hbound Dn rfl B rfl A rfl
    have wsw := wpA k hk
    have whv : (Dn : ℝ) ^ (-beta X) * Real.exp (C * (k : ℝ) * beta X) ≤ 1 / 8 :=
      wsw.trans hueighth
    have wst : (Dn : ℝ) ^ (-beta X) * A ^ k * Real.exp ((k : ℝ) * C * beta X) ≤
        (1 / 8 : ℝ) * A ^ k := by
      have wha : (Dn : ℝ) ^ (-beta X) * A ^ k * Real.exp ((k : ℝ) * C * beta X) =
          ((Dn : ℝ) ^ (-beta X) * Real.exp (C * (k : ℝ) * beta X)) * A ^ k := by
        have : (k : ℝ) * C * beta X = C * (k : ℝ) * beta X := by ring
        rw [this]
        ring
      rw [wha]
      have wem : 0 ≤ A ^ k := pow_nonneg wbK k
      exact mul_le_mul_of_nonneg_right whv wem
    have wqB := hcoll k hk
    have wqA : 32 * (k : ℝ) ^ 2 * A ^ k / Parameters.z X ≤ (1 / 8 : ℝ) * A ^ k := by
      have wha : 32 * (k : ℝ) ^ 2 * A ^ k / Parameters.z X =
          (32 * ((k : ℝ) ^ 2 / Parameters.z X)) * A ^ k := by ring
      rw [wha]
      have h32 : 32 * ((k : ℝ) ^ 2 / Parameters.z X) ≤ 1 / 8 := by
        calc
          32 * ((k : ℝ) ^ 2 / Parameters.z X) ≤ 32 * (1 / 256 : ℝ) := mul_le_mul_of_nonneg_left wqB.le (by norm_num)
          _ = 1 / 8 := by norm_num
      have wem : 0 ≤ A ^ k := pow_nonneg wbK k
      exact mul_le_mul_of_nonneg_right h32 wem
    have wtK : (Dn : ℝ) ^ (-beta X) * A ^ k * Real.exp ((k : ℝ) * C * beta X) +
        32 * (k : ℝ) ^ 2 * A ^ k / Parameters.z X ≤ (1 / 4 : ℝ) * A ^ k := by
      calc
        (Dn : ℝ) ^ (-beta X) * A ^ k * Real.exp ((k : ℝ) * C * beta X) +
            32 * (k : ℝ) ^ 2 * A ^ k / Parameters.z X
          ≤ (1 / 8 : ℝ) * A ^ k + (1 / 8 : ℝ) * A ^ k := add_le_add wst wqA
        _ = (1 / 4 : ℝ) * A ^ k := by ring
    rw [Fintype.card_fin] at wjO
    have wqL : A ^ k - wcv (ι := Fin k) (wO P) Dn B ≤ (1 / 4 : ℝ) * A ^ k :=
      wjO.trans wtK
    have wqJ : A ^ k - (1 / 4 : ℝ) * A ^ k ≤ wcv (ι := Fin k) (wO P) Dn B := by
      linarith [wqL]
    have wfx : 0 < A ^ k := pow_pos wpk k
    have wqh := CompleteAverages.wAj
      (ι := Fin k) (wO P) (SieveConstruction.root X h)
      wvj whD hnonempty
      (wt (ι := Fin k) (P := P) Dn) (wx B)
      (1 / 4 : ℝ) (by norm_num)
      wcf (A ^ k) ((1 / 4 : ℝ) * A ^ k) (1 / 4 : ℝ)
      wqJ le_rfl wfx (by norm_num)
    have wqt : (1 / 2 : ℝ) * A ^ k ≤ (1 - (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ)) * A ^ k := by
      have : (1 / 2 : ℝ) ≤ (1 - (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ)) := by norm_num
      exact mul_le_mul_of_nonneg_right this wfx.le
    exact wqt.trans wqh.2
end Erdos1059.PrincipalMoment
end

-- CharacterConductor
section
namespace Erdos1059
open scoped BigOperators
open scoped Classical
structure wbJ (R : Type*) [CommRing R] (N : ℕ) where
  d : ℕ
  dvd : d ∣ N
  neZero : NeZero d
  char : DirichletCharacter R d
  isPrimitive : char.IsPrimitive
instance {R : Type*} [CommRing R] {N : ℕ} (p : wbJ R N) : NeZero p.d := p.neZero
namespace wbJ
variable {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
noncomputable def wfh (χ : DirichletCharacter R N) : wbJ R N where
  d := χ.conductor
  dvd := χ.conductor_dvd_level
  neZero := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  char := χ.primitiveCharacter
  isPrimitive := χ.primitiveCharacter_isPrimitive
noncomputable def wct (p : wbJ R N) : DirichletCharacter R N :=
  haveI := p.neZero
  DirichletCharacter.changeLevel p.dvd p.char
theorem wld (χ : DirichletCharacter R N) :
    wct (wfh χ) = χ := by
  dsimp [wct, wfh]
  exact χ.changeLevel_primitiveCharacter
theorem wiZ (p : wbJ R N) :
    (wct p).conductor = p.d := by
  dsimp [wct]
  have _inst := p.neZero
  rw [DirichletCharacter.conductor_changeLevel (χ := p.char) p.dvd,
      (DirichletCharacter.isPrimitive_def _).mp p.isPrimitive]
omit [NeZero N] in
theorem ext {p₁ p₂ : wbJ R N} (hd : p₁.d = p₂.d)
    (hchar : p₁.char = hd ▸ p₂.char) : p₁ = p₂ := by
  rcases p₁ with ⟨d₁, dvd₁, ne₁, char₁, prim₁⟩
  rcases p₂ with ⟨d₂, dvd₂, ne₂, char₂, prim₂⟩
  dsimp at hd
  subst hd
  dsimp at hchar
  subst hchar
  congr
theorem wwU :
    Function.Injective (wct (R := R) (N := N)) := by
  intro p₁ p₂ h
  have hd : p₁.d = p₂.d := by
    have h1 := wiZ p₁
    have h2 := wiZ p₂
    rw [h] at h1
    exact h1.symm.trans h2
  rcases p₁ with ⟨d₁, dvd₁, ne₁, char₁, prim₁⟩
  rcases p₂ with ⟨d₂, dvd₂, ne₂, char₂, prim₂⟩
  dsimp at hd
  subst hd
  dsimp [wct] at h
  have _inst := ne₁
  have heq : char₁ = char₂ := DirichletCharacter.changeLevel_injective dvd₁ h
  subst heq
  congr
theorem wzH (p : wbJ R N) :
    wfh (wct p) = p :=
  wwU (wld (wct p))
noncomputable def equiv : DirichletCharacter R N ≃ wbJ R N where
  toFun := wfh
  invFun := wct
  left_inv := wld
  right_inv := wzH
@[simp]
theorem wAE (χ : DirichletCharacter R N) :
    equiv χ = wfh χ :=
  rfl
@[simp]
theorem wAF (p : wbJ R N) :
    equiv.symm p = wct p :=
  rfl
noncomputable def wyH (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    wbJ R N ≃
      (Σ d : {d : ℕ // d ∈ Nat.divisors N}, {χ : DirichletCharacter R d.1 // χ.IsPrimitive}) where
  toFun p := ⟨⟨p.d, Nat.mem_divisors.mpr ⟨p.dvd, NeZero.ne N⟩⟩, ⟨p.char, p.isPrimitive⟩⟩
  invFun s := ⟨s.1.1, Nat.dvd_of_mem_divisors s.1.2, ⟨(Nat.pos_of_mem_divisors s.1.2).ne'⟩, s.2.1, s.2.2⟩
  left_inv := by
    intro p
    rcases p with ⟨d, dvd, ne, char, prim⟩
    rfl
  right_inv := by
    rintro ⟨⟨d, hd⟩, ⟨char, prim⟩⟩
    rfl
noncomputable def wfu (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    DirichletCharacter R N ≃
      (Σ d : {d : ℕ // d ∈ Nat.divisors N}, {χ : DirichletCharacter R d.1 // χ.IsPrimitive}) :=
  equiv.trans (wyH R N)
@[simp]
theorem wAI (R : Type*) [CommRing R] (N : ℕ) [NeZero N]
    (s : Σ d : {d : ℕ // d ∈ Nat.divisors N}, {χ : DirichletCharacter R d.1 // χ.IsPrimitive}) :
    (wfu R N).symm s =
      haveI : NeZero s.1.1 := ⟨(Nat.pos_of_mem_divisors s.1.2).ne'⟩
      DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors s.1.2) s.2.1 :=
  rfl
end wbJ
end Erdos1059
end

-- PrimitiveFamilies
section
namespace Erdos1059
open scoped BigOperators
open scoped Classical
noncomputable def ww (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  if hq : q = 0 then ∅
  else
    have : NeZero q := ⟨hq⟩
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
@[simp]
theorem wxr : ww 0 = ∅ := by
  dsimp [ww]
theorem wwH {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    χ ∈ ww q ↔ χ.IsPrimitive := by
  dsimp [ww]
  simp [hq.ne']
theorem wxq (q : ℕ) :
    ∀ χ ∈ ww q, DirichletCharacter.IsPrimitive χ := by
  intro χ hχ
  by_cases hq : q = 0
  · subst hq
    rw [wxr] at hχ
    cases hχ
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq
    rwa [wwH hpos] at hχ
theorem wzj {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M] (g : DirichletCharacter ℂ q → M) :
    (∑ ψ ∈ ww q, g ψ) =
      ∑ ψ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, g ψ.1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hd : ww q = (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive) := by
    dsimp [ww]
    simp [hq.ne']
  rw [hd]
  let e : {χ : DirichletCharacter ℂ q // χ.IsPrimitive} ≃
      ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)) :=
    Equiv.subtypeEquivRight (by simp)
  rw [← Finset.sum_attach]
  have h_eq : ∀ a : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, g a.1 = g (e a).1 := by
    intro ⟨a, ha⟩
    rfl
  exact (Fintype.sum_equiv e (fun a => g a.1) (fun b => g b.1) h_eq).symm
theorem wzm {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M] (g : DirichletCharacter ℂ q → M) :
    (∑ ψ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, g ψ.1) =
      ∑ ψ ∈ ww q, g ψ :=
  (wzj hq g).symm
end Erdos1059
end

-- FourierTransfer
section
namespace Erdos1059
open scoped BigOperators
open scoped Classical
theorem wgd {α M : Type*} [AddCommMonoid M] (s : Finset α) (g : α → M) :
    (∑ x ∈ s, g x) = ∑ x : {x // x ∈ s}, g x.1 := by
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
theorem wyq {z d a : ℝ} (hz : 0 < z) (hzd : z ≤ d) (ha : 0 ≤ a) :
    d ^ (-a) ≤ z ^ (-a) := by
  rcases eq_or_lt_of_le ha with rfl | wsR
  · simp
  · have wrJ : -a < 0 := neg_lt_zero.mpr wsR
    have wbd : 0 < d := hz.trans_le hzd
    exact (Real.rpow_le_rpow_iff_of_neg wbd hz wrJ).mpr hzd
theorem wnc {N d : ℕ} (hd : d ∣ N) (u : (ZMod N)ˣ) (n : ℕ)
    (hu : (u : ZMod N) = (n : ZMod N)) (ψ : DirichletCharacter ℂ d) :
    (DirichletCharacter.changeLevel hd ψ) (u : ZMod N) = ψ (n : ZMod d) := by
  have h1 : (DirichletCharacter.changeLevel hd ψ) (u : ZMod N) =
      (DirichletCharacter.changeLevel hd ψ) u := rfl
  rw [h1, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd u, hu]
  rw [ZMod.cast_natCast hd]
noncomputable def wq {N : ℕ} (d : ℕ) (ψ : DirichletCharacter ℂ d) :
    DirichletCharacter ℂ N :=
  if hd : d ∣ N ∧ d ≠ 0 then
    have : NeZero d := ⟨hd.2⟩
    DirichletCharacter.changeLevel hd.1 ψ
  else 1
@[simp]
theorem wio {N d : ℕ} (hd : d ∣ N) (hd0 : d ≠ 0) (ψ : DirichletCharacter ℂ d) :
    wq (N := N) d ψ =
      have : NeZero d := ⟨hd0⟩
      DirichletCharacter.changeLevel hd ψ := by
  dsimp [wq]
  simp [hd, hd0]
theorem wws {N d : ℕ} (hd : d ∣ N) (hd0 : d ≠ 0)
    (u : (ZMod N)ˣ) (n : ℕ) (hu : (u : ZMod N) = (n : ZMod N)) (ψ : DirichletCharacter ℂ d) :
    (wq (N := N) d ψ) (u : ZMod N) = ψ (n : ZMod d) := by
  rw [wio hd hd0]
  exact wnc hd u n hu ψ
theorem woQ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ((wbJ.wfu ℂ N) χ).1.1 = χ.conductor := rfl
theorem woR {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ ≠ 1 ↔ 1 < ((wbJ.wfu ℂ N) χ).1.1 := by
  rw [woQ]
  have hne : χ ≠ 1 ↔ χ.conductor ≠ 1 :=
    (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).not
  rw [hne]
  have hpos : 0 < χ.conductor :=
    Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  omega
noncomputable def wla {N : ℕ} [NeZero N] :
    {χ : DirichletCharacter ℂ N // χ ≠ 1} ≃
      {s : (Σ d : {d : ℕ // d ∈ Nat.divisors N}, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) //
        1 < s.1.1} :=
  Equiv.subtypeEquiv (wbJ.wfu ℂ N) (fun χ => woR χ)
noncomputable def wkZ {N : ℕ} :
    {s : (Σ d : {d : ℕ // d ∈ Nat.divisors N}, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) //
      1 < s.1.1} ≃
    (Σ d : {d : ℕ // d ∈ (Nat.divisors N).filter (1 < ·)},
      {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) where
  toFun s := ⟨⟨s.1.1.1, Finset.mem_filter.mpr ⟨s.1.1.2, s.2⟩⟩, s.1.2⟩
  invFun t := ⟨⟨⟨t.1.1, (Finset.mem_filter.mp t.1.2).1⟩, t.2⟩, (Finset.mem_filter.mp t.1.2).2⟩
  left_inv := by
    rintro ⟨⟨⟨d, hd⟩, ⟨ψ, hψ⟩⟩, hlt⟩
    rfl
  right_inv := by
    rintro ⟨⟨d, hd⟩, ⟨ψ, hψ⟩⟩
    rfl
noncomputable def wdY {N : ℕ} [NeZero N] :
    {χ : DirichletCharacter ℂ N // χ ≠ 1} ≃
    (Σ d : {d : ℕ // d ∈ (Nat.divisors N).filter (1 < ·)},
      {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) :=
  wla.trans wkZ
@[simp]
theorem wwM {N : ℕ} [NeZero N]
    (t : Σ d : {d : ℕ // d ∈ (Nat.divisors N).filter (1 < ·)},
      {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) :
    (wdY.symm t).1 = wq t.1.1 t.2.1 := by
  dsimp [wdY, wla, wkZ]
  have wH : t.1.1 ∣ N :=
    Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter t.1.1 t.1.2)
  have wbd : 1 < t.1.1 := (Finset.mem_filter.mp t.1.2).2
  have wtj : t.1.1 ≠ 0 := by omega
  rw [wio wH wtj]
  rfl
theorem wzf {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (g : DirichletCharacter ℂ N → M) :
    (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ N)), g χ) =
      ∑ d ∈ (Nat.divisors N).filter (1 < ·),
        ∑ ψ ∈ ww d,
          g (wq d ψ) := by
  let e_compl : {χ : DirichletCharacter ℂ N // χ ≠ 1} ≃
      ({1}ᶜ : Finset (DirichletCharacter ℂ N)) :=
    Equiv.subtypeEquivRight (fun χ => by simp)
  rw [wgd]
  have h1 : (∑ χ : {χ // χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ N))}, g χ.1) =
      ∑ χ : {χ : DirichletCharacter ℂ N // χ ≠ 1}, g χ.1 := by
    have h_eq : ∀ a : {χ : DirichletCharacter ℂ N // χ ≠ 1}, g a.1 = g (e_compl a).1 := by
      intro ⟨a, ha⟩
      rfl
    exact (Fintype.sum_equiv e_compl (fun a => g a.1) (fun b => g b.1) h_eq).symm
  rw [h1]
  have h2 : (∑ χ : {χ : DirichletCharacter ℂ N // χ ≠ 1}, g χ.1) =
      ∑ t : (Σ d : {d : ℕ // d ∈ (Nat.divisors N).filter (1 < ·)},
        {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
        g (wq t.1.1 t.2.1) := by
    have h_eq : ∀ a : {χ : DirichletCharacter ℂ N // χ ≠ 1},
        g a.1 = g (wq (wdY a).1.1 (wdY a).2.1) := by
      intro a
      have wkd := wwM (wdY a)
      rw [Equiv.symm_apply_apply] at wkd
      rw [← wkd]
    exact Fintype.sum_equiv wdY _ _ h_eq
  rw [h2, Fintype.sum_sigma]
  have wrj (d : {d : ℕ // d ∈ (Nat.divisors N).filter (1 < ·)}) :
      (∑ ψ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}, g (wq d.1 ψ.1)) =
        ∑ ψ ∈ ww d.1, g (wq d.1 ψ) := by
    have wbd : 0 < d.1 := by
      have := (Finset.mem_filter.mp d.2).2
      omega
    exact wzm wbd (fun ψ => g (wq d.1 ψ))
  simp_rw [wrj]
  exact (wgd ((Nat.divisors N).filter (1 < ·))
    (fun d => ∑ ψ ∈ ww d, g (wq d ψ))).symm
noncomputable def wdF {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (f : (ZMod N)ˣ → ℂ) (w : ι → ℂ) (n : ι → ℕ) : ℂ :=
  ∑ d ∈ (Nat.divisors N).filter (1 < ·),
    ∑ ψ ∈ ww d,
      wr f (wq d ψ) * (∑ i, w i * ψ (n i : ZMod d))
theorem wwN {N : ℕ} [NeZero N]
    {ι : Type*} [Fintype ι] (f : (ZMod N)ˣ → ℂ) (w : ι → ℂ) (p : ι → (ZMod N)ˣ) (n : ι → ℕ)
    (hpn : ∀ i, (p i : ZMod N) = (n i : ZMod N)) :
    wfV f w p = wdF f w n := by
  dsimp [wfV, wdF]
  rw [wzf (fun χ => wr f χ * (∑ i, w i * χ (p i : ZMod N)))]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro ψ hψ
  have wH : d ∣ N := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
  have wcr : 1 < d := (Finset.mem_filter.mp hd).2
  have hd0 : d ≠ 0 := by omega
  have hinner : (∑ i, w i * (wq d ψ) (p i : ZMod N)) = ∑ i, w i * ψ (n i : ZMod d) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [wws wH hd0 (p i) (n i) (hpn i) ψ]
  rw [hinner]
theorem wAz {N : ℕ} [NeZero N]
    {ι : Type*} [Fintype ι] (f : (ZMod N)ˣ → ℂ) (w : ι → ℂ) (p : ι → (ZMod N)ˣ) (n : ι → ℕ)
    (hpn : ∀ i, (p i : ZMod N) = (n i : ZMod N)) :
    (∑ i, w i * f (p i)) =
      Local.wc f * (∑ i, w i) + wdF f w n := by
  rw [wAy f w p,
      wwN f w p n hpn]
theorem wwQ {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (f : (ZMod N)ˣ → ℂ) (w : ι → ℂ) (n : ι → ℕ) :
    ‖wdF f w n‖ ≤
      ∑ d ∈ (Nat.divisors N).filter (1 < ·),
        ∑ ψ ∈ ww d,
          ‖wr f (wq d ψ)‖ * ‖∑ i, w i * ψ (n i : ZMod d)‖ := by
  dsimp [wdF]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro d hd
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro ψ hψ
  rw [norm_mul]
def wv (X : ℝ) : Type :=
  {p : ℕ // p ∈ (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime}
noncomputable instance (X : ℝ) : Fintype (wv X) :=
  show Fintype {p : ℕ // p ∈ (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime} from inferInstance
theorem wxg {N : ℕ} [NeZero N]
    (f : (ZMod N)ˣ → ℂ) (X : ℝ)
    (u : wv X → (ZMod N)ˣ)
    (hu : ∀ p : wv X, (u p : ZMod N) = (p.1 : ZMod N)) :
    (∑ p : wv X, (Real.log p.1 : ℂ) * f (u p)) =
      Local.wc f * (∑ p : wv X, (Real.log p.1 : ℂ)) +
      wdF f (fun (p : wv X) => (Real.log p.1 : ℂ)) (fun (p : wv X) => p.1) :=
  wAz f _ u (fun (p : wv X) => p.1) hu
end Erdos1059
end
namespace Erdos1059.Analytic
noncomputable def wbk (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊), Real.log p
noncomputable def wfY (X : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)

noncomputable def wdd [Fact H1] : ℝ := Classical.choose (Fact.out : H1)
theorem wlf [Fact H1] : 0 < wdd :=
  (Classical.choose_spec (Fact.out : H1)).1
theorem wxo [Fact H1]
    {X : ℝ} (hX : 3 ≤ X) {Q : ℕ} (hQ : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 50)) :
    ∑ q ∈ Finset.Ioc 0 Q, ∑ ψ ∈ Erdos1059.ww q,
      ‖wfY X q ψ‖ ≤
        wdd * X * Real.log X ^ 4 :=
  (Classical.choose_spec (Fact.out : H1)).2 X hX Q hQ
end Erdos1059.Analytic

-- PrimeAverages
section
open scoped BigOperators Classical
open Erdos1059
open Erdos1059.Parameters
namespace Erdos1059.Analytic
theorem wAA {X : ℝ} (hx : 0 < x X) :
    (z X) ^ (-(9 : ℝ) / 10) * (x X) ^ (4 : ℝ) = (x X) ^ (-(86 : ℝ)) := by
  unfold z
  have wwi : (x X ^ 100 : ℝ) = (x X) ^ (100 : ℝ) := by
    exact (Real.rpow_natCast (x X) 100).symm
  rw [wwi]
  rw [← Real.rpow_mul hx.le]
  have h2 : (100 : ℝ) * (-(9 : ℝ) / 10) = -90 := by norm_num
  rw [h2]
  rw [← Real.rpow_add hx]
  have h3 : (-90 : ℝ) + 4 = -86 := by norm_num
  rw [h3]
theorem woF {X : ℝ} (hX : 0 ≤ X) :
    ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 50) := by
  have weL : 0 ≤ D X := by
    unfold D
    positivity
  have wBn : (⌊D X⌋₊ : ℝ) ≤ D X := Nat.floor_le weL
  have wtR : ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) = (⌊D X⌋₊ : ℝ) ^ 2 := by
    push_cast
    ring
  rw [wtR]
  have wil : (⌊D X⌋₊ : ℝ) ^ 2 ≤ (D X) ^ 2 := by
    nlinarith
  refine wil.trans ?_
  unfold D
  rw [← Real.rpow_two]
  rw [← Real.rpow_mul hX]
  have : (1 : ℝ) / 100 * 2 = 1 / 50 := by norm_num
  rw [this]
theorem wzi (X : ℝ) :
    (∑ p : wv X, Real.log (p.1 : ℝ)) = wbk X := by
  unfold wbk wv
  have h := (wgd ((Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime)
    (fun p => Real.log (p : ℝ))).symm
  exact h
theorem wzh (X : ℝ) :
    (∑ p : wv X, (Real.log (p.1 : ℝ) : ℂ)) = (wbk X : ℂ) := by
  rw [← Complex.ofReal_sum]
  congr 1
  exact wzi X
theorem wxf {N : ℕ} [NeZero N]
    (f : (ZMod N)ˣ → ℂ) (X : ℝ)
    (u : wv X → (ZMod N)ˣ)
    (hu : ∀ p : wv X, (u p : ZMod N) = (p.1 : ZMod N)) :
    (∑ p : wv X, (Real.log p.1 : ℂ) * f (u p)) -
      (wbk X : ℂ) * Local.wc f =
      wdF f (fun (p : wv X) => (Real.log p.1 : ℂ)) (fun (p : wv X) => p.1) := by
  have hexp := wxg f X u hu
  rw [wzh] at hexp
  rw [hexp, mul_comm (Local.wc f), add_sub_cancel_left]
theorem woa (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℝ) (hzP : ∀ p ∈ P, z ≤ (p : ℝ))
    (d : ℕ) (hd : d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·)) :
    z ≤ (d : ℝ) := by
  have wbA : 0 < ∏ p ∈ P, p := by
    apply Finset.prod_pos
    intro p hp
    exact (hP p hp).pos
  have wkj : 1 < d := (Finset.mem_filter.mp hd).2
  have wH : d ∣ ∏ p ∈ P, p := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
  let q := d.minFac
  have wK : q.Prime := Nat.minFac_prime (ne_of_gt wkj)
  have wuQ : q ∣ d := Nat.minFac_dvd d
  have weS : q ∣ ∏ p ∈ P, p := dvd_trans wuQ wH
  have weV : q ∈ P := by
    have wkr : q ∈ (∏ p ∈ P, p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨wK, weS, ne_of_gt wbA⟩
    rw [PrimeProducts.wcl hP] at wkr
    exact wkr
  have wwc : z ≤ (q : ℝ) := hzP q weV
  have wuU : q ≤ d := Nat.minFac_le (by omega)
  have wuV : (q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr wuU
  exact wwc.trans wuV
theorem wzg (X : ℝ) (r : ℕ) (ψ : DirichletCharacter ℂ r) :
    (∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod r)) =
      wfY X r ψ := by
  unfold wfY wv
  have h := (wgd ((Finset.Ioc ⌊2 * X⌋₊ ⌊3 * X⌋₊).filter Nat.Prime)
    (fun p => (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r))).symm
  rw [h]
  apply Finset.sum_congr rfl
  intro p _hp
  ring
theorem wxp [Fact H1] {X : ℝ} (hX : 3 ≤ X) :
    ∑ r ∈ Finset.Ioc 0 (⌊D X⌋₊ ^ 2),
      ∑ ψ ∈ ww r,
        ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod r)‖ ≤
          wdd * X * (x X) ^ 4 := by
  have wbq : ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 50) := woF (by linarith)
  have weE : (∑ r ∈ Finset.Ioc 0 (⌊D X⌋₊ ^ 2),
      ∑ ψ ∈ ww r,
        ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod r)‖) =
      ∑ r ∈ Finset.Ioc 0 (⌊D X⌋₊ ^ 2),
        ∑ ψ ∈ ww r,
          ‖wfY X r ψ‖ := by
    apply Finset.sum_congr rfl
    intro r _hr
    apply Finset.sum_congr rfl
    intro ψ _hψ
    rw [wzg]
  rw [weE]
  exact wxo hX wbq
theorem wxl {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    [instN : NeZero (∏ p ∈ P, p)]
    (X : ℝ) (hX1 : 1 < X)
    (hzP : ∀ p ∈ P, z X ≤ (p : ℝ))
    (f : (ZMod (∏ p ∈ P, p))ˣ → ℂ)
    (u : wv X → (ZMod (∏ p ∈ P, p))ˣ)
    (hu : ∀ p : wv X, (u p : ZMod (∏ p ∈ P, p)) = (p.1 : ZMod (∏ p ∈ P, p)))
    (M : ℝ) (hM : 0 ≤ M)
    (wbX : ∀ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·), ∀ ψ ∈ ww d,
      ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) → wr f (wq d ψ) = 0)
    (wG : ∀ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·), ∀ ψ ∈ ww d,
      (d : ℝ) ≤ ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) →
      ‖wr f (wq d ψ)‖ ≤ M * (d : ℝ) ^ (-(9 : ℝ) / 10))
    (C_MV : ℝ) (_hC_MV : 0 ≤ C_MV)
    (wcA : ∑ r ∈ Finset.Ioc 0 (⌊D X⌋₊ ^ 2),
      ∑ ψ ∈ ww r,
        ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod r)‖ ≤
          C_MV * X * (x X) ^ 4) :
    ‖(∑ p : wv X, (Real.log p.1 : ℂ) * f (u p)) -
      (wbk X : ℂ) * Local.wc f‖ ≤
      C_MV * M * X * (x X) ^ (-(86 : ℝ)) := by
  have wcs : 0 < x X := by
    unfold x
    exact Real.log_pos hX1
  have wcG : 0 < z X := by
    unfold z
    exact pow_pos wcs 100
  have wdQ := wxf f X u hu
  rw [wdQ]
  let Q_nat := ⌊D X⌋₊ ^ 2
  let Q : ℝ := (Q_nat : ℝ)
  have wwh : 0 ≤ (z X) ^ (-(9 : ℝ) / 10) := by positivity
  have wjE : 0 ≤ M * (z X) ^ (-(9 : ℝ) / 10) := mul_nonneg hM wwh
  have wdr : ∀ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·),
      (∑ ψ ∈ ww d,
        ‖wr f (wq d ψ)‖ * ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod d)‖) ≤
      if (d : ℝ) ≤ Q then
        (M * (z X) ^ (-(9 : ℝ) / 10)) * ∑ ψ ∈ ww d,
          ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod d)‖
      else 0 := by
    intro d hd
    split_ifs with hdQ
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ψ hψ
      have hzd := woa P hP (z X) hzP d hd
      have wex := wG d hd ψ hψ hdQ
      have wqD : (d : ℝ) ^ (-(9 : ℝ) / 10) ≤ (z X) ^ (-(9 : ℝ) / 10) := by
        have wti : -(9 : ℝ) / 10 = -((9 : ℝ) / 10) := by ring
        rw [wti]
        exact wyq wcG hzd (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have wqy : ‖wr f (wq d ψ)‖ ≤ M * (z X) ^ (-(9 : ℝ) / 10) :=
        wex.trans (mul_le_mul_of_nonneg_left wqD hM)
      exact mul_le_mul_of_nonneg_right wqy (norm_nonneg _)
    · have hdQ' : Q < (d : ℝ) := not_le.mp hdQ
      have h0 : ∀ ψ ∈ ww d, wr f (wq d ψ) = 0 :=
        fun ψ hψ => wbX d hd ψ hψ hdQ'
      have wso : (∑ ψ ∈ ww d,
          ‖wr f (wq d ψ)‖ * ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod d)‖) = 0 := by
        apply Finset.sum_eq_zero
        intro ψ hψ
        rw [h0 ψ hψ, norm_zero, zero_mul]
      rw [wso]
  have wqo :
      (∑ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·),
        ∑ ψ ∈ ww d,
          ‖wr f (wq d ψ)‖ * ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod d)‖) ≤
      ∑ d ∈ ((Nat.divisors (∏ p ∈ P, p)).filter (1 < ·)).filter (fun (d : ℕ) => (d : ℝ) ≤ Q),
        (M * (z X) ^ (-(9 : ℝ) / 10)) * ∑ ψ ∈ ww d,
          ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod d)‖ := by
    refine (Finset.sum_le_sum wdr).trans ?_
    rw [← Finset.sum_filter]
  have wbh :
      ((Nat.divisors (∏ p ∈ P, p)).filter (1 < ·)).filter (fun (d : ℕ) => (d : ℝ) ≤ Q) ⊆
      Finset.Ioc 0 Q_nat := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_filter] at hd
    have wkj : 1 < d := hd.1.2
    have wbd : 0 < d := by omega
    have wtg : (d : ℝ) ≤ (Q_nat : ℝ) := hd.2
    have wth : d ≤ Q_nat := by exact_mod_cast wtg
    exact Finset.mem_Ioc.mpr ⟨wbd, wth⟩
  have wqR :
      (∑ d ∈ ((Nat.divisors (∏ p ∈ P, p)).filter (1 < ·)).filter (fun (d : ℕ) => (d : ℝ) ≤ Q),
        (M * (z X) ^ (-(9 : ℝ) / 10)) * ∑ ψ ∈ ww d,
          ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod d)‖) ≤
      ∑ r ∈ Finset.Ioc 0 Q_nat,
        (M * (z X) ^ (-(9 : ℝ) / 10)) * ∑ ψ ∈ ww r,
          ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod r)‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg wbh
    intro r hr _hnot
    apply mul_nonneg wjE
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine (wwQ f (fun (p : wv X) => (Real.log p.1 : ℂ)) (fun p => p.1)).trans ?_
  refine wqo.trans ?_
  refine wqR.trans ?_
  rw [← Finset.mul_sum]
  have wrH := mul_le_mul_of_nonneg_left wcA wjE
  refine wrH.trans ?_
  have h_id := wAA wcs
  have wrI : (x X) ^ 4 = (x X) ^ (4 : ℝ) := (Real.rpow_natCast (x X) 4).symm
  have wbV : M * (z X) ^ (-(9 : ℝ) / 10) * (C_MV * X * (x X) ^ 4) =
      C_MV * M * X * ((z X) ^ (-(9 : ℝ) / 10) * (x X) ^ (4 : ℝ)) := by
    rw [wrI]
    ring
  rw [wbV]
  exact le_of_eq (congrArg (fun t => C_MV * M * X * t) h_id)
theorem wxm {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    [instN : NeZero (∏ p ∈ P, p)]
    (X : ℝ) (hX1 : 1 < X)
    (hzP : ∀ p ∈ P, z X ≤ (p : ℝ))
    (f_real : (ZMod (∏ p ∈ P, p))ˣ → ℝ)
    (u : wv X → (ZMod (∏ p ∈ P, p))ˣ)
    (hu : ∀ p : wv X, (u p : ZMod (∏ p ∈ P, p)) = (p.1 : ZMod (∏ p ∈ P, p)))
    (M : ℝ) (hM : 0 ≤ M)
    (wbX : ∀ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·), ∀ ψ ∈ ww d,
      ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
      wr (fun x => (f_real x : ℂ)) (wq d ψ) = 0)
    (wG : ∀ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·), ∀ ψ ∈ ww d,
      (d : ℝ) ≤ ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) →
      ‖wr (fun x => (f_real x : ℂ)) (wq d ψ)‖ ≤ M * (d : ℝ) ^ (-(9 : ℝ) / 10))
    (C_MV : ℝ) (_hC_MV : 0 ≤ C_MV)
    (wcA : ∑ r ∈ Finset.Ioc 0 (⌊D X⌋₊ ^ 2),
      ∑ ψ ∈ ww r,
        ‖∑ p : wv X, (Real.log p.1 : ℂ) * ψ (p.1 : ZMod r)‖ ≤
          C_MV * X * (x X) ^ 4) :
    |∑ p : wv X, Real.log p.1 * f_real (u p) -
      wbk X * Local.wc f_real| ≤
      C_MV * M * X * (x X) ^ (-(86 : ℝ)) := by
  let f : (ZMod (∏ p ∈ P, p))ˣ → ℂ := fun x => (f_real x : ℂ)
  have whd := wxl hP X hX1 hzP f u hu M hM wbX wG C_MV _hC_MV wcA
  have wcT : (∑ p : wv X, (Real.log p.1 : ℂ) * f (u p)) =
      ((∑ p : wv X, Real.log p.1 * f_real (u p) : ℝ) : ℂ) := by
    push_cast
    rfl
  have wev : Local.wc f = ((Local.wc f_real : ℝ) : ℂ) := by
    unfold Local.wc
    push_cast
    rfl
  rw [wcT, wev] at whd
  have wdQ : ((∑ p : wv X, Real.log p.1 * f_real (u p) : ℝ) : ℂ) -
      (wbk X : ℂ) * ((Local.wc f_real : ℝ) : ℂ) =
      (((∑ p : wv X, Real.log p.1 * f_real (u p)) -
        wbk X * Local.wc f_real : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [wdQ, Complex.norm_real] at whd
  exact whd
theorem wlg [Fact H1] (X : ℝ) (hX : 3 ≤ X)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    [instN : NeZero (∏ p ∈ P, p)]
    (hzP : ∀ p ∈ P, z X ≤ (p : ℝ))
    (f_real : (ZMod (∏ p ∈ P, p))ˣ → ℝ)
    (u : wv X → (ZMod (∏ p ∈ P, p))ˣ)
    (hu : ∀ p : wv X, (u p : ZMod (∏ p ∈ P, p)) = (p.1 : ZMod (∏ p ∈ P, p)))
    (M : ℝ) (hM : 0 ≤ M)
    (wbX : ∀ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·), ∀ ψ ∈ ww d,
      ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
      wr (fun x => (f_real x : ℂ)) (wq d ψ) = 0)
    (wG : ∀ d ∈ (Nat.divisors (∏ p ∈ P, p)).filter (1 < ·), ∀ ψ ∈ ww d,
      (d : ℝ) ≤ ((⌊D X⌋₊ ^ 2 : ℕ) : ℝ) →
      ‖wr (fun x => (f_real x : ℂ)) (wq d ψ)‖ ≤ M * (d : ℝ) ^ (-(9 : ℝ) / 10)) :
    |∑ p : wv X, Real.log p.1 * f_real (u p) -
      wbk X * Local.wc f_real| ≤
      wdd * M * X * (x X) ^ (-(86 : ℝ)) := by
  have hX1 : 1 < X := by linarith
  have wU := wlf
  have wcA := wxp hX
  exact wxm hP X hX1 hzP f_real u hu M hM wbX wG
    wdd wU.le wcA
end Erdos1059.Analytic
end

-- PrimeMomentComparison
section
open scoped BigOperators Classical
open Filter Topology
open Erdos1059.SieveConstruction (R_nat wbz)
namespace Erdos1059.PrimeMomentComparison
theorem woT {X M μ S E_prime A : ℝ} {k : ℕ}
    (hM : X / 2 ≤ M) (hμ : (1 / 2 : ℝ) * A ^ k ≤ μ)
    (hS : M * μ - E_prime ≤ S)
    (hE : E_prime ≤ (1 / 8 : ℝ) * X * A ^ k)
    (hX : 0 ≤ X) (hA : 0 ≤ A) :
    (1 / 8 : ℝ) * X * A ^ k ≤ S := by
  have hAk : 0 ≤ A ^ k := pow_nonneg hA k
  have hX2 : 0 ≤ X / 2 := by linarith
  have wrF : 0 ≤ (1 / 2 : ℝ) * A ^ k := mul_nonneg (by norm_num) hAk
  have wgM : 0 ≤ M := le_trans hX2 hM
  have wcB : (1 / 4 : ℝ) * X * A ^ k ≤ M * μ := by
    calc
      (1 / 4 : ℝ) * X * A ^ k = (X / 2) * ((1 / 2 : ℝ) * A ^ k) := by ring
      _ ≤ M * μ := mul_le_mul hM hμ wrF wgM
  calc
    (1 / 8 : ℝ) * X * A ^ k = (1 / 4 : ℝ) * X * A ^ k - (1 / 8 : ℝ) * X * A ^ k := by ring
    _ ≤ M * μ - E_prime := by linarith
    _ ≤ S := hS
theorem woU {X M μ_i S_i E_i A C₀ E tail₀ tail₁ : ℝ} {k : ℕ}
    (hM : M ≤ 5 * X) (hμ : μ_i ≤ C₀ * A ^ k * tail₀)
    (hS : S_i ≤ M * μ_i + E_i)
    (hE : E_i ≤ E * X * A ^ k * tail₁)
    (hX : 0 ≤ X) (hAk : 0 ≤ A ^ k) (hC₀ : 0 ≤ C₀) (htail₀ : 0 ≤ tail₀)
    (wAO : 0 ≤ E) (htail₁ : 0 ≤ tail₁)
    (wwj : 0 ≤ μ_i) :
    S_i ≤ (5 * C₀ + E) * X * A ^ k * (tail₀ + tail₁) := by
  have wcB : M * μ_i ≤ 5 * C₀ * X * A ^ k * tail₀ := by
    calc
      M * μ_i ≤ (5 * X) * (C₀ * A ^ k * tail₀) := mul_le_mul hM hμ wwj (by positivity)
      _ = 5 * C₀ * X * A ^ k * tail₀ := by ring
  calc
    S_i ≤ M * μ_i + E_i := hS
    _ ≤ 5 * C₀ * X * A ^ k * tail₀ + E * X * A ^ k * tail₁ := by linarith
    _ ≤ (5 * C₀ + E) * X * A ^ k * (tail₀ + tail₁) := by
      have : (5 * C₀ + E) * X * A ^ k * (tail₀ + tail₁) =
        5 * C₀ * X * A ^ k * tail₀ + E * X * A ^ k * tail₁ +
        (5 * C₀ * X * A ^ k * tail₁ + E * X * A ^ k * tail₀) := by ring
      rw [this]
      have hpos1 : 0 ≤ 5 * C₀ * X * A ^ k * tail₁ := by positivity
      have hpos2 : 0 ≤ E * X * A ^ k * tail₀ := by positivity
      linarith
theorem woj (E : ℝ) :
    ∀ᶠ X in atTop, E * (Parameters.x X) ^ (-(86 : ℝ)) ≤ 1 / 8 := by
  have wbq : Tendsto (fun X ↦ (Parameters.x X) ^ (-(86 : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 86)
    exact h.comp Parameters.wbl
  have weC : Tendsto (fun X ↦ E * (Parameters.x X) ^ (-(86 : ℝ))) atTop (𝓝 (E * 0)) :=
    wbq.const_mul E
  rw [MulZeroClass.mul_zero] at weC
  have h_lt : (0 : ℝ) < 1 / 8 := by norm_num
  exact (weC.eventually_lt_const h_lt).mono fun X hX => hX.le
theorem wzu (X : ℝ) :
    Parameters.wM X =
      (Real.exp (-Parameters.u X / 2) + (Real.log (Parameters.D X) / Parameters.z X) ^ 2) +
      (Parameters.x X) ^ (-(86 : ℝ)) := by
  unfold Parameters.wM
  ring
theorem wyb (X : ℝ) :
    0 ≤ Real.exp (-Parameters.u X / 2) + (Real.log (Parameters.D X) / Parameters.z X) ^ 2 := by
  have h1 : 0 ≤ Real.exp (-Parameters.u X / 2) := (Real.exp_pos _).le
  have h2 : 0 ≤ (Real.log (Parameters.D X) / Parameters.z X) ^ 2 := sq_nonneg _
  linarith
theorem wzO {X : ℝ} (hX : 1 < X) :
    0 ≤ (Parameters.x X) ^ (-(86 : ℝ)) := by
  have hx : 0 < Parameters.x X := by
    unfold Parameters.x
    exact Real.log_pos hX
  exact (Real.rpow_pos_of_pos hx _).le
theorem wmj {k : ℕ} {X : ℝ} (hX : 0 ≤ X) (h : Fin k → ℕ)
    (wcp : ∀ i : Fin k, (h i : ℝ) ≤ X) :
    ∀ p ∈ wz X, ∀ i : Fin k,
      (R_nat X h p) ^ 2 * (if bad (SieveConstruction.P X h) p (h i) then (1 : ℝ) else 0) ≤
        (wbz X h i p) ^ 2 := by
  intro p hp i
  by_cases hbad : bad (SieveConstruction.P X h) p (h i)
  · simp only [hbad, ↓reduceIte, mul_one]
    by_cases hcond : p.Prime ∧ Parameters.y X < (p : ℝ)
    · have hR : R_nat X h p = SieveConstruction.R X h (SieveConstruction.wbj X h hcond.1 hcond.2) := by
        dsimp [R_nat]
        rw [dif_pos hcond]
      have hRi : wbz X h i p = SieveConstruction.Ri X h i (SieveConstruction.wbj X h hcond.1 hcond.2) := by
        dsimp [wbz]
        rw [dif_pos hcond]
      rw [hR, hRi]
      have wY : p.Prime := hcond.1
      have wV : Parameters.y X < (p : ℝ) := hcond.2
      have wuG : 2 * X < (p : ℝ) := wef hX hp
      have h_le : h i ≤ p := by
        have : (h i : ℝ) < (p : ℝ) := by
          calc
            (h i : ℝ) ≤ X := wcp i
            _ ≤ 2 * X := by linarith
            _ < (p : ℝ) := wuG
        exact Nat.le_of_lt (Nat.cast_lt.mp this)
      have weP : ∀ q ∈ SieveConstruction.P X h, ¬(q ∣ (p - h i)) := hbad
      exact SieveConstruction.wmk X h i wY wV h_le weP
    · have hR : R_nat X h p = 0 := by
        dsimp [R_nat]
        rw [dif_neg hcond]
      have hRi : wbz X h i p = 0 := by
        dsimp [wbz]
        rw [dif_neg hcond]
      rw [hR, hRi]
  · simp only [hbad, ↓reduceIte, MulZeroClass.mul_zero, sq_nonneg]
structure wiJ (X : ℝ) {k : ℕ} (h : Fin k → ℕ) (a C A : ℝ) where
  hA : 1 ≤ A
  lower_bound : a * X * A ^ k ≤ ∑ p ∈ wz X, Real.log (p : ℝ) * (R_nat X h p) ^ 2
  upper_bound : ∀ i : Fin k, ∑ p ∈ wz X, Real.log (p : ℝ) * (wbz X h i p) ^ 2 ≤
    C * X * A ^ k * Parameters.wM X
structure wdH (X : ℝ) {k : ℕ} (h : Fin k → ℕ) (C₀ E A : ℝ) where
  hA : 1 ≤ A
  μ_princ : ℝ
  wkB : (1 / 2 : ℝ) * A ^ k ≤ μ_princ
  E_princ : ℝ
  wjC : E_princ ≤ E * X * A ^ k * (Parameters.x X) ^ (-(86 : ℝ))
  wka : (Analytic.wbk X) * μ_princ - E_princ ≤
    ∑ p ∈ wz X, Real.log (p : ℝ) * (R_nat X h p) ^ 2
  μ_res : Fin k → ℝ
  wkD : ∀ i, 0 ≤ μ_res i
  wkC : ∀ i, μ_res i ≤ C₀ * A ^ k *
    (Real.exp (-Parameters.u X / 2) + (Real.log (Parameters.D X) / Parameters.z X) ^ 2)
  E_res : Fin k → ℝ
  wjD : ∀ i, E_res i ≤ E * X * A ^ k * (Parameters.x X) ^ (-(86 : ℝ))
  wkb : ∀ i, ∑ p ∈ wz X, Real.log (p : ℝ) * (wbz X h i p) ^ 2 ≤
    (Analytic.wbk X) * μ_res i + E_res i
def wgg (k : ℕ) (A μ_princ : ℝ) : Prop :=
  (1 / 2 : ℝ) * A ^ k ≤ μ_princ
def wgh (X : ℝ) {k : ℕ} (C₀ A : ℝ) (μ_res : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ μ_res i) ∧
  (∀ i, μ_res i ≤ C₀ * A ^ k *
    (Real.exp (-Parameters.u X / 2) + (Real.log (Parameters.D X) / Parameters.z X) ^ 2))
def wdI (X : ℝ) {k : ℕ} (h : Fin k → ℕ) (E A : ℝ)
    (μ_princ : ℝ) (μ_res : Fin k → ℝ) : Prop :=
  |(∑ p ∈ wz X, Real.log (p : ℝ) * (R_nat X h p) ^ 2) - (Analytic.wbk X) * μ_princ| ≤
    E * X * A ^ k * (Parameters.x X) ^ (-(86 : ℝ)) ∧
  ∀ i : Fin k,
    |(∑ p ∈ wz X, Real.log (p : ℝ) * (wbz X h i p) ^ 2) - (Analytic.wbk X) * μ_res i| ≤
      E * X * A ^ k * (Parameters.x X) ^ (-(86 : ℝ))
noncomputable def wdH.wwV
    {X : ℝ} {k : ℕ} {h : Fin k → ℕ} {C₀ E A : ℝ}
    (hA : 1 ≤ A) {μ_princ : ℝ} {μ_res : Fin k → ℝ}
    (wrU : wgg k A μ_princ)
    (wjW : wgh X C₀ A μ_res)
    (wke : wdI X h E A μ_princ μ_res) :
    wdH X h C₀ E A where
  hA := hA
  μ_princ := μ_princ
  wkB := wrU
  E_princ := E * X * A ^ k * (Parameters.x X) ^ (-(86 : ℝ))
  wjC := le_refl _
  wka := by
    have wfE := wke.1
    rw [abs_le] at wfE
    linarith
  μ_res := μ_res
  wkD := wjW.1
  wkC := wjW.2
  E_res := fun _ => E * X * A ^ k * (Parameters.x X) ^ (-(86 : ℝ))
  wjD := fun _ => le_refl _
  wkb := by
    intro i
    have wfE := wke.2 i
    rw [abs_le] at wfE
    linarith
theorem wxd
    {X : ℝ} {k : ℕ} {h : Fin k → ℕ} {C₀ E A : ℝ}
    (hX : 1 < X) (hC₀ : 0 ≤ C₀) (hE : 0 ≤ E)
    (wgL : X / 2 ≤ Analytic.wbk X)
    (wgN : Analytic.wbk X ≤ 5 * X)
    (wgJ : E * (Parameters.x X) ^ (-(86 : ℝ)) ≤ 1 / 8)
    (w : wdH X h C₀ E A) :
    wiJ X h (1 / 8 : ℝ) (5 * C₀ + E) A where
  hA := w.hA
  lower_bound := by
    have hX0 : 0 ≤ X := by linarith
    have hA0 : 0 ≤ A := by linarith [w.hA]
    have hXAk : 0 ≤ X * A ^ k := mul_nonneg hX0 (pow_nonneg hA0 k)
    have wpB : w.E_princ ≤ (1 / 8 : ℝ) * X * A ^ k := by
      calc
        w.E_princ ≤ E * X * A ^ k * (Parameters.x X) ^ (-(86 : ℝ)) := w.wjC
        _ = (X * A ^ k) * (E * (Parameters.x X) ^ (-(86 : ℝ))) := by ring
        _ ≤ (X * A ^ k) * (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left wgJ hXAk
        _ = (1 / 8 : ℝ) * X * A ^ k := by ring
    exact woT wgL w.wkB w.wka wpB hX0 hA0
  upper_bound := by
    intro i
    have hX0 : 0 ≤ X := by linarith
    have hA0 : 0 ≤ A := by linarith [w.hA]
    have hAk : 0 ≤ A ^ k := pow_nonneg hA0 k
    have htail₀ : 0 ≤ Real.exp (-Parameters.u X / 2) + (Real.log (Parameters.D X) / Parameters.z X) ^ 2 :=
      wyb X
    have htail₁ : 0 ≤ (Parameters.x X) ^ (-(86 : ℝ)) := wzO hX
    have wjK := woU
      wgN (w.wkC i) (w.wkb i) (w.wjD i)
      hX0 hAk hC₀ htail₀ hE htail₁ (w.wkD i)
    rw [← wzu X] at wjK
    exact wjK
noncomputable def wyF
    {X : ℝ} (hX : 0 ≤ X) {k : ℕ} {h : Fin k → ℕ}
    (wcp : ∀ i : Fin k, (h i : ℝ) ≤ X)
    (wcz : ∀ q ∈ SieveConstruction.P X h, (q : ℝ) < X)
    {a C A : ℝ}
    (psb : wiJ X h a C A) :
    wiL X h a C A where
  P := SieveConstruction.P X h
  wb := fun _ hq => SieveConstruction.wW X h hq
  wcz := wcz
  R := R_nat X h
  Ri := wbz X h
  pointwise := wmj hX h wcp
  lower_bound := psb.lower_bound
  upper_bound := psb.upper_bound
noncomputable def wyE
    {X : ℝ} (hX : 1 < X) {k : ℕ} {h : Fin k → ℕ}
    (wcp : ∀ i : Fin k, (h i : ℝ) ≤ X)
    (wcz : ∀ q ∈ SieveConstruction.P X h, (q : ℝ) < X)
    {C₀ E A : ℝ} (hC₀ : 0 ≤ C₀) (hE : 0 ≤ E)
    (wgL : X / 2 ≤ Analytic.wbk X)
    (wgN : Analytic.wbk X ≤ 5 * X)
    (wgJ : E * (Parameters.x X) ^ (-(86 : ℝ)) ≤ 1 / 8)
    (w : wdH X h C₀ E A) :
    wiL X h (1 / 8 : ℝ) (5 * C₀ + E) A :=
  wyF (by linarith) wcp wcz
    (wxd hX hC₀ hE wgL wgN wgJ w)
theorem wgy {K : ℝ → ℕ}
    (hK : Asymptotics.IsLittleO Filter.atTop (fun X => (K X : ℝ)) Real.log) :
    ∀ᶠ X in atTop, ∀ k : ℕ, k ≤ K X → (k : ℝ) ≤ Real.log X := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have h_ev := (Asymptotics.isLittleO_iff.mp hK) h1
  have wru := Parameters.wgA
  filter_upwards [h_ev, wru] with X wjI wcs k hk
  simp only [Real.norm_eq_abs] at wjI
  have wrw : 0 ≤ Real.log X := wcs.le
  rw [abs_of_nonneg wrw] at wjI
  have wcE : (K X : ℝ) ≤ Real.log X := by
    have wfE : (K X : ℝ) ≤ |(K X : ℝ)| := le_abs_self _
    linarith
  have wud : (k : ℝ) ≤ (K X : ℝ) := Nat.cast_le.mpr hk
  exact wud.trans wcE
def wmp (K : ℝ → ℕ) (C₀ E : ℝ) : Prop :=
  0 ≤ C₀ ∧ 0 ≤ E ∧
  ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (k : ℕ), k ≤ K X →
    ∀ (h : Fin k → ℕ), Function.Injective h →
    (∀ i : Fin k, 1 ≤ h i ∧ (h i : ℝ) ≤ X) →
    ∃ A : ℝ, Nonempty (wdH X h C₀ E A)
end Erdos1059.PrimeMomentComparison
end

-- ConductorSupport
section
namespace Erdos1059
open Finset
theorem wed (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx wfP
  have wci : Nat.Prime x := hx
  have win : x ∣ ∏ p ∈ S, p := dvd_trans (dvd_mul_right x x) wfP
  have wfG := (Prime.dvd_finsetProd_iff wci.prime id).mp win
  rcases wfG with ⟨p, hpS, hxp⟩
  have heq : x = p := (((hS p hpS).dvd_iff_eq wci.ne_one).mp hxp).symm
  rw [heq] at wfP wci
  rw [← mul_prod_erase S _ hpS] at wfP
  have wux : p ∣ ∏ q ∈ S.erase p, q := by
    apply (mul_dvd_mul_iff_left wci.ne_zero).mp
    exact wfP
  have whr := (Prime.dvd_finsetProd_iff wci.prime id).mp wux
  rcases whr with ⟨q, hq, hpq⟩
  have wuJ : p = q := (((hS q (mem_of_mem_erase hq)).dvd_iff_eq wci.ne_one).mp hpq).symm
  exact (mem_erase.mp hq).1 wuJ.symm
theorem wwS {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {q : ℕ} (hq : q ∈ P) :
    ¬ q ∣ ∏ p ∈ P.erase q, p := by
  intro wcX
  have wii := hP q hq
  have h := (Prime.dvd_finsetProd_iff wii.prime id).mp wcX
  rcases h with ⟨p, wdw, hqp⟩
  have heq : q = p := (((hP p (mem_of_mem_erase wdw)).dvd_iff_eq wii.ne_one).mp hqp).symm
  subst heq
  exact (mem_erase.mp wdw).1 rfl
theorem woc {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {q : ℕ} (hq : q ∈ P) {c : ℕ} (hc : c ∣ ∏ p ∈ P, p) :
    c ∣ (∏ p ∈ P.erase q, p) ↔ ¬ q ∣ c := by
  have wii : Nat.Prime q := hP q hq
  have h_sq : Squarefree (∏ p ∈ P, p) := wed P hP
  have wcV : Squarefree c := h_sq.squarefree_of_dvd hc
  constructor
  · intro wsX hqc
    have wuR : q ∣ ∏ p ∈ P.erase q, p := dvd_trans hqc wsX
    exact wwS hP hq wuR
  · intro hqc
    have wrT : ∀ x, Nat.Prime x → (x ∣ c → x ∣ ∏ p ∈ P.erase q, p) := by
      intro x hx hxc
      have hxP : x ∣ ∏ p ∈ P, p := dvd_trans hxc hc
      have wvR := (Prime.dvd_finsetProd_iff hx.prime id).mp hxP
      rcases wvR with ⟨p, hpP, hxp⟩
      have heq : x = p := (((hP p hpP).dvd_iff_eq hx.ne_one).mp hxp).symm
      subst heq
      have hne : x ≠ q := by
        rintro rfl
        exact hqc hxc
      have wvS : x ∈ P.erase q := mem_erase.mpr ⟨hne, hpP⟩
      exact (Prime.dvd_finsetProd_iff hx.prime id).mpr ⟨x, wvS, dvd_rfl⟩
    have wjQ : ∀ p ∈ P.erase q, Nat.Prime p := fun p hp => hP p (mem_of_mem_erase hp)
    have wAS : Squarefree (∏ p ∈ P.erase q, p) := wed _ wjQ
    rw [← Nat.prod_primeFactors_of_squarefree wcV]
    apply prod_dvd_prod_of_subset
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨wY, wdv, _⟩
    have wuv := wrT p wY wdv
    have wuB := (Prime.dvd_finsetProd_iff wY.prime id).mp wuv
    rcases wuB with ⟨r, hr, hpr⟩
    have heq : p = r := (((wjQ r hr).dvd_iff_eq wY.ne_one).mp hpr).symm
    subst heq
    exact hr
theorem wog {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : c ∣ ∏ p ∈ P, p) {S : Finset ℕ} (hSP : S ⊆ P)
    (wjP : ∀ q ∈ P, q ∣ c ↔ q ∈ S) :
    c = ∏ q ∈ S, q := by
  have h_sq : Squarefree (∏ p ∈ P, p) := wed P hP
  have wcV : Squarefree c := h_sq.squarefree_of_dvd hc
  have wsY : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hc0
    subst hc0
    have : (∏ p ∈ P, p) = 0 := Nat.eq_zero_of_zero_dvd hc
    have hpos : 0 < ∏ p ∈ P, p := prod_pos (fun p hp => (hP p hp).pos)
    exact (ne_of_gt hpos) this
  have wrc : c.primeFactors = S := by
    ext x
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨wci, hxc, _⟩
      have hxP : x ∣ ∏ p ∈ P, p := dvd_trans hxc hc
      have h := (Prime.dvd_finsetProd_iff wci.prime id).mp hxP
      rcases h with ⟨p, hpP, hxp⟩
      have heq : x = p := (((hP p hpP).dvd_iff_eq wci.ne_one).mp hxp).symm
      subst heq
      exact (wjP x hpP).mp hxc
    · intro hxS
      have hxP := hSP hxS
      have wci := hP x hxP
      have hxc := (wjP x hxP).mpr hxS
      exact ⟨wci, hxc, wsY.ne'⟩
  rw [← Nat.prod_primeFactors_of_squarefree wcV, wrc]
theorem wwo {S : Finset ℕ} (wdO : ∀ p ∈ S, Nat.Prime p)
    (a : ℤ) (wfG : ∀ p ∈ S, (p : ℤ) ∣ a) :
    (∏ p ∈ S, (p : ℤ)) ∣ a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hpS ih =>
    have wY : Nat.Prime p := wdO p (mem_insert_self p s)
    have wbM : ∀ q ∈ s, Nat.Prime q := fun q hq => wdO q (mem_insert_of_mem hq)
    rw [prod_insert hpS]
    have wdv : (p : ℤ) ∣ a := wfG p (mem_insert_self p s)
    have wvo : (∏ q ∈ s, (q : ℤ)) ∣ a := ih wbM (fun q hq => wfG q (mem_insert_of_mem hq))
    have wqC : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (wY.coprime_iff_not_dvd).mpr (fun h => hpS (by
        have heq : p = q := (((wbM q hq).dvd_iff_eq wY.ne_one).mp h).symm
        subst heq
        exact hq))
    have wrl : IsCoprime (p : ℤ) (∏ q ∈ s, (q : ℤ)) := by
      rw [← Nat.cast_prod]
      exact (Nat.isCoprime_iff_coprime).mpr wqC
    exact wrl.mul_dvd wdv wvo
theorem wAB {N : ℕ} [NeZero N] {S : Finset ℕ} (wdO : ∀ p ∈ S, Nat.Prime p)
    (hSN : ∀ p ∈ S, p ∣ N) (z : ZMod N)
    (hz : ∀ p (hp : p ∈ S), ZMod.castHom (hSN p hp) (ZMod p) z = 1) :
    ∀ d, d ∣ (∏ p ∈ S, p) → (hdN : d ∣ N) → ZMod.castHom hdN (ZMod d) z = 1 := by
  intro d hd hdN
  obtain rfl | hd0 := eq_or_ne d 0
  · have : (∏ p ∈ S, p) = 0 := Nat.eq_zero_of_zero_dvd hd
    exfalso
    have wU : 0 < ∏ p ∈ S, p := prod_pos (fun p hp => (wdO p hp).pos)
    exact (ne_of_gt wU) this
  have : NeZero d := ⟨hd0⟩
  let k : ℤ := z.val
  have hk : (k : ZMod N) = z := by
    change ((z.val : ℤ) : ZMod N) = z
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hk_p : ∀ p ∈ S, (p : ℤ) ∣ k - 1 := by
    intro p hp
    have : NeZero p := ⟨(wdO p hp).ne_zero⟩
    have hzp := hz p hp
    rw [← hk] at hzp
    rw [map_intCast] at hzp
    have h1 : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by push_cast; rfl
    rw [h1] at hzp
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 k p).mp hzp.symm
  have wrX : (∏ p ∈ S, (p : ℤ)) ∣ k - 1 :=
    wwo wdO (k - 1) hk_p
  have wtl : (d : ℤ) ∣ (∏ p ∈ S, (p : ℤ)) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_dvd_cast hd
  have wH : (d : ℤ) ∣ k - 1 := dvd_trans wtl wrX
  rw [← hk, map_intCast]
  have h1 : (1 : ZMod d) = ((1 : ℤ) : ZMod d) := by push_cast; rfl
  rw [h1]
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub 1 k d).mpr wH).symm
theorem wnb {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (z : ZMod c) :
    ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) z) =
      ZMod.castHom (dvd_trans hab hbc) (ZMod a) z := by
  rw [← RingHom.comp_apply, ZMod.castHom_comp]
section SupportEquiv
variable {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
variable (q : ℕ) (hq : q ∈ P)
theorem wkL
    (χ : DirichletCharacter ℂ (∏ q' : Subtype (· ∈ P), q'.val)) :
    wP (fun q' : Subtype (· ∈ P) => q'.val)
      (wcJ P hP) χ ⟨q, hq⟩ = 1 ↔
    ¬ q ∣ χ.conductor := by
  let ι := Subtype (· ∈ P)
  let a : ι → ℕ := fun q' => q'.val
  have coprime := wcJ P hP
  let N := ∏ q' : ι, a q'
  have wfC : N = ∏ p ∈ P, p := wiv P
  have wbA : 0 < N := by
    rw [wfC]
    exact prod_pos (fun p hp => (hP p hp).pos)
  have : NeZero N := ⟨ne_of_gt wbA⟩
  let q₀ : ι := ⟨q, hq⟩
  let d := ∏ p ∈ P.erase q, p
  have wtc : d ∣ ∏ p ∈ P, p := by
    rw [← mul_prod_erase P _ hq]
    exact dvd_mul_left d q
  have hdN : d ∣ N := by
    rw [wfC]
    exact wtc
  have wbd : 0 < d := prod_pos (fun p hp => (hP p (mem_of_mem_erase hp)).pos)
  have : NeZero d := ⟨ne_of_gt wbd⟩
  have wqS : χ.conductor ∣ d ↔ ¬ q ∣ χ.conductor := by
    have hc : χ.conductor ∣ ∏ p ∈ P, p := by
      rw [← wfC]
      exact DirichletCharacter.conductor_dvd_level χ
    exact woc hP hq hc
  have wqT : DirichletCharacter.FactorsThrough χ d ↔ χ.conductor ∣ d :=
    DirichletCharacter.mem_conductorSet_iff_conductor_dvd (χ := χ) hdN
  have wqU : DirichletCharacter.FactorsThrough χ d ↔ (ZMod.unitsMap hdN).ker ≤ χ.toUnitHom.ker :=
    DirichletCharacter.factorsThrough_iff_ker_unitsMap hdN
  have wro : wP a coprime χ q₀ = 1 ↔
      (ZMod.unitsMap hdN).ker ≤ χ.toUnitHom.ker := by
    constructor
    · intro wfJ u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
      rw [wjf a coprime χ u]
      have wcB : (∏ i : ι, (wP a coprime χ i)
          ((wbn a coprime u i : (ZMod (a i))ˣ) : ZMod (a i))) = ∏ i : ι, (1 : ℂ) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = q₀
        · subst hi
          rw [wfJ, MulChar.one_apply_coe]
        · have wdw : i.val ∈ P.erase q := by
            apply mem_erase.mpr
            refine ⟨?_, i.2⟩
            intro heq
            apply hi
            exact Subtype.ext heq
          have wtU : i.val ∣ d := Finset.dvd_prod_of_mem id wdw
          have hu_d : ZMod.castHom hdN (ZMod d) (u : ZMod N) = 1 := by
            have wkx := congr_arg Units.val hu
            rw [ZMod.unitsMap_val, Units.val_one] at wkx
            exact wkx
          have hu_i : ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (ZMod (a i)) (u : ZMod N) = 1 := by
            have wcq := wnb wtU hdN (u : ZMod N)
            rw [hu_d, map_one] at wcq
            exact wcq.symm
          have wjN := wgr a coprime u i
          rw [hu_i] at wjN
          have wsJ : wbn a coprime u i = 1 :=
            Units.ext (by rw [wjN, Units.val_one])
          rw [wsJ, Units.val_one, MulChar.map_one]
      rw [wcB, Finset.prod_const_one]
    · intro wrn
      rw [wwt]
      intro v
      let u := (wbn a coprime).symm (Pi.mulSingle q₀ v)
      have wvL : u ∈ (ZMod.unitsMap hdN).ker := by
        rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one]
        have hSN : ∀ p ∈ P.erase q, p ∣ N := by
          intro p hp
          have hpP : p ∈ P := mem_of_mem_erase hp
          have wuw : p ∣ ∏ r ∈ P, r := Finset.dvd_prod_of_mem id hpP
          rwa [← wfC] at wuw
        apply wAB (S := P.erase q)
          (fun p hp => hP p (mem_of_mem_erase hp))
          hSN (u : ZMod N) _ d dvd_rfl hdN
        intro p hp
        have wdw := mem_erase.mp hp
        have hpP : p ∈ P := wdw.2
        let j : ι := ⟨p, hpP⟩
        have wub : j ≠ q₀ := by
          intro heq
          have : j.val = q₀.val := congr_arg Subtype.val heq
          exact wdw.1 this
        have weH := wgr a coprime u j
        dsimp [u] at weH
        rw [(wbn a coprime).apply_symm_apply] at weH
        rw [Pi.mulSingle_eq_of_ne wub] at weH
        dsimp [a] at weH
        exact weH.symm
      exact wrn wvL
  rw [wro, ← wqU, wqT, wqS]
theorem wfq
    (χ : DirichletCharacter ℂ (∏ q' : Subtype (· ∈ P), q'.val)) :
    q ∣ χ.conductor ↔
    wP (fun q' : Subtype (· ∈ P) => q'.val)
      (wcJ P hP) χ ⟨q, hq⟩ ≠ 1 := by
  have h := wkL hP q hq χ
  exact ⟨fun hdvd h1 => (h.mp h1) hdvd, fun hne => Classical.byContradiction (fun wrK => hne (h.mpr wrK))⟩
end SupportEquiv
section ConductorFormula
open scoped Classical
variable {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
variable (χ : DirichletCharacter ℂ (∏ q' : Subtype (· ∈ P), q'.val))
noncomputable def wdX :
    (q : Subtype (· ∈ P)) → DirichletCharacter ℂ q.val :=
  wP (fun q' : Subtype (· ∈ P) => q'.val)
    (wcJ P hP) χ
noncomputable def wce : Finset ℕ :=
  haveI : ∀ q : Subtype (· ∈ P), NeZero q.val := fun q => ⟨(hP q.val q.2).ne_zero⟩
  wbR P (wdX hP χ)
theorem wnu :
    wce hP χ = P.filter (fun q => ∃ hq : q ∈ P, wdX hP χ ⟨q, hq⟩ ≠ 1) := by
  ext q
  simp only [wce, wbR, Finset.mem_filter]
theorem wcH (q : ℕ) :
    q ∈ wce hP χ ↔ q ∈ P ∧ q ∣ χ.conductor := by
  rw [wnu, mem_filter]
  constructor
  · rintro ⟨hqP, ⟨hqP', hne⟩⟩
    have heq : (⟨q, hqP'⟩ : Subtype (· ∈ P)) = ⟨q, hqP⟩ := Subtype.ext rfl
    rw [heq] at hne
    dsimp [wdX] at hne
    exact ⟨hqP, (wfq hP q hqP χ).mpr hne⟩
  · rintro ⟨hqP, hdvd⟩
    refine ⟨hqP, ⟨hqP, ?_⟩⟩
    dsimp [wdX]
    exact (wfq hP q hqP χ).mp hdvd
theorem wnw :
    wce hP χ = P.filter (fun q => q ∣ χ.conductor) := by
  ext q
  rw [wcH hP χ, mem_filter]
theorem wnA :
    χ.conductor ∣ ∏ p ∈ P, p := by
  have hdvd := DirichletCharacter.conductor_dvd_level χ
  have h_eq : (∏ p ∈ P, p) = ∏ q' : Subtype (· ∈ P), q'.val :=
    (wiv P).symm
  rw [h_eq]
  exact hdvd
theorem wgm :
    χ.conductor = ∏ q ∈ wce hP χ, q := by
  have wqP := wnA χ
  have wbh : wce hP χ ⊆ P := by
    intro q hq
    exact (wcH hP χ q).mp hq |>.1
  apply wog hP wqP wbh
  intro q hq
  rw [wcH hP χ q]
  exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
theorem wnv [_ha : ∀ q : Subtype (· ∈ P), NeZero q.val] :
    wce hP χ = wbR P (wdX hP χ) :=
  rfl
theorem wnC [_ha : ∀ q : Subtype (· ∈ P), NeZero q.val] :
    χ.conductor = ∏ q ∈ wbR P (wdX hP χ), q := by
  rw [← wnv hP χ]
  exact wgm hP χ
theorem wnB :
    χ.conductor = 1 ↔ wce hP χ = ∅ := by
  constructor
  · intro h1
    rw [wnw, filter_eq_empty_iff]
    intro q hq hdvd
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one (h1 ▸ hdvd)
    exact (hP q hq).ne_one hq1
  · intro whf
    rw [wgm hP χ, whf, prod_empty]
theorem wne :
    χ = 1 ↔ wce hP χ = ∅ := by
  have : NeZero (∏ q' : Subtype (· ∈ P), q'.val) :=
    ⟨ne_of_gt (prod_pos (fun q _ => (hP q.val q.2).pos))⟩
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one,
      wnB hP χ]
end ConductorFormula
section EmptySupport
end EmptySupport
end Erdos1059
end

-- LemmaThree
section
namespace Erdos1059
open scoped BigOperators Classical
section DiagonalDischarge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
theorem wAa
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p)
    (T : Finset (wa ι ℕ P)) (R : Finset ℕ) (B : ℝ) :
    wE (fun q => (ZMod q.val)ˣ) (T.image (fun s => s.wi R)) (wS B) ≤
      (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι := by
  have wgO : ∀ p ∈ P, 3 ≤ p := fun p hp => by
    have := we p hp
    omega
  have hc : ∀ s ∈ T.image (fun s => s.wi R),
      |wS B s| ≤ |wx B s| := by
    intro s _
    have h1 : |wS B s| = wS B s :=
      abs_of_nonneg (wlW B s)
    have h2 : |wx B s| = wS B s := by
      rw [wgi]
      rfl
    rw [h1, h2]
  exact wnS
    (T.image (fun s => s.wi R)) (wS B) B wb wgO hc
end DiagonalDischarge
section RowBoundDischarge
variable {ι : Type*} [Fintype ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
theorem wxF
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p)
    (T : Finset (wa ι ℕ P)) (R : Finset ℕ)
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (D : ℕ) (hD : 1 ≤ D) (hT_D : ∀ s ∈ T, s.wh ≤ D)
    (z : ℝ) (hz : 1 < z) (wda : ∀ q ∈ P, z ≤ (q : ℝ))
    (wdu : Real.exp (2 * (k : ℝ) * Real.log (D : ℝ) / z) ≤ 2)
    (S : Finset ℕ) (hS : S ∈ (T.image (fun s => s.wi R)).image wa.wd) :
    wu (I := ι) (fun q : Subtype (· ∈ S) =>
      rho ((ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P)).val)ˣ) ℝ) ≤ 2 := by
  have wpM : S ⊆ P := wR hS
  have : ∀ q : Subtype (· ∈ S), NeZero q.val := fun q => by
    have : 5 ≤ q.val := we q.val (wpM q.2)
    exact ⟨by omega⟩
  change wu (I := ι) (fun q : Subtype (· ∈ S) => rho (ZMod q.val)ˣ ℝ) ≤ 2
  rw [Finset.mem_image] at hS
  rcases hS with ⟨u, hu, rfl⟩
  rw [Finset.mem_image] at hu
  rcases hu with ⟨s, hs, rfl⟩
  have hSP : (s.wi R).wd ⊆ P := (s.wi R).wN
  have wdT : 0 < s.wh := by
    dsimp [wa.wh]
    apply Finset.prod_pos
    intro p hp
    have : 5 ≤ p := we p (s.wN hp)
    omega
  have wtn := wa.wzJ s R wdT
  have wvM : (s.wi R).wh ≤ D := wtn.trans (hT_D s hs)
  have wbG : (∏ q ∈ (s.wi R).wd, (q : ℝ)) ≤ (D : ℝ) := by
    have : ((s.wi R).wh : ℝ) ≤ (D : ℝ) := by exact_mod_cast wvM
    dsimp [wa.wh] at this
    rw [Nat.cast_prod] at this
    exact this
  have wcG : 0 < z := by linarith
  have wjA : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hz_q : ∀ a ∈ (s.wi R).wd, z ≤ (a : ℝ) := fun a ha =>
    wda a (hSP ha)
  have hq4 : ∀ a ∈ (s.wi R).wd, 4 ≤ (a : ℝ) := fun a ha => by
    have : 5 ≤ a := we a (hSP ha)
    have : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
    linarith
  have wui : ∀ a ∈ (s.wi R).wd, 1 ≤ Real.log (a : ℝ) := fun a ha => by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have wds : (3 : ℝ) ≤ (a : ℝ) := by
      have : 5 ≤ a := we a (hSP ha)
      have : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    have wtL : Real.exp 1 ≤ (a : ℝ) := le_trans (le_of_lt he3) wds
    exact CutoffBounds.wfU wtL
  have wvy := CutoffBounds.wge
    (s.wi R).wd (fun a => (a : ℝ)) z (D : ℝ)
    wcG wjA hz_q hq4 wui wbG
  have wdb : ∀ a ∈ (s.wi R).wd, 0 ≤ 1 / ((a : ℝ) - 2) := fun a ha => by
    have : (4 : ℝ) ≤ (a : ℝ) := hq4 a ha
    have : 0 < (a : ℝ) - 2 := by linarith
    positivity
  have wdD : ∀ a ∈ (s.wi R).wd, 1 / ((a : ℝ) - 2) ≤ 1 := fun a ha => by
    have : (4 : ℝ) ≤ (a : ℝ) := hq4 a ha
    have hsub : 1 ≤ (a : ℝ) - 2 := by linarith
    have hpos : 0 < (a : ℝ) - 2 := by linarith
    exact (div_le_one hpos).mpr hsub
  have wkp : 0 ≤ Real.log (D : ℝ) := by
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one wjA
  have hdiag := CutoffBounds.wje
    (s.wi R).wd (fun a => 1 / ((a : ℝ) - 2))
    (Fintype.card ι) k hk wdb wdD z (D : ℝ)
    wcG wkp wvy
  have wuK : (∏ a ∈ (s.wi R).wd,
      (1 + ((Fintype.card ι : ℝ) - 1) * (1 / ((a : ℝ) - 2)))) ≤ 2 :=
    hdiag.trans wdu
  dsimp [wu]
  have wvH (q : (s.wi R).wd) :
      (1 + ((Fintype.card ι : ℝ) - 1) * rho (ZMod q.val)ˣ ℝ) =
      (1 + ((Fintype.card ι : ℝ) - 1) * (1 / ((q.val : ℝ) - 2))) := by
    congr 2
    have hpr : q.val.Prime := wb q.val (hSP q.2)
    exact wgb hpr
  have wgX : (∏ q ∈ (s.wi R).wd.attach,
      (1 + ((Fintype.card ι : ℝ) - 1) * rho (ZMod q.val)ˣ ℝ)) =
      ∏ a ∈ (s.wi R).wd,
        (1 + ((Fintype.card ι : ℝ) - 1) * (1 / ((a : ℝ) - 2))) := by
    rw [Finset.prod_congr rfl (fun q _ => wvH q)]
    exact Finset.prod_attach (s.wi R).wd (fun a => (1 + ((Fintype.card ι : ℝ) - 1) * (1 / ((a : ℝ) - 2))))
  rw [wgX]
  exact wuK
end RowBoundDischarge
section LemmaThree
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
variable [∀ q : Subtype (· ∈ P), NeZero q.val]
variable [NeZero (∏ q : Subtype (· ∈ P), q.val)]
omit [∀ q : Subtype (· ∈ P), NeZero q.val] [NeZero (∏ q : Subtype (· ∈ P), q.val)] [Fintype ι] [DecidableEq ι] in
lemma wyz (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p) (B : ℝ) :
    0 ≤ wj B (∏ q ∈ P, q).divisors PrimeProducts.rho := by
  dsimp [wj]
  apply Finset.sum_nonneg
  intro d hd
  have wgO : ∀ p ∈ P, 3 ≤ p := fun p hp => by
    have := we p hp
    omega
  have hrho := PrimeProducts.wbP wb wgO hd
  exact mul_nonneg (sq_nonneg _) hrho
theorem wkG
    (wb : ∀ p ∈ P, p.Prime) (we : ∀ p ∈ P, 5 ≤ p)
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (hroot : ∀ q, Function.Injective (roots q))
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P), q.val))
    (k : ℕ) (hk : Fintype.card ι ≤ k)
    (B : ℝ) (hB : 0 < B)
    (z : ℝ) (hz : 1 < z) (hBz : 1 ≤ B * Real.log z)
    (wda : ∀ q ∈ P, z ≤ (q : ℝ))
    (D : ℕ) (hD : 1 ≤ D)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ)
    (hT_D : ∀ s ∈ T, s.wh ≤ D)
    (hc : ∀ s ∈ T, |c s| ≤ wS B s)
    (wdu : Real.exp (2 * (k : ℝ) * Real.log (D : ℝ) / z) ≤ 2)
    (hcost : ∀ q ∈ P, q ∣ χ.conductor → 6 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ)) :
    ‖wr (fun u => ((wcm (wcJ P wb) roots T c u : ℂ) ^ 2)) χ‖ ≤
      2 * (wj B (∏ q ∈ P, q).divisors PrimeProducts.rho) ^ Fintype.card ι *
        (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) := by
  let coprime := wcJ P wb
  let R := wce wb χ
  have hRP : R ⊆ P := by
    intro q hq
    exact (wcH wb χ q).mp hq |>.1
  have wK : ∀ r : Subtype (· ∈ R), (r.val).Prime := fun r =>
    wb r.val (hRP r.2)
  have wbB : ∀ r : Subtype (· ∈ R), 5 ≤ r.val := fun r =>
    we r.val (hRP r.2)
  have hχ_R : ∀ r : Subtype (· ∈ R),
      wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ ⟨r.val, hRP r.2⟩ ≠ 1 := by
    intro r
    have hdvd := ((wcH wb χ r.val).mp r.2).2
    exact (wfq wb r.val (hRP r.2) χ).mp hdvd
  have wbI : ∀ q : Subtype (· ∈ P),
      q.val ∉ R → wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ q = 1 := by
    intro q hq
    have wrL : ¬ q.val ∣ χ.conductor := by
      intro hdvd
      exact hq ((wcH wb χ q.val).mpr ⟨q.2, hdvd⟩)
    exact (wkL wb q.val q.2 χ).mpr wrL
  have hcard : ∀ (q : Subtype (· ∈ P)), 1 < Fintype.card ((ZMod q.val)ˣ) := by
    intro q
    have hpr := wb q.val q.2
    have hge := we q.val q.2
    have hge3 : 3 ≤ q.val := by omega
    exact PrimeCoordinate.wfX hpr hge3
  have wI : ∀ q ∈ P, 0 < q := fun q hq => by
    have := we q hq
    omega
  let A := wj B (∏ q ∈ P, q).divisors PrimeProducts.rho
  have wbK : 0 ≤ A := wyz wb we B
  have hmass := wAa wb we T R B
  have wcf (S : Finset ℕ) (hS : S ∈ (T.image (fun s => s.wi R)).image wa.wd) :
      wu (I := ι) (fun q : Subtype (· ∈ S) =>
        rho ((ZMod (⟨q.val, wR hS q.2⟩ : Subtype (· ∈ P)).val)ˣ) ℝ) ≤ 2 :=
    wxF wb we T R k hk D hD hT_D z hz wda wdu S hS
  have weJ : ∀ q ∈ R, 6 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hdvd := ((wcH wb χ q).mp hq).2
    exact hcost q (hRP hq) hdvd
  have hbound := woN
    coprime roots hroot hcard χ R hRP wK wbB hχ_R wbI
    k hk B hB z hz hBz wI wda T c hc 2 (by norm_num) (le_refl 2) wcf
    A wbK hmass weJ
  have hcond : (χ.conductor : ℝ) = ∏ q ∈ R, (q : ℝ) := by
    have heq : χ.conductor = ∏ q ∈ R, q := wgm wb χ
    rw [heq, Nat.cast_prod]
  rw [hcond]
  exact hbound
omit [Fintype ι] [DecidableEq ι] in
theorem wkF [IsEmpty ι]
    (wb : ∀ p ∈ P, p.Prime)
    (roots : (q : Subtype (· ∈ P)) → ι → (ZMod q.val)ˣ)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P), q.val))
    (hχ : χ ≠ 1)
    (T : Finset (wa ι ℕ P)) (c : wa ι ℕ P → ℝ) :
    wr (fun u => ((wcm (wcJ P wb) roots T c u : ℂ) ^ 2)) χ = 0 := by
  let coprime := wcJ P wb
  rw [wgC]
  have wvA : wce wb χ ≠ ∅ := by
    intro whf
    exact hχ ((wne wb χ).mpr whf)
  obtain ⟨q₀_val, wkt⟩ := Finset.nonempty_iff_ne_empty.mpr wvA
  have wks : q₀_val ∈ P := (wcH wb χ q₀_val).mp wkt |>.1
  let q₀ : Subtype (· ∈ P) := ⟨q₀_val, wks⟩
  have wwl : wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ q₀ ≠ 1 := by
    have hdvd := ((wcH wb χ q₀_val).mp wkt).2
    exact (wfq wb q₀_val wks χ).mp hdvd
  exact wAd roots
    (wP (fun (q : Subtype (· ∈ P)) => q.val) coprime χ) T c q₀ wwl
end LemmaThree
end Erdos1059
end

-- SieveFourier
section
open Erdos1059
open Erdos1059.SieveConstruction
open Filter Topology
namespace Erdos1059.SieveFourier
lemma wiW {q : ℕ} [NeZero q] (hq : q.Prime) (hq5 : 5 ≤ q) :
    1 < Fintype.card (ZMod q)ˣ := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  omega
lemma wyn {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k) (q : Subtype (· ∈ P X h)) :
    Function.Injective (fun (j : {j : Fin k // j ≠ i}) => root X h q j.val) := by
  intro j₁ j₂ hj
  have wbU := wfg X h q hj
  exact Subtype.ext wbU
lemma wxa {k : ℕ} (i : Fin k) {A : ℝ} (hA : 1 ≤ A) :
    A ^ Fintype.card {j : Fin k // j ≠ i} ≤ A ^ k := by
  have h_le : Fintype.card {j : Fin k // j ≠ i} ≤ k := by
    have h1 : Fintype.card {j : Fin k // j ≠ i} ≤ Fintype.card (Fin k) :=
      Fintype.card_subtype_le _
    rwa [Fintype.card_fin] at h1
  exact pow_le_pow_right₀ hA h_le
lemma wiY {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val)) :
    χ.conductor = ∏ q ∈ wbR (P X h) (wP (fun q' : Subtype (· ∈ P X h) => q'.val) (wcI X h) χ), q := by
  have wb : ∀ p ∈ P X h, Nat.Prime p := fun _ hp => wW X h hp
  exact Erdos1059.wnC wb χ
theorem woG
    {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val))
    (wbf : (Dn X) ^ 2 < χ.conductor) :
    wr (fun u => ((wbv X h u : ℂ) ^ 2)) χ = 0 := by
  dsimp [wbv]
  have wI : ∀ q ∈ P X h, 0 < q := fun q hq => (wW X h hq).pos
  have wcQ : ∀ s ∈ wt (ι := Fin k) (P := P X h) (Dn X), s.wh ≤ Dn X :=
    fun s hs => wck.mp hs
  have hcond' : (Dn X) ^ 2 < ∏ q ∈ wbR (P X h) (wP (fun q' : Subtype (· ∈ P X h) => q'.val) (wcI X h) χ), q := by
    rw [← wiY X h χ]
    exact wbf
  exact wjv (wcI X h)
    (root X h) χ wI (wt (Dn X)) (wx (SieveConstruction.B X h)) (Dn X) wcQ hcond'
theorem woJ
    {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val))
    (wbf : (Dn X) ^ 2 < χ.conductor) :
    wr (fun u => ((wbw X h i u : ℂ) ^ 2)) χ = 0 := by
  dsimp [wbw]
  have wI : ∀ q ∈ P X h, 0 < q := fun q hq => (wW X h hq).pos
  have wcQ : ∀ s ∈ wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X), s.wh ≤ Dn X :=
    fun s hs => wck.mp hs
  have hcond' : (Dn X) ^ 2 < ∏ q ∈ wbR (P X h) (wP (fun q' : Subtype (· ∈ P X h) => q'.val) (wcI X h) χ), q := by
    rw [← wiY X h χ]
    exact wbf
  exact wjv
    (ι := {j : Fin k // j ≠ i}) (P := P X h) (wcI X h)
    (fun q ⟨j, _⟩ => root X h q j) χ wI (wt (Dn X))
    (wbr (fun q => (ZMod q.val)ˣ) (Dn X) (SieveConstruction.B X h) i) (Dn X) wcQ hcond'
lemma wiX {k : ℕ} {X : ℝ} {h : Fin k → ℕ}
    (hx : 6 ≤ Parameters.x X) (hk : (k : ℝ) ≤ Parameters.x X)
    {q : ℕ} (hq : q ∈ P X h) :
    6 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
  have hy0 : 0 ≤ Parameters.y X := (Real.exp_pos _).le
  have wih : q.Prime ∧ Parameters.z X < (q : ℝ) ∧ (q : ℝ) ≤ Parameters.y X ∧ ¬(q ∣ AuxiliaryPrimes.Delta h) := by
    rw [P, OmittedPrimes.wbN hy0] at hq
    exact hq
  have wwe : Parameters.z X < (q : ℝ) := wih.2.1
  have wcs : 0 < Parameters.x X := by linarith
  have wby : 0 < (q : ℝ) := by
    have : 0 < Parameters.z X := by
      unfold Parameters.z
      positivity
    linarith
  have wwg : (Parameters.z X) ^ (1 / 10 : ℝ) = (Parameters.x X) ^ (10 : ℝ) := by
    unfold Parameters.z
    have h1 : ((Parameters.x X) ^ 100 : ℝ) = (Parameters.x X) ^ (100 : ℝ) :=
      (Real.rpow_natCast (Parameters.x X) 100).symm
    rw [h1, ← Real.rpow_mul wcs.le]
    congr 1
    norm_num
  have h1 : 6 * (k : ℝ) ^ 2 ≤ (Parameters.x X) ^ (10 : ℝ) := by
    have wBt : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk2 : (k : ℝ) ^ 2 ≤ (Parameters.x X) ^ 2 := by
      nlinarith
    have h6 : 6 * (k : ℝ) ^ 2 ≤ (Parameters.x X) ^ 3 := by
      calc
        6 * (k : ℝ) ^ 2 ≤ Parameters.x X * (k : ℝ) ^ 2 := by
          nlinarith
        _ ≤ Parameters.x X * (Parameters.x X) ^ 2 := by
          nlinarith
        _ = (Parameters.x X) ^ 3 := by ring
    have wAK : (Parameters.x X) ^ 3 ≤ (Parameters.x X) ^ (10 : ℝ) := by
      have wpd : (Parameters.x X) ^ 3 = (Parameters.x X) ^ (3 : ℝ) :=
        (Real.rpow_natCast (Parameters.x X) 3).symm
      rw [wpd]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have h2 : (Parameters.z X) ^ (1 / 10 : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
    have wwf : 0 ≤ Parameters.z X := by
      unfold Parameters.z; positivity
    exact Real.rpow_le_rpow wwf wwe.le (by norm_num)
  rw [← wwg] at h1
  exact h1.trans h2
theorem woI
    {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (we : ∀ q ∈ P X h, 5 ≤ q)
    (hB : 0 < SieveConstruction.B X h)
    (hz : 1 < Parameters.z X)
    (hBz : 1 ≤ SieveConstruction.B X h * Real.log (Parameters.z X))
    (hD : 1 ≤ Dn X)
    (wdu : Real.exp (2 * (k : ℝ) * Real.log (Dn X : ℝ) / Parameters.z X) ≤ 2)
    (hx : 6 ≤ Parameters.x X) (hk : (k : ℝ) ≤ Parameters.x X)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val)) :
    ‖wr (fun u => ((wbv X h u : ℂ) ^ 2)) χ‖ ≤
      2 * (SieveConstruction.A X h) ^ k * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) := by
  have wb : ∀ p ∈ P X h, Nat.Prime p := fun p hp => wW X h hp
  have hroot : ∀ q, Function.Injective (root X h q) := wfg X h
  have whP : Fintype.card (Fin k) ≤ k := by rw [Fintype.card_fin]
  have wda : ∀ q ∈ P X h, Parameters.z X ≤ (q : ℝ) := by
    intro q hq
    have hy0 : 0 ≤ Parameters.y X := (Real.exp_pos _).le
    rw [P, OmittedPrimes.wbN hy0] at hq
    exact hq.2.1.le
  have hT_D : ∀ s ∈ wt (ι := Fin k) (P := P X h) (Dn X), s.wh ≤ Dn X :=
    fun s hs => wck.mp hs
  have hc : ∀ s ∈ wt (ι := Fin k) (P := P X h) (Dn X),
      |wx (SieveConstruction.B X h) s| ≤ wS (SieveConstruction.B X h) s := by
    intro s _
    dsimp [wS]
    rw [wgi]
  have hcost : ∀ q ∈ P X h, q ∣ χ.conductor → 6 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
    fun q hq _ => wiX hx hk hq
  have : NeZero (∏ q : Subtype (· ∈ P X h), q.val) := wfR X h
  have : ∀ q : Subtype (· ∈ P X h), NeZero q.val := fun q => ⟨(wW X h q.2).ne_zero⟩
  have wG := Erdos1059.wkG (ι := Fin k) (P := P X h)
    wb we (root X h) hroot χ k whP (SieveConstruction.B X h) hB
    (Parameters.z X) hz hBz wda (Dn X) hD (wt (Dn X))
    (wx (SieveConstruction.B X h)) hT_D hc wdu hcost
  have who : (∏ q ∈ P X h, q) = N X h := rfl
  have wel : wj (SieveConstruction.B X h) (∏ q ∈ P X h, q).divisors PrimeProducts.rho =
      SieveConstruction.A X h := by
    dsimp [SieveConstruction.A]
    rw [who]
  rw [Fintype.card_fin, wel] at wG
  exact wG
theorem woL
    {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (we : ∀ q ∈ P X h, 5 ≤ q)
    (hB : 0 < SieveConstruction.B X h)
    (hz : 1 < Parameters.z X)
    (hBz : 1 ≤ SieveConstruction.B X h * Real.log (Parameters.z X))
    (hD : 1 ≤ Dn X)
    (wdu : Real.exp (2 * (k : ℝ) * Real.log (Dn X : ℝ) / Parameters.z X) ≤ 2)
    (hx : 6 ≤ Parameters.x X) (hk : (k : ℝ) ≤ Parameters.x X)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val)) :
    ‖wr (fun u => ((wbw X h i u : ℂ) ^ 2)) χ‖ ≤
      2 * (SieveConstruction.A X h) ^ k * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) := by
  have wb : ∀ p ∈ P X h, Nat.Prime p := fun p hp => wW X h hp
  have hroot : ∀ q, Function.Injective (fun (j : {j : Fin k // j ≠ i}) => root X h q j.val) :=
    wyn X h i
  have whP : Fintype.card {j : Fin k // j ≠ i} ≤ k := by
    have h1 : Fintype.card {j : Fin k // j ≠ i} ≤ Fintype.card (Fin k) := Fintype.card_subtype_le _
    rwa [Fintype.card_fin] at h1
  have wda : ∀ q ∈ P X h, Parameters.z X ≤ (q : ℝ) := by
    intro q hq
    have hy0 : 0 ≤ Parameters.y X := (Real.exp_pos _).le
    rw [P, OmittedPrimes.wbN hy0] at hq
    exact hq.2.1.le
  have hT_D : ∀ s ∈ wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X), s.wh ≤ Dn X :=
    fun s hs => wck.mp hs
  have wT : ∀ p ∈ P X h, 3 ≤ p := fun p hp => by
    have := we p hp; omega
  have wy : ∀ q : Subtype (· ∈ P X h), Erdos1059.rho (ZMod q.val)ˣ ℝ = PrimeProducts.wm q.val := by
    intro q
    exact wiA wb q
  have wgD : 1 ∈ (∏ p ∈ P X h, p).divisors := by
    change 1 ∈ (N X h).divisors
    exact Nat.one_mem_divisors.mpr (wdW X h).ne
  have wjy : SieveConstruction.B X h ≠ 0 := hB.ne'
  have hcancel : ∑ d ∈ (∏ p ∈ P X h, p).divisors, a (SieveConstruction.B X h) d * PrimeProducts.rho d = 0 := by
    change ∑ d ∈ (N X h).divisors, a (wl (N X h).divisors PrimeProducts.rho) d * PrimeProducts.rho d = 0
    exact wlu (N X h).divisors PrimeProducts.rho wgD PrimeProducts.wfe wjy
  have hc : ∀ s ∈ wt (ι := {j : Fin k // j ≠ i}) (P := P X h) (Dn X),
      |wbr (fun q => (ZMod q.val)ˣ) (Dn X) (SieveConstruction.B X h) i s| ≤
        wS (SieveConstruction.B X h) s := by
    intro s hs
    have wvq := wck.mp hs
    have wfH := wlk (P X h) wb wT
      (fun q => (ZMod q.val)ˣ) wy i s (Dn X) wvq (SieveConstruction.B X h) hB hcancel
    exact wms X h i s wfH.1 wfH.2
  have hcost : ∀ q ∈ P X h, q ∣ χ.conductor → 6 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
    fun q hq _ => wiX hx hk hq
  have : NeZero (∏ q : Subtype (· ∈ P X h), q.val) := wfR X h
  have : ∀ q : Subtype (· ∈ P X h), NeZero q.val := fun q => ⟨(wW X h q.2).ne_zero⟩
  have wG := Erdos1059.wkG
    (ι := {j : Fin k // j ≠ i}) (P := P X h) wb we
    (fun q ⟨j, _⟩ => root X h q j) hroot χ k whP (SieveConstruction.B X h) hB
    (Parameters.z X) hz hBz wda (Dn X) hD (wt (Dn X))
    (wbr (fun q => (ZMod q.val)ˣ) (Dn X) (SieveConstruction.B X h) i) hT_D hc wdu hcost
  have who : (∏ q ∈ P X h, q) = N X h := rfl
  have wel : wj (SieveConstruction.B X h) (∏ q ∈ P X h, q).divisors PrimeProducts.rho =
      SieveConstruction.A X h := by
    dsimp [SieveConstruction.A]
    rw [who]
  rw [wel] at wG
  have wcy : 1 ≤ SieveConstruction.A X h := by
    change 1 ≤ wj (SieveConstruction.B X h) (N X h).divisors PrimeProducts.rho
    exact CoefficientParameters.wiB wb wT (SieveConstruction.B X h)
  have wgE : (SieveConstruction.A X h) ^ Fintype.card {j : Fin k // j ≠ i} ≤ (SieveConstruction.A X h) ^ k :=
    wxa i wcy
  have wU : 0 ≤ 2 * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) := by positivity
  have wrG : 2 * (SieveConstruction.A X h) ^ Fintype.card {j : Fin k // j ≠ i} * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) ≤
      2 * (SieveConstruction.A X h) ^ k * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) := by
    calc
      2 * (SieveConstruction.A X h) ^ Fintype.card {j : Fin k // j ≠ i} * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ)
        = (SieveConstruction.A X h) ^ Fintype.card {j : Fin k // j ≠ i} * (2 * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ)) := by ring
      _ ≤ (SieveConstruction.A X h) ^ k * (2 * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right wgE wU
      _ = 2 * (SieveConstruction.A X h) ^ k * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) := by ring
  exact wG.trans wrG
theorem woH
    {k : ℕ} [IsEmpty (Fin k)] (X : ℝ) (h : Fin k → ℕ)
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val))
    (hχ : χ ≠ 1) :
    wr (fun u => ((wbv X h u : ℂ) ^ 2)) χ = 0 := by
  have wb : ∀ p ∈ P X h, Nat.Prime p := fun p hp => wW X h hp
  exact Erdos1059.wkF
    wb (root X h) χ hχ (wt (Dn X)) (wx (SieveConstruction.B X h))
theorem woK
    {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    [IsEmpty {j : Fin k // j ≠ i}]
    (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val))
    (hχ : χ ≠ 1) :
    wr (fun u => ((wbw X h i u : ℂ) ^ 2)) χ = 0 := by
  have wb : ∀ p ∈ P X h, Nat.Prime p := fun p hp => wW X h hp
  exact Erdos1059.wkF
    (ι := {j : Fin k // j ≠ i}) (P := P X h) wb (fun q ⟨j, _⟩ => root X h q j) χ hχ
    (wt (Dn X)) (wbr (fun q => (ZMod q.val)ˣ) (Dn X) (SieveConstruction.B X h) i)
theorem wox [Fact H2] {K : ℝ → ℕ} (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∀ᶠ X in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      k ≤ K X →
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ∀ (χ : DirichletCharacter ℂ (∏ q : Subtype (· ∈ P X h), q.val)),
        ((Dn X) ^ 2 < χ.conductor →
          wr (fun u => ((wbv X h u : ℂ) ^ 2)) χ = 0 ∧
          ∀ i : Fin k, wr (fun u => ((wbw X h i u : ℂ) ^ 2)) χ = 0) ∧
        (‖wr (fun u => ((wbv X h u : ℂ) ^ 2)) χ‖ ≤
          2 * (SieveConstruction.A X h) ^ k * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ) ∧
         ∀ i : Fin k, ‖wr (fun u => ((wbw X h i u : ℂ) ^ 2)) χ‖ ≤
          2 * (SieveConstruction.A X h) ^ k * (χ.conductor : ℝ) ^ (-9 / 10 : ℝ)) ∧
        (χ ≠ 1 →
          (IsEmpty (Fin k) → wr (fun u => ((wbv X h u : ℂ) ^ 2)) χ = 0) ∧
          (∀ i : Fin k, IsEmpty {j : Fin k // j ≠ i} → wr (fun u => ((wbw X h i u : ℂ) ^ 2)) χ = 0)) := by
  have hk_x := Parameters.wjl hK
  have wsz := SieveConstruction.wfs
  have h_Dn := ScaleMargins.wek
  have wdq := ScaleMargins.wgw hK 1 zero_lt_one
  have hz1 : ∀ᶠ X in atTop, 1 < Parameters.z X := Parameters.wcK.eventually_gt_atTop 1
  have hx6 : ∀ᶠ X in atTop, 6 ≤ Parameters.x X := Parameters.wbl.eventually_ge_atTop 6
  filter_upwards [hk_x, wsz, h_Dn, wdq, hz1, hx6] with X hkx hthresh hDn hrow hz hx
  intro k h hk hpos hinj hle χ
  have whQ : (k : ℝ) ≤ Real.log X := by
    have h1 := hkx k hk
    exact h1
  have hT := hthresh k h hpos hinj hle whQ
  have we := hT.1
  have wA := hT.2.2.1
  have hBz := hT.2.2.2
  have hDn' : 1 ≤ Dn X := by
    change 1 ≤ Dn X at hDn
    exact hDn
  have wku : Real.exp (2 * (k : ℝ) * Real.log (Dn X : ℝ) / Parameters.z X) ≤ 2 := by
    have h := hrow k hk
    change Real.exp (2 * (k : ℝ) * Real.log (Dn X : ℝ) / Parameters.z X) ≤ 1 + 1 at h
    linarith
  have wko : (k : ℝ) ≤ Parameters.x X := hkx k hk
  refine ⟨?_, ?_, ?_⟩
  · intro hcond
    exact ⟨woG X h χ hcond,
           fun i => woJ X h i χ hcond⟩
  · exact ⟨woI X h we wA hz hBz hDn' wku hx wko χ,
           fun i => woL X h i we wA hz hBz hDn' wku hx wko χ⟩
  · intro hχ
    refine ⟨fun _ => woH X h χ hχ,
            fun i _ => woK X h i χ hχ⟩
end Erdos1059.SieveFourier
end

-- SievePrimeTransfer
section
open Erdos1059
open Erdos1059.SieveConstruction
open Erdos1059.PrimeMomentComparison
theorem wlL (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    Units.mapEquiv (ZMod.ringEquivCongr (rfl : N = N)).toMulEquiv u = u := by
  rw [ZMod.ringEquivCongr_refl]
  exact Units.ext rfl
theorem wju {N₁ N₂ : ℕ} [inst1 : NeZero N₁] [inst2 : NeZero N₂] (h : N₁ = N₂)
    (f₁ : (ZMod N₁)ˣ → ℂ) (f₂ : (ZMod N₂)ˣ → ℂ)
    (hf : ∀ u, f₂ (Units.mapEquiv (ZMod.ringEquivCongr h).toMulEquiv u) = f₁ u)
    (χ₁ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂)
    (hχ : ∀ u : (ZMod N₁)ˣ, χ₂ (Units.mapEquiv (ZMod.ringEquivCongr h).toMulEquiv u : ZMod N₂) = χ₁ (u : ZMod N₁)) :
    Erdos1059.wr f₂ χ₂ = Erdos1059.wr f₁ χ₁ := by
  subst h
  have heq : Units.mapEquiv (ZMod.ringEquivCongr (rfl : N₁ = N₁)).toMulEquiv = MulEquiv.refl _ := by
    apply MulEquiv.ext
    intro u
    exact wlL N₁ u
  have wtO : f₂ = f₁ := by
    ext u
    have hu := hf u
    rw [heq] at hu
    exact hu
  have wwk : (fun u : (ZMod N₁)ˣ => χ₂ (u : ZMod N₁)) = (fun u : (ZMod N₁)ˣ => χ₁ (u : ZMod N₁)) := by
    ext u
    have hu := hχ u
    rw [heq] at hu
    exact hu
  unfold Erdos1059.wr Local.wc
  rw [wtO]
  congr 2
  ext u
  dsimp only
  rw [congrFun wwk u]
theorem wkH {N₁ N₂ : ℕ} [_inst1 : NeZero N₁] [_inst2 : NeZero N₂] (h : N₁ = N₂)
    (d : ℕ) (hd : d ∣ N₂)
    (ψ : DirichletCharacter ℂ d) (u : (ZMod N₁)ˣ) :
    (wq d ψ : DirichletCharacter ℂ N₂) (Units.mapEquiv (ZMod.ringEquivCongr h).toMulEquiv u : ZMod N₂) =
      (wq d ψ : DirichletCharacter ℂ N₁) (u : ZMod N₁) := by
  subst h
  have heq : Units.mapEquiv (ZMod.ringEquivCongr (rfl : N₁ = N₁)).toMulEquiv = MulEquiv.refl _ := by
    apply MulEquiv.ext
    intro x
    exact wlL N₁ x
  have hu : (Units.mapEquiv (ZMod.ringEquivCongr (rfl : N₁ = N₁)).toMulEquiv u : ZMod N₁) = (u : ZMod N₁) := by
    rw [heq]
    rfl
  rw [hu]
theorem wlB (X : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ wz X, f p) = ∑ p : wv X, f p.val :=
  (Finset.sum_coe_sort (wz X) f).symm
theorem y_pos (X : ℝ) : 0 < Parameters.y X := by
  unfold Parameters.y
  exact Real.exp_pos _
theorem wkS {k : ℕ} (X : ℝ) (h : Fin k → ℕ) {q : ℕ} (hq : q ∈ P X h) :
    Parameters.z X < (q : ℝ) ∧ (q : ℝ) ≤ Parameters.y X := by
  rw [P, OmittedPrimes.wbC, Finset.mem_filter] at hq
  have hfull := (OmittedPrimes.wkT (y_pos X).le).mp hq.1
  exact ⟨hfull.2.1, hfull.2.2⟩
noncomputable def wbu [Fact H1] : ℝ :=
  2 * Erdos1059.Analytic.wdd
theorem wyD [Fact H1] : 0 < wbu := by
  unfold wbu
  have : (0 : ℝ) < 2 := by norm_num
  exact mul_pos this Erdos1059.Analytic.wlf
theorem wxi [Fact H1] {k : ℕ} (X : ℝ) (hX : 3 ≤ X)
    (hyX : Parameters.y X < X)
    (h : Fin k → ℕ)
    (wbX : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
      ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
      Erdos1059.wr (fun u => (((R X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ) = 0)
    (wG : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
      (d : ℝ) ≤ ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) →
      ‖Erdos1059.wr (fun u => (((R X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ)‖ ≤
        2 * A X h ^ k * (d : ℝ) ^ (-(9 : ℝ) / 10))
    (hA : 0 ≤ A X h) :
    |∑ p ∈ wz X, Real.log (p : ℝ) * (R_nat X h p) ^ 2 -
      Erdos1059.Analytic.wbk X * Local.wc (fun u => (R X h u) ^ 2)| ≤
      wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) := by
  have hX2 : 2 ≤ X := by linarith
  have wb : ∀ p ∈ P X h, p.Prime := fun p hp => wW X h hp
  have hzP : ∀ p ∈ P X h, Parameters.z X ≤ (p : ℝ) := fun p hp => (wkS X h hp).1.le
  let u : wv X → (ZMod (N X h))ˣ := fun p =>
    let cond := wfZ hX2 hyX p.2
    wbj X h cond.1 cond.2
  have hu : ∀ p : wv X, (u p : ZMod (N X h)) = (p.1 : ZMod (N X h)) := by
    intro p
    dsimp [u]
    exact wgk X h _ _
  have hM : 0 ≤ 2 * A X h ^ k := by
    apply mul_nonneg (by norm_num)
    exact pow_nonneg hA k
  have : NeZero (∏ p ∈ P X h, p) := wdW X h
  have wdp := Erdos1059.Analytic.wlg X hX wb hzP
    (fun u => (R X h u) ^ 2) u hu (2 * A X h ^ k) hM wbX wG
  have weE : (∑ p : wv X, Real.log (p.1 : ℝ) * (R X h (u p)) ^ 2) =
      ∑ p ∈ wz X, Real.log (p : ℝ) * (R_nat X h p) ^ 2 := by
    rw [wlB]
    apply Finset.sum_congr rfl
    intro p _hp
    dsimp [u]
    rw [wmi hX2 hyX h p.2]
  rw [weE] at wdp
  have wbV : Erdos1059.Analytic.wdd * (2 * A X h ^ k) * X * (Parameters.x X) ^ (-(86 : ℝ)) =
      wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) := by
    unfold wbu
    ring
  rw [wbV] at wdp
  exact wdp
theorem wxk [Fact H1] {k : ℕ} (X : ℝ) (hX : 3 ≤ X)
    (hyX : Parameters.y X < X)
    (h : Fin k → ℕ) (i : Fin k)
    (wbX : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
      ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
      Erdos1059.wr (fun u => (((Ri X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ) = 0)
    (wG : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
      (d : ℝ) ≤ ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) →
      ‖Erdos1059.wr (fun u => (((Ri X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ)‖ ≤
        2 * A X h ^ k * (d : ℝ) ^ (-(9 : ℝ) / 10))
    (hA : 0 ≤ A X h) :
    |∑ p ∈ wz X, Real.log (p : ℝ) * (wbz X h i p) ^ 2 -
      Erdos1059.Analytic.wbk X * Local.wc (fun u => (Ri X h i u) ^ 2)| ≤
      wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) := by
  have hX2 : 2 ≤ X := by linarith
  have wb : ∀ p ∈ P X h, p.Prime := fun p hp => wW X h hp
  have hzP : ∀ p ∈ P X h, Parameters.z X ≤ (p : ℝ) := fun p hp => (wkS X h hp).1.le
  let u : wv X → (ZMod (N X h))ˣ := fun p =>
    let cond := wfZ hX2 hyX p.2
    wbj X h cond.1 cond.2
  have hu : ∀ p : wv X, (u p : ZMod (N X h)) = (p.1 : ZMod (N X h)) := by
    intro p
    dsimp [u]
    exact wgk X h _ _
  have hM : 0 ≤ 2 * A X h ^ k := by
    apply mul_nonneg (by norm_num)
    exact pow_nonneg hA k
  have : NeZero (∏ p ∈ P X h, p) := wdW X h
  have wdp := Erdos1059.Analytic.wlg X hX wb hzP
    (fun u => (Ri X h i u) ^ 2) u hu (2 * A X h ^ k) hM wbX wG
  have weE : (∑ p : wv X, Real.log (p.1 : ℝ) * (Ri X h i (u p)) ^ 2) =
      ∑ p ∈ wz X, Real.log (p : ℝ) * (wbz X h i p) ^ 2 := by
    rw [wlB]
    apply Finset.sum_congr rfl
    intro p _hp
    dsimp [u]
    rw [wmn hX2 hyX h i p.2]
  rw [weE] at wdp
  have wbV : Erdos1059.Analytic.wdd * (2 * A X h ^ k) * X * (Parameters.x X) ^ (-(86 : ℝ)) =
      wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) := by
    unfold wbu
    ring
  rw [wbV] at wdp
  exact wdp
theorem wmf {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (u : (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ) :
    R X h (wcb X h u) = wbv X h u := by
  change wbv X h ((wcb X h).symm (wcb X h u)) = wbv X h u
  rw [MulEquiv.symm_apply_apply]
theorem wml {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (u : (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ) :
    Ri X h i (wcb X h u) = wbw X h i u := by
  change wbw X h i ((wcb X h).symm (wcb X h u)) = wbw X h i u
  rw [MulEquiv.symm_apply_apply]
theorem wjs {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (d : ℕ) (hd : d ∣ N X h) (ψ : DirichletCharacter ℂ d) :
    Erdos1059.wr (fun u => (((R X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ) =
      Erdos1059.wr (fun u => (((wbv X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ) := by
  have h_eq : ∀ u : (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ,
      (((R X h (wcb X h u)) ^ 2 : ℝ) : ℂ) = (((wbv X h u) ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [wmf]
  have : NeZero (N X h) := wdW X h
  have : NeZero (∏ q : Subtype (· ∈ P X h), q.val) := wfR X h
  exact wju (wcu X h) _ _ h_eq (wq d ψ) (wq d ψ)
    (wkH (wcu X h) d hd ψ)
theorem wjt {k : ℕ} (X : ℝ) (h : Fin k → ℕ) (i : Fin k)
    (d : ℕ) (hd : d ∣ N X h) (ψ : DirichletCharacter ℂ d) :
    Erdos1059.wr (fun u => (((Ri X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ) =
      Erdos1059.wr (fun u => (((wbw X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ) := by
  have h_eq : ∀ u : (ZMod (∏ q : Subtype (· ∈ P X h), q.val))ˣ,
      (((Ri X h i (wcb X h u)) ^ 2 : ℝ) : ℂ) = (((wbw X h i u) ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [wml]
  have : NeZero (N X h) := wdW X h
  have : NeZero (∏ q : Subtype (· ∈ P X h), q.val) := wfR X h
  exact wju (wcu X h) _ _ h_eq (wq d ψ) (wq d ψ)
    (wkH (wcu X h) d hd ψ)
structure wdg (X : ℝ) {k : ℕ} (h : Fin k → ℕ) : Prop where
  vanish_R : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
    ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
    Erdos1059.wr (fun u => (((wbv X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ) = 0
  bound_R : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
    (d : ℝ) ≤ ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) →
    ‖Erdos1059.wr (fun u => (((wbv X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ)‖ ≤
      2 * A X h ^ k * (d : ℝ) ^ (-(9 : ℝ) / 10)
  vanish_Ri : ∀ (i : Fin k) (d : ℕ) (_hd : d ∈ (Nat.divisors (N X h)).filter (1 < ·)) (ψ : DirichletCharacter ℂ d) (_hψ : ψ ∈ ww d),
    ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
    Erdos1059.wr (fun u => (((wbw X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ) = 0
  bound_Ri : ∀ (i : Fin k) (d : ℕ) (_hd : d ∈ (Nat.divisors (N X h)).filter (1 < ·)) (ψ : DirichletCharacter ℂ d) (_hψ : ψ ∈ ww d),
    (d : ℝ) ≤ ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) →
    ‖Erdos1059.wr (fun u => (((wbw X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ)‖ ≤
      2 * A X h ^ k * (d : ℝ) ^ (-(9 : ℝ) / 10)
structure wmo (X : ℝ) {k : ℕ} (h : Fin k → ℕ) : Prop where
  vanish_R : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
    ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
    Erdos1059.wr (fun u => (((R X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ) = 0
  bound_R : ∀ d ∈ (Nat.divisors (N X h)).filter (1 < ·), ∀ ψ ∈ ww d,
    (d : ℝ) ≤ ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) →
    ‖Erdos1059.wr (fun u => (((R X h u) ^ 2 : ℝ) : ℂ)) (wq d ψ)‖ ≤
      2 * A X h ^ k * (d : ℝ) ^ (-(9 : ℝ) / 10)
  vanish_Ri : ∀ (i : Fin k) (d : ℕ) (_hd : d ∈ (Nat.divisors (N X h)).filter (1 < ·)) (ψ : DirichletCharacter ℂ d) (_hψ : ψ ∈ ww d),
    ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) < (d : ℝ) →
    Erdos1059.wr (fun u => (((Ri X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ) = 0
  bound_Ri : ∀ (i : Fin k) (d : ℕ) (_hd : d ∈ (Nat.divisors (N X h)).filter (1 < ·)) (ψ : DirichletCharacter ℂ d) (_hψ : ψ ∈ ww d),
    (d : ℝ) ≤ ((⌊Parameters.D X⌋₊ ^ 2 : ℕ) : ℝ) →
    ‖Erdos1059.wr (fun u => (((Ri X h i u) ^ 2 : ℝ) : ℂ)) (wq d ψ)‖ ≤
      2 * A X h ^ k * (d : ℝ) ^ (-(9 : ℝ) / 10)
theorem wdg.wlN {k : ℕ} (X : ℝ) (h : Fin k → ℕ)
    (hyp : wdg X h) : wmo X h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd ψ hψ hgt
    have wH : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    rw [wjs X h d wH ψ]
    exact hyp.vanish_R d hd ψ hψ hgt
  · intro d hd ψ hψ hle
    have wH : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    rw [wjs X h d wH ψ]
    exact hyp.bound_R d hd ψ hψ hle
  · intro i d hd ψ hψ hgt
    have wH : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    rw [wjt X h i d wH ψ]
    exact hyp.vanish_Ri i d hd ψ hψ hgt
  · intro i d hd ψ hψ hle
    have wH : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    rw [wjt X h i d wH ψ]
    exact hyp.bound_Ri i d hd ψ hψ hle
theorem wxh [Fact H1] {k : ℕ} (X : ℝ) (hX : 3 ≤ X)
    (hyX : Parameters.y X < X) (h : Fin k → ℕ)
    (hyp : wdg X h) (hA : 0 ≤ A X h) :
    |∑ p ∈ wz X, Real.log (p : ℝ) * (R_nat X h p) ^ 2 -
      Erdos1059.Analytic.wbk X * Local.wc (fun u => (R X h u) ^ 2)| ≤
      wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) := by
  have hypN := hyp.wlN X h
  exact wxi X hX hyX h hypN.vanish_R hypN.bound_R hA
theorem wxj [Fact H1] {k : ℕ} (X : ℝ) (hX : 3 ≤ X)
    (hyX : Parameters.y X < X) (h : Fin k → ℕ) (i : Fin k)
    (hyp : wdg X h) (hA : 0 ≤ A X h) :
    |∑ p ∈ wz X, Real.log (p : ℝ) * (wbz X h i p) ^ 2 -
      Erdos1059.Analytic.wbk X * Local.wc (fun u => (Ri X h i u) ^ 2)| ≤
      wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) := by
  have hypN := hyp.wlN X h
  exact wxk X hX hyX h i (hypN.vanish_Ri i) (hypN.bound_Ri i) hA
theorem wxe [Fact H1] {k : ℕ} (X : ℝ) (hX : 3 ≤ X)
    (hyX : Parameters.y X < X) (h : Fin k → ℕ)
    (hyp : wdg X h) (hA : 0 ≤ A X h) :
    wdI X h wbu (A X h)
      (Local.wc (fun u => (R X h u) ^ 2))
      (fun i => Local.wc (fun u => (Ri X h i u) ^ 2)) := by
  constructor
  · have hR := wxh X hX hyX h hyp hA
    have wbV : wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) =
        wbu * X * (A X h) ^ k * (Parameters.x X) ^ (-(86 : ℝ)) := by ring
    rw [wbV] at hR
    exact hR
  · intro i
    have hRi := wxj X hX hyX h i hyp hA
    have wbV : wbu * A X h ^ k * X * (Parameters.x X) ^ (-(86 : ℝ)) =
        wbu * X * (A X h) ^ k * (Parameters.x X) ^ (-(86 : ℝ)) := by ring
    rw [wbV] at hRi
    exact hRi
theorem wop [Fact H1] {K : ℝ → ℕ}
    (hK : Asymptotics.IsLittleO Filter.atTop (fun X => (K X : ℝ)) Real.log)
    (hSF : ∀ᶠ X in Filter.atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) → k ≤ K X →
      wdg X h) :
    ∀ᶠ X in Filter.atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) → k ≤ K X →
      wdI X h wbu (A X h)
        (Local.wc (fun u => (R X h u) ^ 2))
        (fun i => Local.wc (fun u => (Ri X h i u) ^ 2)) := by
  have h3 : ∀ᶠ X in Filter.atTop, (3 : ℝ) ≤ X := Filter.eventually_ge_atTop 3
  have hyX := Parameters.wjn
  have whQ := wgy hK
  have wcy := SieveConstruction.wjh
  filter_upwards [h3, hyX, whQ, wcy, hSF] with X h3X hyXX wca wph hSFX k h h1 hinj hle hk
  have whR : (k : ℝ) ≤ Real.log X := wca k hk
  have hA1 : 1 ≤ A X h := wph k h h1 hinj hle whR
  have hA0 : 0 ≤ A X h := by linarith
  have hyp := hSFX k h h1 hinj hle hk
  exact wxe X h3X hyXX h hyp hA0
theorem wfS
    {N d : ℕ} [instN : NeZero N] (hd : d ∣ N) (hd1 : 1 < d)
    (ψ : DirichletCharacter ℂ d) (hψ : ψ ∈ ww d) :
    (wq (N := N) d ψ).conductor = d := by
  have hd0 : d ≠ 0 := by omega
  have wbd : 0 < d := by omega
  have wrt := wio hd hd0 ψ
  rw [wrt]
  have wbf := DirichletCharacter.conductor_changeLevel (χ := ψ) hd
  rw [wbf]
  have wrS := wxq d ψ hψ
  exact wrS
theorem wow [Fact H2] {K : ℝ → ℕ}
    (hK : Asymptotics.IsLittleO Filter.atTop (fun X => (K X : ℝ)) Real.log) :
    ∀ᶠ X in Filter.atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) → k ≤ K X →
      wdg X h := by
  have hSF := SieveFourier.wox hK
  filter_upwards [hSF] with X wpV k h h1 hinj hle hk
  have wfD := wpV k h hk h1 hinj hle
  have wjG : (fun u => (((wbv X h u) ^ 2 : ℝ) : ℂ)) = (fun u => ((wbv X h u : ℂ) ^ 2)) := by
    ext u
    push_cast
    rfl
  have wjH (i : Fin k) : (fun u => (((wbw X h i u) ^ 2 : ℝ) : ℂ)) = (fun u => ((wbw X h i u : ℂ) ^ 2)) := by
    ext u
    push_cast
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd ψ hψ hgt
    have wdt : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    have wH : d ∣ (∏ q : Subtype (· ∈ P X h), q.val) := by
      rw [wcu]
      exact wdt
    have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
    have hcond : (wq (N := ∏ q : Subtype (· ∈ P X h), q.val) d ψ).conductor = d :=
      wfS wH hd1 ψ hψ
    have whN : ⌊Parameters.D X⌋₊ ^ 2 < d := by
      exact_mod_cast hgt
    have whM : (Dn X) ^ 2 < (wq (N := ∏ q : Subtype (· ∈ P X h), q.val) d ψ).conductor :=
      whN.trans_eq hcond.symm
    have wbX := (wfD (wq d ψ)).1 whM
    rw [wjG]
    exact wbX.1
  · intro d hd ψ hψ _hle
    have wdt : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    have wH : d ∣ (∏ q : Subtype (· ∈ P X h), q.val) := by
      rw [wcu]
      exact wdt
    have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
    have hcond : (wq (N := ∏ q : Subtype (· ∈ P X h), q.val) d ψ).conductor = d :=
      wfS wH hd1 ψ hψ
    have wG := (wfD (wq d ψ)).2.1.1
    rw [wjG]
    rw [hcond] at wG
    exact wG
  · intro i d hd ψ hψ hgt
    have wdt : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    have wH : d ∣ (∏ q : Subtype (· ∈ P X h), q.val) := by
      rw [wcu]
      exact wdt
    have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
    have hcond : (wq (N := ∏ q : Subtype (· ∈ P X h), q.val) d ψ).conductor = d :=
      wfS wH hd1 ψ hψ
    have whN : ⌊Parameters.D X⌋₊ ^ 2 < d := by
      exact_mod_cast hgt
    have whM : (Dn X) ^ 2 < (wq (N := ∏ q : Subtype (· ∈ P X h), q.val) d ψ).conductor :=
      whN.trans_eq hcond.symm
    have wbX := (wfD (wq d ψ)).1 whM
    rw [wjH i]
    exact wbX.2 i
  · intro i d hd ψ hψ _hle
    have wdt : d ∣ N X h := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_filter d hd)
    have wH : d ∣ (∏ q : Subtype (· ∈ P X h), q.val) := by
      rw [wcu]
      exact wdt
    have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
    have hcond : (wq (N := ∏ q : Subtype (· ∈ P X h), q.val) d ψ).conductor = d :=
      wfS wH hd1 ψ hψ
    have wG := (wfD (wq d ψ)).2.1.2 i
    rw [wjH i]
    rw [hcond] at wG
    exact wG
theorem woq [Fact H1] [Fact H2] {K : ℝ → ℕ}
    (hK : Asymptotics.IsLittleO Filter.atTop (fun X => (K X : ℝ)) Real.log) :
    ∀ᶠ X in Filter.atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) → k ≤ K X →
      wdI X h wbu (A X h)
        (Local.wc (fun u => (R X h u) ^ 2))
        (fun i => Local.wc (fun u => (Ri X h i u) ^ 2)) :=
  wop hK (wow hK)
end

-- FinalProof
section
open Filter Topology
namespace Erdos1059
lemma wmR {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (f : Ω → ℝ) :
    0 ≤ Local.wc (fun x => (f x) ^ 2) := by
  dsimp [Local.wc]
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · exact Nat.cast_nonneg _
theorem wAv [Fact H1] [Fact H2]
    (K : ℝ → ℕ) (hK : (fun X ↦ (K X : ℝ)) =o[atTop] Real.log) :
    ∃ C₀ E : ℝ, PrimeMomentComparison.wmp K C₀ E := by
  obtain ⟨C₀, wpx, wsb⟩ := ResidualMoment.wou hK
  let E := wbu
  have wpC : 0 < E := wyD
  refine ⟨C₀, E, wpx.le, wpC.le, ?_⟩
  have wrW := PrincipalMoment.wor hK
  have wsC := woq hK
  have wqa := SieveConstruction.wjh
  have weA := PrimeMomentComparison.wgy hK
  have wfF : ∀ᶠ X in atTop,
      (∀ (k : ℕ) (_hk : k ≤ K X) (h : Fin k → ℕ) (_h_pos : ∀ j, 1 ≤ h j)
        (_h_inj : Function.Injective h) (_h_le : ∀ j, (h j : ℝ) ≤ X) (i : Fin k),
        Local.wc (fun u : (ZMod (SieveConstruction.N X h))ˣ =>
          (SieveConstruction.Ri X h i u) ^ 2) ≤
          C₀ * (SieveConstruction.A X h) ^ k *
            (Real.exp (-Parameters.u X / 2) + (Real.log (Parameters.D X) / Parameters.z X) ^ 2)) ∧
      (∀ (k : ℕ), k ≤ K X → ∀ (h : Fin k → ℕ),
        (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
        (1 / 2 : ℝ) * (SieveConstruction.A X h) ^ k ≤
          Local.wc (fun x : (q : Subtype (· ∈ SieveConstruction.P X h)) → (ZMod q.val)ˣ =>
            (SieveConstruction.wdJ X h x) ^ 2)) ∧
      (∀ (k : ℕ) (h : Fin k → ℕ),
        (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) → k ≤ K X →
        PrimeMomentComparison.wdI X h E (SieveConstruction.A X h)
          (Local.wc (fun u => (SieveConstruction.R X h u) ^ 2))
          (fun i => Local.wc (fun u => (SieveConstruction.Ri X h i u) ^ 2))) ∧
      (∀ (k : ℕ) (h : Fin k → ℕ),
        (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
        ((k : ℝ) ≤ Real.log X) →
        1 ≤ SieveConstruction.A X h) ∧
      (∀ k : ℕ, k ≤ K X → (k : ℝ) ≤ Real.log X) := by
    filter_upwards [wsb, wrW, wsC, wqa, weA]
      with X hres hprinc htrans hA hklog
    exact ⟨hres, hprinc, htrans, hA, hklog⟩
  rcases Filter.eventually_atTop.mp wfF with ⟨X₀, hX₀⟩
  refine ⟨X₀, ?_⟩
  intro X hX k hk h hinj wcp
  have wey := hX₀ X hX
  have hres := wey.1
  have hprinc := wey.2.1
  have htrans := wey.2.2.1
  have wpg := wey.2.2.2.1
  have hklog := wey.2.2.2.2
  have wU : ∀ i, 1 ≤ h i := fun i => (wcp i).1
  have h_le : ∀ i, (h i : ℝ) ≤ X := fun i => (wcp i).2
  have whR : (k : ℝ) ≤ Real.log X := hklog k hk
  have wcy : 1 ≤ SieveConstruction.A X h := wpg k h wU hinj h_le whR
  let μ_princ := Local.wc (fun u : (ZMod (SieveConstruction.N X h))ˣ => (SieveConstruction.R X h u) ^ 2)
  let μ_res := fun i : Fin k =>
    Local.wc (fun u : (ZMod (SieveConstruction.N X h))ˣ => (SieveConstruction.Ri X h i u) ^ 2)
  have wrV : PrimeMomentComparison.wgg k (SieveConstruction.A X h) μ_princ := by
    dsimp [PrimeMomentComparison.wgg, μ_princ]
    rw [SieveConstruction.wmE]
    exact hprinc k hk h wU hinj h_le
  have wsa : PrimeMomentComparison.wgh X C₀ (SieveConstruction.A X h) μ_res := by
    dsimp [PrimeMomentComparison.wgh, μ_res]
    refine ⟨?_, ?_⟩
    · intro i
      exact wmR _
    · intro i
      exact hres k hk h wU hinj h_le i
  have wsB : PrimeMomentComparison.wdI X h E (SieveConstruction.A X h) μ_princ μ_res :=
    htrans k h wU hinj h_le hk
  have w := PrimeMomentComparison.wdH.wwV
    wcy wrV wsa wsB
  exact ⟨SieveConstruction.A X h, ⟨w⟩⟩
end Erdos1059
end

open Erdos1059 Erdos1059.PrimeMomentComparison Filter
theorem wnt [Fact H1] [Fact H2] : ∀ K : ℝ → ℕ, (fun X => (K X : ℝ)) =o[atTop] Real.log →
  ∀ᶠ X in atTop, X / 2 ≤ (∑ p ∈ (Finset.Ioc ⌊2*X⌋₊ ⌊3*X⌋₊).filter Nat.Prime, Real.log (p : ℝ)) → (∑ p ∈ (Finset.Ioc ⌊2*X⌋₊ ⌊3*X⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ≤ 5 * X →
  ∀ k ≤ K X, ∀ h : Fin k → ℕ, Function.Injective h → (∀ i, 1 ≤ h i ∧ (h i : ℝ) ≤ X) →
  ∃ p : ℕ, p.Prime ∧ 2*X < p ∧ (p : ℝ) ≤ 3*X ∧ ∀ i, (p - h i).Composite := by
  intro K hK
  obtain ⟨C, E, hc, he, X₀, hm⟩ := wAv K hK
  have htail := Parameters.wom hK ((1 / 8 : ℝ) / (5 * C + E + 1))
    (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop X₀, htail,
    woj E, wgy hK,
    SieveConstruction.wos] with X hx hx₀ ht herr hklog hq
  intro hlo hhi k hk h hi hb
  obtain ⟨A, ⟨w⟩⟩ := hm X hx₀ k hk h hi hb
  have hp := hq k h (fun i => (hb i).1) hi (fun i => (hb i).2) (hklog k hk)
  let v := wyE hx (fun i => (hb i).2) hp hc he hlo hhi herr w
  exact woy hx h (fun i => (hb i).2)
    v.wb v.wcz v.R v.Ri v.pointwise (by norm_num : (0 : ℝ) < 1/8)
    (by positivity : 0 ≤ 5 * C + E) w.hA v.lower_bound v.upper_bound (ht k hk)
end
theorem OMA.solution : OMA.R_Erdos1059_erdos_1059_R2.H3 := by
  intro hv hn
  have : Fact OMA.R_Erdos1059_erdos_1059_R2.H1 := ⟨hv⟩
  have : Fact OMA.R_Erdos1059_erdos_1059_R2.H2 := ⟨hn⟩
  exact wnt
