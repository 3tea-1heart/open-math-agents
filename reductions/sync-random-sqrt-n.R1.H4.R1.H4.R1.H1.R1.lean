import OMAReductions.R_sync_random_sqrt_n_R1_H4_R1_H4_R1
import Mathlib
/- 
改编自 Linh V. H. Le 的 SzykulaAvgReset (Apache-2.0)。
https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail
https://doi.org/10.5281/zenodo.25415274
版本 21c6feb5f3778885afca0c205751e0096bae4bc7。仅保留高概率上界所需部分，
按 OMA 的接口分解证明，并适配 Lean 4.33.1。
-/
noncomputable section

/- 通过重采样比较独立词分布，分命中与未命中两种情况控制新状态的分布。 -/
/- 局部估计共用的单词切片、轨迹前缀、首次揭示时间和乘积分布分解。 -/
namespace SzykulaAvgReset.Step1
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
open fiberConditions patchedMaps localLaws deterministicRuns stepTrajectories unusedTargets
open localOutputs outputWords coupledLaws birthSets rareEvents checkpointEvents
open walkEstimates blockEstimates
lemma segmentBounds :
    let rec subword (w : List Bool) (a b : ℕ) : List Bool :=
      (w.drop a).take (b - a)
    ∀ (w : List Bool) (a : ℕ),
    let F := fun b : ℕ => (subword w a b).length ≤ b - a
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro w a F
  simp only [not_exists, not_not]
namespace segmentBounds
end segmentBounds
open segmentBounds
lemma log_two_gt_step1 : (693 / 1000 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith only [h]
lemma log_two_lt_step1 : Real.log 2 < (694 / 1000 : ℝ) := by
  have h := Real.log_two_lt_d9
  linarith only [h]
lemma log_le_tangent {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Real.log y ≤ Real.log a + y / a - 1 := by
  have h1 : Real.log (y / a) ≤ y / a - 1 := Real.log_le_sub_one_of_pos (div_pos hy ha)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt ha)] at h1
  linarith only [h1]
lemma L_max_ge_1000 {n : ℕ} (hn : N0 ≤ n) : (1000 : ℝ) ≤ (L_max n : ℝ) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hM : (1 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith only [hL])
  unfold L_max
  rw [hmax]
  have h1 : (1000 : ℝ) ≤ 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
    nlinarith only [hL, hM]
  exact le_trans h1 (Nat.le_ceil _)
lemma L_max_le_poly {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) ≤ 176 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hM : (1 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith only [hL])
  unfold L_max
  rw [hmax]
  have hc : (Nat.ceil (175 * log2Real n * (Real.log (log2Real n) / Real.log 2)) : ℝ) ≤
      175 * log2Real n * (Real.log (log2Real n) / Real.log 2) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hLM : 1 ≤ log2Real n * (Real.log (log2Real n) / Real.log 2) := by nlinarith only [hL, hM]
  linarith only [hc, hLM]
lemma K_pre_ge_one {n : ℕ} (hn : N0 ≤ n) : 1 ≤ K_pre n := by
  unfold K_pre
  apply Nat.ceil_pos.mpr
  have hlogn : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  positivity
lemma K_pre_le_cubic {n : ℕ} (hn : N0 ≤ n) :
    (K_pre n : ℝ) ≤ (3 / 2 : ℝ) * (L_max n : ℝ) ^ 3 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hLm : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hn
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_lt : Real.log 2 < 694 / 1000 := log_two_lt_step1
  have hlogn_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real; field_simp [ne_of_gt hlog2_pos]
  have hlog2_le_Lm : log2Real n ≤ (1 / 175 : ℝ) * (L_max n : ℝ) := by
    have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
    have hM : (1 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_le_log (by norm_num) (by linarith only [hL])
    have hc : 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) ≤ (L_max n : ℝ) := by
      unfold L_max; rw [hmax]; exact Nat.le_ceil _
    nlinarith only [hL, hM, hc]
  have hinner : ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) ≤
      (745 / 1000 : ℝ) * (L_max n : ℝ) := by
    rw [hlogn_eq]
    have h1 : ((L_max n : ℝ) + 2) * Real.log 2 ≤ (696 / 1000 : ℝ) * (L_max n : ℝ) := by
      nlinarith only [hLm, hlog2_lt, hlog2_pos]
    have h2 : 11 * (log2Real n * Real.log 2) ≤ (45 / 1000 : ℝ) * (L_max n : ℝ) := by
      have h3 : log2Real n * Real.log 2 ≤ ((1 / 175 : ℝ) * (L_max n : ℝ)) * (694 / 1000 : ℝ) := by
        have hnn : 0 ≤ log2Real n := by linarith only [hL]
        nlinarith only [hlog2_le_Lm, hlog2_lt, hlog2_pos, hnn]
      nlinarith only [h3, hLm]
    linarith only [h1, h2]
  have hsq : ((L_max n : ℝ) + 1) ^ 2 ≤ (1003 / 1000 : ℝ) * (L_max n : ℝ) ^ 2 := by
    nlinarith only [hLm]
  have hprod : 2 * ((L_max n : ℝ) + 1) ^ 2 *
      (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) + 1 ≤
      (3 / 2 : ℝ) * (L_max n : ℝ) ^ 3 := by
    have hmain : 2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) ≤
        2 * ((1003 / 1000 : ℝ) * (L_max n : ℝ) ^ 2) * ((745 / 1000 : ℝ) * (L_max n : ℝ)) := by
      have h1 : 0 ≤ ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) := by
        rw [hlogn_eq]; positivity
      have h2 : 0 ≤ 2 * ((L_max n : ℝ) + 1) ^ 2 := by positivity
      calc 2 * ((L_max n : ℝ) + 1) ^ 2 *
              (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ))
          ≤ 2 * ((L_max n : ℝ) + 1) ^ 2 * ((745 / 1000 : ℝ) * (L_max n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner h2
        _ ≤ 2 * ((1003 / 1000 : ℝ) * (L_max n : ℝ) ^ 2) * ((745 / 1000 : ℝ) * (L_max n : ℝ)) := by
            gcongr
    have hcube : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (L_max n : ℝ) ^ 3 := by
      have h2 : (1000 : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLm]
      nlinarith only [hLm, h2]
    have hcube_pos : 0 ≤ (L_max n : ℝ) ^ 3 := by positivity
    linarith only [hmain, hcube, hcube_pos]
  unfold K_pre
  have hceil : (Nat.ceil (2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ))) : ℝ) ≤
      2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by rw [hlogn_eq]; positivity))
  linarith only [hceil, hprod]
lemma nine_log_L_max_le {n : ℕ} (hn : N0 ≤ n) :
    9 * Real.log (L_max n : ℝ) + 6 ≤ (3 / 8 : ℝ) * Real.log (n : ℝ) := by
  have hx : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hx_pos : 0 < log2Real n := by linarith only [hx]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt_step1
  have hlog2_hi : Real.log 2 < (694 / 1000 : ℝ) := log_two_lt_step1
  have hlogn_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real; field_simp [ne_of_gt hlog2_pos]
  have hlog500 : Real.log (500 : ℝ) ≤ 9 * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num) (show (500 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) by norm_num)
    rw [Real.log_pow] at h1; simpa using h1
  have hlogx : Real.log (log2Real n) ≤ 9 * (694 / 1000 : ℝ) + log2Real n / 500 - 1 := by
    have ht := log_le_tangent (a := 500) (y := log2Real n) (by norm_num) hx_pos
    linarith only [ht, hlog500, hlog2_hi]
  set M : ℝ := Real.log (log2Real n) / Real.log 2
  have hM_pos : 0 < M := div_pos (Real.log_pos (by linarith only [hx])) hlog2_pos
  have hM_le : M ≤ (9 * (694 / 1000 : ℝ) + log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by
    dsimp only [M]
    have h1 : Real.log (log2Real n) / Real.log 2 ≤ Real.log (log2Real n) / (693 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt (Real.log_pos (by linarith only [hx])))
        (by norm_num) (le_of_lt hlog2_lo)
    have h2 : Real.log (log2Real n) / (693 / 1000 : ℝ) ≤
        (9 * (694 / 1000 : ℝ) + log2Real n / 500 - 1) / (693 / 1000 : ℝ) :=
      div_le_div_of_nonneg_right hlogx (by norm_num)
    exact le_trans h1 h2
  have hlog9 : Real.log (9 : ℝ) ≤ (10 / 3 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num) (show (9 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith only [h1]
  have hlogM : Real.log M ≤ (10 / 3 : ℝ) * (694 / 1000 : ℝ) + M / 9 - 1 := by
    have ht := log_le_tangent (a := 9) (y := M) (by norm_num) hM_pos
    linarith only [ht, hlog9, hlog2_hi]
  have hlog176 : Real.log (176 : ℝ) ≤ (15 / 2 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num) (show (176 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (15 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith only [h1]
  have hLm_pos : (0 : ℝ) < (L_max n : ℝ) := lt_of_lt_of_le (by norm_num) (L_max_ge_1000 hn)
  have hlogLm : Real.log (L_max n : ℝ) ≤
      (15 / 2 : ℝ) * (694 / 1000 : ℝ) + Real.log (log2Real n) + Real.log M := by
    have h1 := Real.log_le_log hLm_pos (L_max_le_poly hn)
    rw [Real.log_mul (by positivity) (ne_of_gt hM_pos),
      Real.log_mul (by norm_num) (ne_of_gt hx_pos)] at h1
    linarith only [h1, hlog176, hlog2_hi]
  have hrhs_ge : (3 / 8 : ℝ) * (693 / 1000 : ℝ) * log2Real n ≤ (3 / 8 : ℝ) * Real.log (n : ℝ) := by
    rw [hlogn_eq]
    nlinarith only [hlog2_lo, hx_pos]
  linarith only [hlogLm, hlogx, hlogM, hM_le, hx, hrhs_ge]
lemma two_hundred_L_max_pow_nine_le {n : ℕ} (hn : N0 ≤ n) :
    200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h2 : 2 ≤ n := le_trans two_le_N0 hn; positivity
  have hLm_pos : (0 : ℝ) < (L_max n : ℝ) := lt_of_lt_of_le (by norm_num) (L_max_ge_1000 hn)
  have hexp6 : (200 : ℝ) ≤ Real.exp 6 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 7
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hlog200 : Real.log (200 : ℝ) ≤ 6 := by
    have h := Real.log_le_log (by norm_num) hexp6
    rwa [Real.log_exp] at h
  have h9 := nine_log_L_max_le hn
  have hlog_le : Real.log (200 * (L_max n : ℝ) ^ 9) ≤ Real.log ((n : ℝ) ^ ((3 : ℝ) / 8)) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_rpow hn_pos]
    push_cast
    linarith only [hlog200, h9]
  exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hn_pos _)).mp hlog_le
lemma J0Param_ge_one {n : ℕ} (hn : N0 ≤ n) : 1 ≤ J0Param n := by
  unfold J0Param log43Real
  apply Nat.ceil_pos.mpr
  have hlogn : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  positivity
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) hx (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  have h1 := (abs_le.mp hb).2
  nlinarith only [h1]
lemma sm_ge_log_n_step1 {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : Fin (M_epochs n)} :
    1000000 * Real.log (n : ℝ) ≤ sEpoch n δ₀ (m.1 + 1) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have hB : 4 * log2Real n ≤ (B_macro n : ℝ) := by unfold B_macro; exact Nat.le_ceil _
  have hLm : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hlog2_lt : Real.log 2 < 694 / 1000 := log_two_lt_step1
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlogn_le : Real.log (n : ℝ) ≤ log2Real n := by
    have hlogn_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
      unfold log2Real; field_simp [ne_of_gt hlog2_pos]
    rw [hlogn_eq]
    nlinarith only [hL, hlog2_lt, hlog2_pos]
  have hsM : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
  have hsm : sEpoch n δ₀ (M_epochs n) ≤ sEpoch n δ₀ (m.1 + 1) :=
    sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
  have hcube : (1000 : ℝ) ≤ (L_max n : ℝ) ^ 3 := by
    have h2 : (1000 : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLm]
    nlinarith only [hLm, h2]
  have hB_pos : 0 ≤ (B_macro n : ℝ) := by linarith only [hL, hB]
  have h1 : 1000000 * log2Real n ≤ 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by
    have h2 : 1000000 * log2Real n ≤ 100000 * (4 * log2Real n) * 1000 := by linarith only [hL]
    have h3 : 100000 * (4 * log2Real n) * 1000 ≤ 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by
      gcongr
    exact le_trans h2 h3
  linarith only [hlogn_le, h1, hsM, hsm]
lemma eventEpre_any_len {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (v : Fin n) (u : List Bool) (hu : u.length ≤ batchLen n δ₀ (m.1 + 1)) :
    open Classical in
    (Finset.univ.filter (fun x =>
      survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 u x ∧ applyWord D.val.1 u x = v)).card ≤ K_pre n := by
  classical
  cases u with
  | nil =>
    have hsub : Finset.univ.filter (fun x =>
        survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 [] x ∧ applyWord D.val.1 [] x = v) ⊆ {v} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_singleton.mpr hx.2.2
    exact le_trans (Finset.card_le_card hsub) (by simpa using K_pre_ge_one hadm.1)
  | cons c ws =>
    exact D.property.2.2.2.2.2.1 v (c :: ws) (by simp) hu
lemma exists_prefix_count_eq :
    ∀ (w : List Bool) (k : ℕ), k ≤ w.count true →
      ∃ r ≤ w.length, (w.take r).count true = k
  | [], k, hk => by
    have hk0 : k = 0 := by simpa using hk
    exact ⟨0, le_rfl, by simp [hk0]⟩
  | c :: ws, k, hk => by
    cases k with
    | zero => exact ⟨0, Nat.zero_le _, by simp⟩
    | succ k' =>
      cases c with
      | false =>
        have hk' : k' + 1 ≤ ws.count true := by simpa [List.count_cons] using hk
        obtain ⟨r, hr, hcnt⟩ := exists_prefix_count_eq ws (k' + 1) hk'
        exact ⟨r + 1, Nat.succ_le_succ hr, by simpa [List.take_succ_cons, List.count_cons] using hcnt⟩
      | true =>
        have hk' : k' ≤ ws.count true := by
          have : k' + 1 ≤ ws.count true + 1 := by simpa [List.count_cons] using hk
          omega
        obtain ⟨r, hr, hcnt⟩ := exists_prefix_count_eq ws k' hk'
        exact ⟨r + 1, Nat.succ_le_succ hr, by
          simp [List.take_succ_cons, hcnt]⟩
lemma isBlueSafe_take_step1 {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) :
    ∀ (w : List Bool) (r : ℕ) (x : Fin n),
      isBlueSafe A χ w x → isBlueSafe A χ (w.take r) x
  | [], _, _, _ => by simp [isBlueSafe]
  | _ :: _, 0, _, _ => by simp [isBlueSafe]
  | c :: ws, r + 1, x, h => by
    simp only [List.take_succ_cons, isBlueSafe] at h ⊢
    exact ⟨h.1, isBlueSafe_take_step1 A χ ws r (A c x) h.2⟩
lemma blueSafeStarts_high_card_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (W : List Bool) (hW_len : W.length ≤ L_max n) (hW_cnt : J0Param n ≤ W.count true) :
    ((blueSafeStarts D.val.1 D.val.2.1 W).card : ℝ) ≤ (14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
  have hJ1 : 1 ≤ J0Param n := J0Param_ge_one hadm.1
  obtain ⟨r, hr_le, hr_cnt⟩ := exists_prefix_count_eq W (J0Param n - 1) (by omega)
  set W' := W.take r
  have hW'_len : W'.length ≤ L_max n := by
    change (W.take r).length ≤ L_max n
    rw [List.length_take]
    exact le_trans (Nat.min_le_right _ _) hW_len
  have hW'_cnt : W'.count true < J0Param n := by omega
  have hsub : blueSafeStarts D.val.1 D.val.2.1 W ⊆ blueSafeStarts D.val.1 D.val.2.1 W' := by
    intro x hx
    simp only [blueSafeStarts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact isBlueSafe_take_step1 D.val.1 D.val.2.1 W r x hx
  have hcard_le : ((blueSafeStarts D.val.1 D.val.2.1 W).card : ℝ) ≤ ((blueSafeStarts D.val.1 D.val.2.1 W').card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hEDR := (D.property.2.2.2.2.2.2.2.1 W' hW'_len hW'_cnt).2.1
  rw [hr_cnt] at hEDR
  have hpow_eq : thetaBlue ^ (J0Param n - 1) = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ (J0Param n) := by
    unfold thetaBlue
    have hsplit : J0Param n = (J0Param n - 1) + 1 := by omega
    conv_rhs => rw [hsplit, pow_succ]
    ring
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hJ_ge : (7 / 20 : ℝ) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) ≤ (J0Param n : ℝ) := by
    unfold J0Param log43Real; exact Nat.le_ceil _
  have hpow_le : (3 / 4 : ℝ) ^ (J0Param n) ≤ (n : ℝ) ^ (-(7 : ℝ) / 20) := by
    have h1 : (3 / 4 : ℝ) ^ (J0Param n) = Real.exp (-(J0Param n : ℝ) * Real.log (4 / 3 : ℝ)) := by
      have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), hlog34]
      ring_nf
    have h2 : (n : ℝ) ^ (-(7 : ℝ) / 20) = Real.exp (-(7 / 20 : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hmul : (7 / 20 : ℝ) * Real.log (n : ℝ) ≤ (J0Param n : ℝ) * Real.log (4 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hJ_ge (le_of_lt hlog43_pos)
      rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog43_pos)] at this
    linarith only [hmul]
  have hfinal : (104 / 100 : ℝ) * ((n : ℝ) * thetaBlue ^ (J0Param n - 1)) ≤
      (14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
    rw [hpow_eq]
    have hnn : 0 ≤ (n : ℝ) := le_of_lt hn_pos
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(7 : ℝ) / 20) := le_of_lt (Real.rpow_pos_of_pos hn_pos _)
    calc (104 / 100 : ℝ) * ((n : ℝ) * ((4 / 3 : ℝ) * (3 / 4 : ℝ) ^ J0Param n))
        = (416 / 300 : ℝ) * (n : ℝ) * (3 / 4 : ℝ) ^ J0Param n := by ring
      _ ≤ (416 / 300 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by gcongr
      _ ≤ (14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by nlinarith only [hnn, hrpow_nn]
  exact le_trans (le_trans hcard_le hEDR) hfinal
lemma subword_length_le (w : List Bool) (a b : ℕ) :
    (subword w a b).length ≤ w.length := by
  unfold subword
  rw [List.length_take, List.length_drop]
  omega
lemma subword_length_eq (w : List Bool) {a b : ℕ} (hb : b ≤ w.length) :
    (subword w a b).length = b - a := by
  unfold subword
  rw [List.length_take, List.length_drop]
  omega
lemma take_eq_append_subword (w : List Bool) {a b : ℕ} (hab : a ≤ b) :
    w.take b = w.take a ++ subword w a b := by
  unfold subword
  have h1 : w = w.take a ++ w.drop a := (List.take_append_drop a w).symm
  conv_lhs => rw [h1]
  rw [List.take_append]
  have hlen : (w.take a).length ≤ b := le_trans (List.length_take_le a w) hab
  by_cases ha : a ≤ w.length
  · have ht : (w.take a).length = a := List.length_take_of_le ha
    rw [List.take_of_length_le hlen, ht]
  · have hwa : w.take a = w := List.take_of_length_le (by omega)
    have hda : w.drop a = [] := List.drop_of_length_le (by omega)
    rw [hwa, hda]
    simp [List.take_of_length_le (by omega : w.length ≤ b)]
lemma applyWord_take_succ_step1 {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool)
    {s : ℕ} {c : Bool} (hc : w[s]? = some c) (x : Fin n) :
    applyWord A (w.take (s + 1)) x = A c (applyWord A (w.take s) x) := by
  have hs : s < w.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hc
    cases hc
  have hget : w[s] = c := by
    rw [List.getElem?_eq_getElem hs] at hc
    exact Option.some.inj hc
  rw [List.take_succ_eq_append_getElem hs, hget, applyWord_append]
  rfl
lemma detRun_fst_eq_image {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w : List Bool) :
    (detRun A χ S U w).1 = S.image (applyWord A w) := by
  induction w generalizing S U with
  | nil =>
    ext x
    simp [detRun, applyWord]
  | cons c ws ih =>
    simp only [detRun, ih]
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [applyWord_cons]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨A c x, ⟨x, hx, rfl⟩, by simp [applyWord_cons]⟩
lemma mem_detStateAt_iff {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) (z : Fin n) :
    z ∈ detStateAt A χ S₀ U₀ w τ ↔ ∃ x₀ ∈ S₀, applyWord A (w.take τ) x₀ = z := by
  unfold detStateAt
  rw [detRun_fst_eq_image, Finset.mem_image]
lemma detRevAt_succ {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length) :
    detRevAt A χ S₀ U₀ w (s + 1) =
      if w[s] then
        detRevAt A χ S₀ U₀ w s ∪ (detStateAt A χ S₀ U₀ w s).filter (fun v => χ v = false)
      else detRevAt A χ S₀ U₀ w s := by
  unfold detRevAt detStateAt
  rw [List.take_succ_eq_append_getElem hs, detRun_append]
  simp [detRun]
lemma detStateAt_succ {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length) :
    detStateAt A χ S₀ U₀ w (s + 1) = (detStateAt A χ S₀ U₀ w s).image (A w[s]) := by
  unfold detStateAt
  rw [List.take_succ_eq_append_getElem hs, detRun_append]
  simp [detRun]
lemma detRevAt_mono {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {a b : ℕ} (hab : a ≤ b) :
    detRevAt A χ S₀ U₀ w a ⊆ detRevAt A χ S₀ U₀ w b := by
  unfold detRevAt
  rw [take_eq_append_subword w hab, detRun_append]
  exact detRun_U_subset A χ _ _ _
lemma U₀_subset_detRevAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    U₀ ⊆ detRevAt A χ S₀ U₀ w τ :=
  detRun_U_subset A χ S₀ U₀ (w.take τ)
lemma exists_red_step_of_mem_detRevAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {v : Fin n} (hv_notU0 : v ∉ U₀) :
    ∀ τ, v ∈ detRevAt A χ S₀ U₀ w τ →
      ∃ s < τ, w[s]? = some true ∧ v ∈ detStateAt A χ S₀ U₀ w s ∧ χ v = false
  | 0, hv_in => by
    simp [detRevAt, detRun] at hv_in
    exact absurd hv_in hv_notU0
  | τ + 1, hv_in => by
    by_cases hτ : τ < w.length
    · rw [detRevAt_succ A χ S₀ U₀ w hτ] at hv_in
      by_cases hwt : w[τ] = true
      · simp only [hwt] at hv_in
        rcases Finset.mem_union.mp hv_in with hprev | hnew
        · obtain ⟨s, hs, hws, hS, hχ⟩ := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hprev
          exact ⟨s, Nat.lt_succ_of_lt hs, hws, hS, hχ⟩
        · rw [Finset.mem_filter] at hnew
          exact ⟨τ, Nat.lt_succ_self τ, by rw [List.getElem?_eq_getElem hτ, hwt], hnew.1, hnew.2⟩
      · simp only [hwt] at hv_in
        obtain ⟨s, hs, hws, hS, hχ⟩ := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hv_in
        exact ⟨s, Nat.lt_succ_of_lt hs, hws, hS, hχ⟩
    · have htake : w.take (τ + 1) = w.take τ := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have hv_prev : v ∈ detRevAt A χ S₀ U₀ w τ := by
        unfold detRevAt at hv_in ⊢; rwa [htake] at hv_in
      obtain ⟨s, hs, hws, hS, hχ⟩ := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hv_prev
      exact ⟨s, Nat.lt_succ_of_lt hs, hws, hS, hχ⟩
lemma mem_detRevAt_sdiff_iff {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) (v : Fin n) :
    v ∈ detRevAt A χ S₀ U₀ w τ \ U₀ ↔
      ∃ s < τ, w[s]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w s := by
  constructor
  · intro hv
    have hv_in : v ∈ detRevAt A χ S₀ U₀ w τ := (Finset.mem_sdiff.mp hv).1
    have hv_notU0 : v ∉ U₀ := (Finset.mem_sdiff.mp hv).2
    have hex := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hv_in
    classical
    let s0 := Nat.find hex
    have hs0 := Nat.find_spec hex
    refine ⟨s0, hs0.1, hs0.2.1, ?_⟩
    unfold freshAt freshRedSet
    rw [Finset.mem_filter]
    refine ⟨hs0.2.2.1, hs0.2.2.2, ?_⟩
    intro hmemU
    obtain ⟨s', hs'_lt, hws', hS', hχ'⟩ :=
      exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 s0 hmemU
    exact Nat.find_min hex hs'_lt ⟨lt_trans hs'_lt hs0.1, hws', hS', hχ'⟩
  · rintro ⟨s, hs, hws, hvF⟩
    unfold freshAt freshRedSet at hvF
    rw [Finset.mem_filter] at hvF
    have hs_len : s < w.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hws
      cases hws
    have hget : w[s] = true := by
      rw [List.getElem?_eq_getElem hs_len] at hws
      exact Option.some.inj hws
    have hv_notU0 : v ∉ U₀ := fun h => hvF.2.2 (U₀_subset_detRevAt A χ S₀ U₀ w s h)
    have hv_succ : v ∈ detRevAt A χ S₀ U₀ w (s + 1) := by
      rw [detRevAt_succ A χ S₀ U₀ w hs_len]
      simp only [hget, ↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvF.1, hvF.2.1⟩)
    exact Finset.mem_sdiff.mpr ⟨detRevAt_mono A χ S₀ U₀ w (Nat.succ_le_of_lt hs) hv_succ, hv_notU0⟩
lemma freshAt_reveal_unique {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s₁ s₂ : ℕ} {v : Fin n}
    (h1 : w[s₁]? = some true) (hf1 : v ∈ freshAt A χ S₀ U₀ w s₁)
    (h2 : w[s₂]? = some true) (hf2 : v ∈ freshAt A χ S₀ U₀ w s₂) :
    s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem := (mem_detRevAt_sdiff_iff A χ S₀ U₀ w s₂ v).mpr ⟨s₁, hlt, h1, hf1⟩
    have hnot : v ∉ detRevAt A χ S₀ U₀ w s₂ := (Finset.mem_filter.mp hf2).2.2
    exact hnot (Finset.mem_sdiff.mp hmem).1
  · have hmem := (mem_detRevAt_sdiff_iff A χ S₀ U₀ w s₁ v).mpr ⟨s₂, hgt, h2, hf2⟩
    have hnot : v ∉ detRevAt A χ S₀ U₀ w s₁ := (Finset.mem_filter.mp hf1).2.2
    exact hnot (Finset.mem_sdiff.mp hmem).1
lemma detRevTime_eq_of_fresh {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} {v : Fin n}
    (hs : s < w.length) (hws : w[s]? = some true) (hf : v ∈ freshAt A χ S₀ U₀ w s) :
    detRevTime A χ S₀ U₀ w v = s := by
  classical
  unfold detRevTime
  have hex : ∃ t < w.length, w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t := ⟨s, hs, hws, hf⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  exact freshAt_reveal_unique A χ S₀ U₀ w hspec.2.1 hspec.2.2 hws hf
lemma detRevTime_spec_of_mem_sdiff {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {τ : ℕ} (hτ : τ ≤ w.length) {v : Fin n}
    (hv : v ∈ detRevAt A χ S₀ U₀ w τ \ U₀) :
    detRevTime A χ S₀ U₀ w v < τ ∧
    w[detRevTime A χ S₀ U₀ w v]? = some true ∧
    v ∈ freshAt A χ S₀ U₀ w (detRevTime A χ S₀ U₀ w v) := by
  obtain ⟨s, hs, hws, hfs⟩ := (mem_detRevAt_sdiff_iff A χ S₀ U₀ w τ v).mp hv
  have hs_len : s < w.length := lt_of_lt_of_le hs hτ
  have heq := detRevTime_eq_of_fresh A χ S₀ U₀ w hs_len hws hfs
  rw [heq]
  exact ⟨hs, hws, hfs⟩
lemma survivesInBlue_iff_isBlueSafe {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (w : List Bool) (x : Fin n) :
    survivesInBlue A χ w x ↔ isBlueSafe A χ w x := by
  unfold survivesInBlue
  induction w generalizing x with
  | nil => simp [survivesInBU, isBlueSafe]
  | cons c ws ih =>
    simp [survivesInBU, isBlueSafe, ih]
lemma isBlueSafe_imp_survivesInBU {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (U₀ : Finset (Fin n)) (w : List Bool) (x : Fin n) :
    isBlueSafe A χ w x → survivesInBU A χ U₀ w x := by
  induction w generalizing x with
  | nil => intro _; trivial
  | cons c ws ih =>
    rintro ⟨h1, h2⟩
    exact ⟨fun hc => Or.inl (h1 hc), ih (A c x) h2⟩
lemma patchDFA_eq_on_U_old {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) :
    ∀ u ∈ D.val.2.2.2, patchDFA D.val.1 (freshDomain D) Y true u = D.val.1 true u := by
  intro u hu
  have hnot : u ∉ (freshDomain D) := by simp [freshDomain, hu]
  simp [patchDFA, hnot]
lemma survivesInBU_patchDFA_congr {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) (w : List Bool) (x : Fin n) :
    (survivesInBU (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.2 w x ↔
      survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w x) ∧
    (survivesInBU D.val.1 D.val.2.1 D.val.2.2.2 w x →
      applyWord (patchDFA D.val.1 (freshDomain D) Y) w x = applyWord D.val.1 w x) := by
  have h := survivesInBU_and_applyWord_congr_revealed (patchDFA_blueObs D Y)
    (patchDFA_eq_on_U_old D Y) w x
  exact ⟨h.1, fun hs => h.2 (h.1.mpr hs)⟩
lemma survivesInBU_subword_iff {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (U₀ : Finset (Fin n)) (w : List Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (x : Fin n) :
    survivesInBU A χ U₀ (subword w a b) x ↔
      ∀ r, a ≤ r → r < b → w[r]? = some true →
        χ (applyWord A (subword w a r) x) = true ∨ applyWord A (subword w a r) x ∈ U₀ := by
  suffices ∀ (k : ℕ) (a : ℕ), a + k ≤ w.length → ∀ x : Fin n,
      survivesInBU A χ U₀ (subword w a (a + k)) x ↔
        ∀ r, a ≤ r → r < a + k → w[r]? = some true →
          χ (applyWord A (subword w a r) x) = true ∨ applyWord A (subword w a r) x ∈ U₀ by
    have h := this (b - a) a (by omega) x
    simpa [Nat.add_sub_cancel' hab] using h
  intro k
  induction k with
  | zero =>
    intro a _ x
    simp only [Nat.add_zero, subword, Nat.sub_self, List.take_zero, survivesInBU, true_iff]
    intro r har hr
    omega
  | succ k ih =>
    intro a hak x
    have ha_lt : a < w.length := by omega
    have hsub_cons : subword w a (a + (k + 1)) = w[a] :: subword w (a + 1) (a + 1 + k) := by
      unfold subword
      rw [show a + (k + 1) - a = k + 1 by omega, show a + 1 + k - (a + 1) = k by omega]
      rw [List.drop_eq_getElem_cons ha_lt, List.take_succ_cons]
    rw [hsub_cons, survivesInBU, ih (a + 1) (by omega) (A w[a] x)]
    constructor
    · rintro ⟨hhead, htail⟩ r har hr hwr
      by_cases hra : r = a
      · subst hra
        have hwa : w[r] = true := by
          rw [List.getElem?_eq_getElem ha_lt] at hwr
          exact Option.some.inj hwr
        simpa [subword, applyWord] using hhead hwa
      · have har' : a + 1 ≤ r := by omega
        have hsub_r : subword w a r = w[a] :: subword w (a + 1) r := by
          unfold subword
          rw [List.drop_eq_getElem_cons ha_lt]
          have h1 : r - a = (r - (a + 1)) + 1 := by omega
          rw [h1, List.take_succ_cons]
        rw [hsub_r, applyWord_cons]
        exact htail r har' (by omega) hwr
    · intro hall
      refine ⟨fun hwa => ?_, fun r har hr hwr => ?_⟩
      · have h0 := hall a le_rfl (by omega) (by rw [List.getElem?_eq_getElem ha_lt, hwa])
        simpa [subword, applyWord] using h0
      · have hsub_r : subword w a r = w[a] :: subword w (a + 1) r := by
          unfold subword
          rw [List.drop_eq_getElem_cons ha_lt]
          have h1 : r - a = (r - (a + 1)) + 1 := by omega
          rw [h1, List.take_succ_cons]
        have h0 := hall r (by omega) (by omega) hwr
        rwa [hsub_r, applyWord_cons] at h0
lemma applyWord_subword_eq {n : ℕ} (A : (Bool → Fin n → Fin n)) (w : List Bool)
    {a b : ℕ} (hab : a ≤ b) (x₀ : Fin n) :
    applyWord A (subword w a b) (applyWord A (w.take a) x₀) = applyWord A (w.take b) x₀ := by
  rw [← applyWord_append, ← take_eq_append_subword w hab]
lemma freshRemAt_subset_freshBirthBlue_red_union_rareHopEndStates {n : ℕ}
    (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (S₀ U₀ : Finset (Fin n)) (w : List Bool)
    {t : ℕ} (ht : t < w.length) :
    open Classical in
    freshRemAt A χ S₀ U₀ w t ⊆
      (freshBirthBlue A χ S₀ U₀ w t).filter (fun z => χ z = false) ∪
        rareHopEndStates A χ S₀ U₀ w t := by
  classical
  intro v hv
  unfold freshRemAt at hv
  rw [Finset.mem_sdiff, Finset.mem_union] at hv
  obtain ⟨hvF, hv_not⟩ := hv
  have hv_notFirst : v ∉ firstFreshAt A χ S₀ U₀ w t := fun h => hv_not (Or.inl h)
  have hv_notUold : v ∉ freshBirthUold A χ S₀ U₀ w t := fun h => hv_not (Or.inr h)
  have hvS : v ∈ detStateAt A χ S₀ U₀ w t := (Finset.mem_filter.mp hvF).1
  have hvχ : χ v = false := (Finset.mem_filter.mp hvF).2.1
  obtain ⟨x₀, hx₀, hxv⟩ := (mem_detStateAt_iff A χ S₀ U₀ w t v).mp hvS
  have hprior : ∃ s < t, w[s]? = some true ∧ applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s := by
    by_contra hno
    push Not at hno
    apply hv_notFirst
    unfold firstFreshAt
    rw [Finset.mem_filter]
    exact ⟨hvF, x₀, hx₀, hxv, hno⟩
  let Sfresh : Finset ℕ := (Finset.range t).filter (fun s =>
    w[s]? = some true ∧ applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s)
  have hSfresh_ne : Sfresh.Nonempty := by
    obtain ⟨s, hs, hws, hfs⟩ := hprior
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hws, hfs⟩⟩
  let s := Sfresh.max' hSfresh_ne
  have hs_mem := Finset.mem_filter.mp (Finset.max'_mem Sfresh hSfresh_ne)
  have hs_lt : s < t := Finset.mem_range.mp hs_mem.1
  have hws : w[s]? = some true := hs_mem.2.1
  set u := applyWord A (w.take s) x₀
  have huF : u ∈ freshAt A χ S₀ U₀ w s := hs_mem.2.2
  have hs_max : ∀ r, s < r → r < t → w[r]? = some true →
      applyWord A (w.take r) x₀ ∉ freshAt A χ S₀ U₀ w r := by
    intro r hsr hrt hwr hfr
    have hr_mem : r ∈ Sfresh := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrt, hwr, hfr⟩
    have hle : r ≤ s := Finset.le_max' Sfresh r hr_mem
    omega
  let Sdelta : Finset ℕ := (Finset.range t).filter (fun r =>
    s < r ∧ w[r]? = some true ∧ applyWord A (w.take r) x₀ ∈ detRevAt A χ S₀ U₀ w r \ U₀)
  by_cases hSd : Sdelta.Nonempty
  ·
    apply Finset.mem_union_right
    let r := Sdelta.min' hSd
    have hr_mem := Finset.mem_filter.mp (Finset.min'_mem Sdelta hSd)
    have hr_lt : r < t := Finset.mem_range.mp hr_mem.1
    have hsr : s < r := hr_mem.2.1
    have hwr : w[r]? = some true := hr_mem.2.2.1
    set z_r := applyWord A (w.take r) x₀
    have hzr_del : z_r ∈ detRevAt A χ S₀ U₀ w r \ U₀ := hr_mem.2.2.2
    have hsurv : survivesInBU A χ U₀ (subword w (s + 1) r) (A true u) := by
      rw [survivesInBU_subword_iff A χ U₀ w (by omega) (by omega)]
      intro r' hr'1 hr'2 hwr'
      have heq_r' : applyWord A (subword w (s + 1) r') (A true u) = applyWord A (w.take r') x₀ := by
        rw [← applyWord_take_succ_step1 A w hws x₀, applyWord_subword_eq A w hr'1 x₀]
      rw [heq_r']
      have hnotF := hs_max r' (by omega) (lt_trans hr'2 hr_lt) hwr'
      have hnotDel : applyWord A (w.take r') x₀ ∉ detRevAt A χ S₀ U₀ w r' \ U₀ := by
        intro hmemD
        have hr'_mem : r' ∈ Sdelta :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hr'2 hr_lt), by omega, hwr', hmemD⟩
        have hle := Finset.min'_le Sdelta r' hr'_mem
        omega
      have hS' : applyWord A (w.take r') x₀ ∈ detStateAt A χ S₀ U₀ w r' :=
        (mem_detStateAt_iff A χ S₀ U₀ w r' _).mpr ⟨x₀, hx₀, rfl⟩
      by_cases hχ' : χ (applyWord A (w.take r') x₀) = true
      · exact Or.inl hχ'
      · have hχf : χ (applyWord A (w.take r') x₀) = false := Bool.eq_false_iff.mpr hχ'
        have hU' : applyWord A (w.take r') x₀ ∈ detRevAt A χ S₀ U₀ w r' := by
          by_contra hnotU
          exact hnotF (Finset.mem_filter.mpr ⟨hS', hχf, hnotU⟩)
        by_contra hnotU0
        push Not at hnotU0
        exact hnotDel (Finset.mem_sdiff.mpr ⟨hU', hnotU0.2⟩)
    have hhop : isDeltaUHop A χ S₀ U₀ w s r u z_r := by
      refine ⟨hsr, lt_trans hr_lt ht, hws, hwr, (Finset.mem_filter.mp huF).1, ?_, hsurv, ?_, hzr_del⟩
      · exact (mem_detRevAt_sdiff_iff A χ S₀ U₀ w (s + 1) u).mpr ⟨s, Nat.lt_succ_self s, hws, huF⟩
      · change applyWord A (subword w (s + 1) r) (A true u) = z_r
        rw [← applyWord_take_succ_step1 A w hws x₀, applyWord_subword_eq A w (by omega) x₀]
    have hnotEcho : ¬ isEcho4b A χ S₀ U₀ w s r u z_r := by
      rintro ⟨s'_a, hs'_a_lt, _, _, hu_rev, _, _, hw_eq⟩
      have hta_lt : detRevTime A χ S₀ U₀ w z_r < r :=
        (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (le_of_lt (lt_trans hr_lt ht)) hzr_del).1
      have hs_u : detRevTime A χ S₀ U₀ w u = s :=
        detRevTime_eq_of_fresh A χ S₀ U₀ w (lt_trans hs_lt ht) hws huF
      have hsu_le : detRevTime A χ S₀ U₀ w u < s'_a + 1 :=
        (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (by omega) hu_rev).1
      have hlen1 : ((w.drop (s'_a + 1)).take (detRevTime A χ S₀ U₀ w z_r - (s'_a + 1))).length =
          detRevTime A χ S₀ U₀ w z_r - (s'_a + 1) :=
        subword_length_eq w (by omega)
      have hlen2 : ((w.drop (s + 1)).take (r - (s + 1))).length = r - (s + 1) :=
        subword_length_eq w (by omega)
      have hlen_eq : ((w.drop (s'_a + 1)).take (detRevTime A χ S₀ U₀ w z_r - (s'_a + 1))).length =
          ((w.drop (s + 1)).take (r - (s + 1))).length := congrArg List.length hw_eq
      omega
    unfold rareHopEndStates
    rw [Finset.mem_filter]
    refine ⟨hvS, s, r, u, z_r, hr_lt, ⟨hhop, hnotEcho⟩, ?_⟩
    change applyWord A (subword w r t) z_r = v
    rw [applyWord_subword_eq A w (le_of_lt hr_lt) x₀, hxv]
  ·
    apply Finset.mem_union_left
    rw [Finset.mem_filter]
    refine ⟨?_, hvχ⟩
    have hsurvBU : survivesInBU A χ U₀ (subword w (s + 1) t) (A true u) := by
      rw [survivesInBU_subword_iff A χ U₀ w (by omega) (le_of_lt ht)]
      intro r' hr'1 hr'2 hwr'
      have heq_r' : applyWord A (subword w (s + 1) r') (A true u) = applyWord A (w.take r') x₀ := by
        rw [← applyWord_take_succ_step1 A w hws x₀, applyWord_subword_eq A w hr'1 x₀]
      rw [heq_r']
      have hnotF := hs_max r' (by omega) hr'2 hwr'
      have hnotDel : applyWord A (w.take r') x₀ ∉ detRevAt A χ S₀ U₀ w r' \ U₀ := by
        intro hmemD
        exact hSd ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr'2, by omega, hwr', hmemD⟩⟩
      have hS' : applyWord A (w.take r') x₀ ∈ detStateAt A χ S₀ U₀ w r' :=
        (mem_detStateAt_iff A χ S₀ U₀ w r' _).mpr ⟨x₀, hx₀, rfl⟩
      by_cases hχ' : χ (applyWord A (w.take r') x₀) = true
      · exact Or.inl hχ'
      · have hχf : χ (applyWord A (w.take r') x₀) = false := Bool.eq_false_iff.mpr hχ'
        have hU' : applyWord A (w.take r') x₀ ∈ detRevAt A χ S₀ U₀ w r' := by
          by_contra hnotU
          exact hnotF (Finset.mem_filter.mpr ⟨hS', hχf, hnotU⟩)
        by_contra hnotU0
        push Not at hnotU0
        exact hnotDel (Finset.mem_sdiff.mpr ⟨hU', hnotU0.2⟩)
    have happly : applyWord A (subword w (s + 1) t) (A true u) = v := by
      rw [← applyWord_take_succ_step1 A w hws x₀, applyWord_subword_eq A w (by omega) x₀, hxv]
    have hsurvBlue : survivesInBlue A χ (subword w (s + 1) t) (A true u) := by
      by_contra hnotBlue
      apply hv_notUold
      unfold freshBirthUold
      rw [Finset.mem_filter]
      exact ⟨hvS, s, hs_lt, hws, u, huF, hsurvBU, hnotBlue, happly⟩
    unfold freshBirthBlue
    rw [Finset.mem_filter]
    exact ⟨hvS, s, hs_lt, hws, u, huF, hsurvBlue, happly⟩
lemma card_le_card_image_add_pairs {α β : Type} [LinearOrder α] [DecidableEq β]
    (T : Finset α) (φ : α → β) :
    T.card ≤ (T.image φ).card +
      ((T ×ˢ T).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert]
    have hsub : (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) ⊆
        ((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert] at hp ⊢
      exact ⟨⟨Or.inr hp.1.1, Or.inr hp.1.2⟩, hp.2⟩
    by_cases hmem : φ a ∈ s.image φ
    · rw [Finset.insert_eq_of_mem hmem]
      obtain ⟨b, hb, hφb⟩ := Finset.mem_image.mp hmem
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      have hnew : ∃ p ∈ ((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2),
          p ∉ (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine ⟨(a, b), ?_, ?_⟩
          · simp [hb, hlt, hφb]
          · simp [ha]
        · refine ⟨(b, a), ?_, ?_⟩
          · simp [hb, hgt, hφb]
          · simp [ha]
      obtain ⟨p, hp_in, hp_not⟩ := hnew
      have hssub : insert p ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)) ⊆
          ((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) :=
        Finset.insert_subset hp_in hsub
      have hcard_lt : ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)).card + 1 ≤
          (((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)).card := by
        simpa [Finset.card_insert_of_notMem hp_not] using Finset.card_le_card hssub
      omega
    · rw [Finset.card_insert_of_notMem hmem]
      have hle := Finset.card_le_card hsub
      omega
end SzykulaAvgReset.Step1
namespace SzykulaAvgReset.Step2
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
open fiberConditions patchedMaps localLaws deterministicRuns stepTrajectories unusedTargets
open localOutputs outputWords coupledLaws birthSets rareEvents checkpointEvents
open walkEstimates blockEstimates
lemma expect_nonneg {α : Type} [Fintype α] (P : FinProb α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ mean P f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hf a)
lemma wordDist_split_prefix {N d : ℕ} (hd : d ≤ N) :
    ∃ e : (Fin N → Bool) ≃ (Fin d → Bool) × (Fin (N - d) → Bool),
      (∀ w, List.ofFn w = List.ofFn (e w).1 ++ List.ofFn (e w).2) ∧
      (∀ w, (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one N).val w =
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d).val (e w).1 *
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (N - d)).val (e w).2) := by
  let e : (Fin N → Bool) ≃ (Fin d → Bool) × (Fin (N - d) → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩,
                         fun j => w ⟨d + j.1, by omega⟩)
      invFun := fun p i =>
        if h : i.1 < d then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - d, by omega⟩
      left_inv := fun w => funext fun i => by
        by_cases h : i.1 < d
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact congrArg w (Fin.ext (by dsimp only; omega))
      right_inv := fun p => Prod.ext
        (funext fun i => by simp [i.isLt])
        (funext fun j => by
          have hnot : ¬ (d + j.1 < d) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega))) }
  have hofFn : ∀ w, List.ofFn w = List.ofFn (e w).1 ++ List.ofFn (e w).2 := by
    intro w
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < d
      · rw [List.getElem_append_left (by simp [hi])]
        simp [e]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_ofFn, List.length_ofFn, e]
        exact congrArg w (Fin.ext (by dsimp only; omega))
  refine ⟨e, hofFn, fun w => ?_⟩
  rw [← wordProbAlpha_eq_wordDist_weight, ← wordProbAlpha_eq_wordDist_weight,
    ← wordProbAlpha_eq_wordDist_weight, hofFn w, wordProbAlpha_append]
lemma wordDist_split_at {N t : ℕ} (ht : t < N) :
    ∃ e : (Fin N → Bool) ≃ (Fin t → Bool) × Bool × (Fin (N - t - 1) → Bool),
      (∀ w, List.ofFn w = List.ofFn (e w).1 ++ ((e w).2.1 :: List.ofFn (e w).2.2)) ∧
      (∀ w, (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one N).val w =
        (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one t).val (e w).1 *
        ((coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val (e w).2.1 *
         (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (N - t - 1)).val (e w).2.2)) := by
  let e : (Fin N → Bool) ≃ (Fin t → Bool) × Bool × (Fin (N - t - 1) → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.1, Nat.lt_trans i.isLt ht⟩,
                         w ⟨t, ht⟩,
                         fun j => w ⟨t + 1 + j.1, by omega⟩)
      invFun := fun p i =>
        if h1 : i.1 < t then p.1 ⟨i.1, h1⟩
        else if h2 : i.1 = t then p.2.1
        else p.2.2 ⟨i.1 - (t + 1), by omega⟩
      left_inv := fun w => funext fun i => by
        by_cases h1 : i.1 < t
        · simp [h1]
        · by_cases h2 : i.1 = t
          · dsimp only
            simp only [h1, ↓reduceDIte]
            simp only [h2, ↓reduceDIte]
            exact congrArg w (Fin.ext h2.symm)
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg w (Fin.ext (by dsimp only; omega))
      right_inv := fun p => Prod.ext
        (funext fun i => by simp [i.isLt])
        (Prod.ext (by simp) (funext fun j => by
          have h1 : ¬ (t + 1 + j.1 < t) := by omega
          have h2 : ¬ (t + 1 + j.1 = t) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Fin.ext (by dsimp only; omega)))) }
  have hofFn : ∀ w, List.ofFn w = List.ofFn (e w).1 ++ ((e w).2.1 :: List.ofFn (e w).2.2) := by
    intro w
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi1 : i < t
      · rw [List.getElem_append_left (by simp [hi1])]
        simp [e]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn]
        by_cases hi2 : i = t
        · subst hi2; simp [e]
        · have hpos : i - t = (i - (t + 1)) + 1 := by omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_ofFn, e]
          exact congrArg w (Fin.ext (by dsimp only; omega))
  refine ⟨e, hofFn, fun w => ?_⟩
  rw [← wordProbAlpha_eq_wordDist_weight, ← wordProbAlpha_eq_wordDist_weight,
    ← wordProbAlpha_eq_wordDist_weight, hofFn w, wordProbAlpha_append, wordProbAlpha_cons]
end SzykulaAvgReset.Step2

namespace SzykulaAvgReset
open Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
open fiberConditions patchedMaps localLaws deterministicRuns stepTrajectories unusedTargets
open localOutputs outputWords coupledLaws birthSets rareEvents checkpointEvents
open walkEstimates blockEstimates
lemma couplingEstimates :
    let rec outputLaw : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
          (E : (Fin (batchLen n δ₀ (m.1 + 1)) → Bool) → Prop),
          mass (localProb D) (fun z => E (localWordFn D z.1 z.2)) =
            mass (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one
              (batchLen n δ₀ (m.1 + 1))) E
    let rec cleanTransfer : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
          (E : (Fin (batchLen n δ₀ (m.1 + 1)) → Bool) → ((freshDomain D) → Fin n) → Prop),
          mass (localExtProb D) (fun z => E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) ≤
            (5 / 10000 : ℝ) + 2 * (n : ℝ) ^ ((1 : ℝ) / 8) *
              mass (localIndProb D) (fun p => E p.1 p.2)
    let rec resamplingDifference : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
          (Y Y_res : (freshDomain D) → Fin n) (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))),
          let L := batchLen n δ₀ (m.1 + 1)
          let A := patchDFA D.val.1 (freshDomain D) Y
          let A_t := patchDFA D.val.1 (freshDomain D) (tildeY D Y Y_res mb)
          let w := localWord D Y mb
          (∀ τ ≤ L_macro n,
            detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ = detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ ∧
            detRevAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ = detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ) ∧
          (∀ τ ≤ L,
            (detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ \ detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
              4 * B_macro n * L ∧
            (detStateAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ \ detStateAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
              4 * B_macro n * L) ∧
          (∀ τ ≤ L,
            (detRevAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ \ detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
              4 * B_macro n * L ^ 2 ∧
            (detRevAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ \ detRevAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
              4 * B_macro n * L ^ 2) ∧
          (∀ t < L,
            (freshRemAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).card ≤
              (freshRemAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).card + 5 * B_macro n * L ^ 3) ∧
          (∀ τ ≤ L,
            (freshAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
              (freshAt A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card + 5 * B_macro n * L ^ 3) ∧
          (∀ τ ≤ L,
            (freshBirthUold A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card ≤
              (freshBirthUold A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).card + 5 * B_macro n * L ^ 3) ∧
          (∀ τ ≤ L,
            open Classical in
            ((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card ≤
              ((freshBirthBlue A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w τ).filter (fun v => v ∈ D.val.2.2.2)).card +
                5 * B_macro n * L ^ 3)
    let rec freshRemainder : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
          (t : ℕ) (ht : t < batchLen n δ₀ (m.1 + 1)),
          mean (localProb D) (fun z =>
            ((freshRemAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
              (localWord D z.1 z.2) t).card : ℝ)) ≤
            (58 / 100 : ℝ) * sEpoch n δ₀ (m.1 + 1)
    let rec resampledFailure : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m),
          mass (localExtProb D) (fun z =>
            ¬ goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) ≤
            (4 / 1000 : ℝ)
    ∀ (T : Prop),
    (outputLaw ∧ cleanTransfer ∧ resamplingDifference ∧ freshRemainder ∧ resampledFailure → T) →
    outputLaw → cleanTransfer → resamplingDifference → freshRemainder → resampledFailure → T := by
  intro T h h0 h1 h2 h3 h4
  exact h ⟨h0, h1, h2, h3, h4⟩
namespace couplingEstimates
end couplingEstimates
open couplingEstimates
lemma birthEstimates :
    let rec hitBound : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
          (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
          (E : Fin n → List Bool → Prop),
          let d := τ - (t + 1)
          let μ_E : ℝ := 
            open Classical in
            mean (unif (Ω := Fin n)) (fun y =>
              mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
                if E y (List.ofFn u) then (1 : ℝ) else 0))
          open Classical in
          mean (localProb D) (fun z =>
            if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              (((freshAt (patchDFA D.val.1 (freshDomain D) z.1) D.val.2.1 D.val.2.2.1 D.val.2.2.2
                  (localWord D z.1 z.2) t).filter (fun v =>
                E (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
            else 0) ≤
            2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ (m.1 + 1) * μ_E
    let rec missBound : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
          (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
          (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
          (hsub : ∀ Y mb,
            F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
              freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
          (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
            w₁.take t = w₂.take t →
            (∀ v : (freshDomain D),
              v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
            F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
          (E : Fin n → List Bool → Prop),
          let d := τ - (t + 1)
          let μ_E : ℝ := 
            open Classical in
            mean (unif (Ω := Fin n)) (fun y =>
              mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
                if E y (List.ofFn u) then (1 : ℝ) else 0))
          open Classical in
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl := 
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
                E (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
            else 0) ≤
            Lambda2 * alphaTilt *
              mean (localProb D) (fun z =>
                ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E
    let rec conditionalMissBound : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
          (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ batchLen n δ₀ (m.1 + 1))
          (F_sub : (Bool → Fin n → Fin n) → List Bool → ℕ → Finset (Fin n))
          (hsub : ∀ Y mb,
            F_sub (patchDFA D.val.1 (freshDomain D) Y) (localWord D Y mb) t ⊆
              freshAt (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) t)
          (hadapt : ∀ (Y₁ Y₂ : (freshDomain D) → Fin n) (w₁ w₂ : List Bool),
            w₁.take t = w₂.take t →
            (∀ v : (freshDomain D),
              v.1 ∈ detRevAt (patchDFA D.val.1 (freshDomain D) Y₁) D.val.2.1 D.val.2.2.1 D.val.2.2.2 w₁ t → Y₁ v = Y₂ v) →
            F_sub (patchDFA D.val.1 (freshDomain D) Y₁) w₁ t = F_sub (patchDFA D.val.1 (freshDomain D) Y₂) w₂ t)
          (E : Fin n → List Bool → Prop),
          let d := τ - (t + 1)
          let μ_E : ℝ := 
            open Classical in
            mean (unif (Ω := Fin n)) (fun y =>
              mean (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d) (fun u =>
                if E y (List.ofFn u) then (1 : ℝ) else 0))
          open Classical in
          mean (localProb D) (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl := 
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
                E (patchDFA D.val.1 (freshDomain D) z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
            else 0) ≤
            Lambda2 *
              mean (localProb D) (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((F_sub (patchDFA D.val.1 (freshDomain D) z.1) (localWord D z.1 z.2) t).card : ℝ)
                else 0) * μ_E
    ∀ (T : Prop),
    (hitBound ∧ missBound ∧ conditionalMissBound → T) →
    hitBound → missBound → conditionalMissBound → T := by
  intro T h h0 h1 h2
  exact h ⟨h0, h1, h2⟩
namespace birthEstimates
end birthEstimates
open birthEstimates
end SzykulaAvgReset
namespace OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1_H1_R1
open SzykulaAvgReset Finset BigOperators
open law_cases law_cases.FinProb.supportBounds law_cases.FinProb.modelSupport
open law_cases.FinProb.entropy_budget resetScale rates depths times windows epochs scaleBounds
open wordFailure colorBounds firstImage pairFailure
open safeWalks mergeGraphs
open preimageProfiles
open periodicWords transitionBounds walkMass excisions walkEvents
open mergeRates epochLengths redExits
open mixingObservations scheduleCases resolventEvents
open seedBounds auxiliaryLaws freshRedChoices blockConditions canonCases
open fiberConditions patchedMaps localLaws deterministicRuns stepTrajectories unusedTargets
open localOutputs outputWords coupledLaws birthSets rareEvents checkpointEvents
open walkEstimates blockEstimates
open couplingEstimates birthEstimates

def H1 : Prop :=
  outputLaw ∧ cleanTransfer ∧ resamplingDifference

def H2 : Prop :=
  cleanTransfer → resamplingDifference → freshRemainder ∧ resampledFailure

def H3 : Prop :=
  hitBound ∧ missBound ∧ conditionalMissBound

def H4 : Prop :=
  outputLaw → resamplingDifference → freshRemainder → resampledFailure → hitBound → missBound → conditionalMissBound → telescopingEstimate → revealBound ∧ starvationBound

theorem main : H1 → H2 → H3 → H4 → OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1.H1 := by
  intro hr hf hb hl ht
  obtain ⟨hr₁,hr₂,hr₃⟩ := hr
  obtain ⟨hu,hv⟩ := hf hr₂ hr₃
  exact hl hr₁ hr₃ hu hv hb.1 hb.2.1 hb.2.2 ht
end OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1_H1_R1
