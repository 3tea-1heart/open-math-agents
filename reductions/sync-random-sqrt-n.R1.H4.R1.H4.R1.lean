import OMAReductions.R_sync_random_sqrt_n_R1_H4_R1
import Mathlib
/- 
改编自 Linh V. H. Le 的 SzykulaAvgReset (Apache-2.0)。
https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail
https://doi.org/10.5281/zenodo.25415274
版本 21c6feb5f3778885afca0c205751e0096bae4bc7。仅保留高概率上界所需部分，
按 OMA 的接口分解证明，并适配 Lean 4.33.1。
-/
noncomputable section

/- 先估计每一批新揭示的状态数和可用状态不足的次数，再由条件期望推出整体收缩。 -/
/- 构造精确的离散采样器，并证明只依赖已观察边的量在相应条件空间上不变。 -/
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
lemma two_le_N0 : 2 ≤ N0 := by
  unfold N0
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
lemma alphaTilt_nonneg : (0 : ℝ) ≤ alphaTilt := by norm_num [alphaTilt]
lemma alphaTilt_le_one : alphaTilt ≤ (1 : ℝ) := by norm_num [alphaTilt]
lemma thetaBlue_nonneg : (0 : ℝ) ≤ thetaBlue := by norm_num [thetaBlue]
lemma thetaBlue_le_one : thetaBlue ≤ (1 : ℝ) := by norm_num [thetaBlue]
lemma epsRev_nonneg : (0 : ℝ) ≤ epsRev := by norm_num [epsRev]
lemma epsRev_le_ten_neg5 : epsRev ≤ (1 / 100000 : ℝ) := by norm_num [epsRev]
lemma M_ub_lt_one : M_ub < (1 : ℝ) := by norm_num [M_ub]
lemma betaStar_gt_one : (1 : ℝ) < betaStar := by norm_num [betaStar]
lemma betaStar_pos : (0 : ℝ) < betaStar := by norm_num [betaStar]
lemma log_betaStar_pos : (0 : ℝ) < Real.log betaStar := Real.log_pos betaStar_gt_one
lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
lemma n_pos_of_admissible {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀) :
    (0 : ℝ) < (n : ℝ) := by
  have h2 : 2 ≤ n := le_trans two_le_N0 hadm.1
  positivity
lemma sEpoch_antitone (n : ℕ) {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    sEpoch n δ₀ m₂ ≤ sEpoch n δ₀ m₁ := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-(m₂ : ℤ)) ≤ (2 : ℝ) ^ (-(m₁ : ℤ)) := by
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  have hfac : 0 ≤ δ₀ * Real.sqrt (n : ℝ) := mul_nonneg hδ0 (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hpow hfac
  simpa [mul_assoc] using hmul
lemma sEpoch_succ (n : ℕ) (δ₀ : ℝ) (m : ℕ) :
    sEpoch n δ₀ (m + 1) = sEpoch n δ₀ m / 2 := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) / 2 := by
    have heq : (-((m + 1 : ℕ) : ℤ)) = (-(m : ℤ)) - 1 := by omega
    rw [heq, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hpow]
  ring
lemma sEpoch_zero (n : ℕ) (δ₀ : ℝ) :
    sEpoch n δ₀ 0 = δ₀ * Real.sqrt (n : ℝ) := by
  simp [sEpoch]
lemma rEpoch_ge_100000 {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm : m ≤ M_epochs n) :
    100000 ≤ rEpoch n δ₀ m := by
  have hsM : (40000000 : ℝ) ≤ sEpoch n δ₀ (M_epochs n) :=
    le_trans (le_max_left _ _) hadm.2.2.2.2.2
  have hsm : (40000000 : ℝ) ≤ sEpoch n δ₀ m :=
    le_trans hsM (sEpoch_antitone n (le_of_lt hadm.2.1) hm)
  unfold rEpoch
  have h1 : (100000 : ℝ) ≤ (Nat.ceil (sEpoch n δ₀ m / 400) : ℝ) :=
    le_trans (by linarith) (Nat.le_ceil _)
  exact Nat.cast_le.mp h1
lemma dEpoch_pos {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    1 ≤ dEpoch n δ₀ m := by
  have hn : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hrm_pos : (0 : ℝ) < (rEpoch n δ₀ m : ℝ) := by
    have := rEpoch_ge_100000 hadm hm2; positivity
  have hsm_le : sEpoch n δ₀ m ≤ delta0Base * Real.sqrt (n : ℝ) := by
    calc sEpoch n δ₀ m ≤ sEpoch n δ₀ 0 := sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.zero_le m)
      _ = δ₀ * Real.sqrt (n : ℝ) := sEpoch_zero n δ₀
      _ ≤ delta0Base * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hadm.2.2.1 (Real.sqrt_nonneg _)
  have hs_ge : (40000000 : ℝ) ≤ sEpoch n δ₀ m :=
    le_trans (le_trans (le_max_left _ _) hadm.2.2.2.2.2)
      (sEpoch_antitone n (le_of_lt hadm.2.1) hm2)
  have hrm_le : (rEpoch n δ₀ m : ℝ) ≤ sEpoch n δ₀ m / 400 + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith))
  have hrm_sq_lt : (rEpoch n δ₀ m : ℝ) ^ 2 < C0Param * (n : ℝ) := by
    have hrm_le2 : (rEpoch n δ₀ m : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
      have h1 : sEpoch n δ₀ m / 400 + 1 ≤ sEpoch n δ₀ m / 300 := by linarith
      have h2 : sEpoch n δ₀ m / 300 ≤ delta0Base / 300 * Real.sqrt (n : ℝ) := by linarith
      have h3 : delta0Base / 300 ≤ (1 / 100 : ℝ) := by norm_num [delta0Base]
      have h4 : delta0Base / 300 * Real.sqrt (n : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      linarith
    have hsq : (rEpoch n δ₀ m : ℝ) ^ 2 ≤ ((1 / 100 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hrm_pos) hrm_le2 2
    have hsq2 : ((1 / 100 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (1 / 10000 : ℝ) * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hn)]
      norm_num
    have hC0 : (1 / 10000 : ℝ) * (n : ℝ) < C0Param * (n : ℝ) := by
      unfold C0Param; linarith
    linarith
  have hratio : 1 < C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 := by
    rw [one_lt_div (pow_pos hrm_pos 2)]
    exact hrm_sq_lt
  have hlog_pos : 0 < logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) :=
    div_pos (Real.log_pos hratio) log_betaStar_pos
  unfold dEpoch
  exact Nat.ceil_pos.mpr hlog_pos
lemma dEpoch_beta_bounds {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤ betaStar ^ (dEpoch n δ₀ m) ∧
    betaStar ^ (dEpoch n δ₀ m) ≤ betaStar * (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hrm_pos : (0 : ℝ) < (rEpoch n δ₀ m : ℝ) := by
    have := rEpoch_ge_100000 hadm hm2; positivity
  set X : ℝ := C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2
  have hX_pos : 0 < X := div_pos (mul_pos (by norm_num [C0Param]) hn) (pow_pos hrm_pos 2)
  have hd_pos : 1 ≤ dEpoch n δ₀ m := dEpoch_pos hadm hm2
  have hceil_ge : logBetaStar X ≤ (dEpoch n δ₀ m : ℝ) := Nat.le_ceil _
  have hceil_lt : (dEpoch n δ₀ m : ℝ) ≤ logBetaStar X + 1 := by
    have hnn : 0 ≤ logBetaStar X := by
      have : 0 < dEpoch n δ₀ m := hd_pos
      unfold dEpoch at this
      exact le_of_lt (Nat.ceil_pos.mp this)
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hX_eq : X = betaStar ^ (logBetaStar X) := by
    unfold logBetaStar
    rw [Real.rpow_def_of_pos betaStar_pos, mul_div_cancel₀ _ (ne_of_gt log_betaStar_pos),
      Real.exp_log hX_pos]
  constructor
  · calc X = betaStar ^ (logBetaStar X) := hX_eq
      _ ≤ betaStar ^ (dEpoch n δ₀ m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt betaStar_gt_one) hceil_ge
      _ = betaStar ^ (dEpoch n δ₀ m) := Real.rpow_natCast _ _
  · calc betaStar ^ (dEpoch n δ₀ m) = betaStar ^ (dEpoch n δ₀ m : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ ≤ betaStar ^ (logBetaStar X + 1) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt betaStar_gt_one) hceil_lt
      _ = betaStar ^ (logBetaStar X) * betaStar ^ (1 : ℝ) :=
          Real.rpow_add betaStar_pos _ _
      _ = betaStar * X := by rw [Real.rpow_one, ← hX_eq, mul_comm]
lemma dEpoch_le_D_max {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    dEpoch n δ₀ m ≤ D_max n δ₀ := by
  have hn : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hlog2_ge : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have hlog2_pos : 0 < log2Real n := by linarith
  have hδ0_pos : 0 < δ₀ := hadm.2.1
  have hM_lt : (M_epochs n : ℝ) ≤ Real.log (log2Real n) / Real.log 2 + 1 := by
    unfold M_epochs
    apply le_of_lt (Nat.ceil_lt_add_one _)
    exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt log_two_pos)
  have h2m_le : (2 : ℝ) ^ m ≤ 2 * log2Real n := by
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (M_epochs n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_le.mpr hm2)
      _ ≤ (2 : ℝ) ^ (Real.log (log2Real n) / Real.log 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_lt
      _ = (2 : ℝ) ^ (Real.log (log2Real n) / Real.log 2) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * log2Real n := by
          rw [Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_div_cancel₀ _ (ne_of_gt log_two_pos), Real.exp_log hlog2_pos, mul_comm]
  have hrm_ge : δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n) ≤ (rEpoch n δ₀ m : ℝ) := by
    have hs_ge : δ₀ * Real.sqrt (n : ℝ) / (2 * log2Real n) ≤ sEpoch n δ₀ m := by
      unfold sEpoch
      rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hδ0_pos) (Real.sqrt_nonneg _))
        (by positivity) h2m_le
    calc δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)
        = (δ₀ * Real.sqrt (n : ℝ) / (2 * log2Real n)) / 400 := by ring
      _ ≤ sEpoch n δ₀ m / 400 := by linarith
      _ ≤ (rEpoch n δ₀ m : ℝ) := Nat.le_ceil _
  have hrm_lb_pos : 0 < δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n) := by positivity
  have hratio_le :
      C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
        (38400 : ℝ) * (log2Real n / δ₀) ^ 2 := by
    have hsq : (δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)) ^ 2 ≤ (rEpoch n δ₀ m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hrm_lb_pos) hrm_ge 2
    have hdiv : C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
        C0Param * (n : ℝ) / (δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)) ^ 2 :=
      div_le_div_of_nonneg_left (by unfold C0Param; positivity) (pow_pos hrm_lb_pos 2) hsq
    have hsimp : C0Param * (n : ℝ) / (δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)) ^ 2 =
        (38400 : ℝ) * (log2Real n / δ₀) ^ 2 := by
      unfold C0Param
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn)]
      field_simp [ne_of_gt hn, ne_of_gt hδ0_pos, ne_of_gt hlog2_pos]
      norm_num
    linarith
  have hlog_le :
      logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
        2 * logBetaStar (log2Real n / δ₀) + 34 := by
    have hpos_l : 0 < C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 := by
      have := rEpoch_ge_100000 hadm hm2; unfold C0Param; positivity
    have hlog_mono :
        logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
        logBetaStar ((38400 : ℝ) * (log2Real n / δ₀) ^ 2) :=
      div_le_div_of_nonneg_right (Real.log_le_log hpos_l hratio_le) (le_of_lt log_betaStar_pos)
    have hsplit :
        logBetaStar ((38400 : ℝ) * (log2Real n / δ₀) ^ 2) =
        logBetaStar 38400 + 2 * logBetaStar (log2Real n / δ₀) := by
      unfold logBetaStar
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have h38400 : logBetaStar 38400 ≤ 34 := by
      unfold logBetaStar
      rw [div_le_iff₀ log_betaStar_pos]
      have hpow : (38400 : ℝ) ≤ betaStar ^ (34 : ℕ) := by
        unfold betaStar; norm_num
      calc Real.log 38400 ≤ Real.log (betaStar ^ (34 : ℕ)) :=
            Real.log_le_log (by norm_num) hpow
        _ = 34 * Real.log betaStar := by rw [Real.log_pow]; push_cast; ring
    linarith
  unfold dEpoch D_max
  have h1 : (Nat.ceil (logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2)) : ℝ) ≤
      ((Nat.ceil (2 * logBetaStar (log2Real n / δ₀)) + 35 : ℕ) : ℝ) := by
    have hnn : 0 ≤ logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) := by
      have hd := dEpoch_pos hadm hm2
      unfold dEpoch at hd
      exact le_of_lt (Nat.ceil_pos.mp hd)
    have hceil1 := le_of_lt (Nat.ceil_lt_add_one hnn)
    have hceil2 := Nat.le_ceil (2 * logBetaStar (log2Real n / δ₀))
    push_cast
    linarith
  exact Nat.cast_le.mp h1
lemma batchLen_le_L_max_sub_one {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    batchLen n δ₀ m ≤ L_max n - 1 := by
  unfold batchLen
  have hd : dEpoch n δ₀ m ≤ D_max n δ₀ := dEpoch_le_D_max hadm hm2
  calc L_macro n + B_macro n * (1 + dEpoch n δ₀ m)
      ≤ L_macro n + B_macro n * (1 + D_max n δ₀) := by gcongr
    _ ≤ L_max n - 1 := hadm.2.2.2.2.1
lemma D_max_pos (n : ℕ) (δ₀ : ℝ) :
    1 ≤ D_max n δ₀ := by
  unfold D_max; omega
lemma D_max_le_D_pair {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀) :
    D_max n δ₀ ≤ D_pair n := by
  have h1 : (D_max n δ₀ : ℝ) ≤ (3 / 10 : ℝ) * log2Real n := hadm.2.2.2.1
  have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have h2 : (3 / 10 : ℝ) * log2Real n ≤ (D_pair n : ℝ) := by
    unfold D_pair
    exact le_trans (by linarith) (Nat.le_ceil _)
  exact Nat.cast_le.mp (le_trans h1 h2)
lemma exists_fin_sampler {α : Type} [Fintype α] [Nonempty α] (D : ℕ) [NeZero D]
    (p : α → ℝ) (hp_sum : ∑ u, p u = 1)
    (hp_rat : ∀ u, ∃ k : ℕ, p u = (k : ℝ) / (D : ℝ)) :
    ∃ f : Fin D → α, ∀ u, mass (unif (Ω := Fin D)) (fun x => f x = u) = p u := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let k : α → ℕ := fun u => Classical.choose (hp_rat u)
  have hk : ∀ u, p u = (k u : ℝ) / (D : ℝ) := fun u => Classical.choose_spec (hp_rat u)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hsum_k : ∑ u, k u = D := by
    have h1 : ((∑ u, k u : ℕ) : ℝ) / (D : ℝ) = 1 := by
      rw [Nat.cast_sum, Finset.sum_div]
      simpa [hk] using hp_sum
    have h2 : ((∑ u, k u : ℕ) : ℝ) = (D : ℝ) := by
      rwa [div_eq_one_iff_eq (ne_of_gt hD_pos)] at h1
    exact Nat.cast_injective h2
  let kFin : Fin (Fintype.card α) → ℕ := fun i => k (e.symm i)
  have hsum_kFin : ∑ i, kFin i = D := by
    have := Equiv.sum_comp e.symm k
    simpa [kFin] using this.trans hsum_k
  let pref : ℕ → ℕ := fun m =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < m), kFin j
  have hpref_zero : pref 0 = 0 := by simp [pref]
  have hpref_card : pref (Fintype.card α) = D := by
    simp [pref, hsum_kFin]
  have hpref_succ : ∀ i : Fin (Fintype.card α), pref (i.1 + 1) = pref i.1 + kFin i := by
    intro i
    have hfilt :
        Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < i.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < i.1) := by
      simp
    simp only [pref, hfilt, Finset.sum_insert hnotmem, add_comm]
  have hpref_mono : ∀ {a b : ℕ}, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    · intro _ _ _; exact Nat.zero_le _
  have hex : ∀ x : Fin D, ∃ i : Fin (Fintype.card α), pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1) := by
    intro x
    have hS : (Finset.univ.filter (fun i : Fin (Fintype.card α) => x.1 < pref (i.1 + 1))).Nonempty := by
      have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
      refine ⟨⟨Fintype.card α - 1, Nat.sub_lt hcard_pos Nat.one_pos⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : Fintype.card α - 1 + 1 = Fintype.card α := Nat.sub_add_cancel hcard_pos
      rw [hsub, hpref_card]
      exact x.isLt
    set i := (Finset.univ.filter (fun i : Fin (Fintype.card α) => x.1 < pref (i.1 + 1))).min' hS
    have hi_mem : i ∈ Finset.univ.filter (fun i : Fin (Fintype.card α) => x.1 < pref (i.1 + 1)) :=
      Finset.min'_mem _ hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
    refine ⟨i, ?_, hi_mem⟩
    by_cases hi0 : i.1 = 0
    · rw [hi0, hpref_zero]; exact Nat.zero_le _
    · have hi_lt : i.1 < Fintype.card α := i.isLt
      let prev : Fin (Fintype.card α) := ⟨i.1 - 1, by omega⟩
      have hlt : prev < i := Fin.lt_def.mpr (by dsimp [prev]; omega)
      have hnot : prev ∉ Finset.univ.filter (fun j : Fin (Fintype.card α) => x.1 < pref (j.1 + 1)) := by
        intro hmem
        have := Finset.min'_le _ prev hmem
        exact not_le_of_gt hlt this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hprev_eq : prev.1 + 1 = i.1 := by simp [prev]; omega
      simpa [hprev_eq] using hnot
  let f : Fin D → α := fun x => e.symm (Classical.choose (hex x))
  refine ⟨f, fun u => ?_⟩
  have huniq : ∀ (x : Fin D) (i : Fin (Fintype.card α)),
      f x = e.symm i ↔ pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1) := by
    intro x i
    constructor
    · intro hfx
      have heq : Classical.choose (hex x) = i := e.symm.injective hfx
      rw [← heq]
      exact Classical.choose_spec (hex x)
    · intro hrange
      set j := Classical.choose (hex x)
      have hj : pref j.1 ≤ x.1 ∧ x.1 < pref (j.1 + 1) := Classical.choose_spec (hex x)
      have hij : j = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : pref (j.1 + 1) ≤ pref i.1 := hpref_mono (Nat.succ_le_of_lt hlt)
          omega
        · have hle : pref (i.1 + 1) ≤ pref j.1 := hpref_mono (Nat.succ_le_of_lt hgt)
          omega
      exact congrArg e.symm hij
  let i := e u
  have hfilt :
      Finset.univ.filter (fun x : Fin D => f x = u) =
      Finset.univ.filter (fun x : Fin D => pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hu : u = e.symm i := (e.symm_apply_apply u).symm
    conv_lhs => rw [hu]
    exact huniq x i
  have hcard :
      (Finset.univ.filter (fun x : Fin D => pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1))).card = kFin i := by
    have hle_D : pref (i.1 + 1) ≤ D := by
      rw [← hpref_card]
      exact hpref_mono (Nat.succ_le_of_lt i.isLt)
    have hbij :
        Finset.univ.filter (fun x : Fin D => pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1)) =
        (Finset.range (kFin i)).attach.image
          (fun m => ⟨pref i.1 + m.1, by
            have hm := Finset.mem_range.mp m.2
            have := hpref_succ i
            omega⟩) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨x.1 - pref i.1, ?_, ?_⟩
        · have := hpref_succ i; omega
        · omega
      · rintro ⟨m, hm, hmx⟩
        have := hpref_succ i
        omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp only [Fin.ext_iff] at hab
      exact Subtype.ext (Nat.add_left_cancel hab)
  simp only [mass, unif, hfilt, Finset.sum_const, hcard, nsmul_eq_mul,
    Fintype.card_fin]
  have hku : kFin i = k u := by simp [kFin, i]
  rw [hku, hk u, div_eq_mul_inv]
lemma seedBounds :
    let rec missSamplerDenom (n d r : ℕ) : ℕ := 25 ^ d * (n ^ r).factorial
    ∀ (n d : ℕ),
    let F := fun r : ℕ => 0 < missSamplerDenom n d r
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n d F
  simp only [not_exists, not_not]
namespace seedBounds
end seedBounds
open seedBounds
lemma missSamplerDenom_pos (n d r : ℕ) : 0 < missSamplerDenom n d r :=
  Nat.mul_pos (pow_pos (by norm_num) d) (Nat.factorial_pos _)
lemma auxiliaryLaws :
    let rec stepAuxProb (n : ℕ) (δ₀ : ℝ) (em : ℕ) : FinProb ((Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em)))) :=
      independent (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one)
        (independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (dEpoch n δ₀ em))
          (@unif (Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))) _ ⟨⟨0, missSamplerDenom_pos n (dEpoch n δ₀ em) (rEpoch n δ₀ em)⟩⟩))
    let rec batchAuxProb (n : ℕ) (δ₀ : ℝ) (em : ℕ) :
        FinProb (((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em)))))) :=
      independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n))
        (productLaw (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em))
    let rec qMiss {n d : ℕ} [NeZero n] (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (r : ℕ) (u : Fin d → Bool) : ℝ :=
      (wordProbAlpha alphaTilt (List.ofFn u) - qMerge A χ r u) / (1 - totalMergeProb A χ d r)
    let rec sampleMiss {n d : ℕ} [NeZero n]
        (bo : (Fin n → Fin n) × (Fin n → Bool) × (Fin n → Option (Fin n)))
        (r : ℕ) : Fin (missSamplerDenom n d r) → (Fin d → Bool) :=
      open Classical in
      let A_bo : (Bool → Fin n → Fin n) := fun c v =>
        if c = false then bo.1 v else (bo.2.2 v).getD ⟨0, NeZero.pos n⟩
      let χ_bo : Fin n → Bool := bo.2.1
      if h : (∑ u : Fin d → Bool, qMiss A_bo χ_bo r u = 1) ∧
             (∀ u : Fin d → Bool, ∃ k : ℕ, qMiss A_bo χ_bo r u =
               (k : ℝ) / (missSamplerDenom n d r : ℝ)) then
        Classical.choose (@exists_fin_sampler (Fin d → Bool) _ _ (missSamplerDenom n d r) ⟨(missSamplerDenom_pos n d r).ne'⟩ (qMiss A_bo χ_bo r) h.1 h.2)
      else
        fun _ _ => false
    ∀ (n : ℕ) (δ₀ : ℝ) (em : ℕ),
    let F := fun mb => 0 ≤ (batchAuxProb n δ₀ em).val mb
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n δ₀ em F
  simp only [not_exists, not_not]
namespace auxiliaryLaws
end auxiliaryLaws
open auxiliaryLaws
lemma freshRedChoices :
    let rec freshRedSet {n : ℕ} (χ : Fin n → Bool) (S U : Finset (Fin n)) : Finset (Fin n) :=
      S.filter (fun v => χ v = false ∧ v ∉ U)
    let rec firstKFinset {n : ℕ} (F : Finset (Fin n)) (r : ℕ) (hr : r ≤ F.card) : Fin r → Fin n :=
      let L := F.sort (· ≤ ·)
      have hlen : L.length = F.card := Finset.length_sort _
      fun i => L.get ⟨i.1, by omega⟩
    ∀ (n : ℕ) (χ : Fin n → Bool) (S U : Finset (Fin n)),
    let F := fun r : ℕ => ∀ h i, firstKFinset (freshRedSet χ S U) r h i ∈ S
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n χ S U F
  simp only [not_exists, not_not]
namespace freshRedChoices
end freshRedChoices
open freshRedChoices
lemma blueObs_eq_iff {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)} {χ₁ χ₂ : Fin n → Bool} :
    blueObs A₁ χ₁ = blueObs A₂ χ₂ ↔
      A₁ false = A₂ false ∧ χ₁ = χ₂ ∧ ∀ v, χ₁ v = true → A₁ true v = A₂ true v := by
  unfold blueObs
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hχ, hb⟩
    refine ⟨ha, hχ, fun v hv => ?_⟩
    have hbv := congrFun hb v
    rw [hv, ← hχ, hv] at hbv
    simpa using hbv
  · rintro ⟨ha, hχ, hb⟩
    refine ⟨ha, hχ, funext fun v => ?_⟩
    rw [← hχ]
    by_cases hv : χ₁ v = true
    · simp [hv, hb v hv]
    · simp [hv]
lemma isBlueSafe_and_applyWord_congr_blueObs {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    ∀ (w : List Bool) (x : Fin n),
      (isBlueSafe A₁ χ₁ w x ↔ isBlueSafe A₂ χ₂ w x) ∧
      (isBlueSafe A₁ χ₁ w x → applyWord A₁ w x = applyWord A₂ w x) := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  intro w
  induction w with
  | nil => intro x; simp [isBlueSafe, applyWord]
  | cons c ws ih =>
      intro x
      have hc_eq : (c = true → χ₁ x = true) → A₁ c x = A₂ c x := by
        intro hc
        cases c
        · exact congrFun ha x
        · exact hb x (hc rfl)
      constructor
      · simp only [isBlueSafe]
        constructor
        · rintro ⟨hc1, hrest⟩
          refine ⟨by rwa [← hχ], ?_⟩
          have hstep : A₁ c x = A₂ c x := hc_eq hc1
          rw [← hstep]
          exact (ih (A₁ c x)).1.mp hrest
        · rintro ⟨hc2, hrest⟩
          have hc1 : c = true → χ₁ x = true := by rwa [hχ]
          refine ⟨hc1, ?_⟩
          have hstep : A₁ c x = A₂ c x := hc_eq hc1
          rw [hstep]
          exact (ih (A₂ c x)).1.mpr hrest
      · rintro ⟨hc1, hrest⟩
        simp only [applyWord_cons]
        rw [hc_eq hc1]
        exact (ih (A₂ c x)).2 (by rw [← hc_eq hc1]; exact hrest)
lemma isSimpleBlueMerge_congr_blueObs {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂)
    (x y : Fin n) (u : List Bool) :
    isSimpleBlueMerge A₁ χ₁ x y u ↔ isSimpleBlueMerge A₂ χ₂ x y u := by
  have htake : ∀ (w : List Bool) (z : Fin n) (i : ℕ),
      isBlueSafe A₁ χ₁ w z → isBlueSafe A₁ χ₁ (w.take i) z := by
    intro w
    induction w with
    | nil => intro z i _; simp [isBlueSafe]
    | cons c ws ih =>
        intro z i hs
        cases i with
        | zero => simp [isBlueSafe]
        | succ k =>
            simp only [List.take_succ_cons, isBlueSafe]
            exact ⟨hs.1, ih (A₁ c z) k hs.2⟩
  have hcongr := isBlueSafe_and_applyWord_congr_blueObs hbo
  unfold isSimpleBlueMerge
  constructor
  · rintro ⟨hxy, hbx, hby, heq, hx1, hy1, hxy1, hx2, hy2⟩
    have hbx2 := (hcongr u x).1.mp hbx
    have hby2 := (hcongr u y).1.mp hby
    have hax : applyWord A₁ u x = applyWord A₂ u x := (hcongr u x).2 hbx
    have hay : applyWord A₁ u y = applyWord A₂ u y := (hcongr u y).2 hby
    have htx : ∀ i, applyWord A₁ (u.take i) x = applyWord A₂ (u.take i) x :=
      fun i => (hcongr (u.take i) x).2 (htake u x i hbx)
    have hty : ∀ i, applyWord A₁ (u.take i) y = applyWord A₂ (u.take i) y :=
      fun i => (hcongr (u.take i) y).2 (htake u y i hby)
    refine ⟨hxy, hbx2, hby2, by rw [← hax, ← hay, heq], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj hij; rw [← htx i, ← htx j]; exact hx1 i j hi hj hij
    · intro i j hi hj hij; rw [← hty i, ← hty j]; exact hy1 i j hi hj hij
    · intro i j hi hj; rw [← htx i, ← hty j]; exact hxy1 i j hi hj
    · intro i hi; rw [← htx i, ← hax]; exact hx2 i hi
    · intro i hi; rw [← hty i, ← hax]; exact hy2 i hi
  · rintro ⟨hxy, hbx2, hby2, heq, hx1, hy1, hxy1, hx2, hy2⟩
    have hbx := (hcongr u x).1.mpr hbx2
    have hby := (hcongr u y).1.mpr hby2
    have hax : applyWord A₁ u x = applyWord A₂ u x := (hcongr u x).2 hbx
    have hay : applyWord A₁ u y = applyWord A₂ u y := (hcongr u y).2 hby
    have htx : ∀ i, applyWord A₁ (u.take i) x = applyWord A₂ (u.take i) x :=
      fun i => (hcongr (u.take i) x).2 (htake u x i hbx)
    have hty : ∀ i, applyWord A₁ (u.take i) y = applyWord A₂ (u.take i) y :=
      fun i => (hcongr (u.take i) y).2 (htake u y i hby)
    refine ⟨hxy, hbx, hby, by rw [hax, hay, heq], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj hij; rw [htx i, htx j]; exact hx1 i j hi hj hij
    · intro i j hi hj hij; rw [hty i, hty j]; exact hy1 i j hi hj hij
    · intro i j hi hj; rw [htx i, hty j]; exact hxy1 i j hi hj
    · intro i hi; rw [htx i, hax]; exact hx2 i hi
    · intro i hi; rw [hty i, hax]; exact hy2 i hi
lemma blueGraph_congr_blueObs {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    (∀ u, blueMergePairsForWord A₁ χ₁ u = blueMergePairsForWord A₂ χ₂ u) ∧
    (∀ d, blueGraphEdges A₁ χ₁ d = blueGraphEdges A₂ χ₂ d) ∧
    (∀ d, prunedBlueEdges A₁ χ₁ d = prunedBlueEdges A₂ χ₂ d) ∧
    (∀ d (u : Fin d → Bool), minLexCell A₁ χ₁ u = minLexCell A₂ χ₂ u) ∧
    (∀ d r (Y : Fin r → Fin n), mergePairCount A₁ χ₁ d Y = mergePairCount A₂ χ₂ d Y) ∧
    (∀ D, goodBlueEvent n D A₁ χ₁ ↔ goodBlueEvent n D A₂ χ₂) := by
  have hsm := isSimpleBlueMerge_congr_blueObs hbo
  have hmp : ∀ u, blueMergePairsForWord A₁ χ₁ u = blueMergePairsForWord A₂ χ₂ u := by
    intro u
    classical
    ext p; simp [blueMergePairsForWord, hsm]
  have hge : ∀ d, blueGraphEdges A₁ χ₁ d = blueGraphEdges A₂ χ₂ d := by
    intro d
    classical
    ext p; simp [blueGraphEdges, hsm]
  have hdeg : ∀ d v, blueGraphDeg A₁ χ₁ d v = blueGraphDeg A₂ χ₂ d v := by
    intro d v
    classical
    simp [blueGraphDeg, hge]
  have hpe : ∀ d, prunedBlueEdges A₁ χ₁ d = prunedBlueEdges A₂ χ₂ d := by
    intro d
    classical
    ext p; simp [prunedBlueEdges, hge, hdeg]
  have hml : ∀ d (u : Fin d → Bool), minLexCell A₁ χ₁ u = minLexCell A₂ χ₂ u := by
    intro d u
    classical
    ext p; simp [minLexCell, hpe, hsm]
  have hmpc : ∀ d r (Y : Fin r → Fin n), mergePairCount A₁ χ₁ d Y = mergePairCount A₂ χ₂ d Y := by
    intro d r Y
    classical
    simp [mergePairCount, hpe]
  have hgb : ∀ D, goodBlueEvent n D A₁ χ₁ ↔ goodBlueEvent n D A₂ χ₂ := by
    intro D
    simp [goodBlueEvent, hge, blueGraphQ, hdeg, hmp]
  exact ⟨hmp, hge, hpe, hml, hmpc, hgb⟩
lemma blockConditions :
    let rec eventEpad (n : ℕ) (U_old : Finset (Fin n)) (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) : Prop :=
      ∃ Z : Finset (Fin n), Z.card ≤ K_Z n ∧
        ∀ x : Fin n, x ∉ Z →
          rowSum (matPow (matQUKilled A χ U_old Z) (tEarly n)) x ≤ 58 / 10000
    let rec survivesInBU {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (U_old : Finset (Fin n)) :
        List Bool → Fin n → Prop
      | [], _ => True
      | c :: ws, x => (c = true → χ x = true ∨ x ∈ U_old) ∧ survivesInBU A χ U_old ws (A c x)
    let rec eventEpre (n L : ℕ) (U_old : Finset (Fin n)) (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) : Prop :=
      open Classical in
      ∀ v : Fin n, ∀ u : List Bool, 1 ≤ u.length → u.length ≤ L →
        (Finset.univ.filter (fun x => survivesInBU A χ U_old u x ∧ applyWord A u x = v)).card ≤ K_pre n
    let rec eventEcoll (n L : ℕ) (U_old : Finset (Fin n)) (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) : Prop :=
      open Classical in
      ∀ w₁ w₂ : List Bool, w₁ ≠ w₂ → w₁.length ≤ L → w₂.length ≤ L →
        (Finset.univ.filter (fun y =>
          survivesInBU A χ U_old w₁ y ∧ survivesInBU A χ U_old w₂ y ∧
          applyWord A w₁ y = applyWord A w₂ y)).card ≤ 2 * L_max n * K_pre n * c_cyc n
    ∀ (n L : ℕ) (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool),
    let F := fun U => eventEpad n U A χ ∧ eventEpre n L U A χ ∧ eventEcoll n L U A χ
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n L A χ F
  simp only [not_exists, not_not]
namespace blockConditions
end blockConditions
open blockConditions
lemma finprob_pi_split {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)] (P : ∀ i, FinProb (α i)) (i₀ : ι) :
    ∃ (e : (∀ i, α i) ≃ (∀ j : {j : ι // j ≠ i₀}, α j.1) × α i₀),
      (∀ f, (e f).2 = f i₀) ∧
      (∀ bg x, (e.symm (bg, x)) i₀ = x) ∧
      (∀ bg x j (hj : j ≠ i₀), (e.symm (bg, x)) j = bg ⟨j, hj⟩) ∧
      (∀ f, (productLaw P).val f =
        (productLaw (fun j : {j : ι // j ≠ i₀} => P j.1)).val (e f).1 * (P i₀).val (e f).2) := by
  let e : (∀ i, α i) ≃ (∀ j : {j : ι // j ≠ i₀}, α j.1) × α i₀ :=
    { toFun := fun f => (fun j => f j.1, f i₀)
      invFun := fun p i => if h : i = i₀ then h ▸ p.2 else p.1 ⟨i, h⟩
      left_inv := fun f => by
        funext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun p =>
        Prod.ext (funext fun j => by simp [j.2]) (by simp) }
  refine ⟨e, fun _ => rfl, fun _ _ => by simp [e], fun _ _ j hj => by simp [e, hj], fun f => ?_⟩
  simp only [productLaw, e, Equiv.coe_fn_mk]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (P i).val (f i)) (Finset.mem_univ i₀),
    mul_comm]
  congr 1
  symm
  refine Finset.prod_bij (fun (j : {j : ι // j ≠ i₀}) _ => j.1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact Subtype.ext h
  · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl
lemma finprob_pi_split_ex {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)] (P : ∀ i, FinProb (α i)) (i₀ : ι) :
    ∃ (Ω_bg : Type) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg) (e : (∀ i, α i) ≃ Ω_bg × α i₀),
      (∀ f, (e f).2 = f i₀) ∧
      (∀ bg x, (e.symm (bg, x)) i₀ = x) ∧
      (∀ bg x₁ x₂ j, j ≠ i₀ → (e.symm (bg, x₁)) j = (e.symm (bg, x₂)) j) ∧
      (∀ f, (productLaw P).val f = P_bg.val (e f).1 * (P i₀).val (e f).2) := by
  obtain ⟨e, he2, he_at, he_ne, he_w⟩ := finprob_pi_split P i₀
  exact ⟨∀ j : {j : ι // j ≠ i₀}, α j.1, inferInstance,
    productLaw (fun j : {j : ι // j ≠ i₀} => P j.1), e,
    he2, he_at, fun bg x₁ x₂ j hj => by rw [he_ne bg x₁ j hj, he_ne bg x₂ j hj], he_w⟩
lemma dfaProb_split_inj {n r : ℕ} [NeZero n] (F' : Fin r → Fin n)
    (hF'_inj : Function.Injective F') :
    ∃ (Ω_bg : Type) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg)
      (e : (Bool → Fin n → Fin n) ≃ Ω_bg × (Fin r → Fin n)),
      (∀ A i, (e A).2 i = A true (F' i)) ∧
      (∀ bg Y i, e.symm (bg, Y) true (F' i) = Y i) ∧
      (∀ bg Y₁ Y₂, e.symm (bg, Y₁) false = e.symm (bg, Y₂) false) ∧
      (∀ bg Y₁ Y₂ v, (∀ i, F' i ≠ v) → e.symm (bg, Y₁) true v = e.symm (bg, Y₂) true v) ∧
      (∀ A, (dfaProb n).val A =
        P_bg.val (e A).1 * (productLaw (fun _ : Fin r => unif (Ω := Fin n))).val (e A).2) := by
  classical
  let V_F : Finset (Fin n) := Finset.univ.image F'
  let DFARest := (Fin n → Fin n) × ({v : Fin n // v ∉ V_F} → Fin n)
  let eDFA : (Bool → Fin n → Fin n) ≃ DFARest × (Fin r → Fin n) :=
    { toFun := fun A => ((A false, fun v => A true v.1), fun i => A true (F' i))
      invFun := fun p c v =>
        if c = false then p.1.1 v
        else if h : ∃ i : Fin r, F' i = v then p.2 (Classical.choose h)
        else p.1.2 ⟨v, fun hv => by
          rw [Finset.mem_image] at hv
          rcases hv with ⟨i, _, hi⟩
          exact h ⟨i, hi⟩⟩
      left_inv := fun A => by
        funext c v; cases c
        · simp
        · simp only [Bool.true_eq_false, ↓reduceIte]
          split_ifs with h
          · rw [Classical.choose_spec h]
          · rfl
      right_inv := fun p => by
        refine Prod.ext (Prod.ext (funext fun v => by simp) ?_) ?_
        · funext v
          have hne : ¬ ∃ i : Fin r, F' i = v.1 := by
            rintro ⟨i, hi⟩; exact v.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          simp [hne]
        · funext i
          have hex : ∃ j : Fin r, F' j = F' i := ⟨i, rfl⟩
          simp only [Bool.true_eq_false, ↓reduceIte, hex, ↓reduceDIte]
          exact congrArg p.2 (hF'_inj (Classical.choose_spec hex)) }
  refine ⟨DFARest, inferInstance, unif (Ω := DFARest), eDFA,
    fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro bg Y i
    have hex : ∃ j : Fin r, F' j = F' i := ⟨i, rfl⟩
    simp only [eDFA, Equiv.coe_fn_symm_mk, Bool.true_eq_false, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg Y (hF'_inj (Classical.choose_spec hex))
  · intro bg Y₁ Y₂; funext v; simp [eDFA]
  · intro bg Y₁ Y₂ v hv
    have hno : ¬ ∃ i : Fin r, F' i = v := fun ⟨i, hi⟩ => hv i hi
    simp [eDFA, hno]
  · intro A
    have hcard : Fintype.card ((Bool → Fin n → Fin n)) = Fintype.card DFARest * n ^ r := by
      rw [Fintype.card_congr eDFA, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp only [dfaProb, unif, productLaw, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow, ← mul_inv, hcard, Nat.cast_mul, Nat.cast_pow]
lemma firstKFinset_injective {n : ℕ} (F : Finset (Fin n)) (r : ℕ) (hr : r ≤ F.card) :
    Function.Injective (firstKFinset F r hr) := by
  intro i j hij
  unfold firstKFinset at hij
  have hnodup : (F.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hfin := (List.Nodup.get_inj_iff hnodup).mp hij
  have hval : i.1 = j.1 := by simpa using congrArg Fin.val hfin
  exact Fin.ext hval
lemma firstKFinset_mem {n : ℕ} (F : Finset (Fin n)) (r : ℕ) (hr : r ≤ F.card) (i : Fin r) :
    firstKFinset F r hr i ∈ F := by
  unfold firstKFinset
  exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
lemma list_drop_headD {α : Type} (d : α) :
    ∀ (u : List α) (r : ℕ) (hr : r < u.length), (u.drop r).headD d = u[r]
  | [], _, hr => by simp at hr
  | _ :: _, 0, _ => rfl
  | _ :: us, r + 1, hr => list_drop_headD d us r (by simpa using hr)
lemma wordProbAlpha_eq_nat_div {d : ℕ} (u : Fin d → Bool) :
    ∃ a : ℕ, wordProbAlpha alphaTilt (List.ofFn u) = (a : ℝ) / ((25 : ℝ) ^ d) := by
  let w := List.ofFn u
  have hlen : w.count false + w.count true = d := by
    have h1 : ∀ l : List Bool, l.count false + l.count true = l.length := by
      intro l; induction l with
      | nil => simp
      | cons c ls ih => cases c <;> simp [List.count_cons] <;> omega
    simpa [w, List.length_ofFn] using h1 w
  refine ⟨16 ^ (w.count false) * 9 ^ (w.count true), ?_⟩
  unfold wordProbAlpha alphaTilt
  have h1 : (1 - (9 / 25 : ℝ)) = 16 / 25 := by norm_num
  rw [h1, div_pow, div_pow, div_mul_div_comm, ← pow_add, hlen]
  push_cast; rfl
lemma wordProbAlpha_eq_wordDist_weight {d : ℕ} (u : Fin d → Bool) :
    wordProbAlpha alphaTilt (List.ofFn u) =
      (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d).val u := by
  have hgen : ∀ (m : ℕ) (v : Fin m → Bool),
      wordProbAlpha alphaTilt (List.ofFn v) =
        ∏ i : Fin m, (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val (v i) := by
    intro m
    induction m with
    | zero => intro v; simp [wordProbAlpha]
    | succ m ih =>
        intro v
        rw [List.ofFn_succ, Fin.prod_univ_succ, ← ih (fun i => v i.succ)]
        unfold wordProbAlpha
        cases hv0 : v 0
        · simp [coin, List.count_cons, pow_succ]; ring
        · simp [coin, List.count_cons, pow_succ]; ring
  exact hgen d u
lemma wordProbAlpha_sum_one (d : ℕ) :
    ∑ u : Fin d → Bool, wordProbAlpha alphaTilt (List.ofFn u) = 1 := by
  simp_rw [wordProbAlpha_eq_wordDist_weight]
  exact (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one d).sum_one
lemma qMerge_eq_nat_div {n d r : ℕ} [NeZero n] (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (u : Fin d → Bool) :
    ∃ c : ℕ, qMerge A χ r u = (c : ℝ) / ((n : ℝ) ^ r) := by
  classical
  let P := productLaw (fun _ : Fin r => unif (Ω := Fin n))
  let E : (Fin r → Fin n) → Prop := fun Y =>
    mergePairCount A χ d Y = 1 ∧
    ∃ i j : Fin r, i < j ∧
      ((Y i < Y j ∧ (Y i, Y j) ∈ minLexCell A χ u) ∨
       (Y j < Y i ∧ (Y j, Y i) ∈ minLexCell A χ u))
  refine ⟨(Finset.univ.filter E).card, ?_⟩
  unfold qMerge mass
  have hw : ∀ Y : Fin r → Fin n, P.val Y = ((n : ℝ) ^ r)⁻¹ := by
    intro Y
    simp [P, productLaw, unif]
  rw [show (productLaw (fun _ : Fin r => unif (Ω := Fin n))).val = P.val from rfl]
  trans (∑ Y ∈ Finset.univ.filter E, P.val Y)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Y; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hw]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
lemma qMiss_congr_blueObs {n d r : ℕ} [NeZero n] {A₁ A₂ : (Bool → Fin n → Fin n)}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    ∀ u : Fin d → Bool, qMiss A₁ χ₁ r u = qMiss A₂ χ₂ r u := by
  have hbg := blueGraph_congr_blueObs hbo
  have hqM : ∀ u : Fin d → Bool, qMerge A₁ χ₁ r u = qMerge A₂ χ₂ r u := by
    intro u
    unfold qMerge mass
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hbg.2.2.2.2.1, hbg.2.2.2.1]
  have htot : totalMergeProb A₁ χ₁ d r = totalMergeProb A₂ χ₂ d r := by
    unfold totalMergeProb; simp_rw [hqM]
  intro u; unfold qMiss; rw [hqM, htot]
lemma canonCases :
    let rec blueObsCanonDFA {n : ℕ} [NeZero n]
        (bo : (Fin n → Fin n) × (Fin n → Bool) × (Fin n → Option (Fin n))) : (Bool → Fin n → Fin n) :=
      fun c v => if c = false then bo.1 v else (bo.2.2 v).getD ⟨0, NeZero.pos n⟩
    ∀ (n : ℕ) [NeZero n] (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool),
    let F := fun v => blueObsCanonDFA (blueObs A χ) false v = A false v
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i A χ F
  simp only [not_exists, not_not]
namespace canonCases
end canonCases
open canonCases
lemma qMiss_prob_sampleMiss {n D d r : ℕ} [NeZero n] {A : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) (hd1 : 1 ≤ d) (hd2 : d ≤ D) (hr : 4000 ≤ r)
    (hbeta : C0Param * (n : ℝ) / (r : ℝ) ^ 2 ≤ betaStar ^ d ∧
             betaStar ^ d ≤ betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2))
    (u : Fin d → Bool) :
    mass (@unif (Fin (missSamplerDenom n d r)) _ ⟨⟨0, missSamplerDenom_pos n d r⟩⟩)
      (fun s => sampleMiss (blueObs A χ) r s = u) = qMiss A χ r u := by
  classical
  have h61 := lemma6_1_merge_rate hblue hd1 hd2 hr hbeta
  set A_bo : (Bool → Fin n → Fin n) := blueObsCanonDFA (blueObs A χ)
  have hbo_eq : blueObs A_bo (blueObs A χ).2.1 = blueObs A χ := by
    rw [blueObs_eq_iff]
    refine ⟨funext (fun _ => rfl), rfl, fun v hv => ?_⟩
    have hv' : χ v = true := hv
    simp [A_bo, blueObsCanonDFA, blueObs, hv']
  have hqMiss_eq : ∀ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = qMiss A χ r u' :=
    qMiss_congr_blueObs hbo_eq
  have hM_lt : totalMergeProb A χ d r < 1 := lt_of_le_of_lt h61.2.1 M_ub_lt_one
  have h1mM_pos : 0 < 1 - totalMergeProb A χ d r := by linarith only [hM_lt]
  have hsum_one : ∑ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = 1 := by
    simp_rw [hqMiss_eq]
    unfold qMiss
    rw [← Finset.sum_div, Finset.sum_sub_distrib, wordProbAlpha_sum_one]
    change (1 - totalMergeProb A χ d r) / (1 - totalMergeProb A χ d r) = 1
    exact div_self (ne_of_gt h1mM_pos)
  have hrat : ∀ u' : Fin d → Bool, ∃ k : ℕ,
      qMiss A_bo (blueObs A χ).2.1 r u' = (k : ℝ) / (missSamplerDenom n d r : ℝ) := by
    intro u'
    rw [hqMiss_eq]
    have hcu : ∀ v : Fin d → Bool, ∃ c : ℕ, qMerge A χ r v = (c : ℝ) / ((n : ℝ) ^ r) :=
      fun v => qMerge_eq_nat_div A χ v
    let cFn : (Fin d → Bool) → ℕ := fun v => Classical.choose (hcu v)
    have hcFn : ∀ v, qMerge A χ r v = (cFn v : ℝ) / ((n : ℝ) ^ r) :=
      fun v => Classical.choose_spec (hcu v)
    let C : ℕ := ∑ v : Fin d → Bool, cFn v
    have hC_eq : totalMergeProb A χ d r = (C : ℝ) / ((n : ℝ) ^ r) := by
      unfold totalMergeProb
      simp_rw [hcFn]
      rw [← Finset.sum_div, Nat.cast_sum]
    have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) r
    have hC_lt : C < n ^ r := by
      have h1 : (C : ℝ) < (n : ℝ) ^ r := by
        rw [hC_eq, div_lt_one hnr_pos] at hM_lt
        exact hM_lt
      exact_mod_cast h1
    let D_tot : ℕ := n ^ r - C
    have hD_pos : 0 < D_tot := Nat.sub_pos_of_lt hC_lt
    have hD_le : D_tot ≤ n ^ r := Nat.sub_le _ _
    have hD_dvd : D_tot ∣ (n ^ r).factorial := Nat.dvd_factorial hD_pos hD_le
    obtain ⟨qFac, hqFac⟩ := hD_dvd
    obtain ⟨a, ha⟩ := wordProbAlpha_eq_nat_div u'
    have h25_pos : (0 : ℝ) < (25 : ℝ) ^ d := pow_pos (by norm_num) d
    have hle_num : cFn u' * 25 ^ d ≤ a * n ^ r := by
      have h1 : qMerge A χ r u' ≤ wordProbAlpha alphaTilt (List.ofFn u') := by
        have hM1 : M_ub ≤ 1 := le_of_lt M_ub_lt_one
        have hp_nn : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u') := by
          unfold wordProbAlpha alphaTilt; positivity
        exact le_trans (h61.1 u') (by nlinarith only [hM1, hp_nn])
      rw [hcFn u', ha, div_le_div_iff₀ hnr_pos h25_pos] at h1
      exact_mod_cast h1
    let num : ℕ := a * n ^ r - cFn u' * 25 ^ d
    refine ⟨num * qFac, ?_⟩
    have h1mM_eq : 1 - totalMergeProb A χ d r = (D_tot : ℝ) / ((n : ℝ) ^ r) := by
      rw [hC_eq]
      have hD_cast : (D_tot : ℝ) = (n : ℝ) ^ r - (C : ℝ) := by
        have := Nat.cast_sub (R := ℝ) (le_of_lt hC_lt)
        simpa [D_tot] using this
      rw [hD_cast, sub_div, div_self (ne_of_gt hnr_pos)]
    have hnum_cast : (num : ℝ) = (a : ℝ) * (n : ℝ) ^ r - (cFn u' : ℝ) * (25 : ℝ) ^ d := by
      have := Nat.cast_sub (R := ℝ) hle_num
      simpa [num] using this
    have hdenom_cast : (missSamplerDenom n d r : ℝ) = (25 : ℝ) ^ d * ((D_tot : ℝ) * (qFac : ℝ)) := by
      unfold missSamplerDenom
      rw [hqFac]
      push_cast; ring
    have hD_ne : (D_tot : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD_pos
    have hqFac_pos : 0 < qFac := by
      by_contra h0
      have hq0 : qFac = 0 := by omega
      rw [hq0, mul_zero] at hqFac
      exact Nat.ne_of_gt (Nat.factorial_pos _) hqFac
    have hqFac_ne : (qFac : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hqFac_pos
    unfold qMiss
    rw [ha, hcFn u', h1mM_eq, hdenom_cast, Nat.cast_mul, hnum_cast]
    field_simp [ne_of_gt h25_pos, ne_of_gt hnr_pos, hD_ne, hqFac_ne]
  have hcond : (∑ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = 1) ∧
      (∀ u' : Fin d → Bool, ∃ k : ℕ, qMiss A_bo (blueObs A χ).2.1 r u' = (k : ℝ) / (missSamplerDenom n d r : ℝ)) :=
    ⟨hsum_one, hrat⟩
  have hspec := Classical.choose_spec
    (@exists_fin_sampler (Fin d → Bool) _ _ (missSamplerDenom n d r) ⟨(missSamplerDenom_pos n d r).ne'⟩ (qMiss A_bo (blueObs A χ).2.1 r) hcond.1 hcond.2) u
  have hfun : sampleMiss (blueObs A χ) r =
      Classical.choose (@exists_fin_sampler (Fin d → Bool) _ _ (missSamplerDenom n d r) ⟨(missSamplerDenom_pos n d r).ne'⟩ (qMiss A_bo (blueObs A χ).2.1 r) hcond.1 hcond.2) := by
    change (if h : (∑ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = 1) ∧
        (∀ u' : Fin d → Bool, ∃ k : ℕ, qMiss A_bo (blueObs A χ).2.1 r u' =
          (k : ℝ) / (missSamplerDenom n d r : ℝ)) then
      Classical.choose (@exists_fin_sampler (Fin d → Bool) _ _ (missSamplerDenom n d r) ⟨(missSamplerDenom_pos n d r).ne'⟩ (qMiss A_bo (blueObs A χ).2.1 r) h.1 h.2)
    else fun _ _ => false) = _
    rw [dif_pos hcond]
  rw [hfun]
  exact hspec.trans (hqMiss_eq u)
lemma matMB_congr_blueObs {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)} {χ₁ χ₂ : Fin n → Bool}
    (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    matMB A₁ χ₁ = matMB A₂ χ₂ := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  funext x y
  unfold matMB
  rw [congrFun ha x, ← hχ]
  by_cases hx : χ₁ x = true
  · simp [hx, hb x hx]
  · simp [hx]
lemma matQU_congr_revealed {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)} {χ₁ χ₂ : Fin n → Bool}
    {U : Finset (Fin n)} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂)
    (hrev : ∀ u ∈ U, A₁ true u = A₂ true u) :
    matQU A₁ χ₁ U = matQU A₂ χ₂ U := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  funext x y
  unfold matQU
  rw [congrFun ha x, ← hχ]
  by_cases hx : χ₁ x = true ∨ x ∈ U
  · have hbx : A₁ true x = A₂ true x := by
      rcases hx with h1 | h2
      · exact hb x h1
      · exact hrev x h2
    simp [hx, hbx]
  · simp [hx]
lemma survivesInBU_and_applyWord_congr_revealed {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)}
    {χ₁ χ₂ : Fin n → Bool} {U : Finset (Fin n)}
    (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂)
    (hrev : ∀ u ∈ U, A₁ true u = A₂ true u) :
    ∀ (w : List Bool) (x : Fin n),
      (survivesInBU A₁ χ₁ U w x ↔ survivesInBU A₂ χ₂ U w x) ∧
      (survivesInBU A₁ χ₁ U w x → applyWord A₁ w x = applyWord A₂ w x) := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  intro w
  induction w with
  | nil => intro x; simp [survivesInBU, applyWord]
  | cons c ws ih =>
      intro x
      have hc_eq : (c = true → χ₁ x = true ∨ x ∈ U) → A₁ c x = A₂ c x := by
        intro hc
        cases c
        · exact congrFun ha x
        · rcases hc rfl with h1 | h2
          · exact hb x h1
          · exact hrev x h2
      constructor
      · simp only [survivesInBU]
        constructor
        · rintro ⟨hc1, hrest⟩
          refine ⟨by rwa [← hχ], ?_⟩
          rw [← hc_eq hc1]
          exact (ih (A₁ c x)).1.mp hrest
        · rintro ⟨hc2, hrest⟩
          have hc1 : c = true → χ₁ x = true ∨ x ∈ U := by rwa [hχ]
          refine ⟨hc1, ?_⟩
          rw [hc_eq hc1]
          exact (ih (A₂ c x)).1.mpr hrest
      · rintro ⟨hc1, hrest⟩
        simp only [applyWord_cons]
        rw [hc_eq hc1]
        exact (ih (A₂ c x)).2 (by rw [← hc_eq hc1]; exact hrest)
lemma dfaProb_split_finset {n : ℕ} [NeZero n] (R : Finset (Fin n)) :
    ∃ (Ω_bg : Type) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg)
      (e : (Bool → Fin n → Fin n) ≃ Ω_bg × (R → Fin n)),
      (∀ A v, (e A).2 v = A true v.1) ∧
      (∀ bg Y (v : R), e.symm (bg, Y) true v.1 = Y v) ∧
      (∀ bg Y₁ Y₂, e.symm (bg, Y₁) false = e.symm (bg, Y₂) false) ∧
      (∀ bg Y₁ Y₂ v, v ∉ R → e.symm (bg, Y₁) true v = e.symm (bg, Y₂) true v) ∧
      (∀ A, (dfaProb n).val A =
        P_bg.val (e A).1 * (productLaw (fun _ : R => unif (Ω := Fin n))).val (e A).2) := by
  classical
  let DFARest := (Fin n → Fin n) × ({v : Fin n // v ∉ R} → Fin n)
  let eDFA : (Bool → Fin n → Fin n) ≃ DFARest × (R → Fin n) :=
    { toFun := fun A => ((A false, fun v => A true v.1), fun v => A true v.1)
      invFun := fun p c v =>
        if c = false then p.1.1 v
        else if hv : v ∈ R then p.2 ⟨v, hv⟩
        else p.1.2 ⟨v, hv⟩
      left_inv := fun A => by
        funext c v; cases c
        · simp
        · simp only [Bool.true_eq_false, ↓reduceIte]; split_ifs <;> rfl
      right_inv := fun p => by
        refine Prod.ext (Prod.ext (funext fun v => by simp) (funext fun v => by simp [v.2]))
          (funext fun v => by simp [v.2]) }
  refine ⟨DFARest, inferInstance, unif (Ω := DFARest), eDFA,
    fun _ _ => rfl, fun _ _ v => by simp [eDFA, v.2], fun _ _ _ => funext fun _ => by simp [eDFA],
    fun _ _ _ v hv => by simp [eDFA, hv], fun A => ?_⟩
  have hcard : Fintype.card ((Bool → Fin n → Fin n)) = Fintype.card DFARest * n ^ R.card := by
    rw [Fintype.card_congr eDFA, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  simp only [dfaProb, unif, productLaw, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Fintype.card_fin, inv_pow, ← mul_inv, hcard, Nat.cast_mul, Nat.cast_pow]
end SzykulaAvgReset

/- 把一批内的随机轨迹与固定字母串的轨迹对应。分别剥离每个步骤使用的独立随机量。 -/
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
lemma fiberConditions :
    let rec MacroGoodData (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n)) :=
      { D : (Bool → Fin n → Fin n) × (Fin n → Bool) × Finset (Fin n) × Finset (Fin n) //
        let A₀ := D.1
        let χ₀ := D.2.1
        let S₀ := D.2.2.1
        let U_old := D.2.2.2
        (∀ u ∈ U_old, χ₀ u = false) ∧
        (goodBlueEvent n (D_max n δ₀) A₀ χ₀) ∧
        (eventEnu n A₀ χ₀) ∧
        (eventEZ2 n A₀ χ₀) ∧
        (eventEpad n U_old A₀ χ₀) ∧
        (eventEpre n (batchLen n δ₀ (m.1 + 1)) U_old A₀ χ₀) ∧
        (eventEcoll n (batchLen n δ₀ (m.1 + 1)) U_old A₀ χ₀) ∧
        (eventEDR n A₀ χ₀) ∧
        ((S₀.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1)) ∧
        ((U_old.card : ℝ) ≤ epsRev * (n : ℝ)) ∧
        ((∑ x : Fin n, deltaPsiU A₀ χ₀ U_old (batchLen n δ₀ (m.1 + 1) + 1) x) / (n : ℝ) ≤
        78 * Real.sqrt epsRev + 1 / 10000) }
    ∀ (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n)) (P : MacroGoodData n δ₀ m → Prop),
    let F := P
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n δ₀ m P F
  simp only [not_exists, not_not]
namespace fiberConditions
end fiberConditions
open fiberConditions
lemma patchedMaps :
    let rec patchDFA {n : ℕ} (A₀ : (Bool → Fin n → Fin n)) (R_fresh : Finset (Fin n))
        (Y : R_fresh → Fin n) : (Bool → Fin n → Fin n) :=
      fun c v => if c = false then A₀ false v else if hv : v ∈ R_fresh then Y ⟨v, hv⟩ else A₀ true v
    let rec freshDomain {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) : Finset (Fin n) :=
      Finset.univ.filter (fun v => D.val.2.1 v = false ∧ v ∉ D.val.2.2.2)
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun Y : (freshDomain D) → Fin n => ∀ v, patchDFA D.val.1 (freshDomain D) Y false v = D.val.1 false v
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace patchedMaps
end patchedMaps
open patchedMaps
lemma localLaws :
    let rec localStep {n : ℕ} [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n))
        (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))))))
        (τ : ℕ) (st : (Finset (Fin n) × Finset (Fin n) × List Bool)) : (Finset (Fin n) × Finset (Fin n) × List Bool) :=
      open Classical in
      let em := m.1 + 1
      let dm := dEpoch n δ₀ em
      let rm := rEpoch n δ₀ em
      if hpad : τ < L_macro n then
        let c := mb.1 ⟨τ, hpad⟩
        let U' := if c then st.2.1 ∪ st.1.filter (fun v => χ v = false) else st.2.1
        ⟨st.1.image (A c), U', []⟩
      else
        let off := τ - L_macro n
        let kVal := off / (1 + dm)
        let rVal := off % (1 + dm)
        if rVal = 0 then
          if hk : kVal < B_macro n then
            let stepA := mb.2 ⟨kVal, hk⟩
            let c := stepA.1
            let U' := if c then st.2.1 ∪ st.1.filter (fun v => χ v = false) else st.2.1
            let F := freshRedSet χ st.1 st.2.1
            let uWord : Fin dm → Bool :=
              if hgood : goodBlueEvent n (D_max n δ₀) A χ ∧
                  sEpoch n δ₀ em < (st.1.card : ℝ) ∧ rm ≤ F.card ∧ c = true then
                let F' := firstKFinset F rm hgood.2.2.1
                let Y' : Fin rm → Fin n := fun i => A true (F' i)
                if hhit : mergePairCount A χ dm Y' = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A χ u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A χ u)) then
                  Classical.choose hhit.2
                else
                  sampleMiss (blueObs A χ) rm stepA.2.2
              else
                stepA.2.1
            ⟨st.1.image (A c), U', List.ofFn uWord⟩
          else st
        else
          let c := st.2.2.headD false
          let U' := if c then st.2.1 ∪ st.1.filter (fun v => χ v = false) else st.2.1
          ⟨st.1.image (A c), U', st.2.2.tail⟩
    let rec localRun {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :
        ℕ → (Finset (Fin n) × Finset (Fin n) × List Bool)
      | 0 => ⟨D.val.2.2.1, D.val.2.2.2, []⟩
      | τ + 1 => localStep δ₀ m (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 mb τ (localRun D Y mb τ)
    let rec localProb {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) :
        FinProb (((freshDomain D) → Fin n) × ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :=
      independent (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
        (batchAuxProb n δ₀ (m.1 + 1))
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun p => 0 ≤ (localProb D).val p
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace localLaws
end localLaws
open localLaws
lemma deterministicRuns :
    let rec detRun {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) :
        Finset (Fin n) → Finset (Fin n) → List Bool → Finset (Fin n) × Finset (Fin n)
      | S, U, [] => (S, U)
      | S, U, c :: ws =>
          detRun A χ (S.image (A c)) (if c then U ∪ S.filter (fun v => χ v = false) else U) ws
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun w => D.val.2.2.2 ⊆ (detRun D.val.1 D.val.2.1 D.val.2.2.1 D.val.2.2.2 w).2
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace deterministicRuns
end deterministicRuns
open deterministicRuns
lemma detRun_append {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w₁ w₂ : List Bool) :
    detRun A χ S U (w₁ ++ w₂) =
      let r := detRun A χ S U w₁
      detRun A χ r.1 r.2 w₂ := by
  induction w₁ generalizing S U with
  | nil => rfl
  | cons c ws ih => exact ih _ _
lemma detRun_U_subset {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w : List Bool) :
    U ⊆ (detRun A χ S U w).2 := by
  induction w generalizing S U with
  | nil => exact Finset.Subset.rfl
  | cons c ws ih =>
      refine Finset.Subset.trans ?_ (ih _ _)
      cases c <;> simp [Finset.subset_union_left]
lemma detRun_U_red {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (hU : ∀ u ∈ U, χ u = false) (w : List Bool) :
    ∀ u ∈ (detRun A χ S U w).2, χ u = false := by
  induction w generalizing S U with
  | nil => exact hU
  | cons c ws ih =>
      apply ih
      cases c
      · simpa using hU
      · intro u hu
        simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter] at hu
        rcases hu with h1 | h2
        · exact hU u h1
        · exact h2.2
lemma detRun_S_card_le {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w : List Bool) :
    (detRun A χ S U w).1.card ≤ S.card := by
  induction w generalizing S U with
  | nil => exact le_rfl
  | cons c ws ih => exact le_trans (ih _ _) Finset.card_image_le
lemma detRun_congr_on_U_end {n : ℕ} {A₁ A₂ : (Bool → Fin n → Fin n)} {χ : Fin n → Bool}
    (ha : A₁ false = A₂ false) (hbB : ∀ v, χ v = true → A₁ true v = A₂ true v)
    (S U : Finset (Fin n)) (w : List Bool)
    (hbU : ∀ v ∈ (detRun A₂ χ S U w).2, A₁ true v = A₂ true v) :
    detRun A₁ χ S U w = detRun A₂ χ S U w := by
  induction w generalizing S U with
  | nil => rfl
  | cons c ws ih =>
      simp only [detRun]
      have hU' : (if c then U ∪ S.filter (fun v => χ v = false) else U) ⊆
          (detRun A₂ χ (S.image (A₂ c)) (if c then U ∪ S.filter (fun v => χ v = false) else U) ws).2 :=
        detRun_U_subset A₂ χ _ _ ws
      have hS_eq : S.image (A₁ c) = S.image (A₂ c) := by
        apply Finset.image_congr
        intro x hx
        cases c
        · exact congrFun ha x
        · by_cases hxB : χ x = true
          · exact hbB x hxB
          · have hxR : χ x = false := Bool.eq_false_iff.mpr hxB
            apply hbU x
            apply hU'
            simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨hx, hxR⟩
      rw [hS_eq]
      exact ih _ _ hbU
lemma wordProbAlpha_append (w₁ w₂ : List Bool) :
    wordProbAlpha alphaTilt (w₁ ++ w₂) =
      wordProbAlpha alphaTilt w₁ * wordProbAlpha alphaTilt w₂ := by
  unfold wordProbAlpha
  rw [List.count_append, List.count_append, pow_add, pow_add]
  ring
lemma wordProbAlpha_cons (c : Bool) (ws : List Bool) :
    wordProbAlpha alphaTilt (c :: ws) =
      (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val c *
      wordProbAlpha alphaTilt ws := by
  cases c <;> simp [wordProbAlpha, coin, List.count_cons, pow_succ] <;> ring
lemma patchDFA_blueObs {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n) :
    blueObs (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 = blueObs D.val.1 D.val.2.1 := by
  rw [blueObs_eq_iff]
  refine ⟨funext (fun _ => rfl), rfl, fun v hv => ?_⟩
  have hnot : v ∉ (freshDomain D) := by
    simp [freshDomain, hv]
  simp [patchDFA, hnot]
lemma stepTrajectories :
    let rec localOneStep {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (A : (Bool → Fin n → Fin n)) (sa : (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))))
        (S U : Finset (Fin n)) :
        Finset (Fin n) × Finset (Fin n) × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Finset (Fin n) :=
      open Classical in
      let em := m.1 + 1
      let dm := dEpoch n δ₀ em
      let rm := rEpoch n δ₀ em
      let c := sa.1
      let S1 := S.image (A c)
      let U1 := if c then U ∪ S.filter (fun v => D.val.2.1 v = false) else U
      let F := freshRedSet D.val.2.1 S U
      if hgood : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧
          sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ F.card ∧ c = true then
        let F' := firstKFinset F rm hgood.2.2.1
        let Y' : Fin rm → Fin n := fun i => A true (F' i)
        if hhit : mergePairCount A D.val.2.1 dm Y' = 1 ∧
            ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
              ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A D.val.2.1 u) ∨
               (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A D.val.2.1 u)) then
          let u := Classical.choose hhit.2
          let hpair := Classical.choose_spec hhit.2
          let i0 := Classical.choose hpair
          let j0 := Classical.choose (Classical.choose_spec hpair)
          let r := detRun A D.val.2.1 S1 U1 (List.ofFn u)
          (r.1, r.2, u, {F' i0, F' j0})
        else
          let u := sampleMiss (blueObs A D.val.2.1) rm sa.2.2
          let r := detRun A D.val.2.1 S1 U1 (List.ofFn u)
          (r.1, r.2, u, ∅)
      else
        let u := sa.2.1
        let r := detRun A D.val.2.1 S1 U1 (List.ofFn u)
        (r.1, r.2, u, ∅)
    let rec stepsRun {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (A : (Bool → Fin n → Fin n)) :
        ∀ (rem : ℕ), (Fin rem → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))) →
          Finset (Fin n) → Finset (Fin n) →
          Finset (Fin n) × Finset (Fin n) × List Bool × Finset (Fin n)
      | 0, _, S, U => (S, U, [], ∅)
      | rem + 1, steps, S, U =>
          let sa := steps 0
          let res1 := localOneStep D A sa S U
          let res2 := stepsRun D A rem (fun i => steps i.succ) res1.1 res1.2.1
          (res2.1, res2.2.1, (sa.1 :: List.ofFn res1.2.2.1) ++ res2.2.2.1, res1.2.2.2 ∪ res2.2.2.2)
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun k => ∀ s, D.val.2.2.2 ⊆ (stepsRun D D.val.1 k s D.val.2.2.1 D.val.2.2.2).2.1
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace stepTrajectories
end stepTrajectories
open stepTrajectories
lemma localOneStep_winners_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : (Bool → Fin n → Fin n)) (sa : (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))))
    (S U : Finset (Fin n)) (hUold : D.val.2.2.2 ⊆ U) :
    let r := localOneStep D A sa S U
    (r.1, r.2.1) = detRun A D.val.2.1 S U (sa.1 :: List.ofFn r.2.2.1) ∧
    r.2.2.2.card ≤ 2 ∧
    (∀ v ∈ r.2.2.2, v ∈ (freshDomain D) ∧ v ∉ U ∧ v ∈ r.2.1) := by
  classical
  unfold localOneStep
  dsimp only
  by_cases hgood : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧
      sEpoch n δ₀ (m.1 + 1) < (S.card : ℝ) ∧
      rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.val.2.1 S U).card ∧ sa.1 = true
  · rw [dif_pos hgood]
    by_cases hhit : mergePairCount A D.val.2.1 (dEpoch n δ₀ (m.1 + 1))
        (fun i => A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i)) = 1 ∧
        ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
          ((A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i) <
              A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j) ∧
            (A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i),
             A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
           (A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j) <
              A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i) ∧
            (A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j),
             A true (firstKFinset (freshRedSet D.val.2.1 S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))
    · rw [dif_pos hhit]
      refine ⟨rfl, le_trans (Finset.card_insert_le _ _) (by simp), ?_⟩
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have hvF : v ∈ freshRedSet D.val.2.1 S U := by
        rcases hv with rfl | rfl <;> exact firstKFinset_mem _ _ _ _
      simp only [freshRedSet, Finset.mem_filter] at hvF
      refine ⟨?_, hvF.2.2, ?_⟩
      · simp only [freshDomain, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hvF.2.1, fun hu => hvF.2.2 (hUold hu)⟩
      · apply detRun_U_subset
        simp [hgood.2.2.2, hvF.1, hvF.2.1]
    · rw [dif_neg hhit]
      exact ⟨rfl, by simp, fun _ h => by simp at h⟩
  · rw [dif_neg hgood]
    exact ⟨rfl, by simp, fun _ h => by simp at h⟩
lemma stepsRun_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : (Bool → Fin n → Fin n)) :
    ∀ (rem : ℕ) (steps : Fin rem → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))))
      (S U : Finset (Fin n)), D.val.2.2.2 ⊆ U →
      let r := stepsRun D A rem steps S U
      r.2.2.1.length = rem * (1 + dEpoch n δ₀ (m.1 + 1)) ∧
      (r.1, r.2.1) = detRun A D.val.2.1 S U r.2.2.1 ∧
      r.2.2.2.card ≤ 2 * rem ∧
      (∀ v ∈ r.2.2.2, v ∈ (freshDomain D) ∧ v ∉ U ∧ v ∈ r.2.1)
  | 0, _, S, U, _ => by simp [stepsRun, detRun]
  | rem + 1, steps, S, U, hUold => by
      dsimp only [stepsRun]
      have h1 := localOneStep_winners_spec D A (steps 0) S U hUold
      have hU1_sub : U ⊆ (localOneStep D A (steps 0) S U).2.1 := by
        have hdet : (localOneStep D A (steps 0) S U).2.1 =
            (detRun A D.val.2.1 S U ((steps 0).1 :: List.ofFn (localOneStep D A (steps 0) S U).2.2.1)).2 :=
          congrArg Prod.snd h1.1
        rw [hdet]; exact detRun_U_subset _ _ _ _ _
      have h2 := stepsRun_spec D A rem (fun i => steps i.succ)
        (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1
        (Finset.Subset.trans hUold hU1_sub)
      have hU2_sub : (localOneStep D A (steps 0) S U).2.1 ⊆
          (stepsRun D A rem (fun i => steps i.succ)
            (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.1 := by
        have hdet : (stepsRun D A rem (fun i => steps i.succ)
              (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.1 =
            (detRun A D.val.2.1 (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1
              (stepsRun D A rem (fun i => steps i.succ)
                (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.2.1).2 :=
          congrArg Prod.snd h2.2.1
        rw [hdet]; exact detRun_U_subset _ _ _ _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h2.1]; ring
      · rw [detRun_append, ← h1.1, h2.2.1]
      · calc ((localOneStep D A (steps 0) S U).2.2.2 ∪
              (stepsRun D A rem (fun i => steps i.succ)
                (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.2.2).card
            ≤ (localOneStep D A (steps 0) S U).2.2.2.card +
              (stepsRun D A rem (fun i => steps i.succ)
                (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.2.2.card :=
              Finset.card_union_le _ _
          _ ≤ 2 + 2 * rem := Nat.add_le_add h1.2.1 h2.2.2.1
          _ = 2 * (rem + 1) := by ring
      · intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨hR, hnotU, hU1⟩ := h1.2.2 v hv1
          exact ⟨hR, hnotU, hU2_sub hU1⟩
        · obtain ⟨hR, hnotU1, hU2⟩ := h2.2.2.2 v hv2
          exact ⟨hR, fun hU => hnotU1 (hU1_sub hU), hU2⟩
lemma unusedTargets :
    let rec overrideY {n : ℕ} {R : Finset (Fin n)} (U : Finset (Fin n))
        (Y_bg : R → Fin n) (Y_rem : {v : R // v.1 ∉ U} → Fin n) : R → Fin n :=
      fun v => if hv : v.1 ∉ U then Y_rem ⟨v, hv⟩ else Y_bg v
    let rec stepHeadBCount (dm : ℕ) : ℕ → List Bool → ℕ
      | 0, _ => 0
      | rem + 1, w => (if w.headD false = true then 1 else 0) + stepHeadBCount dm rem (w.drop (1 + dm))
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun w => stepHeadBCount (dEpoch n δ₀ (m.1+1)) (B_macro n) w ≤ B_macro n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace unusedTargets
end unusedTargets
open unusedTargets
lemma pi_uniform_split_pred {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (p : α → Prop) [DecidablePred p] :
    ∃ e : (α → Fin n) ≃ ({a : α // p a} → Fin n) × ({a : α // ¬ p a} → Fin n),
      (∀ f a, (e f).1 a = f a.1) ∧
      (∀ f a, (e f).2 a = f a.1) ∧
      (∀ g h a (ha : p a), e.symm (g, h) a = g ⟨a, ha⟩) ∧
      (∀ g h a (ha : ¬ p a), e.symm (g, h) a = h ⟨a, ha⟩) ∧
      (∀ f, (productLaw (fun _ : α => unif (Ω := Fin n))).val f =
        (productLaw (fun _ : {a : α // p a} => unif (Ω := Fin n))).val (e f).1 *
        (productLaw (fun _ : {a : α // ¬ p a} => unif (Ω := Fin n))).val (e f).2) := by
  let e : (α → Fin n) ≃ ({a : α // p a} → Fin n) × ({a : α // ¬ p a} → Fin n) :=
    { toFun := fun f => (fun a => f a.1, fun a => f a.1)
      invFun := fun gh a => if ha : p a then gh.1 ⟨a, ha⟩ else gh.2 ⟨a, ha⟩
      left_inv := fun f => funext fun a => by by_cases ha : p a <;> simp [ha]
      right_inv := fun gh => Prod.ext (funext fun a => by simp [a.2]) (funext fun a => by simp [a.2]) }
  refine ⟨e, fun _ _ => rfl, fun _ _ => rfl, fun _ _ a ha => by simp [e, ha],
    fun _ _ a ha => by simp [e, ha], fun f => ?_⟩
  have hcard : Fintype.card α = Fintype.card {a : α // p a} + Fintype.card {a : α // ¬ p a} := by
    have h1 := Fintype.card_subtype_compl p
    have h2 := Fintype.card_subtype_le p
    omega
  simp only [productLaw, unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← mul_inv, ← pow_add, ← hcard]
lemma card_subtype_not_mem_eq {n : ℕ} (R U : Finset (Fin n)) :
    Fintype.card {v : R // v.1 ∉ U} = (R \ U).card := by
  classical
  have e : {v : R // v.1 ∉ U} ≃ (R \ U : Finset (Fin n)) :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩⟩
      invFun := fun v => ⟨⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, (Finset.mem_sdiff.mp v.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
lemma overrideY_eq_on_not_mem {n : ℕ} {R : Finset (Fin n)} (U : Finset (Fin n))
    (Y_bg : R → Fin n) (Y_rem : {v : R // v.1 ∉ U} → Fin n) (v : R) (hv : v.1 ∉ U) :
    overrideY U Y_bg Y_rem v = Y_rem ⟨v, hv⟩ := by
  simp [overrideY, hv]
lemma overrideY_eq_on_mem {n : ℕ} {R : Finset (Fin n)} (U : Finset (Fin n))
    (Y_bg : R → Fin n) (Y_rem : {v : R // v.1 ∉ U} → Fin n) (v : R) (hv : v.1 ∈ U) :
    overrideY U Y_bg Y_rem v = Y_bg v := by
  simp [overrideY, hv]
lemma detRun_expect_const {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (C : ℝ)
    (h : Finset (Fin n) → Finset (Fin n) → ((freshDomain D) → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (Y_bg' : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U' →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n)))
        (fun Y_rem => h S' U' (overrideY U' Y_bg' Y_rem)) = C) :
    ∀ (w : List Bool) (S U : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n),
      D.val.2.2.2 ⊆ U →
      mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n)))
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U w
          h r.1 r.2 Y) = C := by
  intro w
  induction w with
  | nil =>
      intro S U Y_bg hU
      exact hbase S U Y_bg hU
  | cons c ws ih =>
      intro S U Y_bg hU
      cases c
      ·
        have hstep : ∀ Y_rem : {v : (freshDomain D) // v.1 ∉ U} → Fin n,
            detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) D.val.2.1 S U (false :: ws) =
            detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) D.val.2.1
              (S.image (D.val.1 false)) U ws := by
          intro Y_rem; rfl
        simp_rw [hstep]
        exact ih (S.image (D.val.1 false)) U Y_bg hU
      ·
        classical
        set U' : Finset (Fin n) := U ∪ S.filter (fun v => D.val.2.1 v = false)
        have hU_sub : U ⊆ U' := Finset.subset_union_left
        have hU'_old : D.val.2.2.2 ⊆ U' := Finset.Subset.trans hU hU_sub
        obtain ⟨e, _, _, he1, he2, hew⟩ :=
          pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U')
        let P_all := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
        let P_d := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U'} =>
          unif (Ω := Fin n))
        let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} =>
          unif (Ω := Fin n))
        let P_u' := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U'} => unif (Ω := Fin n))
        let eRest : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} ≃ {v : (freshDomain D) // v.1 ∉ U'} :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} → Fin n) ≃
            ({v : (freshDomain D) // v.1 ∉ U'} → Fin n) :=
          Equiv.arrowCongr eRest (Equiv.refl (Fin n))
        have hreidx : ∀ F : ({v : (freshDomain D) // v.1 ∉ U} → Fin n) → ℝ,
            mean P_all F = mean P_d (fun yd => mean P_r (fun yr => F (e.symm (yd, yr)))) := by
          intro F
          unfold mean
          dsimp only
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => e f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
          intro f _
          rw [hew f, e.symm_apply_apply, mul_assoc]
        rw [hreidx]
        suffices hinner : ∀ yd, mean P_r (fun yr =>
            let Y := overrideY U Y_bg (e.symm (yd, yr))
            let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U (true :: ws)
            h r.1 r.2 Y) = C by
          simp_rw [hinner]; exact P_d.expect_const C
        intro yd
        let Y_bg' : (freshDomain D) → Fin n := fun v =>
          if hv : v.1 ∉ U then
            if hv' : v.1 ∈ U' then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v
          else Y_bg v
        have hY_eq : ∀ yr, overrideY U Y_bg (e.symm (yd, yr)) = overrideY U' Y_bg' (eFun yr) := by
          intro yr; funext v
          by_cases hv : v.1 ∉ U
          · by_cases hv' : v.1 ∈ U'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg']
              exact he1 yd yr ⟨v, hv⟩ hv'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
                Equiv.coe_fn_mk, Equiv.refl_apply, eRest]
              exact he2 yd yr ⟨v, hv⟩ hv'
          · have hv' : v.1 ∈ U' := hU_sub (not_not.mp hv)
            simp [overrideY, hv, hv', Y_bg']
        have hS'_eq : ∀ yr, S.image (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (e.symm (yd, yr))) true) =
            S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true) := by
          intro yr
          apply Finset.image_congr; intro x hx
          rw [hY_eq yr]
          simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hxR
          · have hxU' : x ∈ U' := by
              have hR := (Finset.mem_filter.mp hxR).2.1
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hR⟩)
            simp [overrideY, hxU']
          · rfl
        have hdet_eq : ∀ yr,
            detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (e.symm (yd, yr)))) D.val.2.1 S U (true :: ws) =
            detRun (patchDFA D.val.1 (freshDomain D) (overrideY U' Y_bg' (eFun yr))) D.val.2.1
              (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws := by
          intro yr
          simp only [detRun, ↓reduceIte]
          rw [hS'_eq yr, hY_eq yr]
        have hrew : ∀ yr,
            (let Y := overrideY U Y_bg (e.symm (yd, yr))
             let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 S U (true :: ws)
             h r.1 r.2 Y) =
            (let Y := overrideY U' Y_bg' (eFun yr)
             let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
               (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws
             h r.1 r.2 Y) := by
          intro yr; dsimp only; rw [hdet_eq yr, hY_eq yr]
        simp_rw [hrew]
        have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U'} =
            Fintype.card {v : (freshDomain D) // v.1 ∉ U'} := Fintype.card_congr eRest
        have hPr_eq : ∀ F : ({v : (freshDomain D) // v.1 ∉ U'} → Fin n) → ℝ,
            mean P_r (fun yr => F (eFun yr)) = mean P_u' F := by
          intro F
          unfold mean
          refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eFun.injective h)
            (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
          intro yr _
          congr 1
          simp [P_r, P_u', productLaw, unif, hcard_eq]
        exact (hPr_eq (fun y' =>
          let Y := overrideY U' Y_bg' y'
          let r := detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1
            (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' ws
          h r.1 r.2 Y)).trans
          (ih (S.image (patchDFA D.val.1 (freshDomain D) Y_bg' true)) U' Y_bg' hU'_old)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma stepsRun_word_prob {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    ∀ (rem : ℕ) (S U : Finset (Fin n)) (Y_bg : (freshDomain D) → Fin n) (w : List Bool),
      D.val.2.2.2 ⊆ U →
      w.length = rem * (1 + dEpoch n δ₀ (m.1 + 1)) →
      let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
      let P_st := productLaw (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
      mass (independent P_Y P_st) (fun p =>
        (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1 = w) =
        wordProbAlpha alphaTilt w := by
  classical
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set rm := rEpoch n δ₀ em
  have hdm1 : 1 ≤ dm := dEpoch_pos hadm m.isLt
  have hdm2 : dm ≤ D_max n δ₀ := dEpoch_le_D_max hadm m.isLt
  have hrm4 : 4000 ≤ rm := le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)
  have hbeta := dEpoch_beta_bounds hadm m.isLt
  intro rem
  induction rem with
  | zero =>
      intro S U Y_bg w _ hw
      have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
      subst hwnil
      simp [stepsRun, wordProbAlpha, mass, FinProb.sum_one]
  | succ rem ih =>
      intro S U Y_bg w hUold hw
      have hw' : w.length = (rem + 1) * (1 + dm) := hw
      have hw_pos : 1 + dm ≤ w.length := by
        rw [hw', add_mul, one_mul]; omega
      let c0 : Bool := w.headD false
      let u0_list : List Bool := (w.tail).take dm
      let w_rest : List Bool := w.drop (1 + dm)
      have hu0_len : u0_list.length = dm := by
        simp only [u0_list, List.length_take, List.length_tail]; omega
      let u0 : Fin dm → Bool := fun i => u0_list[i.1]'(by omega)
      have hu0_ofFn : List.ofFn u0 = u0_list := by
        apply List.ext_getElem
        · simp [hu0_len]
        · intro i h1 h2; simp [u0]
      have hw_split : w = (c0 :: List.ofFn u0) ++ w_rest := by
        have hne : w ≠ [] := by intro h; rw [h] at hw_pos; simp at hw_pos
        cases w with
        | nil => exact absurd rfl hne
        | cons c ws =>
            simp only [c0, List.headD_cons, hu0_ofFn, u0_list, List.tail_cons, w_rest]
            rw [List.cons_append]
            congr 1
            have hdrop : (c :: ws).drop (1 + dm) = ws.drop dm := by
              rw [add_comm, List.drop_succ_cons]
            rw [hdrop]
            exact (List.take_append_drop dm ws).symm
      have hw_rest_len : w_rest.length = rem * (1 + dm) := by
        simp only [w_rest, List.length_drop, hw', add_mul, one_mul]; omega
      have hprob_split : wordProbAlpha alphaTilt w =
          (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val c0 *
          wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest := by
        conv_lhs => rw [hw_split]
        rw [wordProbAlpha_append, wordProbAlpha_cons]
      let P_Y := productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U} => unif (Ω := Fin n))
      let P_sa := stepAuxProb n δ₀ em
      let P_sr := productLaw (fun _ : Fin rem => stepAuxProb n δ₀ em)
      let eSt : (Fin (rem + 1) → (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em)))) ≃ (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))) × (Fin rem → (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em)))) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
      have heSt_w : ∀ f, (productLaw (fun _ : Fin (rem + 1) => P_sa)).val f =
          P_sa.val (eSt f).1 * P_sr.val (eSt f).2 := by
        intro f
        dsimp only [productLaw, P_sa, P_sr, eSt, Equiv.coe_fn_mk]
        exact Fin.prod_univ_succ _
      have hrewrite :
          mass (independent P_Y (productLaw (fun _ : Fin (rem + 1) => P_sa))) (fun p =>
            (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg p.1)) (rem + 1) p.2 S U).2.2.1 = w) =
          mean P_sa (fun sa0 =>
            mean P_Y (fun Y_rem =>
              mean P_sr (fun sr =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
                let res1 := localOneStep D A sa0 S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if sa0.1 = c0 ∧ res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0))) := by
        rw [FinProb.prob_eq_expect_indicator]
        unfold mean
        simp_rw [Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        trans (∑ Y_rem : {v : (freshDomain D) // v.1 ∉ U} → Fin n,
          ∑ sa0 : (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))), ∑ sr : Fin rem → (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))),
            P_Y.val Y_rem * (P_sa.val sa0 * P_sr.val sr) *
              (if sa0.1 = c0 ∧
                  (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) sa0 S U).2.2.1 = u0 ∧
                  (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) rem sr
                    (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) sa0 S U).1
                    (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) sa0 S U).2.1).2.2.1 = w_rest
               then (1 : ℝ) else 0))
        · apply Finset.sum_congr rfl; intro Y_rem _
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eSt f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eSt.injective h)
            (fun p _ => ⟨eSt.symm p, Finset.mem_univ _, eSt.apply_symm_apply p⟩) ?_
          intro f _
          dsimp only [independent]
          rw [heSt_w f]
          congr 1
          have hiff : (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.1 = w ↔
              (eSt f).1.1 = c0 ∧
              (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.1 = u0 ∧
              (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) rem (eSt f).2
                (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.1 = w_rest := by
            dsimp only [stepsRun, eSt, Equiv.coe_fn_mk]
            rw [hw_split, List.cons_append, List.cons_append]
            constructor
            · intro h
              have hc : (f 0).1 = c0 := List.cons.inj h |>.1
              have htail : List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (f 0) S U).2.2.1 ++
                  (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) rem (fun i => f i.succ) _ _).2.2.1 =
                  List.ofFn u0 ++ w_rest := List.cons.inj h |>.2
              have hlen1 : (List.ofFn (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (f 0) S U).2.2.1).length =
                  (List.ofFn u0).length := by simp [dm, em]
              obtain ⟨hu_l, hwr⟩ := List.append_inj htail hlen1
              refine ⟨hc, ?_, hwr⟩
              funext i
              have := congrArg (fun l => l[i.1]?) hu_l
              exact (by simpa [dm, em] using this : i.1 < dm ∧ _).2
            · rintro ⟨hc, hu, hwr⟩
              rw [hc, hu, hwr]
          by_cases h : (stepsRun D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.1 = w
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (mt hiff.mpr h)]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sa0 _
          apply Finset.sum_congr rfl; intro Y_rem _
          apply Finset.sum_congr rfl; intro sr _
          ring
      dsimp only
      rw [hrewrite, hprob_split]
      set F := freshRedSet D.val.2.1 S U
      have hdet_rest : ∀ (S1 U1 : Finset (Fin n)) (Y_bg1 : (freshDomain D) → Fin n), D.val.2.2.2 ⊆ U1 →
          mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n)))
            (fun Y_rem1 =>
              mean P_sr (fun sr =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 Y_rem1)
                let r := detRun A D.val.2.1 S1 U1 (List.ofFn u0)
                if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0)) =
            wordProbAlpha alphaTilt w_rest := by
        intro S1 U1 Y_bg1 hU1
        apply detRun_expect_const D (wordProbAlpha alphaTilt w_rest)
          (fun S' U' Y' => mean P_sr (fun sr =>
            if (stepsRun D (patchDFA D.val.1 (freshDomain D) Y') rem sr S' U').2.2.1 = w_rest then (1 : ℝ) else 0))
        · intro S' U' Y_bg' hU'
          have hih := ih S' U' Y_bg' w_rest hU' hw_rest_len
          dsimp only at hih
          rw [FinProb.prob_eq_expect_indicator] at hih
          unfold mean at hih ⊢
          rw [Fintype.sum_prod_type] at hih
          simp_rw [Finset.mul_sum]
          simpa [independent, mul_assoc] using hih
        · exact hU1
      have hPeelC : ∀ g : (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))) → ℝ,
          mean P_sa (fun sa0 => if sa0.1 = c0 then g sa0 else 0) =
            (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val c0 *
              mean (independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)) (fun p => g (c0, p)) := by
        intro g
        unfold P_sa stepAuxProb mean
        rw [Fintype.sum_prod_type]
        have hsum : ∑ b : Bool, ∑ p : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
            (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val b *
              (independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)).val p *
              (if b = c0 then g (b, p) else 0) =
            ∑ p : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
              (coin alphaTilt alphaTilt_nonneg alphaTilt_le_one).val c0 *
                (independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                  (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)).val p * g (c0, p) := by
          rw [Finset.sum_eq_single c0]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ c0) h
        exact hsum.trans (by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring)
      have hfactor_c : ∀ sa0 : (Bool × (Fin (dEpoch n δ₀ em) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))),
          mean P_Y (fun Y_rem => mean P_sr (fun sr =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if sa0.1 = c0 ∧ res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
          if sa0.1 = c0 then
            mean P_Y (fun Y_rem => mean P_sr (fun sr =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0))
          else 0 := by
        intro sa0
        by_cases hc : sa0.1 = c0
        · simp [hc]
        · simp [hc, mean]
      simp_rw [hfactor_c]
      rw [hPeelC]
      rw [mul_assoc]
      congr 1
      by_cases hgood_cond : sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ F.card ∧ c0 = true
      ·
        set U1 : Finset (Fin n) := U ∪ S.filter (fun v => D.val.2.1 v = false)
        have hU_sub : U ⊆ U1 := Finset.subset_union_left
        have hU1_old : D.val.2.2.2 ⊆ U1 := Finset.Subset.trans hUold hU_sub
        let F' : Fin rm → Fin n := firstKFinset F rm hgood_cond.2.1
        have hF'_inj : Function.Injective F' := firstKFinset_injective F rm hgood_cond.2.1
        have hF'_mem : ∀ i, F' i ∈ (freshDomain D) ∧ F' i ∉ U ∧ F' i ∈ U1 := by
          intro i
          have hmem := firstKFinset_mem F rm hgood_cond.2.1 i
          simp only [F, freshRedSet, Finset.mem_filter] at hmem
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1, fun hu => hmem.2.2 (hUold hu)⟩,
            hmem.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1⟩)⟩
        obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
          pi_uniform_split_pred (α := {v : (freshDomain D) // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U1)
        let P_d := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} =>
          unif (Ω := Fin n))
        let P_r := productLaw (fun _ : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} =>
          unif (Ω := Fin n))
        let eRest : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} ≃ {v : (freshDomain D) // v.1 ∉ U1} :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFun : ({v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} → Fin n) ≃
            ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) :=
          Equiv.arrowCongr eRest (Equiv.refl (Fin n))
        let P_us := independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
          (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
        have hstep_good : ∀ (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm))
            (yd : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} → Fin n),
            let Y_bg1 : (freshDomain D) → Fin n := fun v =>
              if hv : v.1 ∉ U then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
            let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
            let u_chosen : Fin dm → Bool :=
              if hhit : mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u)) then
                Classical.choose hhit.2
              else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2
            mean P_r (fun yr => mean P_sr (fun sr =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
              (if u_chosen = u0 then wordProbAlpha alphaTilt w_rest else 0) := by
          intro us yd
          dsimp only
          set Y_bg1 : (freshDomain D) → Fin n := fun v =>
            if hv : v.1 ∉ U then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
          set Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
          set u_chosen : Fin dm → Bool :=
            if hhit : mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
                ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                  ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                   (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u)) then
              Classical.choose hhit.2
            else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2
          have hres1_eq : ∀ yr,
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))
              let res1 := localOneStep D A (c0, us) S U
              res1.2.2.1 = u_chosen ∧
              (res1.1, res1.2.1) = detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
                (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen) := by
            intro yr
            set Y_full := overrideY U Y_bg (eU.symm (yd, yr))
            set A := patchDFA D.val.1 (freshDomain D) Y_full
            have hboA : blueObs A D.val.2.1 = blueObs D.val.1 D.val.2.1 := patchDFA_blueObs D Y_full
            have hbgA := blueGraph_congr_blueObs hboA
            have hgoodA : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧ sEpoch n δ₀ em < (S.card : ℝ) ∧
                rm ≤ F.card ∧ c0 = true :=
              ⟨hbgA.2.2.2.2.2 (D_max n δ₀) |>.mpr D.property.2.1, hgood_cond⟩
            have hYA : (fun i : Fin rm => A true (F' i)) = Y' := by
              funext i
              simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte, (hF'_mem i).1, ↓reduceDIte,
                Y_full, overrideY, (hF'_mem i).2.1]
              exact heU1 yd yr ⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩ (hF'_mem i).2.2
            have hu_eq : (localOneStep D A (c0, us) S U).2.2.1 = u_chosen := by
              have hYA_pt : ∀ i : Fin rm, A true (F' i) = Y' i := fun i => congrFun hYA i
              unfold localOneStep
              dsimp only
              rw [dif_pos hgoodA]
              dsimp only [u_chosen]
              have hhit_iff_A :
                  (mergePairCount A D.val.2.1 dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
                       (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))) ↔
                  (mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u))) := by
                have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
                rw [hF'_eq, hYA, hbgA.2.2.2.2.1]
                simp_rw [hYA_pt, hbgA.2.2.2.1]
              by_cases hhit : mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u))
              · have hhitA := hhit_iff_A.mpr hhit
                rw [dif_pos hhitA, dif_pos hhit]
                dsimp only
                have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
                have hpred_eq :
                    (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                      ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.val.2.1 u) ∨
                       (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.val.2.1 u))) =
                    (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u))) := by
                  funext u
                  exact propext (by rw [hF'_eq]; simp_rw [hYA_pt, hbgA.2.2.2.1])
                have hcc : ∀ (P₁ P₂ : (Fin dm → Bool) → Prop) (hP : P₁ = P₂)
                    (h₁ : ∃ u, P₁ u) (h₂ : ∃ u, P₂ u), Classical.choose h₁ = Classical.choose h₂ := by
                  intro P₁ P₂ hP h₁ h₂; subst hP; rfl
                exact hcc _ _ hpred_eq hhitA.2 hhit.2
              · have hnhitA := mt hhit_iff_A.mp hhit
                rw [dif_neg hnhitA, dif_neg hhit]
                dsimp only
                rw [hboA]
            have hY_eq : Y_full = overrideY U1 Y_bg1 (eFun yr) := by
              funext v
              by_cases hv : v.1 ∉ U
              · by_cases hv' : v.1 ∈ U1
                · simp only [Y_full, overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
                  exact heU1 yd yr ⟨v, hv⟩ hv'
                · simp only [Y_full, overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun,
                    Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, eRest]
                  exact heU2 yd yr ⟨v, hv⟩ hv'
              · have hv' : v.1 ∈ U1 := hU_sub (not_not.mp hv)
                simp [Y_full, overrideY, hv, hv', Y_bg1]
            have hS1_eq : S.image (A c0) = S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true) := by
              rw [hgood_cond.2.2]
              apply Finset.image_congr; intro x hx
              rw [show A = patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr)) by simp [A, hY_eq]]
              simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
              split_ifs with hxR
              · have hxU1 : x ∈ U1 :=
                  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
                simp [overrideY, hxU1]
              · rfl
            have hdet := (localOneStep_winners_spec D A (c0, us) S U hUold).1
            refine ⟨hu_eq, ?_⟩
            rw [hdet, hu_eq]
            simp only [detRun]
            rw [hS1_eq, hgood_cond.2.2]
            simp only [↓reduceIte]
            have hA_eq : A = patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr)) := by
              simp [A, hY_eq]
            rw [hA_eq]
          by_cases huc : u_chosen = u0
          · rw [if_pos huc]
            have hrew : ∀ yr, mean P_sr (fun sr =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) =
                mean P_sr (fun sr =>
                  let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))
                  let r := detRun A D.val.2.1 (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u0)
                  if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0) := by
              intro yr
              obtain ⟨hu1, hd1⟩ := hres1_eq yr
              have hY_eq : overrideY U Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
                funext v
                by_cases hv : v.1 ∉ U
                · by_cases hv' : v.1 ∈ U1
                  · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
                    exact heU1 yd yr ⟨v, hv⟩ hv'
                  · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun,
                      Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, eRest]
                    exact heU2 yd yr ⟨v, hv⟩ hv'
                · have hv' : v.1 ∈ U1 := hU_sub (not_not.mp hv)
                  simp [overrideY, hv, hv', Y_bg1]
              have hS1' : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1 =
                  (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
                    (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)).1 :=
                congrArg Prod.fst hd1
              have hU1' : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1 =
                  (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 (eFun yr))) D.val.2.1
                    (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u_chosen)).2 :=
                congrArg Prod.snd hd1
              dsimp only
              rw [hu1, hS1', hU1', huc, hY_eq]
              simp
            simp_rw [hrew]
            have hcard_eq : Fintype.card {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∉ U1} =
                Fintype.card {v : (freshDomain D) // v.1 ∉ U1} := Fintype.card_congr eRest
            have hPr_eq : ∀ G : ({v : (freshDomain D) // v.1 ∉ U1} → Fin n) → ℝ,
                mean P_r (fun yr => G (eFun yr)) =
                mean (productLaw (fun _ : {v : (freshDomain D) // v.1 ∉ U1} => unif (Ω := Fin n))) G := by
              intro G; unfold mean
              refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => eFun.injective h)
                (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
              intro yr _; congr 1
              simp [P_r, productLaw, unif, hcard_eq]
            exact (hPr_eq (fun y' => mean P_sr (fun sr =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U1 Y_bg1 y')
              let r := detRun A D.val.2.1 (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 (List.ofFn u0)
              if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0))).trans
              (hdet_rest (S.image (patchDFA D.val.1 (freshDomain D) Y_bg1 true)) U1 Y_bg1 hU1_old)
          · rw [if_neg huc]
            have hzero : ∀ yr, mean P_sr (fun sr =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) = 0 := by
              intro yr
              obtain ⟨hu1, _⟩ := hres1_eq yr
              simp [hu1, huc, mean]
            simp_rw [hzero]; simp [mean]
        have hreidx_Y : ∀ us, mean P_Y (fun Y_rem => mean P_sr (fun sr =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
            let res1 := localOneStep D A (c0, us) S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
            mean P_d (fun yd => mean P_r (fun yr => mean P_sr (fun sr =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg (eU.symm (yd, yr)))
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0))) := by
          intro us
          set G : ({v : (freshDomain D) // v.1 ∉ U} → Fin n) → ℝ := fun Y_rem => mean P_sr (fun sr =>
            let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
            let res1 := localOneStep D A (c0, us) S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)
          unfold mean
          dsimp only
          have hrhs : ∑ yd, P_d.val yd * ∑ yr, P_r.val yr * G (eU.symm (yd, yr)) =
              ∑ p ∈ (Finset.univ : Finset _) ×ˢ (Finset.univ : Finset _),
                P_d.val p.1 * (P_r.val p.2 * G (eU.symm p)) := by
            simp_rw [Finset.mul_sum]; exact (Finset.sum_product' _ _ _).symm
          change ∑ ω, P_Y.val ω * G ω = ∑ yd, P_d.val yd * ∑ yr, P_r.val yr * G (eU.symm (yd, yr))
          rw [hrhs]
          refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eU.injective h)
            (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
          intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
        simp_rw [hreidx_Y, hstep_good]
        let idxF' : Fin rm → {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} :=
          fun i => ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
        have hidxF'_inj : Function.Injective idxF' := by
          intro i j hij
          exact hF'_inj (congrArg (fun x => x.1.1.1) hij)
        let P_rm := productLaw (fun _ : Fin rm => unif (Ω := Fin n))
        have hmarg : ∀ G : (Fin rm → Fin n) → ℝ,
            mean P_d (fun yd => G (fun i => yd (idxF' i))) = mean P_rm G := by
          intro G
          let V_img : Finset {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} := Finset.univ.image idxF'
          obtain ⟨eF, heF0, _, _, _, heFw⟩ :=
            pi_uniform_split_pred (α := {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1}) (n := n)
              (fun v => v ∈ V_img)
          let eFin : Fin rm ≃ {v : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} :=
            { toFun := fun i => ⟨idxF' i, Finset.mem_image_of_mem idxF' (Finset.mem_univ i)⟩
              invFun := fun v => Classical.choose (Finset.mem_image.mp v.2)
              left_inv := fun i =>
                hidxF'_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem idxF' (Finset.mem_univ i)))).2
              right_inv := fun v => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
          let eFfun : ({v : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} → Fin n) ≃
              (Fin rm → Fin n) := Equiv.arrowCongr eFin.symm (Equiv.refl (Fin n))
          have hcardF : Fintype.card {v : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} = rm := by
            rw [← Fintype.card_congr eFin, Fintype.card_fin]
          unfold mean
          trans (∑ y1 : {v : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} → Fin n,
            ∑ y2 : {v : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} // v ∉ V_img} → Fin n,
              (productLaw (fun _ => unif (Ω := Fin n))).val y1 *
              (productLaw (fun _ => unif (Ω := Fin n))).val y2 * G (eFfun y1))
          · rw [← Finset.sum_product']
            refine Finset.sum_bij (fun yd _ => eF yd)
              (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => eF.injective h)
              (fun p _ => ⟨eF.symm p, Finset.mem_univ _, eF.apply_symm_apply p⟩) ?_
            intro yd _
            dsimp only
            rw [heFw yd]
            have hGeq : (fun i => yd (idxF' i)) = eFfun (eF yd).1 := by
              funext i
              dsimp only [eFfun, Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, eFin]
              exact (heF0 yd ⟨idxF' i, Finset.mem_image_of_mem idxF' (Finset.mem_univ i)⟩).symm
            rw [hGeq]
            simp [productLaw, unif]
          · trans (∑ y1 : {v : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} → Fin n,
              (productLaw (fun _ => unif (Ω := Fin n))).val y1 * G (eFfun y1))
            · apply Finset.sum_congr rfl; intro y1 _
              simp_rw [mul_assoc, ← Finset.mul_sum]
              congr 1
              rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
            · refine Finset.sum_bij (fun y1 _ => eFfun y1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => eFfun.injective h)
                (fun Y' _ => ⟨eFfun.symm Y', Finset.mem_univ _, eFfun.apply_symm_apply Y'⟩) ?_
              intro y1 _
              have hw1 : (productLaw (fun _ : {v : {v : {v : (freshDomain D) // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} =>
                  unif (Ω := Fin n))).val y1 = P_rm.val (eFfun y1) := by
                have hVc : V_img.card = rm := (Fintype.card_coe V_img).symm.trans hcardF
                simp [P_rm, productLaw, unif, hVc]
              rw [hw1]
        have hstep_prob :
            mean P_us (fun us => mean P_d (fun yd =>
              if (if hhit : mergePairCount D.val.1 D.val.2.1 dm (fun i => yd (idxF' i)) = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((yd (idxF' i) < yd (idxF' j) ∧ (yd (idxF' i), yd (idxF' j)) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                       (yd (idxF' j) < yd (idxF' i) ∧ (yd (idxF' j), yd (idxF' i)) ∈ minLexCell D.val.1 D.val.2.1 u)) then
                  Classical.choose hhit.2
                else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0)) =
            wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest := by
          let HitPred : (Fin rm → Fin n) → Prop := fun Y' =>
            mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
            ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
              ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
               (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u))
          let HitU : (Fin rm → Fin n) → Prop := fun Y' =>
            mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
            ∃ i j : Fin rm, i < j ∧
              ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u0) ∨
               (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u0))
          have hmarg_us : ∀ us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
              mean P_d (fun yd =>
                if (if hhit : HitPred (fun i => yd (idxF' i)) then Classical.choose hhit.2
                    else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0) =
              mean P_rm (fun Y' =>
                if (if hhit : HitPred Y' then Classical.choose hhit.2
                    else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0) :=
            fun us => hmarg (fun Y' =>
              if (if hhit : HitPred Y' then Classical.choose hhit.2
                  else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0)
          change mean P_us (fun us => mean P_d (fun yd =>
            if (if hhit : HitPred (fun i => yd (idxF' i)) then Classical.choose hhit.2
                else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0)) = _
          simp_rw [hmarg_us]
          have hprops := prunedBlue_props_of_goodBlueEvent D.property.2.1 hdm1 hdm2
          have hhit_iff : ∀ Y', (∃ h : HitPred Y', Classical.choose h.2 = u0) ↔ HitU Y' := by
            intro Y'
            constructor
            · rintro ⟨h, hu⟩
              refine ⟨h.1, ?_⟩
              rw [← hu]
              exact Classical.choose_spec h.2
            · intro hu
              have hp : HitPred Y' := ⟨hu.1, u0, hu.2⟩
              refine ⟨hp, ?_⟩
              rcases Classical.choose_spec hp.2 with ⟨i1, j1, hij1, he1⟩
              rcases hu.2 with ⟨i2, j2, hij2, he2⟩
              have hmem1 : (i1, j1) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he1 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij1, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij1, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hmem2 : (i2, j2) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he2 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij2, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij2, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hcard_le1 : (Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm)))).card ≤ 1 := by
                have h1 := hu.1
                unfold mergePairCount at h1
                exact le_of_eq (by convert h1)
              have heq_p : (i1, j1) = (i2, j2) :=
                Finset.card_le_one.mp hcard_le1 (i1, j1) hmem1 (i2, j2) hmem2
              have hi : i1 = i2 := congrArg Prod.fst heq_p
              have hj : j1 = j2 := congrArg Prod.snd heq_p
              subst hi; subst hj
              rcases he1 with ⟨hlt1, hm1⟩ | ⟨hlt1, hm1⟩ <;> rcases he2 with ⟨hlt2, hm2⟩ | ⟨hlt2, hm2⟩
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
          have hswap : mean P_us (fun us => mean P_rm (fun Y' =>
              if (if hhit : HitPred Y' then Classical.choose hhit.2 else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0
              then wordProbAlpha alphaTilt w_rest else 0)) =
              mean P_rm (fun Y' => mean P_us (fun us =>
                if (if hhit : HitPred Y' then Classical.choose hhit.2 else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0
                then wordProbAlpha alphaTilt w_rest else 0)) := by
            unfold mean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro Y' _; apply Finset.sum_congr rfl; intro us _; ring
          rw [hswap]
          have hinner_us : ∀ Y', mean P_us (fun us =>
              if (if hhit : HitPred Y' then Classical.choose hhit.2 else sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2) = u0
              then wordProbAlpha alphaTilt w_rest else 0) =
              ((if HitU Y' then (1 : ℝ) else 0) +
               (if ¬ HitPred Y' then qMiss D.val.1 D.val.2.1 rm u0 else 0)) * wordProbAlpha alphaTilt w_rest := by
            intro Y'
            by_cases hhp : HitPred Y'
            · simp only [hhp, ↓reduceDIte, not_true_eq_false, ↓reduceIte, add_zero]
              by_cases hcu : Classical.choose hhp.2 = u0
              · have hhu : HitU Y' := (hhit_iff Y').mp ⟨hhp, hcu⟩
                simp [hcu, hhu, P_us.expect_const]
              · have hnhu : ¬ HitU Y' := fun h => hcu ((hhit_iff Y').mpr h).choose_spec
                simp [hcu, hnhu, P_us.expect_const]
            · have hnhu : ¬ HitU Y' := fun h => hhp ⟨h.1, u0, h.2⟩
              simp only [hhp, ↓reduceDIte, hnhu, ↓reduceIte, not_false_eq_true, zero_add]
              have hmiss_p : mean P_us (fun us =>
                  if sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2 = u0 then wordProbAlpha alphaTilt w_rest else 0) =
                  qMiss D.val.1 D.val.2.1 rm u0 * wordProbAlpha alphaTilt w_rest := by
                have hq := qMiss_prob_sampleMiss D.property.2.1 hdm1 hdm2 hrm4 hbeta u0
                rw [FinProb.prob_eq_expect_indicator] at hq
                have hprod := FinProb.expect_prod_eq_mul
                  (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                  (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
                  (fun _ => (1 : ℝ))
                  (fun s => if sampleMiss (blueObs D.val.1 D.val.2.1) rm s = u0 then (1 : ℝ) else 0)
                simp only [one_mul, FinProb.expect_const] at hprod
                have h2 : (fun us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm) =>
                    if sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2 = u0 then wordProbAlpha alphaTilt w_rest else 0) =
                    (fun us => wordProbAlpha alphaTilt w_rest *
                      (if sampleMiss (blueObs D.val.1 D.val.2.1) rm us.2 = u0 then (1 : ℝ) else 0)) := by
                  funext us; split_ifs <;> ring
                rw [h2, FinProb.expect_const_mul, hprod, mul_comm]
                congr 1
                rw [← hq]
                congr 1; funext s; split_ifs <;> rfl
              exact hmiss_p
          simp_rw [hinner_us]
          rw [show (fun Y' => ((if HitU Y' then (1 : ℝ) else 0) +
              (if ¬ HitPred Y' then qMiss D.val.1 D.val.2.1 rm u0 else 0)) * wordProbAlpha alphaTilt w_rest) =
              (fun Y' => wordProbAlpha alphaTilt w_rest *
                ((if HitU Y' then (1 : ℝ) else 0) +
                 (if ¬ HitPred Y' then qMiss D.val.1 D.val.2.1 rm u0 else 0))) by funext Y'; ring]
          rw [FinProb.expect_const_mul, FinProb.expect_add, mul_comm]
          congr 1
          have h1 : mean P_rm (fun Y' => if HitU Y' then (1 : ℝ) else 0) = qMerge D.val.1 D.val.2.1 rm u0 := by
            trans (mass P_rm HitU)
            · rw [FinProb.prob_eq_expect_indicator]; congr 1; funext Y'; split_ifs <;> rfl
            · rfl
          have h2 : mean P_rm (fun Y' => if ¬ HitPred Y' then qMiss D.val.1 D.val.2.1 rm u0 else 0) =
              (1 - totalMergeProb D.val.1 D.val.2.1 dm rm) * qMiss D.val.1 D.val.2.1 rm u0 := by
            have h3 : (fun Y' => if ¬ HitPred Y' then qMiss D.val.1 D.val.2.1 rm u0 else 0) =
                (fun Y' => qMiss D.val.1 D.val.2.1 rm u0 * (if ¬ HitPred Y' then (1 : ℝ) else 0)) := by
              funext Y'; split_ifs <;> ring
            have h4 : mean P_rm (fun Y' => if ¬ HitPred Y' then (1 : ℝ) else 0) = mass P_rm (fun Y' => ¬ HitPred Y') := by
              rw [FinProb.prob_eq_expect_indicator]; congr 1; funext Y'; split_ifs <;> rfl
            rw [h3, FinProb.expect_const_mul, h4, FinProb.prob_not, mul_comm]
            congr 2
            unfold totalMergeProb
            have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin dm → Bool))
                (fun u => Finset.univ.filter (fun Y' : Fin rm → Fin n =>
                  mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
                  ∃ i j : Fin rm, i < j ∧
                    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u)))) := by
              intro u₁ _ u₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro Y' h1' h2'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
              rcases h1'.2 with ⟨i1, j1, hij1, he1⟩
              rcases h2'.2 with ⟨i2, j2, hij2, he2⟩
              have hmem1 : (i1, j1) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he1 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij1, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij1, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hmem2 : (i2, j2) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he2 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij2, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij2, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hcard_le1' : (Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.val.1 D.val.2.1 dm)))).card ≤ 1 := by
                have h1 := h1'.1
                unfold mergePairCount at h1
                exact le_of_eq (by convert h1)
              have heq_p := Finset.card_le_one.mp hcard_le1' (i1, j1) hmem1 (i2, j2) hmem2
              have hi : i1 = i2 := congrArg Prod.fst heq_p
              have hj : j1 = j2 := congrArg Prod.snd heq_p
              subst hi; subst hj
              apply hne
              rcases he1 with ⟨hlt1, hm1⟩ | ⟨hlt1, hm1⟩ <;> rcases he2 with ⟨hlt2, hm2⟩ | ⟨hlt2, hm2⟩
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
            have hbiU : Finset.univ.filter HitPred =
                (Finset.univ : Finset (Fin dm → Bool)).biUnion (fun u : Fin dm → Bool =>
                  Finset.univ.filter (fun Y' : Fin rm → Fin n =>
                    mergePairCount D.val.1 D.val.2.1 dm Y' = 1 ∧
                    ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.val.1 D.val.2.1 u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.val.1 D.val.2.1 u)))) := by
              ext Y'; simp [HitPred]
            unfold mass qMerge
            trans (∑ Y' ∈ Finset.univ.filter HitPred, P_rm.val Y')
            · apply Finset.sum_congr _ (fun _ _ => rfl); ext Y'; simp
            rw [hbiU, Finset.sum_biUnion (fun a _ b _ h => hdisj (Set.mem_univ a) (Set.mem_univ b) h)]
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext Y'; simp
          rw [h1, h2]
          unfold qMiss
          have hM_lt : totalMergeProb D.val.1 D.val.2.1 dm rm < 1 :=
            lt_of_le_of_lt (lemma6_1_merge_rate D.property.2.1 hdm1 hdm2 hrm4 hbeta).2.1 M_ub_lt_one
          have h1mM_ne : 1 - totalMergeProb D.val.1 D.val.2.1 dm rm ≠ 0 := by linarith only [hM_lt]
          field_simp [h1mM_ne]; ring
        exact hstep_prob
      ·
        let P_us := independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
          (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩)
        have hstep_ng : ∀ us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
            mean P_Y (fun Y_rem => mean P_sr (fun sr =>
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
            if us.1 = u0 then wordProbAlpha alphaTilt w_rest else 0 := by
          intro us
          have hres1_ng : ∀ Y_rem,
              let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
              let res1 := localOneStep D A (c0, us) S U
              res1.2.2.1 = us.1 ∧
              (res1.1, res1.2.1) = detRun A D.val.2.1 S U (c0 :: List.ofFn us.1) := by
            intro Y_rem
            set A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
            have hngA : ¬ (goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧ sEpoch n δ₀ em < (S.card : ℝ) ∧
                rm ≤ F.card ∧ c0 = true) := fun h => hgood_cond h.2
            refine ⟨?_, (localOneStep_winners_spec D A (c0, us) S U hUold).1 |> fun h => ?_⟩
            · unfold localOneStep; dsimp only; rw [dif_neg hngA]
            · unfold localOneStep at h ⊢; dsimp only at h ⊢; rw [dif_neg hngA] at h ⊢; exact h
          by_cases hu : us.1 = u0
          · rw [if_pos hu]
            have hrew : ∀ Y_rem, mean P_sr (fun sr =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) =
                mean P_sr (fun sr =>
                  let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
                  let r := detRun A D.val.2.1 S U (c0 :: List.ofFn u0)
                  if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0) := by
              intro Y_rem
              obtain ⟨hu1, hd1⟩ := hres1_ng Y_rem
              have hS1' : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (c0, us) S U).1 =
                  (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) D.val.2.1 S U (c0 :: List.ofFn us.1)).1 :=
                congrArg Prod.fst hd1
              have hU1' : (localOneStep D (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) (c0, us) S U).2.1 =
                  (detRun (patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)) D.val.2.1 S U (c0 :: List.ofFn us.1)).2 :=
                congrArg Prod.snd hd1
              dsimp only
              rw [hu1, hu, hS1', hU1']
              simp [hu]
            simp_rw [hrew]
            apply detRun_expect_const D (wordProbAlpha alphaTilt w_rest)
              (fun S' U' Y' => mean P_sr (fun sr =>
                if (stepsRun D (patchDFA D.val.1 (freshDomain D) Y') rem sr S' U').2.2.1 = w_rest then (1 : ℝ) else 0))
            · intro S' U' Y_bg' hU'
              have hih := ih S' U' Y_bg' w_rest hU' hw_rest_len
              dsimp only at hih
              rw [FinProb.prob_eq_expect_indicator] at hih
              unfold mean at hih ⊢
              rw [Fintype.sum_prod_type] at hih
              simp_rw [Finset.mul_sum]
              simpa [independent, mul_assoc] using hih
            · exact hUold
          · rw [if_neg hu]
            have hzero : ∀ Y_rem, mean P_sr (fun sr =>
                let A := patchDFA D.val.1 (freshDomain D) (overrideY U Y_bg Y_rem)
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) = 0 := by
              intro Y_rem
              obtain ⟨hu1, _⟩ := hres1_ng Y_rem
              simp [hu1, hu, mean]
            simp_rw [hzero]; simp [mean]
        simp_rw [hstep_ng]
        unfold mean
        rw [Fintype.sum_prod_type]
        simp_rw [independent]
        trans (∑ s : Fin (missSamplerDenom n dm rm),
          (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).val u0 *
          (@unif (Fin (missSamplerDenom n dm rm)) _ ⟨⟨0, missSamplerDenom_pos n dm rm⟩⟩).val s *
          wordProbAlpha alphaTilt w_rest)
        · rw [Finset.sum_eq_single u0]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ u0) h
        · rw [← wordProbAlpha_eq_wordDist_weight u0]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
end SzykulaAvgReset

/- 将局部输出写成单词与获胜状态集，另行抽取获胜状态的目标以比较两种分布。 -/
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
lemma localOutputs :
    let rec localWordAndWinners {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
        (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) : List Bool × Finset (Fin n) :=
      let A := patchDFA D.val.1 (freshDomain D) Y
      let w_pad := List.ofFn mb.1
      let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
      let r_steps := stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2
      (w_pad ++ r_steps.2.2.1, r_steps.2.2.2)
    let rec localWord {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
        (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) : List Bool :=
      (localWordAndWinners D Y mb).1
    let rec localWinners {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
        (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) : Finset (Fin n) :=
      (localWordAndWinners D Y mb).2
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun Y => ∀ mb, (localWord D Y mb).length = batchLen n δ₀ (m.1+1)
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace localOutputs
end localOutputs
open localOutputs
lemma localWord_length {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
    (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :
    (localWord D Y mb).length = batchLen n δ₀ (m.1 + 1) := by
  unfold localWord localWordAndWinners batchLen
  dsimp only
  have hsub : D.val.2.2.2 ⊆ (detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn mb.1)).2 :=
    detRun_U_subset (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn mb.1)
  have hspec := stepsRun_spec D (patchDFA D.val.1 (freshDomain D) Y) (B_macro n) mb.2
    (detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn mb.1)).1
    (detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 (List.ofFn mb.1)).2 hsub
  simp [List.length_append, List.length_ofFn, hspec.1]
lemma outputWords :
    let rec localWordFn {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
        (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :
        Fin (batchLen n δ₀ (m.1 + 1)) → Bool :=
      fun i => (localWord D Y mb)[i.1]'(by rw [localWord_length]; exact i.isLt)
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun Y => ∀ mb, List.ofFn (localWordFn D Y mb) = localWord D Y mb
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace outputWords
end outputWords
open outputWords
lemma list_ofFn_localWordFn {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
    (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :
    List.ofFn (localWordFn D Y mb) = localWord D Y mb := by
  apply List.ext_getElem
  · simp [localWord_length]
  · intro i h1 h2; simp [localWordFn]
private lemma localRun_pad_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
    (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :
    ∀ τ ≤ L_macro n,
      ((localRun D Y mb τ).1, (localRun D Y mb τ).2.1) =
        detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 ((List.ofFn mb.1).take τ) := by
  intro τ hτ
  induction τ with
  | zero => simp [localRun, detRun]
  | succ τ ih =>
      have hτ_lt : τ < L_macro n := Nat.lt_of_succ_le hτ
      have hprev := ih (Nat.le_of_succ_le hτ)
      have htake : (List.ofFn mb.1).take (τ + 1) = (List.ofFn mb.1).take τ ++ [mb.1 ⟨τ, hτ_lt⟩] := by
        have hlt : τ < (List.ofFn mb.1).length := by simpa [List.length_ofFn] using hτ_lt
        rw [List.take_succ_eq_append_getElem hlt]
        simp
      rw [htake, detRun_append, ← hprev]
      change ((localStep δ₀ m (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 mb τ (localRun D Y mb τ)).1,
        (localStep δ₀ m (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 mb τ (localRun D Y mb τ)).2.1) = _
      unfold localStep
      simp [hτ_lt, detRun]
private lemma localRun_step_inner_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
    (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) (k : Fin (B_macro n)) :
    let A := patchDFA D.val.1 (freshDomain D) Y
    let dm := dEpoch n δ₀ (m.1 + 1)
    let t0 := L_macro n + k.1 * (1 + dm)
    let st0 := localRun D Y mb t0
    let res := localOneStep D A (mb.2 k) st0.1 st0.2.1
    ∀ r ≤ 1 + dm,
      ((localRun D Y mb (t0 + r)).1, (localRun D Y mb (t0 + r)).2.1) =
        detRun A D.val.2.1 st0.1 st0.2.1 (((mb.2 k).1 :: List.ofFn res.2.2.1).take r) ∧
      (1 ≤ r → (localRun D Y mb (t0 + r)).2.2 = (List.ofFn res.2.2.1).drop (r - 1)) := by
  classical
  intro A dm t0 st0 res r hr
  induction r with
  | zero =>
      exact ⟨by simp [detRun, st0], fun h => by omega⟩
  | succ r ih =>
      obtain ⟨ihSU, ihCur⟩ := ih (Nat.le_of_succ_le hr)
      cases r with
      | zero =>
          have hnotpad : ¬ (t0 < L_macro n) := by omega
          have hoff : t0 - L_macro n = k.1 * (1 + dm) := by omega
          have hmod0 : (t0 - L_macro n) % (1 + dm) = 0 := by rw [hoff]; exact Nat.mul_mod_left _ _
          have hdiv : (t0 - L_macro n) / (1 + dm) = k.1 := by
            rw [hoff, Nat.mul_div_cancel _ (by omega : 0 < 1 + dm)]
          have hk_lt : (t0 - L_macro n) / (1 + dm) < B_macro n := by rw [hdiv]; exact k.isLt
          have hfin : (⟨(t0 - L_macro n) / (1 + dm), hk_lt⟩ : Fin (B_macro n)) = k := Fin.ext hdiv
          have hstep : localRun D Y mb (t0 + 1) =
              ⟨st0.1.image (A (mb.2 k).1), if (mb.2 k).1 then st0.2.1 ∪ st0.1.filter (fun v => D.val.2.1 v = false) else st0.2.1, List.ofFn res.2.2.1⟩ := by
            change localStep δ₀ m A D.val.2.1 mb t0 st0 = _
            unfold localStep
            dsimp only
            rw [dif_neg hnotpad]
            have hmod0' : (t0 - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 := hmod0
            rw [if_pos hmod0']
            have hk_lt' : (t0 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n := hk_lt
            rw [dif_pos hk_lt']
            have hfin_eq : (⟨(t0 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk_lt'⟩ : Fin (B_macro n)) = k := hfin
            have hsub_k : ∀ k' : Fin (B_macro n), k' = k →
                (⟨st0.1.image (A (mb.2 k').1), if (mb.2 k').1 then st0.2.1 ∪ st0.1.filter (fun v => D.val.2.1 v = false) else st0.2.1, List.ofFn (if hgood : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧
                       sEpoch n δ₀ (m.1 + 1) < (st0.1.card : ℝ) ∧
                       rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.val.2.1 st0.1 st0.2.1).card ∧
                       (mb.2 k').1 = true then
                       let F' := firstKFinset (freshRedSet D.val.2.1 st0.1 st0.2.1) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                       let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => A true (F' i)
                       if hhit : mergePairCount A D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                           ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                             ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A D.val.2.1 u) ∨
                              (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A D.val.2.1 u)) then
                         Classical.choose hhit.2
                       else sampleMiss (blueObs A D.val.2.1) (rEpoch n δ₀ (m.1 + 1)) (mb.2 k').2.2
                     else (mb.2 k').2.1)⟩ : (Finset (Fin n) × Finset (Fin n) × List Bool)) =
                ⟨st0.1.image (A (mb.2 k).1), if (mb.2 k).1 then st0.2.1 ∪ st0.1.filter (fun v => D.val.2.1 v = false) else st0.2.1, List.ofFn res.2.2.1⟩ := by
              intro k' hk'
              subst hk'
              have hu_eq : (if hgood : goodBlueEvent n (D_max n δ₀) A D.val.2.1 ∧
                  sEpoch n δ₀ (m.1 + 1) < (st0.1.card : ℝ) ∧
                  rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.val.2.1 st0.1 st0.2.1).card ∧
                  (mb.2 k').1 = true then
                  let F' := firstKFinset (freshRedSet D.val.2.1 st0.1 st0.2.1) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                  let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => A true (F' i)
                  if hhit : mergePairCount A D.val.2.1 (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                      ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                        ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A D.val.2.1 u) ∨
                         (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A D.val.2.1 u)) then
                    Classical.choose hhit.2
                  else sampleMiss (blueObs A D.val.2.1) (rEpoch n δ₀ (m.1 + 1)) (mb.2 k').2.2
                else (mb.2 k').2.1) = res.2.2.1 := by
                dsimp only [res, localOneStep]
                split_ifs <;> rfl
              rw [hu_eq]
            exact hsub_k _ hfin_eq
          rw [hstep]
          exact ⟨by simp [detRun], fun _ => by simp⟩
      | succ r' =>
          have hcur_eq : (localRun D Y mb (t0 + (r' + 1))).2.2 = (List.ofFn res.2.2.1).drop r' :=
            ihCur (Nat.succ_le_succ (Nat.zero_le r'))
          have hr'_lt : r' < dm := by omega
          have hnotpad : ¬ (t0 + (r' + 1) < L_macro n) := by omega
          have hoff : t0 + (r' + 1) - L_macro n = k.1 * (1 + dm) + (r' + 1) := by omega
          have hmod_ne : (t0 + (r' + 1) - L_macro n) % (1 + dm) ≠ 0 := by
            rw [hoff, mul_comm k.1 (1 + dm), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hstep : localRun D Y mb (t0 + (r' + 2)) =
              let st := localRun D Y mb (t0 + (r' + 1))
              let c := st.2.2.headD false
              ⟨st.1.image (A c), if c then st.2.1 ∪ st.1.filter (fun v => D.val.2.1 v = false) else st.2.1, st.2.2.tail⟩ := by
            change localStep δ₀ m A D.val.2.1 mb (t0 + (r' + 1)) (localRun D Y mb (t0 + (r' + 1))) = _
            unfold localStep
            dsimp only
            rw [dif_neg hnotpad]
            have hmod_ne' : (t0 + (r' + 1) - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) ≠ 0 := hmod_ne
            rw [if_neg hmod_ne']
          have hhead : ((List.ofFn res.2.2.1).drop r').headD false = res.2.2.1 ⟨r', hr'_lt⟩ := by
            have hlt : r' < (List.ofFn res.2.2.1).length := by simpa [List.length_ofFn] using hr'_lt
            rw [list_drop_headD false _ r' hlt]; simp
          have htake : ((mb.2 k).1 :: List.ofFn res.2.2.1).take (r' + 2) =
              ((mb.2 k).1 :: List.ofFn res.2.2.1).take (r' + 1) ++ [res.2.2.1 ⟨r', hr'_lt⟩] := by
            have hlt : r' + 1 < ((mb.2 k).1 :: List.ofFn res.2.2.1).length := by
              simp [List.length_ofFn]; omega
            rw [List.take_succ_eq_append_getElem hlt]; simp
          rw [hstep]
          dsimp only
          rw [hcur_eq, hhead]
          refine ⟨?_, fun _ => by rw [List.tail_drop]; rfl⟩
          rw [htake, detRun_append, ← ihSU]
          simp [detRun]
private lemma stepsRun_split_prefix {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : (Bool → Fin n → Fin n)) :
    ∀ (rem k : ℕ) (hk : k ≤ rem) (steps : Fin rem → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))))
      (S U : Finset (Fin n)),
      let r1 := stepsRun D A k (fun i => steps ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) S U
      let r2 := stepsRun D A (rem - k) (fun i => steps ⟨k + i.1, by omega⟩) r1.1 r1.2.1
      stepsRun D A rem steps S U = (r2.1, r2.2.1, r1.2.2.1 ++ r2.2.2.1, r1.2.2.2 ∪ r2.2.2.2) := by
  intro rem
  induction rem with
  | zero =>
      intro k hk steps S U
      have hk0 : k = 0 := by omega
      subst hk0
      simp [stepsRun]
  | succ rem ih =>
      intro k hk steps S U
      cases k with
      | zero =>
          dsimp only [stepsRun]
          have heq : (fun i : Fin (rem + 1) => steps ⟨0 + i.1, by omega⟩) = steps := by
            funext i; exact congrArg steps (Fin.ext (Nat.zero_add i.1))
          simp only [List.nil_append, Finset.empty_union, Nat.sub_zero, heq]
          rfl
      | succ k' =>
          have hk' : k' ≤ rem := by omega
          have hih := ih k' hk' (fun i => steps i.succ)
            (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1
          dsimp only [stepsRun] at hih ⊢
          have h1eq : (fun i : Fin k' => steps ⟨i.succ.1, Nat.lt_of_lt_of_le i.succ.isLt hk⟩) =
              (fun i : Fin k' => (fun j : Fin rem => steps j.succ) ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk'⟩) := by
            funext i; rfl
          have h2eq : (fun i : Fin (rem - k') => steps ⟨k' + 1 + i.1, by have := i.isLt; omega⟩) =
              (fun i : Fin (rem - k') => (fun j : Fin rem => steps j.succ) ⟨k' + i.1, by have := i.isLt; omega⟩) := by
            funext i; exact congrArg steps (Fin.ext (by dsimp only [Fin.succ]; omega))
          have hsub : rem + 1 - (k' + 1) = rem - k' := Nat.succ_sub_succ_eq_sub rem k'
          have hr2_eq : ∀ S' U',
              stepsRun D A (rem + 1 - (k' + 1)) (fun i => steps ⟨k' + 1 + i.1, by have := i.isLt; omega⟩) S' U' =
              stepsRun D A (rem - k') (fun i => (fun j : Fin rem => steps j.succ) ⟨k' + i.1, by have := i.isLt; omega⟩) S' U' := by
            intro S' U'
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
                (f₁ : Fin m₁ → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))) (f₂ : Fin m₂ → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))),
                (∀ i : Fin m₁, f₁ i = f₂ ⟨i.1, hm ▸ i.isLt⟩) →
                stepsRun D A m₁ f₁ S' U' = stepsRun D A m₂ f₂ S' U' := by
              intro m₁ m₂ hm; subst hm; intro f₁ f₂ hf
              have : f₁ = f₂ := funext fun i => hf i
              rw [this]
            exact hcast _ _ hsub _ _ (fun i => congrArg steps (Fin.ext (by dsimp only [Fin.succ]; omega)))
          rw [hih]
          simp only [h1eq]
          rw [hr2_eq]
          simp only [List.append_assoc, Finset.union_assoc]
          rfl
lemma localRun_eq_detRun_localWord {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
    (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :
    ∀ τ ≤ batchLen n δ₀ (m.1 + 1),
      (localRun D Y mb τ).1 =
        (detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 ((localWord D Y mb).take τ)).1 ∧
      (localRun D Y mb τ).2.1 =
        (detRun (patchDFA D.val.1 (freshDomain D) Y) D.val.2.1 D.val.2.2.1 D.val.2.2.2 ((localWord D Y mb).take τ)).2 := by
  set A := patchDFA D.val.1 (freshDomain D) Y
  let dm := dEpoch n δ₀ (m.1 + 1)
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn mb.1 := ⟨_, rfl⟩
  let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
  have hUpad : D.val.2.2.2 ⊆ r_pad.2 := detRun_U_subset A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
  have hpad_len : w_pad.length = Lm := by rw [hw_pad, List.length_ofFn, hLm]
  have hchk : ∀ k (hk : k ≤ B_macro n),
      let rk := stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) r_pad.1 r_pad.2
      ((localRun D Y mb (Lm + k * (1 + dm))).1,
       (localRun D Y mb (Lm + k * (1 + dm))).2.1) = (rk.1, rk.2.1) ∧
      (localWord D Y mb).take (Lm + k * (1 + dm)) = w_pad ++ rk.2.2.1 := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨?_, ?_⟩
        · have h0 := localRun_pad_eq D Y mb Lm (le_of_eq hLm)
          have htake0 : w_pad.take Lm = w_pad := List.take_of_length_le (le_of_eq hpad_len)
          rw [← hw_pad, htake0] at h0
          rw [Nat.zero_mul, Nat.add_zero]
          have hpair : ∀ (x : Finset (Fin n) × Finset (Fin n)), x = (x.1, x.2) := fun _ => rfl
          exact h0.trans (hpair r_pad)
        · unfold localWord localWordAndWinners
          dsimp only
          rw [← hw_pad, Nat.zero_mul, Nat.add_zero, List.take_left' hpad_len]
          simp [stepsRun]
    | succ k ih =>
        obtain ⟨ihSU, ihW⟩ := ih (Nat.le_of_succ_le hk)
        have hk_lt : k < B_macro n := Nat.lt_of_succ_le hk
        set kFin : Fin (B_macro n) := ⟨k, hk_lt⟩
        set rk := stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) r_pad.1 r_pad.2
        set rk1 := stepsRun D A (k + 1) (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) r_pad.1 r_pad.2
        have hsplit1 := stepsRun_split_prefix D A (k + 1) k (Nat.le_succ k)
          (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) r_pad.1 r_pad.2
        have hstep1_eq : stepsRun D A (k + 1 - k) (fun i => mb.2 ⟨k + i.1, by omega⟩) rk.1 rk.2.1 =
            let res := localOneStep D A (mb.2 kFin) rk.1 rk.2.1
            (res.1, res.2.1, (mb.2 kFin).1 :: List.ofFn res.2.2.1, res.2.2.2) := by
          have h1 : k + 1 - k = 1 := by omega
          have hcast : ∀ (m₁ : ℕ) (hm : m₁ = 1) (f : Fin m₁ → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))),
              f ⟨0, by omega⟩ = mb.2 kFin →
              stepsRun D A m₁ f rk.1 rk.2.1 =
              let res := localOneStep D A (mb.2 kFin) rk.1 rk.2.1
              (res.1, res.2.1, (mb.2 kFin).1 :: List.ofFn res.2.2.1, res.2.2.2) := by
            intro m₁ hm; subst hm; intro f hf
            have hf0 : f 0 = mb.2 kFin := hf
            simp [stepsRun, hf0]
          exact hcast _ h1 _ (congrArg mb.2 (Fin.ext (by simp [kFin])))
        have hrk1_eq : rk1 =
            let res := localOneStep D A (mb.2 kFin) rk.1 rk.2.1
            (res.1, res.2.1, rk.2.2.1 ++ ((mb.2 kFin).1 :: List.ofFn res.2.2.1), rk.2.2.2 ∪ res.2.2.2) := by
          dsimp only at hsplit1
          change rk1 = _
          rw [show rk1 = _ from hsplit1]
          simp only [rk, hstep1_eq]
        have hinner := (localRun_step_inner_eq D Y mb kFin (1 + dm) le_rfl).1
        simp only [← hLm] at hinner
        have ht_eq : Lm + (k + 1) * (1 + dm) = Lm + k * (1 + dm) + (1 + dm) := by ring
        have hS_eq : (localRun D Y mb (Lm + k * (1 + dm))).1 = rk.1 := congrArg Prod.fst ihSU
        have hU_eq : (localRun D Y mb (Lm + k * (1 + dm))).2.1 = rk.2.1 := congrArg Prod.snd ihSU
        have hlen_rk : rk.2.2.1.length = k * (1 + dm) := (stepsRun_spec D A k _ r_pad.1 r_pad.2 hUpad).1
        have hlen_rk1 : rk1.2.2.1.length = (k + 1) * (1 + dm) := (stepsRun_spec D A (k + 1) _ r_pad.1 r_pad.2 hUpad).1
        have hsplitB := stepsRun_split_prefix D A (B_macro n) (k + 1) hk mb.2 r_pad.1 r_pad.2
        have hW_full : localWord D Y mb =
            (w_pad ++ rk1.2.2.1) ++
              (stepsRun D A (B_macro n - (k + 1)) (fun i => mb.2 ⟨k + 1 + i.1, by omega⟩) rk1.1 rk1.2.1).2.2.1 := by
          unfold localWord localWordAndWinners
          dsimp only
          rw [← hw_pad]
          change w_pad ++ (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.2.1 = _
          rw [hsplitB]
          simp [rk1, List.append_assoc]
        refine ⟨?_, ?_⟩
        · rw [ht_eq, hinner]
          have htake_all : ((mb.2 kFin).1 :: List.ofFn
              (localOneStep D A (mb.2 kFin) (localRun D Y mb (Lm + k * (1 + dm))).1
                (localRun D Y mb (Lm + k * (1 + dm))).2.1).2.2.1).take (1 + dm) =
              (mb.2 kFin).1 :: List.ofFn
              (localOneStep D A (mb.2 kFin) (localRun D Y mb (Lm + k * (1 + dm))).1
                (localRun D Y mb (Lm + k * (1 + dm))).2.1).2.2.1 := by
            apply List.take_of_length_le; simp [dm]
          rw [htake_all, hS_eq, hU_eq]
          have hU_rk : D.val.2.2.2 ⊆ rk.2.1 := by
            have hdet := (stepsRun_spec D A k
              (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)
              r_pad.1 r_pad.2 hUpad).2.1
            have h2 : rk.2.1 = (detRun A D.val.2.1 r_pad.1 r_pad.2 rk.2.2.1).2 := congrArg Prod.snd hdet
            rw [h2]; exact Finset.Subset.trans hUpad (detRun_U_subset A D.val.2.1 r_pad.1 r_pad.2 rk.2.2.1)
          have hspec1 := (localOneStep_winners_spec D A (mb.2 kFin) rk.1 rk.2.1 hU_rk).1
          rw [← hspec1, hrk1_eq]
        · rw [hW_full, List.take_left']
          simp [hpad_len, hlen_rk1]
  intro τ hτ
  by_cases hpad : τ ≤ Lm
  · have h1 := localRun_pad_eq D Y mb τ (hLm ▸ hpad)
    rw [← hw_pad] at h1
    have htake : (localWord D Y mb).take τ = w_pad.take τ := by
      unfold localWord localWordAndWinners
      dsimp only
      rw [← hw_pad, List.take_append_of_le_length (by omega)]
    rw [htake]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · have hτ_gt : Lm < τ := Nat.lt_of_not_ge hpad
    by_cases hτ_end : τ = batchLen n δ₀ (m.1 + 1)
    · subst hτ_end
      have hB := hchk (B_macro n) le_rfl
      have hspecB := stepsRun_spec D A (B_macro n) mb.2 r_pad.1 r_pad.2 hUpad
      have htake_all : (localWord D Y mb).take (batchLen n δ₀ (m.1 + 1)) = localWord D Y mb :=
        List.take_of_length_le (le_of_eq (localWord_length D Y mb))
      rw [htake_all]
      have hdet : detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (localWord D Y mb) =
          ((stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).1,
           (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.1) := by
        unfold localWord localWordAndWinners
        dsimp only
        rw [← hw_pad, detRun_append]
        exact hspecB.2.1.symm
      rw [hdet]
      have hmb_eq : batchLen n δ₀ (m.1 + 1) = Lm + B_macro n * (1 + dm) := by
        rw [hLm]; rfl
      rw [hmb_eq]
      exact ⟨congrArg Prod.fst hB.1, congrArg Prod.snd hB.1⟩
    · have hτ_lt : τ < batchLen n δ₀ (m.1 + 1) := Nat.lt_of_le_of_ne hτ hτ_end
      set off := τ - Lm
      set k := off / (1 + dm)
      set r := off % (1 + dm)
      have hk_lt : k < B_macro n := by
        have hoff_lt : off < B_macro n * (1 + dm) := by
          have : τ < Lm + B_macro n * (1 + dm) := by rw [hLm]; exact hτ_lt
          omega
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff_lt)
      have hr_le : r ≤ 1 + dm := le_of_lt (Nat.mod_lt off (by omega : 0 < 1 + dm))
      have hτ_eq : τ = Lm + k * (1 + dm) + r := by
        have hdm_eq := Nat.div_add_mod off (1 + dm)
        have hcomm : (1 + dm) * k = k * (1 + dm) := Nat.mul_comm _ _
        change (1 + dm) * k + r = off at hdm_eq
        rw [hcomm] at hdm_eq
        omega
      set kFin : Fin (B_macro n) := ⟨k, hk_lt⟩
      obtain ⟨hSU_k, hW_k⟩ := hchk k (le_of_lt hk_lt)
      set rk := stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (le_of_lt hk_lt)⟩) r_pad.1 r_pad.2
      have hdet_k : (rk.1, rk.2.1) = detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 (w_pad ++ rk.2.2.1) := by
        rw [detRun_append]
        exact (stepsRun_spec D A k _ r_pad.1 r_pad.2 hUpad).2.1
      have hinner := (localRun_step_inner_eq D Y mb kFin r hr_le).1
      simp only [← hLm] at hinner
      have hsplitB := stepsRun_split_prefix D A (B_macro n) k (le_of_lt hk_lt) mb.2 r_pad.1 r_pad.2
      have htail_step :
          (stepsRun D A (B_macro n - k) (fun i => mb.2 ⟨k + i.1, by omega⟩) rk.1 rk.2.1).2.2.1 =
          ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1) ++
            (stepsRun D A (B_macro n - k - 1) (fun i => mb.2 ⟨k + 1 + i.1, by omega⟩)
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).1
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.1).2.2.1 := by
        have hrem_eq : B_macro n - k = (B_macro n - k - 1) + 1 := by omega
        have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂ + 1)
            (f₁ : Fin m₁ → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))) (f₂ : Fin m₂ → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))),
            f₁ ⟨0, by omega⟩ = mb.2 kFin →
            (∀ i : Fin m₂, f₁ ⟨i.1 + 1, by omega⟩ = f₂ i) →
            (stepsRun D A m₁ f₁ rk.1 rk.2.1).2.2.1 =
            ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1) ++
              (stepsRun D A m₂ f₂ (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).1
                (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.1).2.2.1 := by
          intro m₁ m₂ hm; subst hm; intro f₁ f₂ h0 hs
          have hf0 : f₁ 0 = mb.2 kFin := h0
          have hfs : (fun i : Fin m₂ => f₁ i.succ) = f₂ := funext fun i => hs i
          dsimp only [stepsRun]
          rw [hf0, hfs]
        exact hcast _ _ hrem_eq _ _ (congrArg mb.2 (Fin.ext (by simp [kFin])))
          (fun i => congrArg mb.2 (Fin.ext (by dsimp only; omega)))
      have hW_split : localWord D Y mb =
          (w_pad ++ rk.2.2.1) ++
          (((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1) ++
            (stepsRun D A (B_macro n - k - 1) (fun i => mb.2 ⟨k + 1 + i.1, by omega⟩)
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).1
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.1).2.2.1) := by
        unfold localWord localWordAndWinners
        dsimp only
        rw [← hw_pad]
        change w_pad ++ (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.2.1 = _
        rw [hsplitB]
        simp only [List.append_assoc, rk]
        exact congrArg (fun l => w_pad ++ (rk.2.2.1 ++ l)) htail_step
      have hlen_pre : (w_pad ++ rk.2.2.1).length = Lm + k * (1 + dm) := by
        rw [List.length_append, hpad_len, (stepsRun_spec D A k _ r_pad.1 r_pad.2 hUpad).1]
      have hlen_one : ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1).length = 1 + dm := by
        rw [List.length_cons, List.length_ofFn]; omega
      have htake_τ : (localWord D Y mb).take τ =
          (w_pad ++ rk.2.2.1) ++
            ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1).take r := by
        have htake_gen : ∀ (a b c : List Bool) (t r' : ℕ),
            t = a.length + r' → r' ≤ b.length →
            (a ++ (b ++ c)).take t = a ++ b.take r' := by
          intro a b c t r' ht hr'
          rw [ht, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.take_append_of_le_length hr']
        rw [hW_split]
        exact htake_gen _ _ _ τ r (by omega) (by omega)
      have hS_k : (localRun D Y mb (Lm + k * (1 + dm))).1 = rk.1 := congrArg Prod.fst hSU_k
      have hU_k : (localRun D Y mb (Lm + k * (1 + dm))).2.1 = rk.2.1 := congrArg Prod.snd hSU_k
      have hfinal : ((localRun D Y mb τ).1, (localRun D Y mb τ).2.1) =
          detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 ((localWord D Y mb).take τ) := by
        rw [htake_τ, detRun_append, ← hdet_k, hτ_eq, hinner, hS_k, hU_k]
      exact ⟨congrArg Prod.fst hfinal, congrArg Prod.snd hfinal⟩
lemma localWinners_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
    (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) :
    (localWinners D Y mb).card ≤ 2 * B_macro n ∧
    ∀ v ∈ localWinners D Y mb,
      v ∈ (freshDomain D) ∧
      v ∉ (localRun D Y mb (L_macro n)).2.1 ∧
      v ∈ (localRun D Y mb (batchLen n δ₀ (m.1 + 1))).2.1 := by
  set A := patchDFA D.val.1 (freshDomain D) Y
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn mb.1 := ⟨_, rfl⟩
  let r_pad := detRun A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
  have hUpad : D.val.2.2.2 ⊆ r_pad.2 := detRun_U_subset A D.val.2.1 D.val.2.2.1 D.val.2.2.2 w_pad
  have hspec := stepsRun_spec D A (B_macro n) mb.2 r_pad.1 r_pad.2 hUpad
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  have hpad_U : (localRun D Y mb Lm).2.1 = r_pad.2 := by
    have h0 := localRun_pad_eq D Y mb Lm (le_of_eq hLm)
    have hlen : w_pad.length = Lm := by rw [hw_pad, List.length_ofFn, hLm]
    have h2 : w_pad.take Lm = w_pad := List.take_of_length_le (le_of_eq hlen)
    rw [← hw_pad, h2] at h0
    exact congrArg Prod.snd h0
  rw [hLm] at hpad_U
  have hend_U : (localRun D Y mb (batchLen n δ₀ (m.1 + 1))).2.1 =
      (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.1 := by
    have h1 := (localRun_eq_detRun_localWord D Y mb (batchLen n δ₀ (m.1 + 1)) le_rfl).2
    have htake : (localWord D Y mb).take (batchLen n δ₀ (m.1 + 1)) = localWord D Y mb :=
      List.take_of_length_le (le_of_eq (localWord_length D Y mb))
    rw [h1, htake]
    unfold localWord localWordAndWinners
    dsimp only
    rw [← hw_pad, detRun_append]
    exact (congrArg Prod.snd hspec.2.1).symm
  have hwin_eq : localWinners D Y mb = (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.2.2 := by
    unfold localWinners localWordAndWinners
    dsimp only
    rw [← hw_pad]
  rw [hwin_eq]
  refine ⟨hspec.2.2.1, fun v hv => ?_⟩
  obtain ⟨hR, hnotU, hUend⟩ := hspec.2.2.2 v hv
  exact ⟨hR, by rwa [hpad_U], by rwa [hend_U]⟩
lemma coupledLaws :
    let rec tildeY {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y Y_res : (freshDomain D) → Fin n)
        (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) : (freshDomain D) → Fin n :=
      open Classical in
      fun v => if v.1 ∈ localWinners D Y mb then Y_res v else Y v
    let rec localExtProb {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) :
        FinProb ((((freshDomain D) → Fin n) × ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) × ((freshDomain D) → Fin n)) :=
      independent (localProb D) (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
    let rec localIndProb {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) :
        FinProb ((Fin (batchLen n δ₀ (m.1 + 1)) → Bool) × ((freshDomain D) → Fin n)) :=
      independent (bits alphaTilt alphaTilt_nonneg alphaTilt_le_one (batchLen n δ₀ (m.1 + 1)))
        (productLaw (fun _ : (freshDomain D) => unif (Ω := Fin n)))
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun p => 0 ≤ (localExtProb D).val p
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace coupledLaws
end coupledLaws
open coupledLaws
lemma birthSets :
    let rec detStateAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
      (detRun A χ S₀ U₀ (w.take τ)).1
    let rec detRevAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
      (detRun A χ S₀ U₀ (w.take τ)).2
    let rec freshAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) : Finset (Fin n) :=
      freshRedSet χ (detStateAt A χ S₀ U₀ w t) (detRevAt A χ S₀ U₀ w t)
    let rec firstFreshAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) : Finset (Fin n) :=
      open Classical in
      (freshAt A χ S₀ U₀ w t).filter (fun v =>
        ∃ x₀ ∈ S₀, applyWord A (w.take t) x₀ = v ∧
          ∀ s < t, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s)
    let rec survivesInBlue {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool) (w : List Bool) (x : Fin n) : Prop :=
      survivesInBU A χ ∅ w x
    let rec freshBirthBlue {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
      open Classical in
      (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
        ∃ t < τ, w[t]? = some true ∧
          ∃ v ∈ freshAt A χ S₀ U₀ w t,
            let w_suf := (w.drop (t + 1)).take (τ - (t + 1))
            survivesInBlue A χ w_suf (A true v) ∧ applyWord A w_suf (A true v) = z)
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun w => ∀ t, firstFreshAt D.val.1 D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t ⊆ freshAt D.val.1 D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace birthSets
end birthSets
open birthSets
lemma rareEvents :
    let rec freshBirthUold {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
      open Classical in
      (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
        ∃ t < τ, w[t]? = some true ∧
          ∃ v ∈ freshAt A χ S₀ U₀ w t,
            let w_suf := (w.drop (t + 1)).take (τ - (t + 1))
            survivesInBU A χ U₀ w_suf (A true v) ∧
            ¬ survivesInBlue A χ w_suf (A true v) ∧
            applyWord A w_suf (A true v) = z)
    let rec freshRemAt {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) : Finset (Fin n) :=
      freshAt A χ S₀ U₀ w t \ (firstFreshAt A χ S₀ U₀ w t ∪ freshBirthUold A χ S₀ U₀ w t)
    let rec detRevTime {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (v : Fin n) : ℕ :=
      open Classical in
      if h : ∃ t < w.length, w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t then
        Nat.find h
      else w.length
    let rec isDeltaUHop {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s t : ℕ) (u v : Fin n) : Prop :=
      s < t ∧ t < w.length ∧ w[s]? = some true ∧ w[t]? = some true ∧
      u ∈ detStateAt A χ S₀ U₀ w s ∧ u ∈ detRevAt A χ S₀ U₀ w (s + 1) \ U₀ ∧
      let w_mid := (w.drop (s + 1)).take (t - (s + 1))
      survivesInBU A χ U₀ w_mid (A true u) ∧ applyWord A w_mid (A true u) = v ∧
      v ∈ detRevAt A χ S₀ U₀ w t \ U₀
    let rec isEcho4b {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s t : ℕ) (u v : Fin n) : Prop :=
      let t_a := detRevTime A χ S₀ U₀ w v
      ∃ s'_a < t_a, w[s'_a]? = some true ∧
        u ∈ detStateAt A χ S₀ U₀ w s'_a ∧ u ∈ detRevAt A χ S₀ U₀ w (s'_a + 1) \ U₀ ∧
        let w1 := (w.drop (s'_a + 1)).take (t_a - (s'_a + 1))
        let w2 := (w.drop (s + 1)).take (t - (s + 1))
        survivesInBU A χ U₀ w1 (A true u) ∧ applyWord A w1 (A true u) = v ∧ w1 = w2
    let rec isRareHop {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s t : ℕ) (u v : Fin n) : Prop :=
      isDeltaUHop A χ S₀ U₀ w s t u v ∧ ¬ isEcho4b A χ S₀ U₀ w s t u v
    let rec rareHopEndStates {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
      open Classical in
      (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
        ∃ s t u v, t < τ ∧ isRareHop A χ S₀ U₀ w s t u v ∧
          applyWord A ((w.drop t).take (τ - t)) v = z)
    let rec freshBlueHitDeltaU {n : ℕ} (A : (Bool → Fin n → Fin n)) (χ : Fin n → Bool)
        (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
      open Classical in
      (freshBirthBlue A χ S₀ U₀ w τ).filter (fun v => v ∈ detRevAt A χ S₀ U₀ w τ \ U₀)
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun w => ∀ t, (rareHopEndStates D.val.1 D.val.2.1 D.val.2.2.1 D.val.2.2.2 w t).card ≤ n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace rareEvents
end rareEvents
open rareEvents
lemma checkpointEvents :
    let rec goodTildeBlock {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m)
        (w : Fin (batchLen n δ₀ (m.1 + 1)) → Bool) (Y_tilde : (freshDomain D) → Fin n) : Prop :=
      let L := batchLen n δ₀ (m.1 + 1)
      let sm := sEpoch n δ₀ (m.1 + 1)
      let A_t := patchDFA D.val.1 (freshDomain D) Y_tilde
      let wL := List.ofFn w
      (∀ t < L, ((freshRemAt A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL t).card : ℝ) ≤ (57 / 100 : ℝ) * sm) ∧
      (∀ τ ≤ L, ((rareHopEndStates A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm) ∧
      (∀ τ ≤ L, ((freshBlueHitDeltaU A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm) ∧
      (∀ τ ≤ L,
        (215 / 1000 : ℝ) * ((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).card : ℝ) -
          (5 / 1000 : ℝ) * sm ≤
          (((freshBirthBlue A_t D.val.2.1 D.val.2.2.1 D.val.2.2.2 wL τ).filter (fun v => D.val.2.1 v = false)).card : ℝ))
    let rec isHitStepAt {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
        (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) (t : ℕ) : Prop :=
      let em := m.1 + 1
      let dm := dEpoch n δ₀ em
      if t < L_macro n then False
      else
        let off := t - L_macro n
        let kVal := off / (1 + dm)
        let rVal := off % (1 + dm)
        if hk : kVal < B_macro n then
          rVal ≠ 0 ∧
          let st := localRun D Y mb (L_macro n + kVal * (1 + dm))
          (localOneStep D (patchDFA D.val.1 (freshDomain D) Y) (mb.2 ⟨kVal, hk⟩) st.1 st.2.1).2.2.2.Nonempty
        else False
    let rec localStarvedCount {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
        (D : MacroGoodData n δ₀ m) (Y : (freshDomain D) → Fin n)
        (mb : ((Fin (L_macro n) → Bool) × (Fin (B_macro n) → (Bool × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))))))) : ℕ :=
      open Classical in
      (Finset.univ.filter (fun k : Fin (B_macro n) =>
        let st := localRun D Y mb (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
        sEpoch n δ₀ (m.1 + 1) < (st.1.card : ℝ) ∧
        (freshRedSet D.val.2.1 st.1 st.2.1).card < rEpoch n δ₀ (m.1 + 1))).card
    ∀ (n : ℕ) [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n)) (D : MacroGoodData n δ₀ m),
    let F := fun Y => ∀ mb, goodTildeBlock D (localWordFn D Y mb) Y → localStarvedCount D Y mb ≤ B_macro n
    (∀ x, F x) ↔ ¬ ∃ x, ¬ F x := by
  intro n i δ₀ m D F
  simp only [not_exists, not_not]
namespace checkpointEvents
end checkpointEvents
open checkpointEvents
end SzykulaAvgReset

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
lemma blockEstimates :
    let rec revealBound : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m),
          mean (localProb D) (fun z =>
            (((localRun D z.1 z.2 (batchLen n δ₀ (m.1 + 1))).2.1 \ D.val.2.2.2).card : ℝ)) ≤
            (286 / 1000 : ℝ) * (batchLen n δ₀ (m.1 + 1) : ℝ) * sEpoch n δ₀ (m.1 + 1)
    let rec starvationBound : Prop :=
      ∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
          (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m),
          mean (localProb D) (fun z => (localStarvedCount D z.1 z.2 : ℝ)) ≤
            (58 / 100 : ℝ) * (B_macro n : ℝ)
    ∀ (T : Prop),
    (revealBound ∧ starvationBound → T) →
    revealBound → starvationBound → T := by
  intro T h h0 h1
  exact h ⟨h0, h1⟩
namespace blockEstimates
end blockEstimates
open blockEstimates
end SzykulaAvgReset
namespace OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1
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

def H1 : Prop :=
  telescopingEstimate → revealBound ∧ starvationBound

def H2 : Prop :=
  (revealBound ∧ starvationBound) →
  (cycleEstimate ∧ concentrationEstimate ∧ mixingEstimate ∧ resolventTail ∧ resolventBound ∧ blueEstimate) →
  (∀ {n : ℕ} [NeZero n] {δ₀ : ℝ}
      (hadm : Phase2Admissible n δ₀)
      (V_used : (Fin n → Fin n) → Finset (Fin n))
      (S₀ : (Bool → Fin n → Fin n) → Finset (Fin n))
      (hS₀_local : ∀ A A' : (Bool → Fin n → Fin n),
        A false = A' false →
        (∀ v ∈ V_used (A false), A true v = A' true v) →
        S₀ A = S₀ A')
      (E_init : (Bool → Fin n → Fin n) → Prop)
      (hE_local : ∀ A A' : (Bool → Fin n → Fin n),
        A false = A' false →
        (∀ v ∈ V_used (A false), A true v = A' true v) →
        (E_init A ↔ E_init A'))
      (hE_V : ∀ A, E_init A → ((V_used (A false)).card : ℝ) ≤ (1 / 100 : ℝ) * epsRev * (n : ℝ))
      (hE_S : ∀ A, E_init A → ((S₀ A).card : ℝ) ≤ δ₀ * Real.sqrt n),
      mass (dfaProb n) (fun A =>
        E_init A ∧
        ¬ ∃ w₂ : List Bool,
            (w₂.length : ℝ) ≤
              K_len * δ₀ * Real.log (Real.exp 1 / δ₀) * Real.sqrt n +
                (M_epochs n : ℝ) * (L_max n : ℝ) ∧
            ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n δ₀ (M_epochs n)) ≤
        4 * (n : ℝ) ^ (-(9 : ℝ) / 2))

theorem main : H1 → H2 → OMA.R_sync_random_sqrt_n_R1_H4_R1.H4 := by
  intro hl hg he ht
  exact hg (hl ht) he
end OMA.R_sync_random_sqrt_n_R1_H4_R1_H4_R1
