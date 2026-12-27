import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R2

-- Reduction BatemanHornConjecture.bateman_horn_conjecture.R2.H2.R1 of step BatemanHornConjecture.bateman_horn_conjecture.R2.H2
-- Credit: @ywb10150011

/-
# Continuous-to-Discrete Discretization and Single- vs. Multi-Polynomial Split for Bateman–Horn

This reduction (`BatemanHornConjecture.bateman_horn_conjecture.R2.H2.R1`) eliminates the
continuous Lebesgue `intervalIntegral` from `BatemanHornConjecture.bateman_horn_conjecture.R2.H2`
and reduces it unconditionally to a purely discrete integer Cesàro mean, then splits cleanly
without strengthening between single-polynomial and multi-polynomial families:

1. **Exact continuous-to-discrete transfer (`integral_mean_of_discrete_sum`)**:
   Since `CountSimultaneousPrimes S t` is constant on each unit interval `[m, m + 1)`, splitting
   `∫ t in (1 : ℝ)..x` over `[m, m + 1]` (`1 ≤ m < ⌊x⌋₊`) plus the fractional tail `[⌊x⌋₊, x]`
   sandwiches the continuous integral between the discrete sums with weights `(Real.log m)^k`
   and `(Real.log (m + 1))^k`. Using `log (m + 1) - log m ≤ 1 / m`, the elementary power
   difference bound `(log (m + 1))^k - (log m)^k ≤ k * (log (m + 1))^(k - 1) / m`, the trivial
   bound `CountSimultaneousPrimes S m ≤ m + 1`, and `(log x)^k / x → 0`, both the discretization
   error and the fractional tail are `o(x^2)`. Thus convergence of the discrete integer mean
   `(∑ m ∈ Finset.Ico 1 N, (CountSimultaneousPrimes S m : ℝ) * (Real.log m) ^ S.card) / N^2 → L`
   unconditionally implies convergence of the continuous integral mean to `L`.

2. **Non-strengthening structural split**:
   - `H1`: Single-polynomial regime (`S = {f}`, `BunyakovskyCondition f`, `SchinzelCondition {f}`),
     with simplified linear weight `Real.log m` and denominator `f.natDegree`.
   - `H2`: Multi-polynomial simultaneous prime-tuple regime (`2 ≤ S.card`).
-/

open Polynomial Asymptotics Filter Topology BatemanHornConjecture MeasureTheory Finset
open scoped BigOperators

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1

-- ============================================================================
-- Section 1: Elementary bounds on CountSimultaneousPrimes and log powers
-- ============================================================================

private lemma countSimultaneousPrimes_eq_floor (S : Finset ℤ[X]) (t : ℝ) :
    CountSimultaneousPrimes S t = CountSimultaneousPrimes S (⌊t⌋₊ : ℝ) := by
  unfold CountSimultaneousPrimes
  have hfl : ⌊(⌊t⌋₊ : ℝ)⌋₊ = ⌊t⌋₊ := Nat.floor_natCast ⌊t⌋₊
  rw [hfl]

private lemma countSimultaneousPrimes_eq_of_Ico (S : Finset ℤ[X]) {m : ℕ} {t : ℝ}
    (hm : (m : ℝ) ≤ t) (ht : t < (m : ℝ) + 1) :
    CountSimultaneousPrimes S t = CountSimultaneousPrimes S (m : ℝ) := by
  have h0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) hm
  rw [countSimultaneousPrimes_eq_floor S t]
  have hfl : ⌊t⌋₊ = m := (Nat.floor_eq_iff h0).mpr ⟨hm, ht⟩
  rw [hfl]

private lemma countSimultaneousPrimes_le (S : Finset ℤ[X]) (x : ℝ) :
    (CountSimultaneousPrimes S x : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
  unfold CountSimultaneousPrimes
  have hcard : (Finset.filter (fun n : ℕ => ∀ f ∈ S, (f.eval ↑n).natAbs.Prime)
      (Finset.range (⌊x⌋₊ + 1))).card ≤ (Finset.range (⌊x⌋₊ + 1)).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_range] at hcard
  exact_mod_cast hcard

private lemma log_succ_sub_log_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) := div_pos hm1_pos hm_pos
  have hle := Real.log_le_sub_one_of_pos hpos
  have hsub : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  linarith

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    b ^ k - a ^ k ≤ (k : ℝ) * b ^ (k - 1) * (b - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : 0 ≤ b := le_trans ha hab
    have hsplit : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by ring
    rw [hsplit]
    cases k with
    | zero =>
      simp
    | succ j =>
      have h1 : a * (b ^ (j + 1) - a ^ (j + 1)) ≤ b * ((j + 1 : ℕ) * b ^ j * (b - a)) := by
        have hba : 0 ≤ b ^ (j + 1) - a ^ (j + 1) :=
          sub_nonneg.mpr (pow_le_pow_left₀ ha hab (j + 1))
        calc a * (b ^ (j + 1) - a ^ (j + 1))
            ≤ b * (b ^ (j + 1) - a ^ (j + 1)) := mul_le_mul_of_nonneg_right hab hba
          _ ≤ b * (((j + 1 : ℕ) : ℝ) * b ^ j * (b - a)) :=
              mul_le_mul_of_nonneg_left ih hb
      have hring : (b - a) * b ^ (j + 1) + b * (((j + 1 : ℕ) : ℝ) * b ^ j * (b - a)) =
          ((j + 1 + 1 : ℕ) : ℝ) * b ^ (j + 1) * (b - a) := by
        push_cast
        ring
      simp only [Nat.add_sub_cancel]
      linarith

private lemma log_pow_succ_sub_le (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Real.log ((m : ℝ) + 1)) ^ k - (Real.log (m : ℝ)) ^ k ≤
      (k : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (k - 1) / (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hab : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have h1 := pow_sub_pow_le ha hab k
  have h2 := log_succ_sub_log_le hm
  have hcoeff : 0 ≤ (k : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (k - 1) := by
    have hb : 0 ≤ Real.log ((m : ℝ) + 1) := le_trans ha hab
    positivity
  calc (Real.log ((m : ℝ) + 1)) ^ k - (Real.log (m : ℝ)) ^ k
      ≤ (k : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (k - 1) *
          (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := h1
    _ ≤ (k : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (k - 1) * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hcoeff
    _ = (k : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (k - 1) / (m : ℝ) := by ring

-- ============================================================================
-- Section 2: Asymptotic decay of (log x)^k / x and integral decomposition
-- ============================================================================

private lemma tendsto_log_pow_div_self (k : ℕ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ k / x) atTop (𝓝 0) := by
  have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 by norm_num)
  have hlim := h.tendsto_div_nhds_zero
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg hx.le
  rw [Real.rpow_natCast, Real.rpow_one]

private lemma monotone_integrand (S : Finset ℤ[X]) :
    Monotone (fun t : ℝ => (CountSimultaneousPrimes S t : ℝ) * (Real.log (max 1 t)) ^ S.card) := by
  intro x y hxy
  have hc : CountSimultaneousPrimes S x ≤ CountSimultaneousPrimes S y := by
    unfold CountSimultaneousPrimes
    apply Finset.card_le_card
    intro n hn'
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hn'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.add_le_add_right (Nat.floor_mono hxy) 1)), hp⟩
  have hx : 0 ≤ Real.log (max 1 x) := Real.log_nonneg (le_max_left _ _)
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le_max le_rfl hxy)
  exact mul_le_mul (Nat.cast_le.mpr hc) (pow_le_pow_left₀ hx hlog S.card)
    (pow_nonneg hx _) (Nat.cast_nonneg _)

private lemma integral_Ico_split (F : ℝ → ℝ) (hF : Monotone F) :
    ∀ N : ℕ, 1 ≤ N →
      (∫ t in (1 : ℝ)..(N : ℝ), F t) =
        ∑ m ∈ Finset.Ico 1 N, ∫ t in (m : ℝ)..((m : ℝ) + 1), F t := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ← ih]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (a := 1) (b := (k : ℝ)))
      (hF.intervalIntegrable (μ := volume) (a := (k : ℝ)) (b := (k : ℝ) + 1))
    simpa [Nat.cast_succ] using hadd.symm

private lemma integral_unit_bounds (S : Finset ℤ[X]) {m : ℕ} (hm : 1 ≤ m) :
    (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card ≤
      (∫ t in (m : ℝ)..((m : ℝ) + 1),
        (CountSimultaneousPrimes S t : ℝ) * (Real.log (max 1 t)) ^ S.card) ∧
    (∫ t in (m : ℝ)..((m : ℝ) + 1),
      (CountSimultaneousPrimes S t : ℝ) * (Real.log (max 1 t)) ^ S.card) ≤
      (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log ((m : ℝ) + 1)) ^ S.card := by
  let F := fun t : ℝ => (CountSimultaneousPrimes S t : ℝ) * (Real.log (max 1 t)) ^ S.card
  have hF : Monotone F := monotone_integrand S
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  constructor
  · have hlow : (∫ _t in (m : ℝ)..((m : ℝ) + 1), F (m : ℝ)) ≤
        ∫ t in (m : ℝ)..((m : ℝ) + 1), F t :=
      intervalIntegral.integral_mono_on hle intervalIntegrable_const hF.intervalIntegrable
        (fun t ht => hF ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    have h1 : ((m : ℝ) + 1 - (m : ℝ)) * F (m : ℝ) =
        (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card := by
      dsimp only [F]; rw [max_eq_right hm1]; ring
    linarith
  · -- On [m, m + 1), CountSimultaneousPrimes S t = CountSimultaneousPrimes S m, and {m + 1} has measure 0.
    let G := fun _t : ℝ =>
      (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log ((m : ℝ) + 1)) ^ S.card
    have hup : (∫ t in (m : ℝ)..((m : ℝ) + 1), F t) ≤
        ∫ t in (m : ℝ)..((m : ℝ) + 1), G t := by
      refine intervalIntegral.integral_mono_ae_restrict hle hF.intervalIntegrable
        intervalIntegrable_const ?_
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ t ∂volume, t ≠ (m : ℝ) + 1 := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with t ht hmem
      have ht_lt : t < (m : ℝ) + 1 := lt_of_le_of_ne hmem.2 ht
      have ht_ge : (m : ℝ) ≤ t := hmem.1
      have hcnt : CountSimultaneousPrimes S t = CountSimultaneousPrimes S (m : ℝ) :=
        countSimultaneousPrimes_eq_of_Ico S ht_ge ht_lt
      have hmax : max 1 t = t := max_eq_right (le_trans hm1 ht_ge)
      have hlog : Real.log t ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_trans hm1 ht_ge)) hmem.2
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (le_trans hm1 ht_ge)
      dsimp only [F, G]
      rw [hcnt, hmax]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog S.card) (Nat.cast_nonneg _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hup
    have h1 : ((m : ℝ) + 1 - (m : ℝ)) *
        ((CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log ((m : ℝ) + 1)) ^ S.card) =
        (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log ((m : ℝ) + 1)) ^ S.card := by ring
    linarith

-- ============================================================================
-- Section 3: Main unconditional continuous-to-discrete transfer theorem
-- ============================================================================

private lemma integral_mean_of_discrete_sum (S : Finset ℤ[X]) (L : ℝ)
    (hdisc : Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.Ico 1 N,
        (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card) / (N : ℝ) ^ 2)
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ =>
      (∫ t in (1 : ℝ)..x, (CountSimultaneousPrimes S t : ℝ) *
        (Real.log (max 1 t)) ^ S.card) / x ^ 2)
      atTop (𝓝 L) := by
  let F := fun t : ℝ => (CountSimultaneousPrimes S t : ℝ) * (Real.log (max 1 t)) ^ S.card
  let A : ℕ → ℝ := fun N =>
    ∑ m ∈ Finset.Ico 1 N,
      (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card
  have hF : Monotone F := monotone_integrand S
  -- Auxiliary limits as x → ∞
  have hfloor_top : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N => ⟨(N : ℝ), fun x hx => Nat.le_floor hx⟩
  have hA_lim : Tendsto (fun x : ℝ => A ⌊x⌋₊ / (⌊x⌋₊ : ℝ) ^ 2) atTop (𝓝 L) :=
    hdisc.comp hfloor_top
  have hinv_zero : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun x : ℝ => 1 - 1 / x) (h := fun _ : ℝ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hinv_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      rw [show (1 : ℝ) - 1 / x = (x - 1) / x by field_simp [hx.ne']]
      exact div_le_div_of_nonneg_right h1.le hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (div_le_one hx).mpr (Nat.floor_le hx.le)
  have hratio2 : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) / x) ^ 2) atTop (𝓝 1) := by
    simpa using hratio.pow 2
  have hlow_lim : Tendsto (fun x : ℝ => (A ⌊x⌋₊ / (⌊x⌋₊ : ℝ) ^ 2) * ((⌊x⌋₊ : ℝ) / x) ^ 2)
      atTop (𝓝 L) := by
    simpa using hA_lim.mul hratio2
  -- Error term 1: discretization error ≤ 2 * |S| * (log x)^(|S|-1) / x → 0
  have herr1_lim : Tendsto (fun x : ℝ =>
      2 * (S.card : ℝ) * ((Real.log x) ^ (S.card - 1) / x)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_self (S.card - 1)).const_mul (2 * (S.card : ℝ))
  -- Error term 2: tail error ≤ (x + 1) / x * ((log x)^|S| / x) → 0
  have herr2_lim : Tendsto (fun x : ℝ =>
      (1 + 1 / x) * ((Real.log x) ^ S.card / x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) + 1 / x) atTop (𝓝 1) := by
      have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.add hinv
    simpa using h1.mul (tendsto_log_pow_div_self S.card)
  have hup_lim : Tendsto (fun x : ℝ =>
      (A ⌊x⌋₊ / (⌊x⌋₊ : ℝ) ^ 2) * ((⌊x⌋₊ : ℝ) / x) ^ 2 +
      2 * (S.card : ℝ) * ((Real.log x) ^ (S.card - 1) / x) +
      (1 + 1 / x) * ((Real.log x) ^ S.card / x)) atTop (𝓝 L) := by
    simpa using (hlow_lim.add herr1_lim).add herr2_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · -- Lower bound for x ≥ 2
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by push_cast; linarith)
    have hN_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (a := 1) (b := (⌊x⌋₊ : ℝ)))
      (hF.intervalIntegrable (μ := volume) (a := (⌊x⌋₊ : ℝ)) (b := x))
    have htail_nn : 0 ≤ ∫ t in (⌊x⌋₊ : ℝ)..x, F t := by
      refine intervalIntegral.integral_nonneg hNx fun t _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_nonneg (le_max_left _ _)) _)
    have hsum_le : A ⌊x⌋₊ ≤ ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), F t := by
      rw [integral_Ico_split F hF ⌊x⌋₊ hN1]
      exact Finset.sum_le_sum fun m hm => (integral_unit_bounds S (Finset.mem_Ico.mp hm).1).1
    have hle_int : A ⌊x⌋₊ ≤ ∫ t in (1 : ℝ)..x, F t := by linarith
    have hdiv := div_le_div_of_nonneg_right hle_int (sq_nonneg x)
    have heq : (A ⌊x⌋₊ / (⌊x⌋₊ : ℝ) ^ 2) * ((⌊x⌋₊ : ℝ) / x) ^ 2 = A ⌊x⌋₊ / x ^ 2 := by
      field_simp [hN_pos.ne', hx_pos.ne']
    linarith
  · -- Upper bound for x ≥ 2
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by push_cast; linarith)
    have hN_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hxN1 : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (a := 1) (b := (⌊x⌋₊ : ℝ)))
      (hF.intervalIntegrable (μ := volume) (a := (⌊x⌋₊ : ℝ)) (b := x))
    -- Main integral bound on [1, ⌊x⌋₊]
    have hmain_le : (∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), F t) ≤
        A ⌊x⌋₊ + 2 * (S.card : ℝ) * x * (Real.log x) ^ (S.card - 1) := by
      rw [integral_Ico_split F hF ⌊x⌋₊ hN1]
      have hstep : ∀ m ∈ Finset.Ico 1 ⌊x⌋₊,
          (∫ t in (m : ℝ)..((m : ℝ) + 1), F t) ≤
            (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card +
            2 * (S.card : ℝ) * (Real.log x) ^ (S.card - 1) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmN : m < ⌊x⌋₊ := (Finset.mem_Ico.mp hm).2
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1_le_x : (m : ℝ) + 1 ≤ x := by
          have : (m + 1 : ℕ) ≤ ⌊x⌋₊ := hmN
          have : ((m + 1 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr this
          push_cast at this
          linarith
        have hup_m := (integral_unit_bounds S hm1).2
        have hdiff_m := log_pow_succ_sub_le S.card hm1
        have hcnt_m : (CountSimultaneousPrimes S (m : ℝ) : ℝ) ≤ (m : ℝ) + 1 := by
          have := countSimultaneousPrimes_le S (m : ℝ)
          rwa [Nat.floor_natCast] at this
        have hcnt_ratio : (CountSimultaneousPrimes S (m : ℝ) : ℝ) / (m : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hm_pos]
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have hlog_le : (Real.log ((m : ℝ) + 1)) ^ (S.card - 1) ≤ (Real.log x) ^ (S.card - 1) := by
          have h0 : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
          exact pow_le_pow_left₀ h0 (Real.log_le_log (by linarith) hm1_le_x) _
        have hprod : (CountSimultaneousPrimes S (m : ℝ) : ℝ) *
            ((Real.log ((m : ℝ) + 1)) ^ S.card - (Real.log (m : ℝ)) ^ S.card) ≤
            2 * (S.card : ℝ) * (Real.log x) ^ (S.card - 1) := by
          calc (CountSimultaneousPrimes S (m : ℝ) : ℝ) *
                ((Real.log ((m : ℝ) + 1)) ^ S.card - (Real.log (m : ℝ)) ^ S.card)
              ≤ (CountSimultaneousPrimes S (m : ℝ) : ℝ) *
                  ((S.card : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (S.card - 1) / (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiff_m (Nat.cast_nonneg _)
            _ = ((CountSimultaneousPrimes S (m : ℝ) : ℝ) / (m : ℝ)) *
                  ((S.card : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (S.card - 1)) := by ring
            _ ≤ 2 * ((S.card : ℝ) * (Real.log x) ^ (S.card - 1)) := by
                have h0 : 0 ≤ (S.card : ℝ) * (Real.log ((m : ℝ) + 1)) ^ (S.card - 1) := by
                  have := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith)
                  positivity
                exact mul_le_mul hcnt_ratio
                  (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)) h0 (by norm_num)
            _ = 2 * (S.card : ℝ) * (Real.log x) ^ (S.card - 1) := by ring
        linarith
      calc (∑ m ∈ Finset.Ico 1 ⌊x⌋₊, ∫ t in (m : ℝ)..((m : ℝ) + 1), F t)
          ≤ ∑ m ∈ Finset.Ico 1 ⌊x⌋₊,
              ((CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card +
                2 * (S.card : ℝ) * (Real.log x) ^ (S.card - 1)) :=
            Finset.sum_le_sum hstep
        _ = A ⌊x⌋₊ + ((Finset.Ico 1 ⌊x⌋₊).card : ℝ) *
              (2 * (S.card : ℝ) * (Real.log x) ^ (S.card - 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ A ⌊x⌋₊ + x * (2 * (S.card : ℝ) * (Real.log x) ^ (S.card - 1)) := by
            have hcard : ((Finset.Ico 1 ⌊x⌋₊).card : ℝ) ≤ x := by
              rw [Nat.card_Ico]
              have : (⌊x⌋₊ - 1 : ℕ) ≤ ⌊x⌋₊ := Nat.sub_le _ _
              have : ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr this
              linarith
            have hnn : 0 ≤ 2 * (S.card : ℝ) * (Real.log x) ^ (S.card - 1) := by
              have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)
              positivity
            linarith [mul_le_mul_of_nonneg_right hcard hnn]
        _ = A ⌊x⌋₊ + 2 * (S.card : ℝ) * x * (Real.log x) ^ (S.card - 1) := by ring
    -- Tail integral bound on [⌊x⌋₊, x]
    have htail_le : (∫ t in (⌊x⌋₊ : ℝ)..x, F t) ≤ (x + 1) * (Real.log x) ^ S.card := by
      have hup_t : (∫ t in (⌊x⌋₊ : ℝ)..x, F t) ≤ ∫ _t in (⌊x⌋₊ : ℝ)..x, F x :=
        intervalIntegral.integral_mono_on hNx hF.intervalIntegrable intervalIntegrable_const
          (fun t ht => hF ht.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hup_t
      have hFx_nn : 0 ≤ F x :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_nonneg (le_max_left _ _)) _)
      have hFx_le : F x ≤ (x + 1) * (Real.log x) ^ S.card := by
        dsimp only [F]
        rw [max_eq_right (show (1 : ℝ) ≤ x by linarith)]
        have hcnt_x : (CountSimultaneousPrimes S x : ℝ) ≤ x + 1 := by
          linarith [countSimultaneousPrimes_le S x]
        exact mul_le_mul_of_nonneg_right hcnt_x
          (pow_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)) _)
      calc (∫ t in (⌊x⌋₊ : ℝ)..x, F t)
          ≤ (x - (⌊x⌋₊ : ℝ)) * F x := hup_t
        _ ≤ 1 * F x := mul_le_mul_of_nonneg_right hxN1 hFx_nn
        _ = F x := one_mul _
        _ ≤ (x + 1) * (Real.log x) ^ S.card := hFx_le
    have htot : (∫ t in (1 : ℝ)..x, F t) ≤
        A ⌊x⌋₊ + 2 * (S.card : ℝ) * x * (Real.log x) ^ (S.card - 1) +
        (x + 1) * (Real.log x) ^ S.card := by linarith
    have hdiv := div_le_div_of_nonneg_right htot (sq_nonneg x)
    have hident : (A ⌊x⌋₊ + 2 * (S.card : ℝ) * x * (Real.log x) ^ (S.card - 1) +
          (x + 1) * (Real.log x) ^ S.card) / x ^ 2 =
        (A ⌊x⌋₊ / (⌊x⌋₊ : ℝ) ^ 2) * ((⌊x⌋₊ : ℝ) / x) ^ 2 +
        2 * (S.card : ℝ) * ((Real.log x) ^ (S.card - 1) / x) +
        (1 + 1 / x) * ((Real.log x) ^ S.card / x) := by
      field_simp [hN_pos.ne', hx_pos.ne']
    linarith

-- ============================================================================
-- Section 4: Non-strengthening discrete split (H1: single poly, H2: multi-poly)
-- ============================================================================

/-- Discrete log-weighted Cesàro mean for a single polynomial (`S = {f}`, Bunyakovsky–Bateman–Horn
regime). -/
def H1 : Prop :=
  ∀ f : ℤ[X], BunyakovskyCondition f → SchinzelCondition {f} →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct {f}) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes {f} (m : ℝ) : ℝ) * Real.log (m : ℝ)) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (f.natDegree : ℝ)) / 2))

/-- Discrete log-weighted Cesàro mean for multi-polynomial families (`2 ≤ S.card`, simultaneous
prime-tuple regime). -/
def H2 : Prop :=
  ∀ S : Finset ℤ[X], 2 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (DegreesProduct S : ℝ)) / 2))

-- ============================================================================
-- Section 5: Main assembly
-- ============================================================================

theorem main : H1 → H2 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2.H2 := by
  intro h1 h2 S hne hf hsch C hC hlim
  apply integral_mean_of_discrete_sum S ((C / (DegreesProduct S : ℝ)) / 2)
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
  by_cases hcard : S.card = 1
  · obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hcard
    have hdeg : DegreesProduct ({f} : Finset ℤ[X]) = f.natDegree := by
      simp [DegreesProduct]
    have hdisc := h1 f (hf f (Finset.mem_singleton_self f)) hsch C hC hlim
    simpa [hdeg] using hdisc
  · exact h2 S (by omega) hf hsch C hC hlim

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1
