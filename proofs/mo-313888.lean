import OMAStatements.S_mo_313888
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

section Mod_VerticalPoincare
namespace OMA.MO313888.VerticalPoincare
open scoped BigOperators
lemma isometry_pow_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₗᵢ[ℂ] E) (n : ℕ) (v : E) :
    ‖(T ^ n) v - v‖ ≤ (n : ℝ) * ‖T v - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (T ^ (n + 1)) v - v = T ((T ^ n) v - v) + (T v - v) := by
      simp [pow_succ', map_sub]
    calc ‖(T ^ (n + 1)) v - v‖
        = ‖T ((T ^ n) v - v) + (T v - v)‖ := by rw [hstep]
      _ ≤ ‖T ((T ^ n) v - v)‖ + ‖T v - v‖ := norm_add_le _ _
      _ = ‖(T ^ n) v - v‖ + ‖T v - v‖ := by rw [T.norm_map]
      _ ≤ (n : ℝ) * ‖T v - v‖ + ‖T v - v‖ := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ‖T v - v‖ := by push_cast; ring
lemma comm_pow_pow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →ₗᵢ[ℂ] E) (ζ : ℂ)
    (hcomm : ∀ v, A (B v) = ζ • B (A v)) (m n : ℕ) (v : E) :
    (A ^ m) ((B ^ n) v) = ζ ^ (m * n) • (B ^ n) ((A ^ m) v) := by
  have h1 : ∀ n v, A ((B ^ n) v) = ζ ^ n • (B ^ n) (A v) := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      calc A ((B ^ (n + 1)) v)
          = A (B ((B ^ n) v)) := by simp [pow_succ']
        _ = ζ • B (A ((B ^ n) v)) := hcomm _
        _ = ζ • B (ζ ^ n • (B ^ n) (A v)) := by rw [ih]
        _ = ζ • (ζ ^ n • B ((B ^ n) (A v))) := by rw [map_smul]
        _ = ζ ^ (n + 1) • (B ^ (n + 1)) (A v) := by
          rw [smul_smul]; simp [pow_succ']
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    calc (A ^ (m + 1)) ((B ^ n) v)
        = A ((A ^ m) ((B ^ n) v)) := by simp [pow_succ']
      _ = A (ζ ^ (m * n) • (B ^ n) ((A ^ m) v)) := by rw [ih]
      _ = ζ ^ (m * n) • A ((B ^ n) ((A ^ m) v)) := by rw [map_smul]
      _ = ζ ^ (m * n) • (ζ ^ n • (B ^ n) (A ((A ^ m) v))) := by rw [h1]
      _ = ζ ^ ((m + 1) * n) • (B ^ n) ((A ^ (m + 1)) v) := by
        rw [smul_smul, ← pow_add]
        have : m * n + n = (m + 1) * n := by ring
        rw [this]; simp [pow_succ']
lemma heisenberg_commutator_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →ₗᵢ[ℂ] E) (ζ : ℂ)
    (hcomm : ∀ v, A (B v) = ζ • B (A v)) (j : ℕ) (v : E) :
    ‖(1 : ℂ) - ζ ^ (j ^ 2)‖ * ‖v‖ ≤ 2 * (j : ℝ) * (‖A v - v‖ + ‖B v - v‖) := by
  have hsq : (A ^ j) ((B ^ j) v) = ζ ^ (j ^ 2) • (B ^ j) ((A ^ j) v) := by
    have := comm_pow_pow A B ζ hcomm j j v
    rwa [← sq] at this
  have hlhs : ‖(1 : ℂ) - ζ ^ (j ^ 2)‖ * ‖v‖ =
      ‖(B ^ j) ((A ^ j) v) - (A ^ j) ((B ^ j) v)‖ := by
    rw [hsq]
    have hsub : (B ^ j) ((A ^ j) v) - ζ ^ (j ^ 2) • (B ^ j) ((A ^ j) v) =
        ((1 : ℂ) - ζ ^ (j ^ 2)) • (B ^ j) ((A ^ j) v) := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, (B ^ j).norm_map, (A ^ j).norm_map]
  have htri1 : ‖(B ^ j) ((A ^ j) v) - v‖ ≤
      ‖(A ^ j) v - v‖ + ‖(B ^ j) v - v‖ := by
    have : (B ^ j) ((A ^ j) v) - v = (B ^ j) ((A ^ j) v - v) + ((B ^ j) v - v) := by
      simp [map_sub]
    rw [this]
    calc ‖(B ^ j) ((A ^ j) v - v) + ((B ^ j) v - v)‖
        ≤ ‖(B ^ j) ((A ^ j) v - v)‖ + ‖(B ^ j) v - v‖ := norm_add_le _ _
      _ = ‖(A ^ j) v - v‖ + ‖(B ^ j) v - v‖ := by rw [(B ^ j).norm_map]
  have htri2 : ‖(A ^ j) ((B ^ j) v) - v‖ ≤
      ‖(B ^ j) v - v‖ + ‖(A ^ j) v - v‖ := by
    have : (A ^ j) ((B ^ j) v) - v = (A ^ j) ((B ^ j) v - v) + ((A ^ j) v - v) := by
      simp [map_sub]
    rw [this]
    calc ‖(A ^ j) ((B ^ j) v - v) + ((A ^ j) v - v)‖
        ≤ ‖(A ^ j) ((B ^ j) v - v)‖ + ‖(A ^ j) v - v‖ := norm_add_le _ _
      _ = ‖(B ^ j) v - v‖ + ‖(A ^ j) v - v‖ := by rw [(A ^ j).norm_map]
  rw [hlhs]
  have hdiff : (B ^ j) ((A ^ j) v) - (A ^ j) ((B ^ j) v) =
      ((B ^ j) ((A ^ j) v) - v) - ((A ^ j) ((B ^ j) v) - v) := by abel
  calc ‖(B ^ j) ((A ^ j) v) - (A ^ j) ((B ^ j) v)‖
      ≤ ‖(B ^ j) ((A ^ j) v) - v‖ + ‖(A ^ j) ((B ^ j) v) - v‖ := by
        rw [hdiff]; exact norm_sub_le _ _
    _ ≤ 2 * (‖(A ^ j) v - v‖ + ‖(B ^ j) v - v‖) := by linarith
    _ ≤ 2 * ((j : ℝ) * ‖A v - v‖ + (j : ℝ) * ‖B v - v‖) := by
        have ha := isometry_pow_sub_le A j v
        have hb := isometry_pow_sub_le B j v
        linarith
    _ = 2 * (j : ℝ) * (‖A v - v‖ + ‖B v - v‖) := by ring
lemma norm_one_sub_exp_I_mul (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).re = 1 - Real.cos θ := by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))).im = -Real.sin θ := by
      simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      exact this
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin, mul_pow, sq_abs]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))),
             abs_nonneg (Real.sin (θ / 2))]
lemma norm_one_sub_exp_I_mul_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  rw [norm_one_sub_exp_I_mul]
  have := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at this
  linarith
lemma sin_lower_on_band {θ : ℝ} (hlo : 1 ≤ |θ|) (hhi : |θ| ≤ 4) :
    2 * Real.sin (1 / 2) ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := by
  rw [norm_one_sub_exp_I_mul]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsin_abs : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h] at hhi ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · rw [abs_of_neg h] at hhi ⊢
      have : θ / 2 = -((-θ) / 2) := by ring
      rw [this, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [hsin_abs]
  have hhalf_lo : (1 / 2 : ℝ) ≤ |θ| / 2 := by linarith
  have hhalf_hi : |θ| / 2 ≤ 2 := by linarith
  have hmono : Real.sin (1 / 2) ≤ Real.sin (|θ| / 2) := by
    rcases le_or_gt (|θ| / 2) (Real.pi / 2) with h | h
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, h⟩ hhalf_lo
    · have : Real.sin (|θ| / 2) = Real.sin (Real.pi - |θ| / 2) := (Real.sin_pi_sub _).symm
      rw [this]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith
lemma freq_sum_bound {t : ℝ} (ht : 0 < |t|) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K,
      ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 / (k : ℝ) ^ 2 ≤ 9 * |t| := by
  let M : ℕ := ⌊1 / |t|⌋₊
  have hsplit : ∑ k ∈ Finset.Icc 1 K,
        ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 / (k : ℝ) ^ 2 ≤
      ∑ k ∈ (Finset.Icc 1 K).filter (· ≤ M), |t| ^ 2 +
      ∑ k ∈ (Finset.Icc 1 K).filter (M < ·), 4 / (k : ℝ) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (· ≤ M)]
    have hnot : (Finset.Icc 1 K).filter (fun k => ¬ k ≤ M) =
        (Finset.Icc 1 K).filter (M < ·) := by
      ext k; simp [not_le]
    rw [hnot]
    gcongr with k hk k hk
    · have h1 := norm_one_sub_exp_I_mul_le ((k : ℝ) * t)
      have hk_pos : (0 : ℝ) < k := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        positivity
      rw [abs_mul, abs_of_pos hk_pos] at h1
      have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 ≤
          ((k : ℝ) * |t|) ^ 2 := by
        push_cast at h1 ⊢
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 / (k : ℝ) ^ 2
          ≤ ((k : ℝ) * |t|) ^ 2 / (k : ℝ) ^ 2 := by gcongr
        _ = |t| ^ 2 := by field_simp
    · have h1 := norm_one_sub_exp_I_mul ((k : ℝ) * t)
      have hle2 : ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ≤ 2 := by
        push_cast at h1 ⊢
        rw [h1]
        linarith [Real.abs_sin_le_one (x := ((k : ℝ) * t) / 2)]
      have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t)))]
      gcongr
  have hpart1 : ∑ _k ∈ (Finset.Icc 1 K).filter (· ≤ M), |t| ^ 2 ≤ |t| := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 K).filter (· ≤ M)).card ≤ M := by
      calc ((Finset.Icc 1 K).filter (· ≤ M)).card
          ≤ (Finset.Icc 1 M).card := by
            apply Finset.card_le_card
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            exact ⟨hk.1.1, hk.2⟩
        _ = M := by simp
    have hM_le : (M : ℝ) ≤ 1 / |t| := Nat.floor_le (by positivity)
    calc (((Finset.Icc 1 K).filter (· ≤ M)).card : ℝ) * |t| ^ 2
        ≤ (M : ℝ) * |t| ^ 2 := by gcongr
      _ ≤ (1 / |t|) * |t| ^ 2 := by gcongr
      _ = |t| := by field_simp
  have hpart2 : ∑ k ∈ (Finset.Icc 1 K).filter (M < ·), (4 : ℝ) / (k : ℝ) ^ 2 ≤ 8 * |t| := by
    have htele : ∀ k : ℕ, 1 ≤ k →
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 * ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk1 : (0 : ℝ) < k := by positivity
      have hk2 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hsub : (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
          1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        push_cast; field_simp; ring
      rw [hsub]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    have hsum_Icc : ∀ a b : ℕ, 1 ≤ a →
        ∑ k ∈ Finset.Icc a b, ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
          (1 : ℝ) / (a : ℝ) := by
      intro a b ha
      by_cases h : a ≤ b
      · have hexact : ∀ m : ℕ,
            ∑ k ∈ Finset.Icc a (a + m),
                ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
              (1 : ℝ) / (a : ℝ) - 1 / ((a + m + 1 : ℕ) : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hs : Finset.Icc a (a + (m + 1)) =
                insert (a + (m + 1)) (Finset.Icc a (a + m)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs, Finset.sum_insert (by simp), ihm]
            push_cast; ring
        have hm := hexact (b - a)
        have heqb : a + (b - a) = b := by omega
        rw [heqb] at hm
        rw [hm]
        have : (0 : ℝ) ≤ 1 / ((b + 1 : ℕ) : ℝ) := by positivity
        linarith
      · have : Finset.Icc a b = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [this, Finset.sum_empty]
        positivity
    have hsub_set : (Finset.Icc 1 K).filter (M < ·) ⊆ Finset.Icc (M + 1) K := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.2, hk.1.2⟩
    calc ∑ k ∈ (Finset.Icc 1 K).filter (M < ·), (4 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc (M + 1) K, (4 : ℝ) / (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub_set
          intro _ _ _; positivity
      _ ≤ ∑ k ∈ Finset.Icc (M + 1) K,
            8 * ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          have := htele k hk1
          have h4 : (4 : ℝ) / (k : ℝ) ^ 2 = 4 * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
          linarith
      _ = 8 * ∑ k ∈ Finset.Icc (M + 1) K,
            ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
          have := hsum_Icc (M + 1) K (by omega)
          linarith
      _ ≤ 8 * |t| := by
          have hM_gt : 1 / |t| < ((M + 1 : ℕ) : ℝ) := by
            simpa [M] using Nat.lt_floor_add_one (1 / |t|)
          have hinv : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ |t| := by
            rw [div_le_iff₀ (by positivity)]
            have : 1 < |t| * ((M + 1 : ℕ) : ℝ) := by
              rwa [div_lt_iff₀ ht, mul_comm] at hM_gt
            linarith
          linarith
  linarith
theorem single_freq_vertical_ineq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →ₗᵢ[ℂ] E) (t : ℝ) (ht_le : |t| ≤ Real.pi)
    (hcomm : ∀ v, A (B v) = Complex.exp (Complex.I * (t : ℂ)) • B (A v))
    (K : ℕ) (v : E) :
    (∑ k ∈ Finset.Icc 1 K,
        ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 / (k : ℝ) ^ 2) * ‖v‖ ^ 2 ≤
      (288 / Real.sin (1 / 2) ^ 2) * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Finset.sum_const_zero, zero_mul]
    positivity
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    let j : ℕ := ⌈1 / Real.sqrt |t|⌉₊
    have hsqrt_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr ht_pos
    have hj_ge_one : 1 ≤ j := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have : 1 / Real.sqrt |t| ≤ 0 := Nat.ceil_eq_zero.mp h0
      have : 0 < 1 / Real.sqrt |t| := by positivity
      linarith
    have hj_lo : 1 / Real.sqrt |t| ≤ (j : ℝ) := Nat.le_ceil _
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsqrt_le : Real.sqrt |t| ≤ 2 := by
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    have hj_hi : (j : ℝ) ≤ 2 / Real.sqrt |t| := by
      have h1 : (j : ℝ) < 1 / Real.sqrt |t| + 1 := Nat.ceil_lt_add_one (by positivity)
      by_cases hbig : 1 ≤ Real.sqrt |t|
      · have hle1 : 1 / Real.sqrt |t| ≤ 1 := by
          rw [div_le_one hsqrt_pos]; exact hbig
        have hj1 : j = 1 := by
          have : (j : ℝ) < 2 := by linarith
          have : j < 2 := by exact_mod_cast this
          omega
        rw [hj1, Nat.cast_one, le_div_iff₀ hsqrt_pos]
        linarith
      · push Not at hbig
        have h2 : 1 ≤ 1 / Real.sqrt |t| := by
          rw [le_div_iff₀ hsqrt_pos]; linarith
        have htwo : 2 / Real.sqrt |t| = 1 / Real.sqrt |t| + 1 / Real.sqrt |t| := by ring
        linarith
    have hj2t_lo : 1 ≤ (j : ℝ) ^ 2 * |t| := by
      have h1 : (1 / Real.sqrt |t|) ^ 2 ≤ (j : ℝ) ^ 2 := by gcongr
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt ht_pos)] at h1
      calc (1 : ℝ) = (1 / |t|) * |t| := by field_simp
        _ ≤ (j : ℝ) ^ 2 * |t| := by gcongr
    have hj2t_hi : (j : ℝ) ^ 2 * |t| ≤ 4 := by
      have h1 : (j : ℝ) ^ 2 ≤ (2 / Real.sqrt |t|) ^ 2 := by gcongr
      rw [div_pow, Real.sq_sqrt (le_of_lt ht_pos)] at h1
      norm_num at h1
      calc (j : ℝ) ^ 2 * |t| ≤ (4 / |t|) * |t| := by gcongr
        _ = 4 := by field_simp
    have hband : 2 * Real.sin (1 / 2) ≤
        ‖(1 : ℂ) - Complex.exp (Complex.I * (((j ^ 2 : ℕ) : ℝ) * t))‖ := by
      have h0 := sin_lower_on_band (θ := ((j ^ 2 : ℕ) : ℝ) * t)
        (by rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j ^ 2 : ℕ) : ℝ)), Nat.cast_pow])
        (by rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j ^ 2 : ℕ) : ℝ)), Nat.cast_pow])
      convert h0 using 2
      push_cast; ring
    have hpow_exp : Complex.exp (Complex.I * (t : ℂ)) ^ (j ^ 2) =
        Complex.exp (Complex.I * (((j ^ 2 : ℕ) : ℝ) * t)) := by
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hcomm_bd := heisenberg_commutator_bound A B (Complex.exp (Complex.I * (t : ℂ))) hcomm j v
    rw [hpow_exp] at hcomm_bd
    have hc_pos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hv_bd : 2 * Real.sin (1 / 2) * ‖v‖ ≤ 2 * (j : ℝ) * (‖A v - v‖ + ‖B v - v‖) := by
      calc 2 * Real.sin (1 / 2) * ‖v‖
          ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (((j ^ 2 : ℕ) : ℝ) * t))‖ * ‖v‖ := by gcongr
        _ ≤ 2 * (j : ℝ) * (‖A v - v‖ + ‖B v - v‖) := hcomm_bd
    have hsin_v : Real.sin (1 / 2) * ‖v‖ ≤ (j : ℝ) * (‖A v - v‖ + ‖B v - v‖) := by linarith
    have hv_sq : Real.sin (1 / 2) ^ 2 * ‖v‖ ^ 2 ≤
        2 * (j : ℝ) ^ 2 * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) := by
      have hsq : (Real.sin (1 / 2) * ‖v‖) ^ 2 ≤ ((j : ℝ) * (‖A v - v‖ + ‖B v - v‖)) ^ 2 := by
        gcongr
      have ham : (‖A v - v‖ + ‖B v - v‖) ^ 2 ≤ 2 * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) := by
        nlinarith [sq_nonneg (‖A v - v‖ - ‖B v - v‖)]
      nlinarith
    have hsum_bd : ∑ k ∈ Finset.Icc 1 K,
        ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 / (k : ℝ) ^ 2 ≤ 9 * |t| :=
      freq_sum_bound ht_pos K
    have hj_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj_ge_one
      positivity
    have hsum_j : 9 * |t| ≤ 36 / (j : ℝ) ^ 2 := by
      rw [le_div_iff₀ hj_pos]; linarith
    have hmul : (∑ k ∈ Finset.Icc 1 K,
        ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 / (k : ℝ) ^ 2) * ‖v‖ ^ 2 ≤
        (36 / (j : ℝ) ^ 2) * ‖v‖ ^ 2 := by
      have : ∑ k ∈ Finset.Icc 1 K,
          ‖(1 : ℂ) - Complex.exp (Complex.I * ((k : ℝ) * t))‖ ^ 2 / (k : ℝ) ^ 2 ≤
          36 / (j : ℝ) ^ 2 := le_trans hsum_bd hsum_j
      gcongr
    have hfinal : (36 / (j : ℝ) ^ 2) * ‖v‖ ^ 2 ≤
        (72 / Real.sin (1 / 2) ^ 2) * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hj_pos]
      have hdiv : ‖v‖ ^ 2 ≤ 2 * (j : ℝ) ^ 2 * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) / Real.sin (1 / 2) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 36 * ‖v‖ ^ 2
          ≤ 36 * (2 * (j : ℝ) ^ 2 * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) / Real.sin (1 / 2) ^ 2) := by
            gcongr
        _ = 72 / Real.sin (1 / 2) ^ 2 * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) * (j : ℝ) ^ 2 := by
            ring
    have h72_288 : (72 / Real.sin (1 / 2) ^ 2) * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) ≤
        (288 / Real.sin (1 / 2) ^ 2) * (‖A v - v‖ ^ 2 + ‖B v - v‖ ^ 2) := by
      gcongr; norm_num
    exact le_trans hmul (le_trans hfinal h72_288)
end OMA.MO313888.VerticalPoincare
end Mod_VerticalPoincare

section Mod_FiniteHeisenbergPoincare
namespace OMA.MO313888.FiniteHeisenberg
open scoped BigOperators
open OMA.MO313888.VerticalPoincare
noncomputable def ζ (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
lemma norm_ζ (N : ℕ) : ‖ζ N‖ = 1 := by
  unfold ζ
  have : 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
lemma ζ_pow_eq_exp (N k : ℕ) :
    ζ N ^ k = Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  unfold ζ
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring
lemma ζ_pow_N {N : ℕ} (hN : 0 < N) : ζ N ^ N = 1 := by
  rw [ζ_pow_eq_exp]
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have : (2 * Real.pi * (N : ℝ) / (N : ℝ) : ℝ) = 2 * Real.pi := by field_simp
  rw [this, mul_comm Complex.I]
  push_cast
  exact Complex.exp_two_pi_mul_I
lemma ζ_pow_eq_one_iff {N m : ℕ} (hN : 0 < N) (hm : m < N) :
    ζ N ^ m = 1 ↔ m = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < m := Nat.pos_of_ne_zero hne
    rw [ζ_pow_eq_exp] at h
    have hnorm := norm_one_sub_exp_I_mul (2 * Real.pi * (m : ℝ) / (N : ℝ))
    rw [h, sub_self, norm_zero] at hnorm
    have hsin0 : Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) = 0 := by
      have : (2 * Real.pi * (m : ℝ) / (N : ℝ)) / 2 = Real.pi * (m : ℝ) / (N : ℝ) := by ring
      rw [this] at hnorm
      have := abs_eq_zero.mp (by linarith : |Real.sin (Real.pi * (m : ℝ) / (N : ℝ))| = 0)
      exact this
    have hangle_pos : 0 < Real.pi * (m : ℝ) / (N : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast hpos
      have : (0 : ℝ) < N := by exact_mod_cast hN
      have := Real.pi_pos
      positivity
    have hangle_lt : Real.pi * (m : ℝ) / (N : ℝ) < Real.pi := by
      have h1 : (m : ℝ) < (N : ℝ) := by exact_mod_cast hm
      have h2 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_lt_iff₀ h2]
      nlinarith [Real.pi_pos]
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hangle_pos hangle_lt
    linarith
  · rintro rfl; simp
lemma sum_ζ_pow {N : ℕ} (hN : 0 < N) (d : ℕ) :
    ∑ w : Fin N, (ζ N ^ d) ^ w.val = if N ∣ d then (N : ℂ) else 0 := by
  by_cases hd : N ∣ d
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    have h1 : ζ N ^ (N * q) = 1 := by
      rw [pow_mul, ζ_pow_N hN, one_pow]
    simp [h1]
  · rw [if_neg hd]
    have hne1 : ζ N ^ d ≠ 1 := by
      have hmod : ζ N ^ d = ζ N ^ (d % N) := by
        have hdiv : d = N * (d / N) + d % N := (Nat.div_add_mod d N).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, ζ_pow_N hN, one_pow, one_mul]
      rw [hmod]
      intro h
      have h0 : d % N = 0 := (ζ_pow_eq_one_iff hN (Nat.mod_lt d hN)).mp h
      exact hd (Nat.dvd_of_mod_eq_zero h0)
    have hsum : ∑ w : Fin N, (ζ N ^ d) ^ w.val = ∑ i ∈ Finset.range N, (ζ N ^ d) ^ i := by
      rw [Fin.sum_univ_eq_sum_range]
    rw [hsum, geom_sum_eq hne1]
    have hpowN : (ζ N ^ d) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ζ_pow_N hN, one_pow]
    simp [hpowN]
lemma sum_ζ_mul_conj {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    ∑ m : Fin N, ζ N ^ (m.val * a.val) * star (ζ N ^ (m.val * b.val)) =
      if a = b then (N : ℂ) else 0 := by
  have hstar : ∀ x : ℂ, ‖x‖ = 1 → x * star x = 1 := by
    intro x hx
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
    norm_num
  have hterm : ∀ m : Fin N,
      ζ N ^ (m.val * a.val) * star (ζ N ^ (m.val * b.val)) =
        (ζ N ^ ((a.val + (N - b.val)) % N)) ^ m.val := by
    intro m
    have hmod : ζ N ^ ((a.val + (N - b.val)) % N) = ζ N ^ (a.val + (N - b.val)) := by
      have hdiv : a.val + (N - b.val) = N * ((a.val + (N - b.val)) / N) +
          (a.val + (N - b.val)) % N := (Nat.div_add_mod _ N).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, ζ_pow_N hN, one_pow, one_mul]
    rw [hmod, ← pow_mul, mul_comm (a.val + (N - b.val)) m.val, mul_add, pow_add]
    have hinv : ζ N ^ (m.val * (N - b.val)) = star (ζ N ^ (m.val * b.val)) := by
      have hprod : ζ N ^ (m.val * (N - b.val)) * ζ N ^ (m.val * b.val) = 1 := by
        rw [← pow_add]
        have : m.val * (N - b.val) + m.val * b.val = N * m.val := by
          have hb : b.val ≤ N := le_of_lt b.isLt
          calc m.val * (N - b.val) + m.val * b.val
              = m.val * ((N - b.val) + b.val) := by ring
            _ = m.val * N := by rw [Nat.sub_add_cancel hb]
            _ = N * m.val := by ring
        rw [this, pow_mul, ζ_pow_N hN, one_pow]
      have hnorm : ‖ζ N ^ (m.val * b.val)‖ = 1 := by
        rw [norm_pow, norm_ζ, one_pow]
      calc ζ N ^ (m.val * (N - b.val))
          = ζ N ^ (m.val * (N - b.val)) * (ζ N ^ (m.val * b.val) * star (ζ N ^ (m.val * b.val))) := by
            rw [hstar _ hnorm, mul_one]
        _ = (ζ N ^ (m.val * (N - b.val)) * ζ N ^ (m.val * b.val)) * star (ζ N ^ (m.val * b.val)) := by
            ring
        _ = star (ζ N ^ (m.val * b.val)) := by rw [hprod, one_mul]
    rw [hinv]
  simp_rw [hterm]
  rw [sum_ζ_pow hN]
  have hdvd : N ∣ (a.val + (N - b.val)) % N ↔ a = b := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
    constructor
    · intro h
      have hsum_dvd : N ∣ a.val + (N - b.val) := Nat.dvd_of_mod_eq_zero h
      ext
      obtain ⟨q, hq⟩ := hsum_dvd
      have ha := a.isLt
      have hb := b.isLt
      have hq1 : q = 1 := by
        nlinarith [show 1 ≤ N - b.val by omega, show a.val + (N - b.val) < 2 * N by omega]
      subst hq1
      omega
    · rintro rfl
      have : a.val + (N - a.val) = N := Nat.add_sub_cancel' (le_of_lt a.isLt)
      rw [this, Nat.mod_self]
  rw [if_congr hdvd rfl rfl]
noncomputable def dft {N : ℕ} (f : Fin N → ℂ) (m : Fin N) : ℂ :=
  ∑ w : Fin N, f w * star (ζ N ^ (m.val * w.val))
theorem parseval_fin {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) :
    ∑ m : Fin N, ‖dft f m‖ ^ 2 = (N : ℝ) * ∑ w : Fin N, ‖f w‖ ^ 2 := by
  have hc : ((∑ m : Fin N, ‖dft f m‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ((∑ w : Fin N, ‖f w‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    push_cast
    calc ∑ m : Fin N, (‖dft f m‖ : ℂ) ^ 2
        = ∑ m : Fin N, dft f m * star (dft f m) := by simp_rw [hnorm_sq]
      _ = ∑ m : Fin N,
            (∑ a : Fin N, f a * star (ζ N ^ (m.val * a.val))) *
            (∑ b : Fin N, star (f b) * ζ N ^ (m.val * b.val)) := by
          simp [dft]
      _ = ∑ m : Fin N, ∑ a : Fin N, ∑ b : Fin N,
            f a * star (f b) * (ζ N ^ (m.val * b.val) * star (ζ N ^ (m.val * a.val))) := by
          congr 1; ext m
          rw [Finset.sum_mul]
          congr 1; ext a
          rw [Finset.mul_sum]
          congr 1; ext b; ring
      _ = ∑ a : Fin N, ∑ b : Fin N,
            f a * star (f b) *
              (∑ m : Fin N, ζ N ^ (m.val * b.val) * star (ζ N ^ (m.val * a.val))) := by
          rw [Finset.sum_comm]
          congr 1; ext a
          rw [Finset.sum_comm]
          congr 1; ext b
          rw [Finset.mul_sum]
      _ = ∑ a : Fin N, ∑ b : Fin N,
            f a * star (f b) * (if b = a then (N : ℂ) else 0) := by
          congr 1; ext a; congr 1; ext b
          rw [sum_ζ_mul_conj hN b a]
      _ = ∑ a : Fin N, f a * star (f a) * (N : ℂ) := by
          congr 1; ext a
          simp [Finset.sum_ite_eq']
      _ = (N : ℂ) * ∑ a : Fin N, (‖f a‖ : ℂ) ^ 2 := by
          rw [Finset.mul_sum]
          congr 1; ext a
          rw [← hnorm_sq (f a)]; ring
  exact_mod_cast hc
lemma dft_shift {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) (k : ℕ) (m : Fin N) :
    dft (fun w => f ⟨(w.val + k) % N, Nat.mod_lt _ hN⟩) m =
      ζ N ^ (m.val * k) * dft f m := by
  have hbij : ∑ w : Fin N,
      f ⟨(w.val + k) % N, Nat.mod_lt _ hN⟩ * star (ζ N ^ (m.val * w.val)) =
      ∑ u : Fin N,
      f u * star (ζ N ^ (m.val * ((u.val + (N - k % N)) % N))) := by
    let e : Fin N ≃ Fin N :=
      { toFun := fun w => ⟨(w.val + k) % N, Nat.mod_lt _ hN⟩
        invFun := fun u => ⟨(u.val + (N - k % N)) % N, Nat.mod_lt _ hN⟩
        left_inv := fun w => by
          ext; dsimp
          have hw := w.isLt
          have hk := Nat.mod_lt k hN
          have h1 : ((w.val + k) % N + (N - k % N)) % N =
              (w.val + (k % N + (N - k % N))) % N := by
            rw [Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod w.val (k % N + _),
                Nat.mod_add_mod k N (N - k % N), Nat.add_mod_mod]
          rw [h1, Nat.add_sub_cancel' (le_of_lt hk), Nat.add_mod_right, Nat.mod_eq_of_lt hw]
        right_inv := fun u => by
          ext; dsimp
          have hu := u.isLt
          have hk := Nat.mod_lt k hN
          have h1 : ((u.val + (N - k % N)) % N + k) % N =
              (u.val + ((N - k % N) + k % N)) % N := by
            rw [Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod u.val ((N - k % N) + k % N),
                Nat.add_mod_mod (N - k % N) k N, Nat.add_mod_mod]
          rw [h1, Nat.sub_add_cancel (le_of_lt hk), Nat.add_mod_right, Nat.mod_eq_of_lt hu] }
    exact Fintype.sum_equiv e _ _ (fun w => by
      have hw : (e.symm (e w)).val = w.val := congrArg Fin.val (e.symm_apply_apply w)
      show f (e w) * star (ζ N ^ (m.val * w.val)) =
        f (e w) * star (ζ N ^ (m.val * (e.symm (e w)).val))
      rw [hw])
  rw [dft, hbij, dft, Finset.mul_sum]
  congr 1; ext u
  have hmod : ζ N ^ (m.val * ((u.val + (N - k % N)) % N)) =
      ζ N ^ (m.val * (u.val + (N - k % N))) := by
    have hdiv : u.val + (N - k % N) = N * ((u.val + (N - k % N)) / N) +
        (u.val + (N - k % N)) % N := (Nat.div_add_mod _ N).symm
    conv_rhs => rw [hdiv, mul_add, pow_add]
    have : ζ N ^ (m.val * (N * ((u.val + (N - k % N)) / N))) = 1 := by
      have heq : m.val * (N * ((u.val + (N - k % N)) / N)) =
          N * (m.val * ((u.val + (N - k % N)) / N)) := by ring
      rw [heq, pow_mul, ζ_pow_N hN, one_pow]
    rw [this, one_mul]
  rw [hmod, mul_add, pow_add, star_mul']
  have hstar_k : star (ζ N ^ (m.val * (N - k % N))) = ζ N ^ (m.val * k) := by
    have hk_mod : ζ N ^ (m.val * k) = ζ N ^ (m.val * (k % N)) := by
      have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
      conv_lhs => rw [hdiv, mul_add, pow_add]
      have : ζ N ^ (m.val * (N * (k / N))) = 1 := by
        have heq : m.val * (N * (k / N)) = N * (m.val * (k / N)) := by ring
        rw [heq, pow_mul, ζ_pow_N hN, one_pow]
      rw [this, one_mul]
    rw [hk_mod]
    have hprod : ζ N ^ (m.val * (N - k % N)) * ζ N ^ (m.val * (k % N)) = 1 := by
      rw [← pow_add]
      have hle : k % N ≤ N := le_of_lt (Nat.mod_lt k hN)
      have heq : m.val * (N - k % N) + m.val * (k % N) = N * m.val := by
        calc m.val * (N - k % N) + m.val * (k % N)
            = m.val * ((N - k % N) + k % N) := by ring
          _ = m.val * N := by rw [Nat.sub_add_cancel hle]
          _ = N * m.val := by ring
      rw [heq, pow_mul, ζ_pow_N hN, one_pow]
    have hnorm : ‖ζ N ^ (m.val * (N - k % N))‖ = 1 := by rw [norm_pow, norm_ζ, one_pow]
    have hmul_star : star (ζ N ^ (m.val * (N - k % N))) * ζ N ^ (m.val * (N - k % N)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    calc star (ζ N ^ (m.val * (N - k % N)))
        = star (ζ N ^ (m.val * (N - k % N))) * (ζ N ^ (m.val * (N - k % N)) * ζ N ^ (m.val * (k % N))) := by
          rw [hprod, mul_one]
      _ = (star (ζ N ^ (m.val * (N - k % N))) * ζ N ^ (m.val * (N - k % N))) * ζ N ^ (m.val * (k % N)) := by
          ring
      _ = ζ N ^ (m.val * (k % N)) := by rw [hmul_star, one_mul]
  rw [hstar_k]; ring
end OMA.MO313888.FiniteHeisenberg
end Mod_FiniteHeisenbergPoincare

section Mod_HeisenbergDistortion
namespace OMA.MO313888.HeisenbergDistortion
open scoped BigOperators
open OMA.MO313888.VerticalPoincare
open OMA.MO313888.FiniteHeisenberg
abbrev H3F (N : ℕ) := Fin N × Fin N × Fin N
def shiftX {N : ℕ} (hN : 0 < N) (g : H3F N) : H3F N :=
  (⟨(g.1.val + 1) % N, Nat.mod_lt _ hN⟩, g.2.1, g.2.2)
def shiftY {N : ℕ} (hN : 0 < N) (g : H3F N) : H3F N :=
  (g.1, ⟨(g.2.1.val + 1) % N, Nat.mod_lt _ hN⟩, ⟨(g.2.2.val + g.1.val) % N, Nat.mod_lt _ hN⟩)
def shiftZ {N : ℕ} (hN : 0 < N) (k : ℕ) (g : H3F N) : H3F N :=
  (g.1, g.2.1, ⟨(g.2.2.val + k) % N, Nat.mod_lt _ hN⟩)
def succEquiv {N : ℕ} (hN : 0 < N) : Fin N ≃ Fin N where
  toFun a := ⟨(a.val + 1) % N, Nat.mod_lt _ hN⟩
  invFun a := ⟨(a.val + (N - 1)) % N, Nat.mod_lt _ hN⟩
  left_inv a := by
    ext; dsimp
    have ha := a.isLt
    by_cases h : a.val + 1 < N
    · rw [Nat.mod_eq_of_lt h]
      have : a.val + 1 + (N - 1) = a.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have heq : a.val + 1 = N := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      omega
  right_inv a := by
    ext; dsimp
    have ha := a.isLt
    by_cases h : a.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      have : N - 1 + 1 = N := by omega
      rw [this, Nat.mod_self]
    · have hlt : a.val + (N - 1) = N + (a.val - 1) := by omega
      rw [hlt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : a.val - 1 < N)]
      have : a.val - 1 + 1 = a.val := by omega
      rw [this, Nat.mod_eq_of_lt ha]
abbrev FreqSpace (N : ℕ) := EuclideanSpace ℂ (Fin N × Fin N)
noncomputable def opA {N : ℕ} (hN : 0 < N) : FreqSpace N →ₗᵢ[ℂ] FreqSpace N where
  toFun v := WithLp.toLp 2 (fun p => v (succEquiv hN p.1, p.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin N × Fin N => v (succEquiv hN p.1, p.2))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let e : (Fin N × Fin N) ≃ (Fin N × Fin N) := Equiv.prodCongr (succEquiv hN) (Equiv.refl _)
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    change ‖WithLp.toLp 2 (fun p : Fin N × Fin N => v (succEquiv hN p.1, p.2))‖ = ‖v‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Fin N × Fin N => v (succEquiv hN p.1, p.2))),
               norm_nonneg v]
noncomputable def opB {N : ℕ} (hN : 0 < N) (m : Fin N) : FreqSpace N →ₗᵢ[ℂ] FreqSpace N where
  toFun v := WithLp.toLp 2 (fun p => ζ N ^ (m.val * p.1.val) * v (p.1, succEquiv hN p.2))
  map_add' u v := by ext p; simp [mul_add]
  map_smul' c v := by ext p; simp [mul_left_comm]
  norm_map' v := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin N × Fin N =>
        ζ N ^ (m.val * p.1.val) * v (p.1, succEquiv hN p.2))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let e : (Fin N × Fin N) ≃ (Fin N × Fin N) := Equiv.prodCongr (Equiv.refl _) (succEquiv hN)
      exact Fintype.sum_equiv e _ _ (fun p => by
        show ‖ζ N ^ (m.val * p.1.val) * v (e p)‖ ^ 2 = ‖v (e p)‖ ^ 2
        rw [norm_mul, norm_pow, norm_ζ, one_pow, one_mul])
    change ‖WithLp.toLp 2 (fun p : Fin N × Fin N =>
        ζ N ^ (m.val * p.1.val) * v (p.1, succEquiv hN p.2))‖ = ‖v‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Fin N × Fin N =>
                 ζ N ^ (m.val * p.1.val) * v (p.1, succEquiv hN p.2))),
               norm_nonneg v]
lemma ζ_pow_succ_mod {N : ℕ} (hN : 0 < N) (m x : Fin N) :
    ζ N ^ (m.val * ((x.val + 1) % N)) = ζ N ^ (m.val * (x.val + 1)) := by
  have hdiv : x.val + 1 = N * ((x.val + 1) / N) + (x.val + 1) % N := (Nat.div_add_mod _ N).symm
  conv_rhs => rw [hdiv, mul_add, pow_add]
  have : ζ N ^ (m.val * (N * ((x.val + 1) / N))) = 1 := by
    have heq : m.val * (N * ((x.val + 1) / N)) = N * (m.val * ((x.val + 1) / N)) := by ring
    rw [heq, pow_mul, ζ_pow_N hN, one_pow]
  rw [this, one_mul]
lemma opA_opB_comm {N : ℕ} (hN : 0 < N) (m : Fin N) (v : FreqSpace N) :
    opA hN (opB hN m v) = ζ N ^ m.val • opB hN m (opA hN v) := by
  ext p
  show ζ N ^ (m.val * ((p.1.val + 1) % N)) * v (succEquiv hN p.1, succEquiv hN p.2) =
    ζ N ^ m.val * (ζ N ^ (m.val * p.1.val) * v (succEquiv hN p.1, succEquiv hN p.2))
  rw [ζ_pow_succ_mod hN m p.1, mul_add, mul_one, pow_add]
  ring
noncomputable def freqAngle {N : ℕ} (m : Fin N) : ℝ :=
  if 2 * m.val ≤ N then 2 * Real.pi * (m.val : ℝ) / (N : ℝ)
  else 2 * Real.pi * (m.val : ℝ) / (N : ℝ) - 2 * Real.pi
lemma freqAngle_abs_le_pi {N : ℕ} (hN : 0 < N) (m : Fin N) : |freqAngle m| ≤ Real.pi := by
  unfold freqAngle
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hm_lt : (m.val : ℝ) < N := by exact_mod_cast m.isLt
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with h
  · have hnonneg : 0 ≤ 2 * Real.pi * (m.val : ℝ) / (N : ℝ) := by positivity
    rw [abs_of_nonneg hnonneg, div_le_iff₀ hNp]
    have h' : 2 * (m.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    nlinarith
  · push Not at h
    have hnonpos : 2 * Real.pi * (m.val : ℝ) / (N : ℝ) - 2 * Real.pi ≤ 0 := by
      have : 2 * Real.pi * (m.val : ℝ) / (N : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ hNp]; nlinarith
      linarith
    rw [abs_of_nonpos hnonpos]
    have h' : (N : ℝ) < 2 * (m.val : ℝ) := by exact_mod_cast h
    have : Real.pi ≤ 2 * Real.pi * (m.val : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNp]; nlinarith
    linarith
lemma exp_freqAngle {N : ℕ} (m : Fin N) :
    Complex.exp (Complex.I * (freqAngle m : ℂ)) = ζ N ^ m.val := by
  unfold freqAngle
  rw [ζ_pow_eq_exp]
  split_ifs with h
  · rfl
  · push_cast
    have : Complex.I * (2 * (Real.pi : ℂ) * (m.val : ℂ) / (N : ℂ) - 2 * (Real.pi : ℂ)) =
        Complex.I * (2 * (Real.pi : ℂ) * (m.val : ℂ) / (N : ℂ)) - 2 * (Real.pi : ℂ) * Complex.I := by
      ring
    rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
noncomputable def vdft {N : ℕ} (u : H3F N → ℂ) (m : Fin N) : FreqSpace N :=
  WithLp.toLp 2 (fun p => dft (fun z => u (p.1, p.2, z)) m)
lemma vdft_shiftX {N : ℕ} (hN : 0 < N) (u : H3F N → ℂ) (m : Fin N) :
    vdft (fun g => u (shiftX hN g)) m - vdft u m = opA hN (vdft u m) - vdft u m := rfl
lemma vdft_shiftY {N : ℕ} (hN : 0 < N) (u : H3F N → ℂ) (m : Fin N) :
    vdft (fun g => u (shiftY hN g)) m - vdft u m = opB hN m (vdft u m) - vdft u m := by
  ext p
  show dft (fun z => u (p.1, succEquiv hN p.2, ⟨(z.val + p.1.val) % N, Nat.mod_lt _ hN⟩)) m -
      dft (fun z => u (p.1, p.2, z)) m =
    ζ N ^ (m.val * p.1.val) * dft (fun z => u (p.1, succEquiv hN p.2, z)) m -
      dft (fun z => u (p.1, p.2, z)) m
  rw [dft_shift hN (fun z => u (p.1, succEquiv hN p.2, z)) p.1.val m]
lemma vdft_shiftZ {N : ℕ} (hN : 0 < N) (u : H3F N → ℂ) (k : ℕ) (m : Fin N) :
    vdft (fun g => u (shiftZ hN k g)) m - vdft u m =
      (ζ N ^ (m.val * k) - 1) • vdft u m := by
  ext p
  show dft (fun z => u (p.1, p.2, ⟨(z.val + k) % N, Nat.mod_lt _ hN⟩)) m -
      dft (fun z => u (p.1, p.2, z)) m =
    (ζ N ^ (m.val * k) - 1) * dft (fun z => u (p.1, p.2, z)) m
  rw [dft_shift hN (fun z => u (p.1, p.2, z)) k m]
  ring
lemma sum_norm_sq_vdft {N : ℕ} (hN : 0 < N) (u : H3F N → ℂ) :
    ∑ m : Fin N, ‖vdft u m‖ ^ 2 = (N : ℝ) * ∑ g : H3F N, ‖u g‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  calc ∑ p : Fin N × Fin N, ∑ m : Fin N, ‖dft (fun z => u (p.1, p.2, z)) m‖ ^ 2
      = ∑ p : Fin N × Fin N, (N : ℝ) * ∑ z : Fin N, ‖u (p.1, p.2, z)‖ ^ 2 := by
        congr 1; ext p
        exact parseval_fin hN (fun z => u (p.1, p.2, z))
    _ = (N : ℝ) * ∑ p : Fin N × Fin N, ∑ z : Fin N, ‖u (p.1, p.2, z)‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ = (N : ℝ) * ∑ g : H3F N, ‖u g‖ ^ 2 := by
        congr 1
        rw [← Fintype.sum_prod_type']
        let e : (Fin N × Fin N) × Fin N ≃ H3F N := Equiv.prodAssoc _ _ _
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
lemma vdft_sub {N : ℕ} (u v : H3F N → ℂ) (m : Fin N) :
    vdft (fun g => u g - v g) m = vdft u m - vdft v m := by
  ext p
  show (∑ z : Fin N, (u (p.1, p.2, z) - v (p.1, p.2, z)) * star (ζ N ^ (m.val * z.val))) =
    (∑ z : Fin N, u (p.1, p.2, z) * star (ζ N ^ (m.val * z.val))) -
    (∑ z : Fin N, v (p.1, p.2, z) * star (ζ N ^ (m.val * z.val)))
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem discrete_vertical_poincare {N : ℕ} (hN : 0 < N) (K : ℕ) (u : H3F N → ℂ) :
    ∑ k ∈ Finset.Icc 1 K,
        (∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2) / (k : ℝ) ^ 2 ≤
      (288 / Real.sin (1 / 2) ^ 2) *
        (∑ g : H3F N, (‖u (shiftX hN g) - u g‖ ^ 2 + ‖u (shiftY hN g) - u g‖ ^ 2)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hmode : ∀ m : Fin N,
      (∑ k ∈ Finset.Icc 1 K,
          ‖(1 : ℂ) - ζ N ^ (m.val * k)‖ ^ 2 / (k : ℝ) ^ 2) * ‖vdft u m‖ ^ 2 ≤
        (288 / Real.sin (1 / 2) ^ 2) *
          (‖opA hN (vdft u m) - vdft u m‖ ^ 2 + ‖opB hN m (vdft u m) - vdft u m‖ ^ 2) := by
    intro m
    have hcomm : ∀ v : FreqSpace N,
        opA hN (opB hN m v) = Complex.exp (Complex.I * (freqAngle m : ℂ)) • opB hN m (opA hN v) := by
      intro v; rw [exp_freqAngle]; exact opA_opB_comm hN m v
    have h := single_freq_vertical_ineq (opA hN) (opB hN m) (freqAngle m)
      (freqAngle_abs_le_pi hN m) hcomm K (vdft u m)
    have hpow : ∀ k : ℕ,
        Complex.exp (Complex.I * ((k : ℝ) * (freqAngle m : ℂ))) = ζ N ^ (m.val * k) := by
      intro k
      have heq : Complex.I * ((k : ℝ) * (freqAngle m : ℂ)) =
          (k : ℕ) * (Complex.I * (freqAngle m : ℂ)) := by push_cast; ring
      rw [heq, Complex.exp_nat_mul, exp_freqAngle, ← pow_mul]
    simpa only [hpow] using h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hmode m)
  have hlhs : ∑ m : Fin N,
      (∑ k ∈ Finset.Icc 1 K, ‖(1 : ℂ) - ζ N ^ (m.val * k)‖ ^ 2 / (k : ℝ) ^ 2) * ‖vdft u m‖ ^ 2 =
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
        (∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2) / (k : ℝ) ^ 2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; ext k
    rw [show (N : ℝ) * ((∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2) / (k : ℝ) ^ 2) =
      ((N : ℝ) * ∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2) / (k : ℝ) ^ 2 by ring]
    rw [← sum_norm_sq_vdft hN (fun g => u (shiftZ hN k g) - u g), Finset.sum_div]
    congr 1; ext m
    rw [vdft_sub, vdft_shiftZ, norm_smul, mul_pow, norm_sub_rev (ζ N ^ (m.val * k)) 1]
    ring
  have hrhs : ∑ m : Fin N,
      (288 / Real.sin (1 / 2) ^ 2) *
        (‖opA hN (vdft u m) - vdft u m‖ ^ 2 + ‖opB hN m (vdft u m) - vdft u m‖ ^ 2) =
      (N : ℝ) * ((288 / Real.sin (1 / 2) ^ 2) *
        (∑ g : H3F N, (‖u (shiftX hN g) - u g‖ ^ 2 + ‖u (shiftY hN g) - u g‖ ^ 2))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hA : ∑ m : Fin N, ‖opA hN (vdft u m) - vdft u m‖ ^ 2 =
        (N : ℝ) * ∑ g : H3F N, ‖u (shiftX hN g) - u g‖ ^ 2 := by
      rw [← sum_norm_sq_vdft hN (fun g => u (shiftX hN g) - u g)]
      congr 1; ext m
      rw [vdft_sub, vdft_shiftX]
    have hB : ∑ m : Fin N, ‖opB hN m (vdft u m) - vdft u m‖ ^ 2 =
        (N : ℝ) * ∑ g : H3F N, ‖u (shiftY hN g) - u g‖ ^ 2 := by
      rw [← sum_norm_sq_vdft hN (fun g => u (shiftY hN g) - u g)]
      congr 1; ext m
      rw [vdft_sub, vdft_shiftY]
    rw [hA, hB, Finset.sum_add_distrib]
    ring
  rw [hlhs, hrhs] at hsum
  exact le_of_mul_le_mul_left hsum hNp
theorem discrete_vertical_poincare_euclidean {N d : ℕ} (hN : 0 < N) (K : ℕ)
    (f : H3F N → EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ Finset.Icc 1 K,
        (∑ g : H3F N, ‖f (shiftZ hN k g) - f g‖ ^ 2) / (k : ℝ) ^ 2 ≤
      (288 / Real.sin (1 / 2) ^ 2) *
        (∑ g : H3F N, (‖f (shiftX hN g) - f g‖ ^ 2 + ‖f (shiftY hN g) - f g‖ ^ 2)) := by
  have hcoord : ∀ r : Fin d,
      ∑ k ∈ Finset.Icc 1 K,
          (∑ g : H3F N, ‖((f (shiftZ hN k g) r - f g r : ℝ) : ℂ)‖ ^ 2) / (k : ℝ) ^ 2 ≤
        (288 / Real.sin (1 / 2) ^ 2) *
          (∑ g : H3F N, (‖((f (shiftX hN g) r - f g r : ℝ) : ℂ)‖ ^ 2 +
                         ‖((f (shiftY hN g) r - f g r : ℝ) : ℂ)‖ ^ 2)) := by
    intro r
    simpa only [Complex.ofReal_sub] using discrete_vertical_poincare hN K (fun g => ((f g r : ℝ) : ℂ))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hcoord r)
  have hlhs : ∑ r : Fin d, ∑ k ∈ Finset.Icc 1 K,
      (∑ g : H3F N, ‖((f (shiftZ hN k g) r - f g r : ℝ) : ℂ)‖ ^ 2) / (k : ℝ) ^ 2 =
      ∑ k ∈ Finset.Icc 1 K,
        (∑ g : H3F N, ‖f (shiftZ hN k g) - f g‖ ^ 2) / (k : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    congr 1; ext k
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    congr 1; ext g
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext r
    show ‖((f (shiftZ hN k g) r - f g r : ℝ) : ℂ)‖ ^ 2 = ‖f (shiftZ hN k g) r - f g r‖ ^ 2
    rw [Complex.norm_real]
  have hrhs : ∑ r : Fin d, (288 / Real.sin (1 / 2) ^ 2) *
      (∑ g : H3F N, (‖((f (shiftX hN g) r - f g r : ℝ) : ℂ)‖ ^ 2 +
                     ‖((f (shiftY hN g) r - f g r : ℝ) : ℂ)‖ ^ 2)) =
      (288 / Real.sin (1 / 2) ^ 2) *
        (∑ g : H3F N, (‖f (shiftX hN g) - f g‖ ^ 2 + ‖f (shiftY hN g) - f g‖ ^ 2)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    congr 1; ext g
    rw [Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    congr 1
    · congr 1; ext r
      show ‖((f (shiftX hN g) r - f g r : ℝ) : ℂ)‖ ^ 2 = ‖f (shiftX hN g) r - f g r‖ ^ 2
      rw [Complex.norm_real]
    · congr 1; ext r
      show ‖((f (shiftY hN g) r - f g r : ℝ) : ℂ)‖ ^ 2 = ‖f (shiftY hN g) r - f g r‖ ^ 2
      rw [Complex.norm_real]
  rwa [hlhs, hrhs] at hsum
theorem heisenberg_distortion_lower_bound {N d : ℕ} (hN : 0 < N) (K : ℕ)
    (f : H3F N → EuclideanSpace ℝ (Fin d)) {lower upper : ℝ}
    (hlower : 0 ≤ lower) (hupper : 0 ≤ upper)
    (hX : ∀ g : H3F N, ‖f (shiftX hN g) - f g‖ ≤ upper)
    (hY : ∀ g : H3F N, ‖f (shiftY hN g) - f g‖ ≤ upper)
    (hZ : ∀ k ∈ Finset.Icc 1 K, ∀ g : H3F N,
      lower * Real.sqrt (k : ℝ) ≤ ‖f (shiftZ hN k g) - f g‖) :
    lower ^ 2 * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ≤
      (576 / Real.sin (1 / 2) ^ 2) * upper ^ 2 := by
  have hpoinc := discrete_vertical_poincare_euclidean hN K f
  have hcard_pos : (0 : ℝ) < (Fintype.card (H3F N) : ℝ) := by
    have : 0 < Fintype.card (H3F N) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hlo : (Fintype.card (H3F N) : ℝ) *
      (lower ^ 2 * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ))) ≤
      ∑ k ∈ Finset.Icc 1 K,
        (∑ g : H3F N, ‖f (shiftZ hN k g) - f g‖ ^ 2) / (k : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk_pos : (0 : ℝ) < k := by
      have := (Finset.mem_Icc.mp hk).1
      positivity
    have hinner : (Fintype.card (H3F N) : ℝ) * (lower ^ 2 * (k : ℝ)) ≤
        ∑ g : H3F N, ‖f (shiftZ hN k g) - f g‖ ^ 2 := by
      calc (Fintype.card (H3F N) : ℝ) * (lower ^ 2 * (k : ℝ))
          = ∑ _g : H3F N, lower ^ 2 * (k : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g : H3F N, ‖f (shiftZ hN k g) - f g‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro g _
            have h1 := hZ k hk g
            have hsq := pow_le_pow_left₀ (by positivity) h1 2
            rw [mul_pow, Real.sq_sqrt (le_of_lt hk_pos)] at hsq
            exact hsq
    calc (Fintype.card (H3F N) : ℝ) * (lower ^ 2 * ((1 : ℝ) / (k : ℝ)))
        = ((Fintype.card (H3F N) : ℝ) * (lower ^ 2 * (k : ℝ))) / (k : ℝ) ^ 2 := by field_simp
      _ ≤ (∑ g : H3F N, ‖f (shiftZ hN k g) - f g‖ ^ 2) / (k : ℝ) ^ 2 := by gcongr
  have hhi : (288 / Real.sin (1 / 2) ^ 2) *
      (∑ g : H3F N, (‖f (shiftX hN g) - f g‖ ^ 2 + ‖f (shiftY hN g) - f g‖ ^ 2)) ≤
      (Fintype.card (H3F N) : ℝ) * ((576 / Real.sin (1 / 2) ^ 2) * upper ^ 2) := by
    have hinner : ∑ g : H3F N, (‖f (shiftX hN g) - f g‖ ^ 2 + ‖f (shiftY hN g) - f g‖ ^ 2) ≤
        (Fintype.card (H3F N) : ℝ) * (2 * upper ^ 2) := by
      calc ∑ g : H3F N, (‖f (shiftX hN g) - f g‖ ^ 2 + ‖f (shiftY hN g) - f g‖ ^ 2)
          ≤ ∑ _g : H3F N, (upper ^ 2 + upper ^ 2) := by
            apply Finset.sum_le_sum
            intro g _
            have hx := pow_le_pow_left₀ (norm_nonneg _) (hX g) 2
            have hy := pow_le_pow_left₀ (norm_nonneg _) (hY g) 2
            linarith
        _ = (Fintype.card (H3F N) : ℝ) * (2 * upper ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hC_pos : 0 ≤ (288 : ℝ) / Real.sin (1 / 2) ^ 2 := by positivity
    calc (288 / Real.sin (1 / 2) ^ 2) *
          (∑ g : H3F N, (‖f (shiftX hN g) - f g‖ ^ 2 + ‖f (shiftY hN g) - f g‖ ^ 2))
        ≤ (288 / Real.sin (1 / 2) ^ 2) * ((Fintype.card (H3F N) : ℝ) * (2 * upper ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner hC_pos
      _ = (Fintype.card (H3F N) : ℝ) * ((576 / Real.sin (1 / 2) ^ 2) * upper ^ 2) := by ring
  exact le_of_mul_le_mul_left (le_trans hlo (le_trans hpoinc hhi)) hcard_pos
lemma harmonic_sum_dyadic (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      calc (1 : ℝ) / 2
          = ∑ _k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
              rw [Nat.card_Icc]
              have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
              omega
            rw [hcard]
            have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
            push_cast
            field_simp
            ring
        _ ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Finset.mem_Icc] at hk
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
            have hk_le : (k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hk.2
            exact one_div_le_one_div_of_le hk_pos hk_le
    push_cast
    linarith
theorem no_bounded_distortion_heisenberg (D : ℝ) (_hD : 0 < D) :
    ∃ K : ℕ, ∀ (N d : ℕ) (hN : 0 < N) (f : H3F N → EuclideanSpace ℝ (Fin d))
      (lower upper : ℝ), 0 < lower → 0 < upper → upper / lower < D →
      (∀ g : H3F N, ‖f (shiftX hN g) - f g‖ ≤ upper) →
      (∀ g : H3F N, ‖f (shiftY hN g) - f g‖ ≤ upper) →
      (∀ k ∈ Finset.Icc 1 K, ∀ g : H3F N,
        lower * Real.sqrt (k : ℝ) ≤ ‖f (shiftZ hN k g) - f g‖) → False := by
  let C : ℝ := 576 / Real.sin (1 / 2) ^ 2
  let m : ℕ := ⌈2 * C * D ^ 2⌉₊
  refine ⟨2 ^ m, fun N d hN f lower upper hlo hup hdist hX hY hZ => ?_⟩
  have hbd := heisenberg_distortion_lower_bound hN (2 ^ m) f (le_of_lt hlo) (le_of_lt hup) hX hY hZ
  have hharm := harmonic_sum_dyadic m
  have hC_pos : 0 < C := by
    dsimp [C]
    have hsin : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    positivity
  have hD_sq : upper ^ 2 < D ^ 2 * lower ^ 2 := by
    have : upper < D * lower := (div_lt_iff₀ hlo).mp hdist
    nlinarith
  have hm_ge : C * D ^ 2 ≤ (m : ℝ) / 2 := by
    have := Nat.le_ceil (2 * C * D ^ 2)
    linarith
  have hlo_sq : 0 < lower ^ 2 := by positivity
  nlinarith
end OMA.MO313888.HeisenbergDistortion
end Mod_HeisenbergDistortion

section Mod_RicciCurvature
namespace OMA.MO313888.RicciBounds
noncomputable def U (r : ℝ) : ℝ := 1 + r ^ 2
noncomputable def L (r : ℝ) : ℝ := 100 + Real.log (U r)
noncomputable def v (r : ℝ) : ℝ := r ^ 2 / U r
noncomputable def q (r : ℝ) : ℝ := 1 / (4 * L r)
noncomputable def h (r : ℝ) : ℝ := 1 + 3 / (2 * L r)
noncomputable def dq (r : ℝ) : ℝ := 2 * q r / L r
noncomputable def dh (r : ℝ) : ℝ := 2 * (h r - 1) / L r
noncomputable def A (m : ℕ) (r : ℝ) : ℝ := 2 * (m : ℝ) * q r + h r
lemma U_pos (r : ℝ) : 0 < U r := by unfold U; positivity
lemma U_ge_one (r : ℝ) : 1 ≤ U r := by unfold U; nlinarith [sq_nonneg r]
lemma L_ge_100 (r : ℝ) : 100 ≤ L r := by
  unfold L
  linarith [Real.log_nonneg (U_ge_one r)]
lemma L_pos (r : ℝ) : 0 < L r := by linarith [L_ge_100 r]
lemma v_nonneg (r : ℝ) : 0 ≤ v r := by
  unfold v; exact div_nonneg (sq_nonneg r) (le_of_lt (U_pos r))
lemma v_lt_one (r : ℝ) : v r < 1 := by
  unfold v U
  rw [div_lt_one (by positivity)]
  linarith
lemma q_pos (r : ℝ) : 0 < q r := by
  unfold q; have := L_pos r; positivity
lemma q_le (r : ℝ) : q r ≤ 1 / 400 := by
  unfold q
  have hL := L_ge_100 r
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith
lemma h_pos (r : ℝ) : 0 < h r := by
  unfold h; have := L_pos r; positivity
lemma h_ge_one (r : ℝ) : 1 ≤ h r := by
  unfold h; have := L_pos r; linarith [show (0 : ℝ) < 3 / (2 * L r) by positivity]
lemma h_le (r : ℝ) : h r ≤ 1 + 3 / 200 := by
  unfold h
  have hL := L_ge_100 r
  have : 3 / (2 * L r) ≤ 3 / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith
lemma dq_nonneg (r : ℝ) : 0 ≤ dq r := by
  unfold dq; exact div_nonneg (by linarith [q_pos r]) (le_of_lt (L_pos r))
lemma dq_le (r : ℝ) : dq r ≤ 2 / 100 * q r := by
  unfold dq
  have hL := L_ge_100 r
  have hq := q_pos r
  rw [div_le_iff₀ (L_pos r)]
  nlinarith
lemma dq_le_const (r : ℝ) : dq r ≤ 5 / 100000 := by
  have := dq_le r
  have := q_le r
  linarith
lemma dh_nonneg (r : ℝ) : 0 ≤ dh r := by
  unfold dh
  exact div_nonneg (by linarith [h_ge_one r]) (le_of_lt (L_pos r))
lemma dh_le (r : ℝ) : dh r ≤ 2 / 100 * h r := by
  unfold dh
  have hL := L_ge_100 r
  have hh := h_ge_one r
  rw [div_le_iff₀ (L_pos r)]
  nlinarith
lemma dh_le_const (r : ℝ) : dh r ≤ 3 / 10000 := by
  unfold dh h
  have hL := L_ge_100 r
  have hsimp : 2 * (1 + 3 / (2 * L r) - 1) / L r = 3 / L r ^ 2 := by
    field_simp; ring
  rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
lemma A_le (m : ℕ) (hm : m ≤ 2) (r : ℝ) : A m r ≤ 1.025 := by
  unfold A
  have hq := q_le r
  have hqp := q_pos r
  have hh := h_le r
  have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  nlinarith
lemma tangential_warping_lower {m p : ℕ} (hm : m ≤ 2) (hp : 9 ≤ p) (r : ℝ)
    {Q dQ : ℝ} (hQ : 0 < Q) (hdQ_lo : 0 ≤ dQ) (hdQ_hi : dQ ≤ 2 / 100 * Q) :
    2.45 * Q ≤ ((p : ℝ) + 1) * Q - ((2 + (p : ℝ) / 2 + A m r) * Q + dQ) * v r := by
  have hA := A_le m hm r
  have hv0 := v_nonneg r
  have hv1 := v_lt_one r
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hA_nonneg : 0 ≤ A m r := by
    unfold A
    have h1 : 0 ≤ 2 * (m : ℝ) * q r := mul_nonneg (by positivity) (le_of_lt (q_pos r))
    linarith [h_pos r]
  have hcoeff_pos : 0 ≤ (2 + (p : ℝ) / 2 + A m r) * Q + dQ := by nlinarith
  have hsub_le : ((2 + (p : ℝ) / 2 + A m r) * Q + dQ) * v r ≤
      (2 + (p : ℝ) / 2 + A m r) * Q + dQ := by
    nlinarith
  nlinarith
theorem horizontal_ricci_pos {m p : ℕ} (hm : m ≤ 2) (hp : 9 ≤ p) (r : ℝ) :
    0 < ((p : ℝ) + 1) * q r - ((2 + (p : ℝ) / 2 + A m r) * q r + dq r) * v r - q r / 2 := by
  have h1 := tangential_warping_lower hm hp r (q_pos r) (dq_nonneg r) (dq_le r)
  linarith [q_pos r]
theorem central_ricci_pos {m p : ℕ} (hm : m ≤ 2) (hp : 9 ≤ p) (r : ℝ) :
    0 < ((p : ℝ) + 1) * h r - ((2 + (p : ℝ) / 2 + A m r) * h r + dh r) * v r := by
  have h1 := tangential_warping_lower hm hp r (h_pos r) (dh_nonneg r) (dh_le r)
  linarith [h_pos r]
theorem sphere_ricci_pos (r : ℝ) : 0 < (3 : ℝ) / 2 - 5 * v r / 4 := by
  linarith [v_lt_one r]
theorem radial_ricci_pos {m p : ℕ} (hm : m ≤ 2) (hp : 9 ≤ p) (r : ℝ) :
    0 < (p : ℝ) / 4 - 2 * (m : ℝ) * (q r + q r ^ 2 + dq r) - (h r + h r ^ 2 + dh r) := by
  have hq := q_le r
  have hqp := q_pos r
  have hdq := dq_le_const r
  have hdqp := dq_nonneg r
  have hh := h_le r
  have hhp := h_pos r
  have hdh := dh_le_const r
  have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hq_sum : q r + q r ^ 2 + dq r ≤ 0.0026 := by nlinarith
  have hh_sum : h r + h r ^ 2 + dh r ≤ 2.046 := by nlinarith
  have hterm_q : 2 * (m : ℝ) * (q r + q r ^ 2 + dq r) ≤ 0.0104 := by nlinarith
  nlinarith
end OMA.MO313888.RicciBounds
end Mod_RicciCurvature

section Mod_ColbrookManifold
namespace OMA.MO313888.Colbrook
open Bundle Manifold Set MeasureTheory Filter
open scoped BigOperators Bundle ContDiff ENNReal Topology
noncomputable section
abbrev E13 := EuclideanSpace ℝ (Fin 13)
def baseIdx (i : Fin 10) : Fin 13 := ⟨i.val, by omega⟩
def idxX : Fin 13 := ⟨10, by omega⟩
def idxY : Fin 13 := ⟨11, by omega⟩
def idxZ : Fin 13 := ⟨12, by omega⟩
def coordCLM (i : Fin 13) : E13 →L[ℝ] ℝ :=
  EuclideanSpace.proj i
@[simp] lemma coordCLM_apply (i : Fin 13) (v : E13) : coordCLM i v = v i := rfl
def radSq (q : E13) : ℝ := ∑ i : Fin 10, (q (baseIdx i)) ^ 2
def baseU (q : E13) : ℝ := 1 + radSq q
def baseL (q : E13) : ℝ := 100 + Real.log (baseU q)
def wSph (q : E13) : ℝ := (baseU q) ^ (-(1 : ℝ) / 2)
def wAxis (q : E13) : ℝ := 1 / (Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)))
def wHoriz (q : E13) : ℝ := (baseL q) ^ (-(1 : ℝ) / 8)
def wCent (q : E13) : ℝ :=
  (1 / 2 : ℝ) * ((baseU q) ^ (-(1 : ℝ) / 2) * (baseL q) ^ (-(3 : ℝ) / 4))
lemma radSq_nonneg (q : E13) : 0 ≤ radSq q :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
lemma baseU_ge_one (q : E13) : 1 ≤ baseU q := by
  unfold baseU; linarith [radSq_nonneg q]
lemma baseU_pos (q : E13) : 0 < baseU q :=
  lt_of_lt_of_le zero_lt_one (baseU_ge_one q)
lemma baseL_ge_100 (q : E13) : 100 ≤ baseL q := by
  unfold baseL; linarith [Real.log_nonneg (baseU_ge_one q)]
lemma baseL_pos (q : E13) : 0 < baseL q := by linarith [baseL_ge_100 q]
lemma wSph_pos (q : E13) : 0 < wSph q :=
  Real.rpow_pos_of_pos (baseU_pos q) _
lemma wAxis_pos (q : E13) : 0 < wAxis q := by
  unfold wAxis
  have h : 0 < Real.sqrt (baseU q) := Real.sqrt_pos_of_pos (baseU_pos q)
  positivity
lemma wHoriz_pos (q : E13) : 0 < wHoriz q :=
  Real.rpow_pos_of_pos (baseL_pos q) _
lemma wCent_pos (q : E13) : 0 < wCent q := by
  unfold wCent
  have hU := Real.rpow_pos_of_pos (baseU_pos q) (-(1 : ℝ) / 2)
  have hL := Real.rpow_pos_of_pos (baseL_pos q) (-(3 : ℝ) / 4)
  positivity
lemma contDiff_radSq : ContDiff ℝ ∞ radSq := by
  unfold radSq
  apply ContDiff.sum
  intro i _
  exact (coordCLM (baseIdx i)).contDiff.pow 2
lemma contDiff_baseU : ContDiff ℝ ∞ baseU := by
  unfold baseU
  exact contDiff_const.add contDiff_radSq
lemma contDiff_baseL : ContDiff ℝ ∞ baseL := by
  unfold baseL
  exact contDiff_const.add (contDiff_baseU.log (fun q => (baseU_pos q).ne'))
lemma contDiff_wSph : ContDiff ℝ ∞ wSph := by
  unfold wSph
  exact contDiff_baseU.rpow_const_of_ne (fun q => (baseU_pos q).ne')
lemma contDiff_wAxis : ContDiff ℝ ∞ wAxis := by
  unfold wAxis
  have hsqrt : ContDiff ℝ ∞ (fun q => Real.sqrt (baseU q)) :=
    contDiff_baseU.sqrt (fun q => (baseU_pos q).ne')
  exact contDiff_const.div (hsqrt.mul (contDiff_const.add hsqrt)) (fun q => by
    have h : 0 < Real.sqrt (baseU q) := Real.sqrt_pos_of_pos (baseU_pos q)
    positivity)
lemma contDiff_wHoriz : ContDiff ℝ ∞ wHoriz := by
  unfold wHoriz
  exact contDiff_baseL.rpow_const_of_ne (fun q => (baseL_pos q).ne')
lemma contDiff_wCent : ContDiff ℝ ∞ wCent := by
  unfold wCent
  exact contDiff_const.mul
    ((contDiff_baseU.rpow_const_of_ne (fun q => (baseU_pos q).ne')).mul
      (contDiff_baseL.rpow_const_of_ne (fun q => (baseL_pos q).ne')))
def metricMatrix (q : E13) : Matrix (Fin 13) (Fin 13) ℝ :=
  fun i j =>
    (if i.val < 10 ∧ j.val < 10 then
      (if i = j then wSph q else 0) + wAxis q * q i * q j
    else 0) +
    (if i = idxX ∧ j = idxX then (wHoriz q) ^ 2 else 0) +
    (if i = idxY ∧ j = idxY then (wHoriz q) ^ 2 + (wCent q) ^ 2 * (q idxX) ^ 2 else 0) +
    (if i = idxZ ∧ j = idxZ then (wCent q) ^ 2 else 0) +
    (if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent q) ^ 2 * q idxX else 0)
lemma contDiff_metricMatrix (i j : Fin 13) :
    ContDiff ℝ ∞ (fun q => metricMatrix q i j) := by
  unfold metricMatrix
  have h1 : ContDiff ℝ ∞ (fun q =>
      if i.val < 10 ∧ j.val < 10 then (if i = j then wSph q else 0) + wAxis q * q i * q j else 0) := by
    by_cases h : i.val < 10 ∧ j.val < 10
    · simp only [h, and_self, ↓reduceIte]
      have ha : ContDiff ℝ ∞ (fun q => if i = j then wSph q else 0) := by
        split_ifs <;> [exact contDiff_wSph; exact contDiff_const]
      exact ha.add ((contDiff_wAxis.mul (coordCLM i).contDiff).mul (coordCLM j).contDiff)
    · simp only [h, ↓reduceIte]; exact contDiff_const
  have h2 : ContDiff ℝ ∞ (fun q => if i = idxX ∧ j = idxX then (wHoriz q) ^ 2 else 0) := by
    split_ifs <;> [exact contDiff_wHoriz.pow 2; exact contDiff_const]
  have h3 : ContDiff ℝ ∞ (fun q => if i = idxY ∧ j = idxY then (wHoriz q) ^ 2 + (wCent q) ^ 2 * (q idxX) ^ 2 else 0) := by
    split_ifs <;> [exact (contDiff_wHoriz.pow 2).add ((contDiff_wCent.pow 2).mul ((coordCLM idxX).contDiff.pow 2)); exact contDiff_const]
  have h4 : ContDiff ℝ ∞ (fun q => if i = idxZ ∧ j = idxZ then (wCent q) ^ 2 else 0) := by
    split_ifs <;> [exact contDiff_wCent.pow 2; exact contDiff_const]
  have h5 : ContDiff ℝ ∞ (fun q => if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent q) ^ 2 * q idxX else 0) := by
    split_ifs <;> [exact ((contDiff_wCent.pow 2).neg).mul (coordCLM idxX).contDiff; exact contDiff_const]
  exact (((h1.add h2).add h3).add h4).add h5
def basisBilin (i j : Fin 13) : E13 →L[ℝ] E13 →L[ℝ] ℝ :=
  (coordCLM i).smulRight (coordCLM j)
@[simp] lemma basisBilin_apply (i j : Fin 13) (v w : E13) :
    basisBilin i j v w = v i * w j := rfl
def metricTensor (q : E13) : E13 →L[ℝ] E13 →L[ℝ] ℝ :=
  ∑ i : Fin 13, ∑ j : Fin 13, metricMatrix q i j • basisBilin i j
lemma metricTensor_apply_sum (q v w : E13) :
    metricTensor q v w = ∑ i : Fin 13, ∑ j : Fin 13, metricMatrix q i j * v i * w j := by
  simp only [metricTensor, sum_apply, smul_apply, smul_eq_mul, basisBilin_apply, mul_assoc]
def radCov (q v : E13) : ℝ := ∑ i : Fin 10, q (baseIdx i) * v (baseIdx i)
lemma metricTensor_apply (q v w : E13) :
    metricTensor q v w =
      wSph q * (∑ i : Fin 10, v (baseIdx i) * w (baseIdx i)) +
      wAxis q * (radCov q v * radCov q w) +
      (wHoriz q) ^ 2 * (v idxX * w idxX + v idxY * w idxY) +
      (wCent q) ^ 2 * ((v idxZ - q idxX * v idxY) * (w idxZ - q idxX * w idxY)) := by
  rw [metricTensor_apply_sum]
  have hmat : ∀ i j : Fin 13, metricMatrix q i j * v i * w j =
      (if i.val < 10 ∧ j.val < 10 then
        (if i = j then wSph q * (v i * w j) else 0) +
        wAxis q * ((q i * v i) * (q j * w j))
      else 0) +
      (if i = idxX ∧ j = idxX then (wHoriz q) ^ 2 * (v idxX * w idxX) else 0) +
      (if i = idxY ∧ j = idxY then ((wHoriz q) ^ 2 + (wCent q) ^ 2 * (q idxX) ^ 2) * (v idxY * w idxY) else 0) +
      (if i = idxZ ∧ j = idxZ then (wCent q) ^ 2 * (v idxZ * w idxZ) else 0) +
      (if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent q) ^ 2 * q idxX * (v i * w j) else 0) := by
    intro i j
    unfold metricMatrix
    split_ifs <;> simp_all <;> ring
  simp_rw [hmat, Finset.sum_add_distrib]
  have hs_base : ∑ i : Fin 13, ∑ j : Fin 13,
      (if i.val < 10 ∧ j.val < 10 then
        (if i = j then wSph q * (v i * w j) else 0) +
        wAxis q * ((q i * v i) * (q j * w j))
      else 0) =
      wSph q * (∑ i : Fin 10, v (baseIdx i) * w (baseIdx i)) +
      wAxis q * (radCov q v * radCov q w) := by
    have hsplit_inner : ∀ i : Fin 13,
        ∑ j : Fin 13, (if i.val < 10 ∧ j.val < 10 then
          (if i = j then wSph q * (v i * w j) else 0) +
          wAxis q * ((q i * v i) * (q j * w j)) else 0) =
        if i.val < 10 then
          wSph q * (v i * w i) + wAxis q * ((q i * v i) * radCov q w)
        else 0 := by
      intro i
      by_cases hi : i.val < 10
      · simp only [hi, true_and, ↓reduceIte]
        have hsum_j : ∑ j : Fin 13, (if j.val < 10 then
            (if i = j then wSph q * (v i * w j) else 0) +
            wAxis q * ((q i * v i) * (q j * w j)) else 0) =
          ∑ j : Fin 10, ((if i = baseIdx j then wSph q * (v i * w (baseIdx j)) else 0) +
            wAxis q * ((q i * v i) * (q (baseIdx j) * w (baseIdx j)))) := by
          rw [← Finset.sum_filter]
          symm
          apply Finset.sum_nbij baseIdx
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
          · intro a _ b _ h; exact Fin.ext (by simpa [baseIdx] using congrArg Fin.val h)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro j _; rfl
        rw [hsum_j, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp [baseIdx]
          · intro j _ hj; simp [show i ≠ baseIdx j from fun h => hj (Fin.ext (by simpa [baseIdx] using (congrArg Fin.val h).symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [radCov, ← Finset.mul_sum]
      · simp [hi]
    simp_rw [hsplit_inner]
    have hsum_i : ∑ i : Fin 13, (if i.val < 10 then
        wSph q * (v i * w i) + wAxis q * ((q i * v i) * radCov q w) else 0) =
      ∑ i : Fin 10, (wSph q * (v (baseIdx i) * w (baseIdx i)) +
        wAxis q * ((q (baseIdx i) * v (baseIdx i)) * radCov q w)) := by
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_nbij baseIdx
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ h; exact Fin.ext (by simpa [baseIdx] using congrArg Fin.val h)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro i _; rfl
    rw [hsum_i, Finset.sum_add_distrib]
    simp only [radCov, ← Finset.mul_sum, ← Finset.sum_mul]
  have hs_x : ∑ i : Fin 13, ∑ j : Fin 13,
      (if i = idxX ∧ j = idxX then (wHoriz q) ^ 2 * (v idxX * w idxX) else 0) =
      (wHoriz q) ^ 2 * (v idxX * w idxX) := by
    simp [ite_and]
  have hs_y : ∑ i : Fin 13, ∑ j : Fin 13,
      (if i = idxY ∧ j = idxY then ((wHoriz q) ^ 2 + (wCent q) ^ 2 * (q idxX) ^ 2) * (v idxY * w idxY) else 0) =
      ((wHoriz q) ^ 2 + (wCent q) ^ 2 * (q idxX) ^ 2) * (v idxY * w idxY) := by
    simp [ite_and]
  have hs_z : ∑ i : Fin 13, ∑ j : Fin 13,
      (if i = idxZ ∧ j = idxZ then (wCent q) ^ 2 * (v idxZ * w idxZ) else 0) =
      (wCent q) ^ 2 * (v idxZ * w idxZ) := by
    simp [ite_and]
  have hs_yz : ∑ i : Fin 13, ∑ j : Fin 13,
      (if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent q) ^ 2 * q idxX * (v i * w j) else 0) =
      -(wCent q) ^ 2 * q idxX * (v idxY * w idxZ + v idxZ * w idxY) := by
    have hneq : idxY ≠ idxZ := by decide
    have hinner : ∀ i : Fin 13,
        ∑ j : Fin 13, (if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent q) ^ 2 * q idxX * (v i * w j) else 0) =
        (if i = idxY then -(wCent q) ^ 2 * q idxX * (v idxY * w idxZ) else 0) +
        (if i = idxZ then -(wCent q) ^ 2 * q idxX * (v idxZ * w idxY) else 0) := by
      intro i
      by_cases hy : i = idxY
      · subst hy; simp [hneq, Finset.sum_ite_eq']
      · by_cases hz : i = idxZ
        · subst hz; simp [hneq.symm, Finset.sum_ite_eq']
        · simp [hy, hz]
    simp_rw [hinner, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hs_base, hs_x, hs_y, hs_z, hs_yz]
  ring
lemma metricTensor_symm (q v w : E13) :
    metricTensor q v w = metricTensor q w v := by
  simp only [metricTensor_apply]
  have hsum : (∑ i : Fin 10, v (baseIdx i) * w (baseIdx i)) =
      ∑ i : Fin 10, w (baseIdx i) * v (baseIdx i) :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hsum]; ring
lemma metricTensor_self (q v : E13) :
    metricTensor q v v =
      wSph q * (∑ i : Fin 10, (v (baseIdx i)) ^ 2) +
      wAxis q * (radCov q v) ^ 2 +
      (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) +
      (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 := by
  simp only [metricTensor_apply, sq]
lemma metricTensor_self_nonneg (q v : E13) : 0 ≤ metricTensor q v v := by
  rw [metricTensor_self]
  have h1 := wSph_pos q
  have h2 := wAxis_pos q
  have h3 := sq_nonneg (wHoriz q)
  have h4 := sq_nonneg (wCent q)
  have hs : 0 ≤ ∑ i : Fin 10, (v (baseIdx i)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  positivity
lemma metricTensor_self_pos (q v : E13) (hv : v ≠ 0) : 0 < metricTensor q v v := by
  have hnn := metricTensor_self_nonneg q v
  refine lt_of_le_of_ne hnn ?_
  intro heq
  apply hv
  have h0 : metricTensor q v v = 0 := heq.symm
  rw [metricTensor_self] at h0
  have h1 := wSph_pos q
  have h2 := wAxis_pos q
  have h3 : 0 < (wHoriz q) ^ 2 := pow_pos (wHoriz_pos q) 2
  have h4 : 0 < (wCent q) ^ 2 := pow_pos (wCent_pos q) 2
  have hs : 0 ≤ ∑ i : Fin 10, (v (baseIdx i)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ht1 : wSph q * (∑ i : Fin 10, (v (baseIdx i)) ^ 2) = 0 := by
    nlinarith [sq_nonneg (radCov q v), sq_nonneg (v idxX), sq_nonneg (v idxY), sq_nonneg (v idxZ - q idxX * v idxY)]
  have ht3 : (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) = 0 := by
    nlinarith [sq_nonneg (radCov q v), sq_nonneg (v idxZ - q idxX * v idxY)]
  have ht4 : (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 = 0 := by
    nlinarith [sq_nonneg (radCov q v), sq_nonneg (v idxX), sq_nonneg (v idxY)]
  have hsum0 : ∑ i : Fin 10, (v (baseIdx i)) ^ 2 = 0 := (mul_eq_zero.mp ht1).resolve_left h1.ne'
  have hxy0 : (v idxX) ^ 2 + (v idxY) ^ 2 = 0 := (mul_eq_zero.mp ht3).resolve_left h3.ne'
  have hz0 : v idxZ - q idxX * v idxY = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp ht4).resolve_left h4.ne')
  have hvx : v idxX = 0 := by nlinarith [sq_nonneg (v idxX), sq_nonneg (v idxY)]
  have hvy : v idxY = 0 := by nlinarith [sq_nonneg (v idxX), sq_nonneg (v idxY)]
  have hvz : v idxZ = 0 := by rw [hvy, mul_zero, sub_zero] at hz0; exact hz0
  ext k
  by_cases hk : k.val < 10
  · have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v (baseIdx i)))).mp hsum0
      ⟨k.val, hk⟩ (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hmem
  · have : k.val = 10 ∨ k.val = 11 ∨ k.val = 12 := by omega
    rcases this with h | h | h
    · have : k = idxX := Fin.ext h; rw [this]; exact hvx
    · have : k = idxY := Fin.ext h; rw [this]; exact hvy
    · have : k = idxZ := Fin.ext h; rw [this]; exact hvz
set_option synthInstance.maxHeartbeats 80000 in
lemma contDiff_metricTensor : ContDiff ℝ ∞ metricTensor := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h : ContDiff ℝ ∞ (fun q : E13 =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (basisBilin i j)) (metricMatrix q i j)) :=
    contDiff_const.clm_apply (contDiff_metricMatrix i j)
  exact h
lemma metricTensor_self_lower (q v : E13) :
    min (wSph q) (min ((wHoriz q) ^ 2 / (2 * (1 + (q idxX) ^ 2))) ((wCent q) ^ 2 / 2)) * ‖v‖ ^ 2 ≤
      metricTensor q v v := by
  set c := min (wSph q) (min ((wHoriz q) ^ 2 / (2 * (1 + (q idxX) ^ 2))) ((wCent q) ^ 2 / 2))
  have hc1 : c ≤ wSph q := min_le_left _ _
  have hc2 : c ≤ (wHoriz q) ^ 2 / (2 * (1 + (q idxX) ^ 2)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ (wCent q) ^ 2 / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hnorm : ‖v‖ ^ 2 = (∑ i : Fin 10, (v (baseIdx i)) ^ 2) +
      (v idxX) ^ 2 + (v idxY) ^ 2 + (v idxZ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_castSucc (n := 12), Fin.sum_univ_castSucc (n := 11),
      Fin.sum_univ_castSucc (n := 10)]
    have h1 : ∀ i : Fin 10, i.castSucc.castSucc.castSucc = baseIdx i := fun i => Fin.ext rfl
    simp_rw [h1]
    have hx : (Fin.last 10 : Fin 11).castSucc.castSucc = idxX := Fin.ext rfl
    have hy : (Fin.last 11 : Fin 12).castSucc = idxY := Fin.ext rfl
    have hz : (Fin.last 12 : Fin 13) = idxZ := Fin.ext rfl
    rw [hx, hy, hz]
  rw [hnorm, metricTensor_self]
  have haxis : 0 ≤ wAxis q * (radCov q v) ^ 2 :=
    mul_nonneg (wAxis_pos q).le (sq_nonneg _)
  have hbase_le : c * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 ≤
      wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 :=
    mul_le_mul_of_nonneg_right hc1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hz_ineq : (v idxZ) ^ 2 ≤ 2 * (v idxZ - q idxX * v idxY) ^ 2 + 2 * (q idxX) ^ 2 * (v idxY) ^ 2 := by
    nlinarith [sq_nonneg (v idxZ - 2 * q idxX * v idxY)]
  have hc0 : 0 ≤ c := le_min (wSph_pos q).le
    (le_min (div_nonneg (sq_nonneg _) (by positivity)) (div_nonneg (sq_nonneg _) (by norm_num)))
  have hxy_bound : c * ((v idxX) ^ 2 + (1 + 2 * (q idxX) ^ 2) * (v idxY) ^ 2) ≤
      (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) := by
    have hc2' : c * (2 * (1 + (q idxX) ^ 2)) ≤ (wHoriz q) ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hc2
    have h1 : c ≤ (wHoriz q) ^ 2 := by nlinarith [sq_nonneg (q idxX)]
    have h2 : c * (1 + 2 * (q idxX) ^ 2) ≤ (wHoriz q) ^ 2 := by nlinarith [sq_nonneg (q idxX)]
    nlinarith [sq_nonneg (v idxX), sq_nonneg (v idxY)]
  have hz_bound : c * (2 * (v idxZ - q idxX * v idxY) ^ 2) ≤
      (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 := by
    have hc3' : c * 2 ≤ (wCent q) ^ 2 := (le_div_iff₀ (by norm_num)).mp hc3
    nlinarith [sq_nonneg (v idxZ - q idxX * v idxY)]
  nlinarith
structure ColbrookM : Type where
  val : E13
instance : TopologicalSpace ColbrookM :=
  TopologicalSpace.induced ColbrookM.val inferInstance
def colbrookHomeomorph : ColbrookM ≃ₜ E13 where
  toFun := ColbrookM.val
  invFun := ColbrookM.mk
  left_inv p := by cases p; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
instance : SecondCountableTopology ColbrookM :=
  colbrookHomeomorph.secondCountableTopology
instance : T1Space ColbrookM where
  t1 x := by
    have heq : ({x} : Set ColbrookM) = colbrookHomeomorph ⁻¹' {colbrookHomeomorph x} := by
      ext y; simp
    rw [heq]
    exact isClosed_singleton.preimage colbrookHomeomorph.continuous
instance : RegularSpace ColbrookM :=
  colbrookHomeomorph.isInducing.regularSpace
def globalChart : OpenPartialHomeomorph ColbrookM E13 :=
  colbrookHomeomorph.toOpenPartialHomeomorph
instance : ChartedSpace E13 ColbrookM where
  atlas := {globalChart}
  chartAt _ := globalChart
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _
instance : IsManifold 𝓘(ℝ, E13) ∞ ColbrookM where
  compatible := by
    rintro e₁ e₂ he₁ he₂
    simp only [atlas] at he₁ he₂
    subst he₁; subst he₂
    have hrefl : globalChart.symm ≫ₕ globalChart = OpenPartialHomeomorph.refl E13 := by
      ext x <;> simp [globalChart, colbrookHomeomorph]
    rw [hrefl]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, E13)).id_mem
def metricTensorTangent (p : ColbrookM) : TangentSpace 𝓘(ℝ, E13) p →L[ℝ] TangentSpace 𝓘(ℝ, E13) p →L[ℝ] ℝ := metricTensor p.val
set_option synthInstance.maxHeartbeats 80000 in
def colbrookRiemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E13) ∞ E13 (fun p : ColbrookM ↦ TangentSpace 𝓘(ℝ, E13) p) where
  inner := metricTensorTangent
  symm p v w := metricTensor_symm p.val v w
  pos p v hv := metricTensor_self_pos p.val v hv
  isVonNBounded p := by
    set c := min (wSph p.val) (min ((wHoriz p.val) ^ 2 / (2 * (1 + (p.val idxX) ^ 2))) ((wCent p.val) ^ 2 / 2))
    have hc_pos : 0 < c := by
      refine lt_min (wSph_pos p.val) (lt_min ?_ ?_)
      · exact div_pos (pow_pos (wHoriz_pos p.val) 2) (by positivity)
      · exact div_pos (pow_pos (wCent_pos p.val) 2) (by norm_num)
    have hsub : {v : E13 | metricTensor p.val v v < 1} ⊆ Metric.ball (0 : E13) (Real.sqrt (1 / c)) := by
      intro v hv
      simp only [Metric.mem_ball, dist_zero_right]
      have hlow := metricTensor_self_lower p.val v
      have hsq : ‖v‖ ^ 2 < 1 / c := by
        rw [lt_div_iff₀ hc_pos]
        linarith [show metricTensor p.val v v < 1 from hv]
      have h := Real.sqrt_lt_sqrt (sq_nonneg ‖v‖) hsq
      rwa [Real.sqrt_sq (norm_nonneg v)] at h
    exact (NormedSpace.isVonNBounded_ball ℝ E13 (Real.sqrt (1 / c))).subset hsub
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    have hcomp : ContMDiffAt 𝓘(ℝ, E13) 𝓘(ℝ, E13 →L[ℝ] E13 →L[ℝ] ℝ) ∞
        (fun q : ColbrookM => metricTensor q.val) p := by
      rw [contMDiffAt_iff]
      refine ⟨(contDiff_metricTensor.continuous.comp colbrookHomeomorph.continuous).continuousAt, ?_⟩
      rw [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id]
      exact contDiff_metricTensor.contDiffAt.contDiffWithinAt
    convert! hcomp using 1
    ext q v w
    have hsymm : ∀ u : E13, (trivializationAt E13 (TangentSpace 𝓘(ℝ, E13)) p).symm q u = u := fun u => by
      erw [VectorBundleCore.localTriv_symm_apply (tangentBundleCore 𝓘(ℝ, E13) ColbrookM) ⟨globalChart, Set.mem_singleton _⟩ (Set.mem_univ q) u]
      simp [globalChart, colbrookHomeomorph, Function.comp_def]; rfl
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, metricTensorTangent]
    simp [globalChart, colbrookHomeomorph]
    erw [ContinuousLinearMap.comp_apply, Trivialization.symmL_apply]
    · rw [hsymm, hsymm]; rfl
    · exact Set.mem_univ q
noncomputable instance :
    RiemannianBundle (fun p : ColbrookM ↦ TangentSpace 𝓘(ℝ, E13) p) :=
  ⟨colbrookRiemannianMetric.toRiemannianMetric⟩
instance :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E13) ∞ E13
      (fun p : ColbrookM ↦ TangentSpace 𝓘(ℝ, E13) p) :=
  ⟨⟨colbrookRiemannianMetric.inner, colbrookRiemannianMetric.contMDiff, fun _ _ _ => rfl⟩⟩
instance :
    IsContinuousRiemannianBundle E13 (fun p : ColbrookM ↦ TangentSpace 𝓘(ℝ, E13) p) :=
  ⟨⟨colbrookRiemannianMetric.inner, colbrookRiemannianMetric.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
noncomputable instance : EMetricSpace ColbrookM :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E13) ColbrookM
instance : IsRiemannianManifold 𝓘(ℝ, E13) ColbrookM :=
  ⟨fun _ _ => rfl⟩
lemma mfderiv_mk_eq {γ : ℝ → E13} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => ColbrookM.mk (γ s)) t 1 =
      (deriv γ t : E13) := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => ColbrookM.mk (γ s)) t := by
    rw [mdifferentiableAt_iff]
    exact ⟨colbrookHomeomorph.symm.continuous.continuousAt.comp hγ.continuousAt,
      hγ.differentiableWithinAt⟩
  rw [hm.mfderiv]
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) t (fun s => ColbrookM.mk (γ s)) = γ := rfl
  rw [hw, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl
lemma norm_tangent_eq {p : ColbrookM} {v : TangentSpace 𝓘(ℝ, E13) p} :
    ‖v‖ = Real.sqrt (metricTensor p.val v v) := by
  rw [norm_eq_sqrt_real_inner]
  rfl
lemma enorm_tangent_eq {p : ColbrookM} {v : TangentSpace 𝓘(ℝ, E13) p} :
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (metricTensor p.val v v)) := by
  rw [← ofReal_norm, norm_tangent_eq]
lemma riemannianEDist_lt_top (p q : ColbrookM) :
    riemannianEDist 𝓘(ℝ, E13) p q < ⊤ := by
  let γ : ℝ → E13 := fun t => p.val + t • (q.val - p.val)
  let σ : ℝ → ColbrookM := fun t => ColbrookM.mk (γ t)
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hσ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 σ (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff]
    refine ⟨colbrookHomeomorph.symm.continuous.comp hγ_smooth.continuous, fun t y => ?_⟩
    exact (hγ_smooth.of_le (by simp)).contDiffOn
  have hle : riemannianEDist 𝓘(ℝ, E13) p q ≤ pathELength 𝓘(ℝ, E13) σ 0 1 := by
    apply riemannianEDist_le_pathELength hσ_smooth
    · cases p; simp [σ, γ]
    · cases q; simp [σ, γ]
    · exact zero_le_one
  refine lt_of_le_of_lt hle ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  let g : ℝ → ℝ := fun t => Real.sqrt (metricTensor (γ t) (q.val - p.val) (q.val - p.val))
  have hg_cont : Continuous g := by
    apply Real.continuous_sqrt.comp
    exact ((contDiff_metricTensor.continuous.comp hγ_smooth.continuous).clm_apply
      continuous_const).clm_apply continuous_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn (s := Icc (0 : ℝ) 1)
  have hbound : ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t 1‖ₑ ≤
      ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal M := by
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hdiff : DifferentiableAt ℝ γ t := (hγ_smooth.differentiable (by simp)) t
    have hderiv : deriv γ t = q.val - p.val := by
      have hd : HasDerivAt γ (0 + (1 : ℝ) • (q.val - p.val)) t :=
        (hasDerivAt_const t p.val).add ((hasDerivAt_id t).smul_const (q.val - p.val))
      simpa using hd.deriv
    rw [enorm_tangent_eq]
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t 1 = (q.val - p.val : E13) := by
      rw [mfderiv_mk_eq hdiff, hderiv]
    rw [hmf]
    apply ENNReal.ofReal_le_ofReal
    have := hM t ht
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine lt_of_le_of_lt hbound ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
noncomputable instance : MetricSpace ColbrookM :=
  EMetricSpace.toMetricSpace (fun p q => (riemannianEDist_lt_top p q).ne)
def radPot (q : E13) : ℝ := 2 * (baseU q) ^ ((1 : ℝ) / 4)
lemma radPot_contDiff : ContDiff ℝ ∞ radPot := by
  unfold radPot
  exact contDiff_const.mul (contDiff_baseU.rpow_const_of_ne (fun q => (baseU_pos q).ne'))
lemma radPot_deriv_bound (q v : E13) :
    |fderiv ℝ radPot q v| ≤ Real.sqrt (metricTensor q v v) := by
  have hU := baseU_pos q
  have hfderiv : fderiv ℝ radPot q v =
      (baseU q) ^ (-(3 : ℝ) / 4) * radCov q v := by
    have hU_hd : HasFDerivAt baseU (2 • ∑ i : Fin 10, q (baseIdx i) • coordCLM (baseIdx i)) q := by
      unfold baseU radSq
      have hs : HasFDerivAt (fun x : E13 => ∑ i : Fin 10, (x (baseIdx i)) ^ 2)
          (∑ i : Fin 10, (2 * q (baseIdx i)) • coordCLM (baseIdx i)) q := by
        have hsum_fn : (fun x : E13 => ∑ i : Fin 10, (x (baseIdx i)) ^ 2) =
            ∑ i : Fin 10, (fun x : E13 => (x (baseIdx i)) ^ 2) := by funext x; simp
        rw [hsum_fn]
        apply HasFDerivAt.sum
        intro i _
        have hc : HasFDerivAt (fun x : E13 => x (baseIdx i)) (coordCLM (baseIdx i)) q :=
          (coordCLM (baseIdx i)).hasFDerivAt
        refine (hc.pow 2).congr_fderiv ?_
        ext w; simp
      refine ((hasFDerivAt_const (1 : ℝ) q).add hs).congr_fderiv ?_
      ext w; simp [Finset.mul_sum]; congr 1; ext i; ring
    have hrp : HasFDerivAt radPot
        ((baseU q) ^ (-(3 : ℝ) / 4) • ∑ i : Fin 10, q (baseIdx i) • coordCLM (baseIdx i)) q := by
      unfold radPot
      have h1 := (hasDerivAt_id (baseU q)).rpow_const (p := (1 : ℝ) / 4) (Or.inl hU.ne')
      have h2 := h1.comp_hasFDerivAt q hU_hd
      refine (h2.const_mul 2).congr_fderiv ?_
      ext w
      simp
      ring
    have := congrArg (fun L => L v) hrp.fderiv
    simpa [radCov] using this
  rw [hfderiv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hU _)]
  have hcs : |radCov q v| ^ 2 ≤ radSq q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 := by
    rw [radCov, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 10 => q (baseIdx i)) (fun i : Fin 10 => v (baseIdx i))
  have hsq : ((baseU q) ^ (-(3 : ℝ) / 4) * |radCov q v|) ^ 2 ≤ metricTensor q v v := by
    rw [metricTensor_self]
    have hrest : 0 ≤ wAxis q * (radCov q v) ^ 2 +
        (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) +
        (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 := by
      have := wAxis_pos q; positivity
    suffices ((baseU q) ^ (-(3 : ℝ) / 4) * |radCov q v|) ^ 2 ≤
        wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 by linarith
    have hr_le_U : radSq q ≤ baseU q := by unfold baseU; linarith
    have hrp_sq : ((baseU q) ^ (-(3 : ℝ) / 4)) ^ 2 * baseU q = wSph q := by
      unfold wSph
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le]
      rw [show -(3 : ℝ) / 4 * (2 : ℕ) = -(3 : ℝ) / 2 by norm_num]
      calc (baseU q) ^ (-(3 : ℝ) / 2) * baseU q
          = (baseU q) ^ (-(3 : ℝ) / 2) * (baseU q) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (baseU q) ^ (-(3 : ℝ) / 2 + 1) := (Real.rpow_add hU _ _).symm
        _ = (baseU q) ^ (-(1 : ℝ) / 2) := by norm_num
    calc ((baseU q) ^ (-(3 : ℝ) / 4) * |radCov q v|) ^ 2
        = ((baseU q) ^ (-(3 : ℝ) / 4)) ^ 2 * |radCov q v| ^ 2 := by ring
      _ ≤ ((baseU q) ^ (-(3 : ℝ) / 4)) ^ 2 * (radSq q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ ((baseU q) ^ (-(3 : ℝ) / 4)) ^ 2 * (baseU q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2) := by
          gcongr
      _ = (((baseU q) ^ (-(3 : ℝ) / 4)) ^ 2 * baseU q) * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 := by
          ring
      _ = wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 := by rw [hrp_sq]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity)] at h
end
end OMA.MO313888.Colbrook
end Mod_ColbrookManifold

section Mod_ColbrookComplete
namespace OMA.MO313888.Colbrook
open Bundle Manifold Set MeasureTheory Filter intervalIntegral
open scoped BigOperators Bundle ContDiff ENNReal Topology
noncomputable section
private lemma curve_val_contDiff {γ : ℝ → ColbrookM} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 γ) :
    ContDiff ℝ 1 (fun t => (γ t).val) := by
  rw [contMDiff_iff] at hγ
  have h := hγ.2 0 (γ 0)
  have htarget : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target ∩
      (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm ⁻¹' γ ⁻¹' (extChartAt 𝓘(ℝ, E13) (γ 0)).source = Set.univ := by
    ext t
    simp [extChartAt, chartAt_self_eq, globalChart, colbrookHomeomorph]
  have hfn : (↑(extChartAt 𝓘(ℝ, E13) (γ 0)) ∘ γ ∘ ↑(extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm) =
      fun t => (γ t).val := rfl
  rw [htarget, hfn] at h
  exact contDiffOn_univ.mp h
private lemma abs_sub_le_of_fderiv_le_nonneg
    {Φ : E13 → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {γ : ℝ → ColbrookM} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) {B : ℝ} (hB : 0 ≤ B)
    (hlen : pathELength 𝓘(ℝ, E13) (fun s => γ s) 0 1 ≤ ENNReal.ofReal B)
    (hbound : ∀ s ∈ Icc (0 : ℝ) t,
      |fderiv ℝ Φ (γ s).val (deriv (fun r => (γ r).val) s)| ≤
        C * Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
          (deriv (fun r => (γ r).val) s))) :
    |Φ (γ t).val - Φ (γ 0).val| ≤ C * B := by
  have hc : ContDiff ℝ 1 (fun r => (γ r).val) := curve_val_contDiff hγ
  let g : ℝ → ℝ := fun s => Φ (γ s).val
  let g' : ℝ → ℝ := fun s => fderiv ℝ Φ (γ s).val (deriv (fun r => (γ r).val) s)
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt g (g' s) s := by
    intro s _
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (γ s).val) (γ s).val :=
      (hΦ.differentiable one_ne_zero (γ s).val).hasFDerivAt
    have h2 : HasDerivAt (fun r => (γ r).val) (deriv (fun r => (γ r).val) s) s :=
      (hc.differentiable one_ne_zero s).hasDerivAt
    exact h1.comp_hasDerivAt s h2
  have hg'_cont : Continuous g' := by
    have hf : Continuous (fun s => fderiv ℝ Φ (γ s).val) :=
      (hΦ.continuous_fderiv one_ne_zero).comp hc.continuous
    have hd : Continuous (fun s => deriv (fun r => (γ r).val) s) :=
      hc.continuous_deriv le_rfl
    exact hf.clm_apply hd
  have hftc : ∫ s in (0 : ℝ)..t, g' s = g t - g 0 :=
    integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 t)
  have hspeed_cont : Continuous (fun s =>
      Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s))) := by
    have hd : Continuous (fun s => deriv (fun r => (γ r).val) s) :=
      hc.continuous_deriv le_rfl
    refine Real.continuous_sqrt.comp ?_
    exact ((contDiff_metricTensor.continuous.comp hc.continuous).clm_apply hd).clm_apply hd
  have habs_int : |∫ s in (0 : ℝ)..t, g' s| ≤
      ∫ s in (0 : ℝ)..t, C * Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s)) := by
    calc |∫ s in (0 : ℝ)..t, g' s|
        ≤ ∫ s in (0 : ℝ)..t, |g' s| := abs_integral_le_integral_abs ht0
      _ ≤ ∫ s in (0 : ℝ)..t, C * Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
            (deriv (fun r => (γ r).val) s)) := by
          apply integral_mono_on ht0 (hg'_cont.abs.intervalIntegrable 0 t)
            ((hspeed_cont.const_mul C).intervalIntegrable 0 t)
          intro s hs; exact hbound s hs
  rw [hftc, intervalIntegral.integral_const_mul] at habs_int
  have hlen_sub : ∫⁻ s in Icc (0 : ℝ) t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ ≤ ENNReal.ofReal B := by
    have h1 : ∫⁻ s in Icc (0 : ℝ) t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ ≤
        ∫⁻ s in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ :=
      lintegral_mono_set (Icc_subset_Icc_right ht1)
    have hlen' : ∫⁻ s in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ ≤ ENNReal.ofReal B := by
      rwa [pathELength_eq_lintegral_mfderiv_Icc] at hlen
    exact h1.trans hlen'
  have hmf_eq : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ =
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s))) := by
    intro s
    have hdif : DifferentiableAt ℝ (fun r => (γ r).val) s := hc.differentiable one_ne_zero s
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1 = deriv (fun r => (γ r).val) s :=
      mfderiv_mk_eq hdif
    rw [enorm_tangent_eq, hm]
  have hint_le_B : ∫ s in (0 : ℝ)..t,
      Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s)) ≤ B := by
    rw [intervalIntegral.integral_of_le ht0]
    have hnn : ∀ s : ℝ, 0 ≤ Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s)) := fun s => Real.sqrt_nonneg _
    have hle_enn : ENNReal.ofReal (∫ s in Ioc (0 : ℝ) t,
        Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
          (deriv (fun r => (γ r).val) s))) ≤ ENNReal.ofReal B := by
      rw [ofReal_integral_eq_lintegral_ofReal hspeed_cont.integrableOn_Ioc
        (ae_of_all _ hnn)]
      calc ∫⁻ s in Ioc (0 : ℝ) t,
            ENNReal.ofReal (Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
              (deriv (fun r => (γ r).val) s)))
          ≤ ∫⁻ s in Icc (0 : ℝ) t,
              ENNReal.ofReal (Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
                (deriv (fun r => (γ r).val) s))) :=
            lintegral_mono_set Ioc_subset_Icc_self
        _ = ∫⁻ s in Icc (0 : ℝ) t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ := by
            congr 1; funext s; exact (hmf_eq s).symm
        _ ≤ ENNReal.ofReal B := hlen_sub
    exact ENNReal.ofReal_le_ofReal_iff hB |>.mp hle_enn
  exact habs_int.trans (mul_le_mul_of_nonneg_left hint_le_B hC)
private lemma abs_coord_x_le (q v : E13) :
    |v idxX| ≤ (baseL q) ^ ((1 : ℝ) / 8) * Real.sqrt (metricTensor q v v) := by
  have hL := baseL_pos q
  have hsq : (v idxX) ^ 2 ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v := by
    have hprod : ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2 = 1 := by
      unfold wHoriz
      rw [← mul_pow, ← Real.rpow_add hL, show (1 : ℝ) / 8 + -(1 : ℝ) / 8 = 0 by norm_num,
        Real.rpow_zero, one_pow]
    have h1 : (wHoriz q) ^ 2 * (v idxX) ^ 2 ≤ metricTensor q v v := by
      rw [metricTensor_self]
      have := wSph_pos q; have := wAxis_pos q
      linarith [show 0 ≤ wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 +
        wAxis q * (radCov q v) ^ 2 +
        (wHoriz q) ^ 2 * (v idxY) ^ 2 +
        (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 by positivity]
    calc (v idxX) ^ 2
        = (((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2) * (v idxX) ^ 2 := by rw [hprod, one_mul]
      _ = ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * ((wHoriz q) ^ 2 * (v idxX) ^ 2) := by ring
      _ ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)] at h
  exact h
private lemma abs_coord_y_le (q v : E13) :
    |v idxY| ≤ (baseL q) ^ ((1 : ℝ) / 8) * Real.sqrt (metricTensor q v v) := by
  have hL := baseL_pos q
  have hsq : (v idxY) ^ 2 ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v := by
    have hprod : ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2 = 1 := by
      unfold wHoriz
      rw [← mul_pow, ← Real.rpow_add hL, show (1 : ℝ) / 8 + -(1 : ℝ) / 8 = 0 by norm_num,
        Real.rpow_zero, one_pow]
    have h1 : (wHoriz q) ^ 2 * (v idxY) ^ 2 ≤ metricTensor q v v := by
      rw [metricTensor_self]
      have := wSph_pos q; have := wAxis_pos q
      linarith [show 0 ≤ wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 +
        wAxis q * (radCov q v) ^ 2 +
        (wHoriz q) ^ 2 * (v idxX) ^ 2 +
        (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 by positivity]
    calc (v idxY) ^ 2
        = (((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2) * (v idxY) ^ 2 := by rw [hprod, one_mul]
      _ = ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * ((wHoriz q) ^ 2 * (v idxY) ^ 2) := by ring
      _ ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)] at h
  exact h
private lemma abs_coord_z_le (q v : E13) :
    |v idxZ| ≤ (2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4) +
      |q idxX| * (baseL q) ^ ((1 : ℝ) / 8)) * Real.sqrt (metricTensor q v v) := by
  have hU := baseU_pos q
  have hL := baseL_pos q
  have hdiff_sq : (v idxZ - q idxX * v idxY) ^ 2 ≤
      (2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 * metricTensor q v v := by
    have hprod : (2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 *
        (wCent q) ^ 2 = 1 := by
      unfold wCent
      have hU1 : (baseU q) ^ ((1 : ℝ) / 2) * (baseU q) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hU]; norm_num
      have hL1 : (baseL q) ^ ((3 : ℝ) / 4) * (baseL q) ^ (-(3 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hL]; norm_num
      rw [← mul_pow]
      have hbase : 2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4) *
          ((1 : ℝ) / 2 * ((baseU q) ^ (-(1 : ℝ) / 2) * (baseL q) ^ (-(3 : ℝ) / 4))) = 1 := by
        calc _ = ((baseU q) ^ ((1 : ℝ) / 2) * (baseU q) ^ (-(1 : ℝ) / 2)) *
                 ((baseL q) ^ ((3 : ℝ) / 4) * (baseL q) ^ (-(3 : ℝ) / 4)) := by ring
          _ = 1 * 1 := by rw [hU1, hL1]
          _ = 1 := one_mul 1
      rw [hbase, one_pow]
    have h1 : (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 ≤ metricTensor q v v := by
      rw [metricTensor_self]
      have := wSph_pos q; have := wAxis_pos q
      linarith [show 0 ≤ wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 +
        wAxis q * (radCov q v) ^ 2 +
        (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) by positivity]
    calc (v idxZ - q idxX * v idxY) ^ 2
        = ((2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 * (wCent q) ^ 2) *
            (v idxZ - q idxX * v idxY) ^ 2 := by rw [hprod, one_mul]
      _ = (2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 *
            ((wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2) := by ring
      _ ≤ (2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 *
            metricTensor q v v := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hdiff : |v idxZ - q idxX * v idxY| ≤
      2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4) *
        Real.sqrt (metricTensor q v v) := by
    have h := Real.sqrt_le_sqrt hdiff_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
    exact h
  have hy := abs_coord_y_le q v
  calc |v idxZ|
      = |(v idxZ - q idxX * v idxY) + q idxX * v idxY| := by ring_nf
    _ ≤ |v idxZ - q idxX * v idxY| + |q idxX * v idxY| := abs_add_le _ _
    _ = |v idxZ - q idxX * v idxY| + |q idxX| * |v idxY| := by rw [abs_mul]
    _ ≤ 2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4) *
          Real.sqrt (metricTensor q v v) +
        |q idxX| * ((baseL q) ^ ((1 : ℝ) / 8) * Real.sqrt (metricTensor q v v)) := by gcongr
    _ = (2 * (baseU q) ^ ((1 : ℝ) / 2) * (baseL q) ^ ((3 : ℝ) / 4) +
          |q idxX| * (baseL q) ^ ((1 : ℝ) / 8)) * Real.sqrt (metricTensor q v v) := by ring
instance : ProperSpace ColbrookM where
  isCompact_closedBall p₀ R := by
    let B : ℝ := max R 0 + 1
    have hB_pos : 0 < B := by positivity
    let Φmax : ℝ := radPot p₀.val + B
    let Umax : ℝ := (Φmax / 2) ^ (4 : ℕ)
    have hUmax_ge_one : 1 ≤ Umax := by
      have h1 : 1 ≤ baseU p₀.val := by
        unfold baseU; linarith [show 0 ≤ radSq p₀.val from Finset.sum_nonneg fun _ _ => sq_nonneg _]
      have h2 : 2 ≤ radPot p₀.val := by
        unfold radPot
        have : (1 : ℝ) ≤ (baseU p₀.val) ^ ((1 : ℝ) / 4) := Real.one_le_rpow h1 (by norm_num)
        linarith
      exact one_le_pow₀ (by linarith)
    let Lmax : ℝ := 100 + Real.log Umax
    have hLmax_pos : 0 < Lmax := by
      have : 0 ≤ Real.log Umax := Real.log_nonneg hUmax_ge_one
      linarith
    let Xbound : ℝ := |p₀.val idxX| + Lmax ^ ((1 : ℝ) / 8) * B
    let Ybound : ℝ := |p₀.val idxY| + Lmax ^ ((1 : ℝ) / 8) * B
    let Cz : ℝ := 2 * Umax ^ ((1 : ℝ) / 2) * Lmax ^ ((3 : ℝ) / 4) +
      Xbound * Lmax ^ ((1 : ℝ) / 8)
    let Zbound : ℝ := |p₀.val idxZ| + Cz * B
    let Ubound : ℝ := Real.sqrt Umax
    let boxBound : Fin 13 → ℝ := fun k =>
      if k.val < 10 then Ubound
      else if k.val = 10 then Xbound
      else if k.val = 11 then Ybound
      else Zbound
    let K : Set E13 := {q | ∀ k : Fin 13, q k ∈ Icc (-boxBound k) (boxBound k)}
    have hK_compact : IsCompact K := by
      let e : E13 ≃ₜ (Fin 13 → ℝ) := (EuclideanSpace.equiv (Fin 13) ℝ).toHomeomorph
      have hprod : IsCompact (Set.univ.pi fun k : Fin 13 => Icc (-boxBound k) (boxBound k)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have heq : K = e.symm '' (Set.univ.pi fun k : Fin 13 => Icc (-boxBound k) (boxBound k)) := by
        ext q
        constructor
        · intro hq
          exact ⟨e q, fun k _ => hq k, e.symm_apply_apply q⟩
        · rintro ⟨x, hx, rfl⟩ k
          exact hx k (Set.mem_univ k)
      rw [heq]
      exact hprod.image e.symm.continuous
    have hsub : Metric.closedBall p₀ R ⊆ colbrookHomeomorph.symm '' K := by
      intro q hq
      refine ⟨q.val, ?_, by cases q; rfl⟩
      have hd : dist p₀ q ≤ R := by
        simpa [Metric.mem_closedBall, dist_comm] using hq
      have hedist : riemannianEDist 𝓘(ℝ, E13) p₀ q < ENNReal.ofReal B := by
        have : riemannianEDist 𝓘(ℝ, E13) p₀ q = ENNReal.ofReal (dist p₀ q) := by
          change edist p₀ q = ENNReal.ofReal (dist p₀ q)
          exact edist_dist p₀ q
        rw [this]
        exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by linarith [le_max_left R 0])
      rcases exists_lt_locally_constant_of_riemannianEDist_lt hedist zero_lt_one with
        ⟨γ, hγ0, hγ1, hγ_smooth, hlen, _, _⟩
      have hΦ_bound : ∀ t ∈ Icc (0 : ℝ) 1, baseU (γ t).val ≤ Umax := by
        intro t ht
        have hdiff := abs_sub_le_of_fderiv_le_nonneg (radPot_contDiff.of_le (by simp)) hγ_smooth
          ht.1 ht.2 zero_le_one hB_pos.le hlen.le (fun s _ => by
            simpa only [one_mul] using radPot_deriv_bound (γ s).val (deriv (fun r => (γ r).val) s))
        have hle : radPot (γ t).val ≤ Φmax := by
          have h1 := (abs_sub_le_iff.mp hdiff).1
          rw [hγ0] at h1
          linarith
        have hpos_U := baseU_pos (γ t).val
        have hpow : (baseU (γ t).val) ^ ((1 : ℝ) / 4) ≤ Φmax / 2 := by
          unfold radPot at hle; linarith
        have h4 : ((baseU (γ t).val) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (Φmax / 2) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hpow 4
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hpos_U.le,
          show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at h4
      have hL_bound : ∀ t ∈ Icc (0 : ℝ) 1, baseL (γ t).val ≤ Lmax := by
        intro t ht
        unfold baseL Lmax
        have := Real.log_le_log (baseU_pos (γ t).val) (hΦ_bound t ht)
        linarith
      have hx_bound : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).val idxX| ≤ Xbound := by
        intro t ht
        have hdiff := abs_sub_le_of_fderiv_le_nonneg (coordCLM idxX).contDiff hγ_smooth
          ht.1 ht.2 (by positivity : 0 ≤ Lmax ^ ((1 : ℝ) / 8)) hB_pos.le hlen.le (fun s hs => by
            have hf : fderiv ℝ (coordCLM idxX) (γ s).val = coordCLM idxX :=
              (coordCLM idxX).hasFDerivAt.fderiv
            rw [hf, coordCLM_apply]
            exact (abs_coord_x_le _ _).trans (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (baseL_pos _).le (hL_bound s ⟨hs.1, hs.2.trans ht.2⟩) (by norm_num))
              (Real.sqrt_nonneg _)))
        rw [hγ0, coordCLM_apply, coordCLM_apply] at hdiff
        have := abs_sub_abs_le_abs_sub ((γ t).val idxX) (p₀.val idxX)
        linarith
      have hy_bound : |(γ 1).val idxY| ≤ Ybound := by
        have hdiff := abs_sub_le_of_fderiv_le_nonneg (coordCLM idxY).contDiff hγ_smooth
          zero_le_one le_rfl (by positivity : 0 ≤ Lmax ^ ((1 : ℝ) / 8)) hB_pos.le hlen.le (fun s hs => by
            have hf : fderiv ℝ (coordCLM idxY) (γ s).val = coordCLM idxY :=
              (coordCLM idxY).hasFDerivAt.fderiv
            rw [hf, coordCLM_apply]
            exact (abs_coord_y_le _ _).trans (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (baseL_pos _).le (hL_bound s hs) (by norm_num))
              (Real.sqrt_nonneg _)))
        rw [hγ0, coordCLM_apply, coordCLM_apply] at hdiff
        have := abs_sub_abs_le_abs_sub ((γ 1).val idxY) (p₀.val idxY)
        linarith
      have hz_bound : |(γ 1).val idxZ| ≤ Zbound := by
        have hdiff := abs_sub_le_of_fderiv_le_nonneg (coordCLM idxZ).contDiff hγ_smooth
          zero_le_one le_rfl (by positivity : 0 ≤ Cz) hB_pos.le hlen.le (fun s hs => by
            have hf : fderiv ℝ (coordCLM idxZ) (γ s).val = coordCLM idxZ :=
              (coordCLM idxZ).hasFDerivAt.fderiv
            rw [hf, coordCLM_apply]
            refine (abs_coord_z_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
            have hU_le := Real.rpow_le_rpow (baseU_pos _).le (hΦ_bound s hs) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have hL_le1 := Real.rpow_le_rpow (baseL_pos _).le (hL_bound s hs) (by norm_num : (0 : ℝ) ≤ 3 / 4)
            have hL_le2 := Real.rpow_le_rpow (baseL_pos _).le (hL_bound s hs) (by norm_num : (0 : ℝ) ≤ 1 / 8)
            have hx_le := hx_bound s hs
            have h1 : 2 * (baseU (γ s).val) ^ ((1 : ℝ) / 2) * (baseL (γ s).val) ^ ((3 : ℝ) / 4) ≤
                2 * Umax ^ ((1 : ℝ) / 2) * Lmax ^ ((3 : ℝ) / 4) := by
              apply mul_le_mul (by linarith) hL_le1
                (Real.rpow_nonneg (baseL_pos _).le _) (by positivity)
            have h2 : |(γ s).val idxX| * (baseL (γ s).val) ^ ((1 : ℝ) / 8) ≤
                Xbound * Lmax ^ ((1 : ℝ) / 8) := by
              apply mul_le_mul hx_le hL_le2
                (Real.rpow_nonneg (baseL_pos _).le _) (by positivity)
            dsimp only [Cz]
            linarith)
        rw [hγ0, coordCLM_apply, coordCLM_apply] at hdiff
        have := abs_sub_abs_le_abs_sub ((γ 1).val idxZ) (p₀.val idxZ)
        linarith
      intro k
      rw [← hγ1]
      dsimp only [boxBound]
      by_cases h10 : k.val < 10
      · simp only [h10, ↓reduceIte, mem_Icc, ← abs_le]
        have hU1 := hΦ_bound 1 ⟨zero_le_one, le_rfl⟩
        have hterm : ((γ 1).val k) ^ 2 ≤ Umax := by
          let j : Fin 10 := ⟨k.val, h10⟩
          have hk : k = baseIdx j := by ext; rfl
          rw [hk]
          have hle_sum : ((γ 1).val (baseIdx j)) ^ 2 ≤ radSq (γ 1).val :=
            Finset.single_le_sum (f := fun i : Fin 10 => ((γ 1).val (baseIdx i)) ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ j)
          unfold baseU at hU1; linarith
        have := Real.sqrt_le_sqrt hterm
        rwa [Real.sqrt_sq_eq_abs] at this
      · simp only [h10, ↓reduceIte]
        by_cases heq10 : k.val = 10
        · simp only [heq10, ↓reduceIte, mem_Icc, ← abs_le]
          have hk : k = idxX := Fin.ext heq10
          rw [hk]; exact hx_bound 1 ⟨zero_le_one, le_rfl⟩
        · simp only [heq10, ↓reduceIte]
          by_cases heq11 : k.val = 11
          · simp only [heq11, ↓reduceIte, mem_Icc, ← abs_le]
            have hk : k = idxY := Fin.ext heq11
            rw [hk]; exact hy_bound
          · simp only [heq11, ↓reduceIte, mem_Icc, ← abs_le]
            have h12 : idxZ.val = 12 := rfl
            have hk : k = idxZ := Fin.ext (by omega)
            rw [hk]; exact hz_bound
    exact (hK_compact.image colbrookHomeomorph.symm.continuous).of_isClosed_subset
      Metric.isClosed_closedBall hsub
instance : CompleteSpace ColbrookM := inferInstance
end
end OMA.MO313888.Colbrook
end Mod_ColbrookComplete

section Mod_ColbrookDistortion
namespace OMA.MO313888.Colbrook
open Bundle Manifold Set MeasureTheory Filter intervalIntegral
open scoped BigOperators Bundle ContDiff ENNReal Topology
open OMA.MO313888.HeisenbergDistortion
noncomputable section
private lemma curve_val_contDiff' {γ : ℝ → ColbrookM}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 γ) :
    ContDiff ℝ 1 (fun t => (γ t).val) := by
  rw [contMDiff_iff] at hγ
  have h := hγ.2 0 (γ 0)
  have htarget : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target ∩
      (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm ⁻¹' γ ⁻¹' (extChartAt 𝓘(ℝ, E13) (γ 0)).source = Set.univ := by
    ext t
    simp [extChartAt, chartAt_self_eq, globalChart, colbrookHomeomorph]
  have hfn : (↑(extChartAt 𝓘(ℝ, E13) (γ 0)) ∘ γ ∘ ↑(extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm) =
      fun t => (γ t).val := rfl
  rw [htarget, hfn] at h
  exact contDiffOn_univ.mp h
private lemma speed_integrable_and_le
    {γ : ℝ → ColbrookM} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hlen : pathELength 𝓘(ℝ, E13) γ 0 1 ≤ ENNReal.ofReal B) :
    ∫ s in (0 : ℝ)..t,
      Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s)) ≤ B := by
  have hc : ContDiff ℝ 1 (fun r => (γ r).val) := curve_val_contDiff' hγ
  have hspeed_cont : Continuous (fun s =>
      Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s))) := by
    have hd : Continuous (fun s => deriv (fun r => (γ r).val) s) :=
      hc.continuous_deriv le_rfl
    refine Real.continuous_sqrt.comp ?_
    exact ((contDiff_metricTensor.continuous.comp hc.continuous).clm_apply hd).clm_apply hd
  have hlen_sub : ∫⁻ s in Icc (0 : ℝ) t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ ≤ ENNReal.ofReal B := by
    have h1 : ∫⁻ s in Icc (0 : ℝ) t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ ≤
        ∫⁻ s in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ :=
      lintegral_mono_set (Icc_subset_Icc_right ht1)
    have hlen' : ∫⁻ s in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ ≤ ENNReal.ofReal B := by
      rwa [pathELength_eq_lintegral_mfderiv_Icc] at hlen
    exact h1.trans hlen'
  have hmf_eq : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ =
      ENNReal.ofReal (Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s))) := by
    intro s
    have hdif : DifferentiableAt ℝ (fun r => (γ r).val) s := hc.differentiable one_ne_zero s
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1 = deriv (fun r => (γ r).val) s :=
      mfderiv_mk_eq hdif
    rw [enorm_tangent_eq, hm]
  rw [intervalIntegral.integral_of_le ht0]
  have hnn : ∀ s : ℝ, 0 ≤ Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
      (deriv (fun r => (γ r).val) s)) := fun _ => Real.sqrt_nonneg _
  have hle_enn : ENNReal.ofReal (∫ s in Ioc (0 : ℝ) t,
      Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s))) ≤ ENNReal.ofReal B := by
    rw [ofReal_integral_eq_lintegral_ofReal hspeed_cont.integrableOn_Ioc (ae_of_all _ hnn)]
    calc ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal (Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
            (deriv (fun r => (γ r).val) s)))
        ≤ ∫⁻ s in Icc (0 : ℝ) t,
            ENNReal.ofReal (Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
              (deriv (fun r => (γ r).val) s))) :=
          lintegral_mono_set Ioc_subset_Icc_self
      _ = ∫⁻ s in Icc (0 : ℝ) t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) γ s 1‖ₑ := by
          congr 1; funext s; exact (hmf_eq s).symm
      _ ≤ ENNReal.ofReal B := hlen_sub
  exact ENNReal.ofReal_le_ofReal_iff hB |>.mp hle_enn
private lemma abs_sub_le_of_fderiv_le'
    {Φ : E13 → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {γ : ℝ → ColbrookM} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hlen : pathELength 𝓘(ℝ, E13) γ 0 1 ≤ ENNReal.ofReal B)
    (hbound : ∀ s ∈ Icc (0 : ℝ) t,
      |fderiv ℝ Φ (γ s).val (deriv (fun r => (γ r).val) s)| ≤
        C * Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
          (deriv (fun r => (γ r).val) s))) :
    |Φ (γ t).val - Φ (γ 0).val| ≤ C * B := by
  have hc : ContDiff ℝ 1 (fun r => (γ r).val) := curve_val_contDiff' hγ
  let g : ℝ → ℝ := fun s => Φ (γ s).val
  let g' : ℝ → ℝ := fun s => fderiv ℝ Φ (γ s).val (deriv (fun r => (γ r).val) s)
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt g (g' s) s := by
    intro s _
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (γ s).val) (γ s).val :=
      (hΦ.differentiable one_ne_zero (γ s).val).hasFDerivAt
    have h2 : HasDerivAt (fun r => (γ r).val) (deriv (fun r => (γ r).val) s) s :=
      (hc.differentiable one_ne_zero s).hasDerivAt
    exact h1.comp_hasDerivAt s h2
  have hg'_cont : Continuous g' :=
    ((hΦ.continuous_fderiv one_ne_zero).comp hc.continuous).clm_apply (hc.continuous_deriv le_rfl)
  have hftc : ∫ s in (0 : ℝ)..t, g' s = g t - g 0 :=
    integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 t)
  have hspeed_cont : Continuous (fun s =>
      Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s))) := by
    have hd : Continuous (fun s => deriv (fun r => (γ r).val) s) :=
      hc.continuous_deriv le_rfl
    refine Real.continuous_sqrt.comp ?_
    exact ((contDiff_metricTensor.continuous.comp hc.continuous).clm_apply hd).clm_apply hd
  have habs_int : |∫ s in (0 : ℝ)..t, g' s| ≤
      ∫ s in (0 : ℝ)..t, C * Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
        (deriv (fun r => (γ r).val) s)) := by
    calc |∫ s in (0 : ℝ)..t, g' s|
        ≤ ∫ s in (0 : ℝ)..t, |g' s| := abs_integral_le_integral_abs ht0
      _ ≤ ∫ s in (0 : ℝ)..t, C * Real.sqrt (metricTensor (γ s).val (deriv (fun r => (γ r).val) s)
            (deriv (fun r => (γ r).val) s)) :=
          integral_mono_on ht0 (hg'_cont.abs.intervalIntegrable 0 t)
            ((hspeed_cont.const_mul C).intervalIntegrable 0 t) hbound
  rw [hftc, intervalIntegral.integral_const_mul] at habs_int
  exact habs_int.trans (mul_le_mul_of_nonneg_left (speed_integrable_and_le hγ ht0 ht1 hB hlen) hC)
private lemma abs_coord_x_le' (q v : E13) :
    |v idxX| ≤ (baseL q) ^ ((1 : ℝ) / 8) * Real.sqrt (metricTensor q v v) := by
  have hL := baseL_pos q
  have hsq : (v idxX) ^ 2 ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v := by
    have hprod : ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2 = 1 := by
      unfold wHoriz
      rw [← mul_pow, ← Real.rpow_add hL, show (1 : ℝ) / 8 + -(1 : ℝ) / 8 = 0 by norm_num,
        Real.rpow_zero, one_pow]
    have h1 : (wHoriz q) ^ 2 * (v idxX) ^ 2 ≤ metricTensor q v v := by
      rw [metricTensor_self]
      have := wSph_pos q; have := wAxis_pos q
      linarith [show 0 ≤ wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 +
        wAxis q * (radCov q v) ^ 2 + (wHoriz q) ^ 2 * (v idxY) ^ 2 +
        (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 by positivity]
    calc (v idxX) ^ 2
        = (((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2) * (v idxX) ^ 2 := by rw [hprod, one_mul]
      _ = ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * ((wHoriz q) ^ 2 * (v idxX) ^ 2) := by ring
      _ ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
private lemma abs_coord_y_le' (q v : E13) :
    |v idxY| ≤ (baseL q) ^ ((1 : ℝ) / 8) * Real.sqrt (metricTensor q v v) := by
  have hL := baseL_pos q
  have hsq : (v idxY) ^ 2 ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v := by
    have hprod : ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2 = 1 := by
      unfold wHoriz
      rw [← mul_pow, ← Real.rpow_add hL, show (1 : ℝ) / 8 + -(1 : ℝ) / 8 = 0 by norm_num,
        Real.rpow_zero, one_pow]
    have h1 : (wHoriz q) ^ 2 * (v idxY) ^ 2 ≤ metricTensor q v v := by
      rw [metricTensor_self]
      have := wSph_pos q; have := wAxis_pos q
      linarith [show 0 ≤ wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 +
        wAxis q * (radCov q v) ^ 2 + (wHoriz q) ^ 2 * (v idxX) ^ 2 +
        (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 by positivity]
    calc (v idxY) ^ 2
        = (((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * (wHoriz q) ^ 2) * (v idxY) ^ 2 := by rw [hprod, one_mul]
      _ = ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * ((wHoriz q) ^ 2 * (v idxY) ^ 2) := by ring
      _ ≤ ((baseL q) ^ ((1 : ℝ) / 8)) ^ 2 * metricTensor q v v :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
private lemma abs_vert_form_le (q v : E13) :
    |v idxZ - q idxX * v idxY| ≤
      2 * Real.sqrt (baseU q) * (baseL q) ^ ((3 : ℝ) / 4) * Real.sqrt (metricTensor q v v) := by
  have hU := baseU_pos q
  have hL := baseL_pos q
  have hsq : (v idxZ - q idxX * v idxY) ^ 2 ≤
      (2 * Real.sqrt (baseU q) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 * metricTensor q v v := by
    have hprod : (2 * Real.sqrt (baseU q) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 *
        (wCent q) ^ 2 = 1 := by
      unfold wCent
      have hU1 : Real.sqrt (baseU q) * (baseU q) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU]; norm_num
      have hL1 : (baseL q) ^ ((3 : ℝ) / 4) * (baseL q) ^ (-(3 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hL]; norm_num
      rw [← mul_pow]
      have hbase : 2 * Real.sqrt (baseU q) * (baseL q) ^ ((3 : ℝ) / 4) *
          ((1 : ℝ) / 2 * ((baseU q) ^ (-(1 : ℝ) / 2) * (baseL q) ^ (-(3 : ℝ) / 4))) = 1 := by
        calc _ = (Real.sqrt (baseU q) * (baseU q) ^ (-(1 : ℝ) / 2)) *
                 ((baseL q) ^ ((3 : ℝ) / 4) * (baseL q) ^ (-(3 : ℝ) / 4)) := by ring
          _ = 1 * 1 := by rw [hU1, hL1]
          _ = 1 := one_mul 1
      rw [hbase, one_pow]
    have h1 : (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 ≤ metricTensor q v v := by
      rw [metricTensor_self]
      have := wSph_pos q; have := wAxis_pos q
      linarith [show 0 ≤ wSph q * ∑ i : Fin 10, (v (baseIdx i)) ^ 2 +
        wAxis q * (radCov q v) ^ 2 + (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) by positivity]
    calc (v idxZ - q idxX * v idxY) ^ 2
        = ((2 * Real.sqrt (baseU q) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 * (wCent q) ^ 2) *
            (v idxZ - q idxX * v idxY) ^ 2 := by rw [hprod, one_mul]
      _ = (2 * Real.sqrt (baseU q) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 *
            ((wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2) := by ring
      _ ≤ (2 * Real.sqrt (baseU q) * (baseL q) ^ ((3 : ℝ) / 4)) ^ 2 * metricTensor q v v :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
private def radPotAxis (q : E13) : ℝ := Real.sqrt (baseU q)
private lemma radPotAxis_contDiff : ContDiff ℝ ∞ radPotAxis :=
  contDiff_baseU.sqrt (fun q => (baseU_pos q).ne')
private lemma radPotAxis_deriv_bound (q v : E13) :
    |fderiv ℝ radPotAxis q v| ≤ Real.sqrt 2 * Real.sqrt (metricTensor q v v) := by
  have hU := baseU_pos q
  have hsqrtU : 0 < Real.sqrt (baseU q) := Real.sqrt_pos_of_pos hU
  have hfderiv : fderiv ℝ radPotAxis q v = radCov q v / Real.sqrt (baseU q) := by
    have hU_hd : HasFDerivAt baseU (2 • ∑ i : Fin 10, q (baseIdx i) • coordCLM (baseIdx i)) q := by
      unfold baseU radSq
      have hs : HasFDerivAt (fun x : E13 => ∑ i : Fin 10, (x (baseIdx i)) ^ 2)
          (∑ i : Fin 10, (2 * q (baseIdx i)) • coordCLM (baseIdx i)) q := by
        have hsum_fn : (fun x : E13 => ∑ i : Fin 10, (x (baseIdx i)) ^ 2) =
            ∑ i : Fin 10, (fun x : E13 => (x (baseIdx i)) ^ 2) := by funext x; simp
        rw [hsum_fn]
        apply HasFDerivAt.sum
        intro i _
        have hc : HasFDerivAt (fun x : E13 => x (baseIdx i)) (coordCLM (baseIdx i)) q :=
          (coordCLM (baseIdx i)).hasFDerivAt
        refine (hc.pow 2).congr_fderiv ?_
        ext w; simp
      refine ((hasFDerivAt_const (1 : ℝ) q).add hs).congr_fderiv ?_
      ext w; simp [Finset.mul_sum]; congr 1; ext i; ring
    have hrp : HasFDerivAt radPotAxis
        ((1 / Real.sqrt (baseU q)) • ∑ i : Fin 10, q (baseIdx i) • coordCLM (baseIdx i)) q := by
      unfold radPotAxis
      have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (baseU q))) (baseU q) :=
        Real.hasDerivAt_sqrt hU.ne'
      have h2 := h1.comp_hasFDerivAt q hU_hd
      refine h2.congr_fderiv ?_
      ext w
      change (1 / (2 * Real.sqrt (baseU q))) * ((2 : ℕ) • (∑ x, q (baseIdx x) • coordCLM (baseIdx x)) w) =
        (1 / Real.sqrt (baseU q)) * (∑ x, q (baseIdx x) • coordCLM (baseIdx x)) w
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      field_simp
    have := congrArg (fun L => L v) hrp.fderiv
    simpa [radCov, div_eq_inv_mul] using this
  rw [hfderiv, abs_div, abs_of_pos hsqrtU]
  have hsq : (|radCov q v| / Real.sqrt (baseU q)) ^ 2 ≤ 2 * metricTensor q v v := by
    rw [div_pow, sq_abs, Real.sq_sqrt hU.le, metricTensor_self]
    have h1_le_sqrt : 1 ≤ Real.sqrt (baseU q) := Real.one_le_sqrt.mpr (baseU_ge_one q)
    have hcoeff : 1 / baseU q ≤ 2 * wAxis q := by
      unfold wAxis
      rw [show 2 * (1 / (Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)))) =
        2 / (Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q))) by ring]
      rw [div_le_div_iff₀ hU (by positivity)]
      have hsqU : Real.sqrt (baseU q) * Real.sqrt (baseU q) = baseU q := Real.mul_self_sqrt hU.le
      nlinarith
    have hrest : 0 ≤ wSph q * (∑ i : Fin 10, (v (baseIdx i)) ^ 2) +
        (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) +
        (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2 := by
      have := wSph_pos q
      have : 0 ≤ ∑ i : Fin 10, (v (baseIdx i)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    calc (radCov q v) ^ 2 / baseU q
        = (1 / baseU q) * (radCov q v) ^ 2 := by ring
      _ ≤ (2 * wAxis q) * (radCov q v) ^ 2 := by gcongr
      _ = 2 * (wAxis q * (radCov q v) ^ 2) := by ring
      _ ≤ 2 * (wSph q * (∑ i : Fin 10, (v (baseIdx i)) ^ 2) +
               wAxis q * (radCov q v) ^ 2 +
               (wHoriz q) ^ 2 * ((v idxX) ^ 2 + (v idxY) ^ 2) +
               (wCent q) ^ 2 * (v idxZ - q idxX * v idxY) ^ 2) := by linarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
def embedE13 (x y z : ℝ) : E13 :=
  WithLp.toLp 2 (fun k : Fin 13 =>
    if k.val = 10 then x else if k.val = 11 then y else if k.val = 12 then z else 0)
def embedColbrook (x y z : ℝ) : ColbrookM :=
  ColbrookM.mk (embedE13 x y z)
@[simp] lemma embedE13_base (x y z : ℝ) (i : Fin 10) : embedE13 x y z (baseIdx i) = 0 := by
  have hi : i.val < 10 := i.isLt
  show (if i.val = 10 then x else if i.val = 11 then y else if i.val = 12 then z else 0) = 0
  have h10 : i.val ≠ 10 := by omega
  have h11 : i.val ≠ 11 := by omega
  have h12 : i.val ≠ 12 := by omega
  simp [h10, h11, h12]
@[simp] lemma embedE13_x (x y z : ℝ) : embedE13 x y z idxX = x := by
  simp [embedE13, idxX]
@[simp] lemma embedE13_y (x y z : ℝ) : embedE13 x y z idxY = y := by
  simp [embedE13, idxY]
@[simp] lemma embedE13_z (x y z : ℝ) : embedE13 x y z idxZ = z := by
  simp [embedE13, idxZ]
lemma baseU_embedE13 (x y z : ℝ) : baseU (embedE13 x y z) = 1 := by
  simp [baseU, radSq]
lemma baseL_embedE13 (x y z : ℝ) : baseL (embedE13 x y z) = 100 := by
  simp [baseL, baseU_embedE13]
lemma wHoriz_embedE13_le_one (x y z : ℝ) : wHoriz (embedE13 x y z) ≤ 1 := by
  unfold wHoriz
  rw [baseL_embedE13]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
private lemma dist_le_of_linear_path (p q : ColbrookM) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (metricTensor (p.val + t • (q.val - p.val)) (q.val - p.val) (q.val - p.val)) ≤ C) :
    dist p q ≤ C := by
  let γ : ℝ → E13 := fun t => p.val + t • (q.val - p.val)
  let σ : ℝ → ColbrookM := fun t => ColbrookM.mk (γ t)
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hσ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 σ (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff]
    refine ⟨colbrookHomeomorph.symm.continuous.comp hγ_smooth.continuous, fun _ _ => ?_⟩
    exact (hγ_smooth.of_le (by simp)).contDiffOn
  have hle : riemannianEDist 𝓘(ℝ, E13) p q ≤ pathELength 𝓘(ℝ, E13) σ 0 1 := by
    apply riemannianEDist_le_pathELength hσ_smooth
    · cases p; simp [σ, γ]
    · cases q; simp [σ, γ]
    · exact zero_le_one
  have hpath : pathELength 𝓘(ℝ, E13) σ 0 1 ≤ ENNReal.ofReal C := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t 1‖ₑ
        ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal C := by
          apply setLIntegral_mono' measurableSet_Icc
          intro t ht
          have hdiff : DifferentiableAt ℝ γ t := (hγ_smooth.differentiable (by simp)) t
          have hderiv : deriv γ t = q.val - p.val := by
            have hd : HasDerivAt γ (0 + (1 : ℝ) • (q.val - p.val)) t :=
              (hasDerivAt_const t p.val).add ((hasDerivAt_id t).smul_const (q.val - p.val))
            simpa using hd.deriv
          rw [enorm_tangent_eq, mfderiv_mk_eq hdiff, hderiv]
          exact ENNReal.ofReal_le_ofReal (hbound t ht)
      _ = ENNReal.ofReal C := by simp [Real.volume_Icc]
  have hedist : ENNReal.ofReal (dist p q) ≤ ENNReal.ofReal C := by
    rw [← edist_dist]
    exact hle.trans hpath
  exact ENNReal.ofReal_le_ofReal_iff hC |>.mp hedist
lemma dist_embed_deltaX (dx x y z : ℝ) :
    dist (embedColbrook x y z) (embedColbrook (x + dx) y z) ≤ |dx| := by
  refine dist_le_of_linear_path _ _ |dx| (abs_nonneg dx) ?_
  intro t _
  have hpt : embedE13 x y z + t • (embedE13 (x + dx) y z - embedE13 x y z) =
      embedE13 (x + t * dx) y z := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    by_cases h10 : k.val = 10
    · have hk : k = idxX := Fin.ext h10; rw [hk]; simp
    · by_cases h11 : k.val = 11
      · have hk : k = idxY := Fin.ext h11; rw [hk]; simp
      · by_cases h12 : k.val = 12
        · have hk : k = idxZ := Fin.ext h12; rw [hk]; simp
        · simp [embedE13, h10, h11, h12]
  have hvel : embedE13 (x + dx) y z - embedE13 x y z = embedE13 dx 0 0 := by
    ext k
    simp only [PiLp.sub_apply]
    by_cases h10 : k.val = 10
    · have hk : k = idxX := Fin.ext h10; rw [hk]; simp
    · by_cases h11 : k.val = 11
      · have hk : k = idxY := Fin.ext h11; rw [hk]; simp
      · by_cases h12 : k.val = 12
        · have hk : k = idxZ := Fin.ext h12; rw [hk]; simp
        · simp [embedE13, h10, h11, h12]
  change Real.sqrt (metricTensor (embedE13 x y z + t • (embedE13 (x + dx) y z - embedE13 x y z))
    (embedE13 (x + dx) y z - embedE13 x y z) (embedE13 (x + dx) y z - embedE13 x y z)) ≤ |dx|
  rw [hpt, hvel, metricTensor_self]
  simp only [embedE13_base, embedE13_x, embedE13_y, embedE13_z, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, radCov, sub_self,
    add_zero, zero_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (wHoriz_pos _).le, Real.sqrt_sq_eq_abs]
  calc wHoriz (embedE13 (x + t * dx) y z) * |dx|
      ≤ 1 * |dx| := mul_le_mul_of_nonneg_right (wHoriz_embedE13_le_one _ _ _) (abs_nonneg _)
    _ = |dx| := one_mul _
lemma dist_embed_deltaY (dy x y z : ℝ) :
    dist (embedColbrook x y z) (embedColbrook x (y + dy) (z + dy * x)) ≤ |dy| := by
  refine dist_le_of_linear_path _ _ |dy| (abs_nonneg dy) ?_
  intro t _
  have hpt : embedE13 x y z + t • (embedE13 x (y + dy) (z + dy * x) - embedE13 x y z) =
      embedE13 x (y + t * dy) (z + t * (dy * x)) := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    by_cases h10 : k.val = 10
    · have hk : k = idxX := Fin.ext h10; rw [hk]; simp
    · by_cases h11 : k.val = 11
      · have hk : k = idxY := Fin.ext h11; rw [hk]; simp
      · by_cases h12 : k.val = 12
        · have hk : k = idxZ := Fin.ext h12; rw [hk]; simp
        · simp [embedE13, h10, h11, h12]
  have hvel : embedE13 x (y + dy) (z + dy * x) - embedE13 x y z = embedE13 0 dy (dy * x) := by
    ext k
    simp only [PiLp.sub_apply]
    by_cases h10 : k.val = 10
    · have hk : k = idxX := Fin.ext h10; rw [hk]; simp
    · by_cases h11 : k.val = 11
      · have hk : k = idxY := Fin.ext h11; rw [hk]; simp
      · by_cases h12 : k.val = 12
        · have hk : k = idxZ := Fin.ext h12; rw [hk]; simp
        · simp [embedE13, h10, h11, h12]
  change Real.sqrt (metricTensor
    (embedE13 x y z + t • (embedE13 x (y + dy) (z + dy * x) - embedE13 x y z))
    (embedE13 x (y + dy) (z + dy * x) - embedE13 x y z)
    (embedE13 x (y + dy) (z + dy * x) - embedE13 x y z)) ≤ |dy|
  rw [hpt, hvel, metricTensor_self]
  simp only [embedE13_base, embedE13_x, embedE13_y, embedE13_z, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, radCov, add_zero, zero_add]
  have hvert : dy * x - x * dy = 0 := by ring
  rw [hvert, zero_pow (by norm_num), mul_zero, add_zero]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (wHoriz_pos _).le, Real.sqrt_sq_eq_abs]
  calc wHoriz (embedE13 x (y + t * dy) (z + t * (dy * x))) * |dy|
      ≤ 1 * |dy| := mul_le_mul_of_nonneg_right (wHoriz_embedE13_le_one _ _ _) (abs_nonneg _)
    _ = |dy| := one_mul _
lemma dist_embed_stepX (x y z : ℝ) :
    dist (embedColbrook x y z) (embedColbrook (x + 1) y z) ≤ 1 := by
  simpa using dist_embed_deltaX 1 x y z
lemma dist_embed_stepY (x y z : ℝ) :
    dist (embedColbrook x y z) (embedColbrook x (y + 1) (z + x)) ≤ 1 := by
  simpa using dist_embed_deltaY 1 x y z
lemma dist_embed_commutator (p q : ℕ) (x y z : ℝ) :
    dist (embedColbrook x y z) (embedColbrook x y (z + (p : ℝ) * (q : ℝ))) ≤
      2 * (p : ℝ) + 2 * (q : ℝ) := by
  let p0 := embedColbrook x y z
  let p1 := embedColbrook (x + (p : ℝ)) y z
  let p2 := embedColbrook (x + (p : ℝ)) (y + (q : ℝ)) (z + (q : ℝ) * (x + (p : ℝ)))
  let p3 := embedColbrook x (y + (q : ℝ)) (z + (q : ℝ) * (x + (p : ℝ)))
  let p4 := embedColbrook x y (z + (p : ℝ) * (q : ℝ))
  have h01 : dist p0 p1 ≤ (p : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] using dist_embed_deltaX (p : ℝ) x y z
  have h12 : dist p1 p2 ≤ (q : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] using dist_embed_deltaY (q : ℝ) (x + (p : ℝ)) y z
  have h23 : dist p2 p3 ≤ (p : ℝ) := by
    have h := dist_embed_deltaX (-(p : ℝ)) (x + (p : ℝ)) (y + (q : ℝ)) (z + (q : ℝ) * (x + (p : ℝ)))
    simpa [show x + (p : ℝ) + -(p : ℝ) = x by ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] using h
  have h34 : dist p3 p4 ≤ (q : ℝ) := by
    have h := dist_embed_deltaY (-(q : ℝ)) x (y + (q : ℝ)) (z + (q : ℝ) * (x + (p : ℝ)))
    have hring : z + (q : ℝ) * (x + (p : ℝ)) + -(q : ℝ) * x = z + (p : ℝ) * (q : ℝ) := by ring
    rw [show y + (q : ℝ) + -(q : ℝ) = y by ring, hring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at h
    exact h
  have ht1 : dist p0 p2 ≤ dist p0 p1 + dist p1 p2 := dist_triangle p0 p1 p2
  have ht2 : dist p0 p3 ≤ dist p0 p2 + dist p2 p3 := dist_triangle p0 p2 p3
  have ht3 : dist p0 p4 ≤ dist p0 p3 + dist p3 p4 := dist_triangle p0 p3 p4
  linarith
lemma dist_embed_deltaZ_nat (c : ℕ) (x y z : ℝ) :
    dist (embedColbrook x y z) (embedColbrook x y (z + (c : ℝ))) ≤
      8 * (Nat.sqrt c : ℝ) + 2 := by
  let s := Nat.sqrt c
  let r := c - s * s
  have hs_le : s * s ≤ c := Nat.sqrt_le c
  have hc_lt : c < (s + 1) * (s + 1) := Nat.lt_succ_sqrt c
  have hr_le : r ≤ 2 * s := by
    have h1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    omega
  have hc_eq : (c : ℝ) = (s : ℝ) * (s : ℝ) + (r : ℝ) := by
    have : c = s * s + r := by omega
    exact_mod_cast this
  have h1 := dist_embed_commutator s s x y z
  have h2 := dist_embed_commutator 1 r x y (z + (s : ℝ) * (s : ℝ))
  have htri := dist_triangle (embedColbrook x y z) (embedColbrook x y (z + (s : ℝ) * (s : ℝ)))
    (embedColbrook x y (z + (c : ℝ)))
  have h2' : dist (embedColbrook x y (z + (s : ℝ) * (s : ℝ))) (embedColbrook x y (z + (c : ℝ))) ≤
      2 + 2 * (r : ℝ) := by
    have harg : z + (c : ℝ) = z + (s : ℝ) * (s : ℝ) + (1 : ℕ) * (r : ℝ) := by
      simp only [Nat.cast_one, one_mul]; linarith
    rw [harg]
    simpa only [Nat.cast_one, mul_one] using h2
  have hr_cast : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hr_le
  linarith
lemma dist_embed_origin_le (a b c : ℕ) :
    dist (embedColbrook 0 0 0) (embedColbrook (a : ℝ) (b : ℝ) (c : ℝ)) ≤
      (a : ℝ) + (b : ℝ) + 8 * (Nat.sqrt c : ℝ) + 2 := by
  have h1 : dist (embedColbrook 0 0 0) (embedColbrook 0 (b : ℝ) 0) ≤ (b : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)] using dist_embed_deltaY (b : ℝ) 0 0 0
  have h2 : dist (embedColbrook 0 (b : ℝ) 0) (embedColbrook (a : ℝ) (b : ℝ) 0) ≤ (a : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)] using dist_embed_deltaX (a : ℝ) 0 (b : ℝ) 0
  have h3 : dist (embedColbrook (a : ℝ) (b : ℝ) 0) (embedColbrook (a : ℝ) (b : ℝ) (c : ℝ)) ≤
      8 * (Nat.sqrt c : ℝ) + 2 := by
    simpa using dist_embed_deltaZ_nat c (a : ℝ) (b : ℝ) 0
  linarith [dist_triangle (embedColbrook 0 0 0) (embedColbrook 0 (b : ℝ) 0)
    (embedColbrook (a : ℝ) (b : ℝ) (c : ℝ)),
    dist_triangle (embedColbrook 0 (b : ℝ) 0) (embedColbrook (a : ℝ) (b : ℝ) 0)
    (embedColbrook (a : ℝ) (b : ℝ) (c : ℝ))]
lemma dist_embed_stepZ_lower (a b c : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hbig : 10 * (100 + Real.log (9 * (k : ℝ))) ^ ((3 : ℝ) / 4) ≤ (k : ℝ)) :
    Real.sqrt (k : ℝ) / (3 * (100 + Real.log (9 * (k : ℝ))) ^ ((3 : ℝ) / 8)) ≤
      dist (embedColbrook a b c) (embedColbrook a b (c + (k : ℝ))) := by
  let Lk : ℝ := 100 + Real.log (9 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hLk_ge_100 : (100 : ℝ) ≤ Lk := by
    dsimp only [Lk]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 9 * (k : ℝ) by linarith)]
  have hLk_pos : 0 < Lk := by linarith
  let B : ℝ := Real.sqrt (k : ℝ) / (3 * Lk ^ ((3 : ℝ) / 8))
  have hB_pos : 0 < B := by positivity
  by_contra hlt
  push Not at hlt
  have hedist : riemannianEDist 𝓘(ℝ, E13) (embedColbrook a b c) (embedColbrook a b (c + (k : ℝ))) <
      ENNReal.ofReal B := by
    have : riemannianEDist 𝓘(ℝ, E13) (embedColbrook a b c) (embedColbrook a b (c + (k : ℝ))) =
        ENNReal.ofReal (dist (embedColbrook a b c) (embedColbrook a b (c + (k : ℝ)))) := by
      exact (edist_dist (embedColbrook a b c) (embedColbrook a b (c + (k : ℝ))))
    rw [this]
    exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr hlt
  rcases exists_lt_locally_constant_of_riemannianEDist_lt hedist zero_lt_one with
    ⟨γ, hγ0, hγ1, hγ_smooth, hlen, _, _⟩
  have hB_le_sqrtk : B ≤ Real.sqrt (k : ℝ) := by
    dsimp only [B]
    have hdenom : 1 ≤ 3 * Lk ^ ((3 : ℝ) / 8) := by
      have : (1 : ℝ) ≤ Lk ^ ((3 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    exact div_le_self (Real.sqrt_nonneg _) hdenom
  have hsqrtU_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (baseU (γ t).val) ≤ 1 + Real.sqrt 2 * B := by
    intro t ht
    have hdiff := abs_sub_le_of_fderiv_le' (radPotAxis_contDiff.of_le (by simp)) hγ_smooth
      ht.1 ht.2 (Real.sqrt_nonneg 2) hB_pos.le hlen.le
      (fun s _ => radPotAxis_deriv_bound (γ s).val (deriv (fun r => (γ r).val) s))
    have h1 := (abs_sub_le_iff.mp hdiff).1
    rw [hγ0] at h1
    change Real.sqrt (baseU (γ t).val) - Real.sqrt (baseU (embedE13 a b c)) ≤ Real.sqrt 2 * B at h1
    rw [baseU_embedE13, Real.sqrt_one] at h1
    linarith
  have hU_bound : ∀ t ∈ Icc (0 : ℝ) 1, baseU (γ t).val ≤ 9 * (k : ℝ) := by
    intro t ht
    have hs := hsqrtU_bound t ht
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hle : Real.sqrt (baseU (γ t).val) ≤ 3 * Real.sqrt (k : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.one_le_sqrt.mpr hk_ge_one
      nlinarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (baseU_pos _).le, mul_pow, Real.sq_sqrt hk_pos.le] at hsq
    linarith
  have hL_bound : ∀ t ∈ Icc (0 : ℝ) 1, baseL (γ t).val ≤ Lk := by
    intro t ht
    unfold baseL
    dsimp only [Lk]
    linarith [Real.log_le_log (baseU_pos (γ t).val) (hU_bound t ht)]
  have hx_bound : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).val idxX - a| ≤ Lk ^ ((1 : ℝ) / 8) * B := by
    intro t ht
    have hdiff := abs_sub_le_of_fderiv_le' (coordCLM idxX).contDiff hγ_smooth
      ht.1 ht.2 (by positivity : 0 ≤ Lk ^ ((1 : ℝ) / 8)) hB_pos.le hlen.le (fun s hs => by
        rw [(coordCLM idxX).hasFDerivAt.fderiv, coordCLM_apply]
        exact (abs_coord_x_le' _ _).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (baseL_pos _).le (hL_bound s ⟨hs.1, hs.2.trans ht.2⟩) (by norm_num))
          (Real.sqrt_nonneg _)))
    rw [hγ0, coordCLM_apply, coordCLM_apply] at hdiff
    simpa [embedColbrook] using hdiff
  have hc : ContDiff ℝ 1 (fun r => (γ r).val) := curve_val_contDiff' hγ_smooth
  let φ : ℝ → ℝ := fun t => (γ t).val idxZ - a * (γ t).val idxY
  let φ' : ℝ → ℝ := fun t =>
    (deriv (fun r => (γ r).val) t) idxZ - a * (deriv (fun r => (γ r).val) t) idxY
  have hφ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have hd := (hc.differentiable one_ne_zero t).hasDerivAt
    have hz : HasDerivAt (fun r => (γ r).val idxZ) ((deriv (fun r => (γ r).val) t) idxZ) t :=
      (coordCLM idxZ).hasFDerivAt.comp_hasDerivAt t hd
    have hy : HasDerivAt (fun r => (γ r).val idxY) ((deriv (fun r => (γ r).val) t) idxY) t :=
      (coordCLM idxY).hasFDerivAt.comp_hasDerivAt t hd
    exact hz.sub (hy.const_mul a)
  have hφ'_cont : Continuous φ' :=
    ((coordCLM idxZ).continuous.comp (hc.continuous_deriv le_rfl)).sub
      (continuous_const.mul ((coordCLM idxY).continuous.comp (hc.continuous_deriv le_rfl)))
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
    integral_eq_sub_of_hasDerivAt hφ_deriv (hφ'_cont.intervalIntegrable 0 1)
  have hφ_diff : φ 1 - φ 0 = (k : ℝ) := by
    simp only [φ, hγ0, hγ1, embedColbrook, embedE13_y, embedE13_z]
    ring
  let Ctot : ℝ := 2 * (1 + Real.sqrt 2 * B) * Lk ^ ((3 : ℝ) / 4) + Lk ^ ((1 : ℝ) / 4) * B
  have hspeed_cont : Continuous (fun t =>
      Real.sqrt (metricTensor (γ t).val (deriv (fun r => (γ r).val) t)
        (deriv (fun r => (γ r).val) t))) := by
    have hd : Continuous (fun r => deriv (fun s => (γ s).val) r) :=
      hc.continuous_deriv le_rfl
    refine Real.continuous_sqrt.comp ?_
    exact ((contDiff_metricTensor.continuous.comp hc.continuous).clm_apply hd).clm_apply hd
  have hφ'_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |φ' t| ≤ Ctot * Real.sqrt (metricTensor (γ t).val (deriv (fun r => (γ r).val) t)
        (deriv (fun r => (γ r).val) t)) := by
    intro t ht
    set q := (γ t).val
    set v := deriv (fun r => (γ r).val) t
    have hsplit : φ' t = (v idxZ - q idxX * v idxY) + (q idxX - a) * v idxY := by
      dsimp only [φ']; ring
    have h1 : |v idxZ - q idxX * v idxY| ≤
        2 * (1 + Real.sqrt 2 * B) * Lk ^ ((3 : ℝ) / 4) * Real.sqrt (metricTensor q v v) := by
      refine (abs_vert_form_le q v).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have hU := hsqrtU_bound t ht
      have hL := Real.rpow_le_rpow (baseL_pos q).le (hL_bound t ht) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      apply mul_le_mul (by linarith) hL (Real.rpow_nonneg (baseL_pos q).le _) (by positivity)
    have h2 : |(q idxX - a) * v idxY| ≤
        Lk ^ ((1 : ℝ) / 4) * B * Real.sqrt (metricTensor q v v) := by
      rw [abs_mul]
      have hx := hx_bound t ht
      have hy : |v idxY| ≤ Lk ^ ((1 : ℝ) / 8) * Real.sqrt (metricTensor q v v) :=
        (abs_coord_y_le' q v).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (baseL_pos q).le (hL_bound t ht) (by norm_num))
          (Real.sqrt_nonneg _))
      have hprod : Lk ^ ((1 : ℝ) / 8) * Lk ^ ((1 : ℝ) / 8) = Lk ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hLk_pos]; norm_num
      calc |q idxX - a| * |v idxY|
          ≤ (Lk ^ ((1 : ℝ) / 8) * B) * (Lk ^ ((1 : ℝ) / 8) * Real.sqrt (metricTensor q v v)) :=
            mul_le_mul hx hy (abs_nonneg _) (by positivity)
        _ = (Lk ^ ((1 : ℝ) / 8) * Lk ^ ((1 : ℝ) / 8)) * B * Real.sqrt (metricTensor q v v) := by ring
        _ = Lk ^ ((1 : ℝ) / 4) * B * Real.sqrt (metricTensor q v v) := by rw [hprod]
    calc |φ' t|
        = |(v idxZ - q idxX * v idxY) + (q idxX - a) * v idxY| := by rw [hsplit]
      _ ≤ |v idxZ - q idxX * v idxY| + |(q idxX - a) * v idxY| := abs_add_le _ _
      _ ≤ 2 * (1 + Real.sqrt 2 * B) * Lk ^ ((3 : ℝ) / 4) * Real.sqrt (metricTensor q v v) +
          Lk ^ ((1 : ℝ) / 4) * B * Real.sqrt (metricTensor q v v) := add_le_add h1 h2
      _ = Ctot * Real.sqrt (metricTensor q v v) := by dsimp only [Ctot]; ring
  have hk_le : (k : ℝ) ≤ Ctot * B := by
    calc (k : ℝ)
        = |φ 1 - φ 0| := by rw [hφ_diff, abs_of_pos hk_pos]
      _ = |∫ t in (0 : ℝ)..1, φ' t| := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..1, |φ' t| := abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, Ctot * Real.sqrt (metricTensor (γ t).val
            (deriv (fun r => (γ r).val) t) (deriv (fun r => (γ r).val) t)) :=
          integral_mono_on zero_le_one (hφ'_cont.abs.intervalIntegrable 0 1)
            ((hspeed_cont.const_mul Ctot).intervalIntegrable 0 1) hφ'_bound
      _ = Ctot * ∫ t in (0 : ℝ)..1, Real.sqrt (metricTensor (γ t).val
            (deriv (fun r => (γ r).val) t) (deriv (fun r => (γ r).val) t)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Ctot * B :=
          mul_le_mul_of_nonneg_left (speed_integrable_and_le hγ_smooth zero_le_one le_rfl hB_pos.le hlen.le)
            (by positivity)
  have hL14_le_L34 : Lk ^ ((1 : ℝ) / 4) ≤ Lk ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hB_sq : B ^ 2 = (k : ℝ) / (9 * Lk ^ ((3 : ℝ) / 4)) := by
    dsimp only [B]
    have hpow : (Lk ^ ((3 : ℝ) / 8)) ^ 2 = Lk ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLk_pos.le]
      norm_num
    rw [div_pow, Real.sq_sqrt hk_pos.le, mul_pow, hpow]
    norm_num
  have hsqrt2_le : Real.sqrt 2 * B ≤ 2 * B :=
    mul_le_mul_of_nonneg_right hsqrt2 hB_pos.le
  by_cases hB1 : B < 1
  · have hCtot_le : Ctot ≤ 7 * Lk ^ ((3 : ℝ) / 4) := by
      dsimp only [Ctot]
      have h1 : 2 * (1 + Real.sqrt 2 * B) * Lk ^ ((3 : ℝ) / 4) ≤ 6 * Lk ^ ((3 : ℝ) / 4) := by
        nlinarith [show (0 : ℝ) < Lk ^ ((3 : ℝ) / 4) by positivity]
      have h2 : Lk ^ ((1 : ℝ) / 4) * B ≤ Lk ^ ((3 : ℝ) / 4) := by
        have := mul_le_mul_of_nonneg_right hL14_le_L34 hB_pos.le
        nlinarith [show (0 : ℝ) < Lk ^ ((3 : ℝ) / 4) by positivity]
      linarith
    have : (k : ℝ) ≤ 7 * Lk ^ ((3 : ℝ) / 4) := by nlinarith [show (0 : ℝ) < Lk ^ ((3 : ℝ) / 4) by positivity]
    linarith [hbig, show (0 : ℝ) < Lk ^ ((3 : ℝ) / 4) by positivity]
  · push Not at hB1
    have hCtot_le : Ctot ≤ 7 * Lk ^ ((3 : ℝ) / 4) * B := by
      dsimp only [Ctot]
      have h1 : 2 * (1 + Real.sqrt 2 * B) * Lk ^ ((3 : ℝ) / 4) ≤ 6 * Lk ^ ((3 : ℝ) / 4) * B := by
        nlinarith [show (0 : ℝ) < Lk ^ ((3 : ℝ) / 4) by positivity]
      have h2 : Lk ^ ((1 : ℝ) / 4) * B ≤ Lk ^ ((3 : ℝ) / 4) * B :=
        mul_le_mul_of_nonneg_right hL14_le_L34 hB_pos.le
      linarith
    have hk_le_7 : (k : ℝ) ≤ 7 * Lk ^ ((3 : ℝ) / 4) * B ^ 2 := by nlinarith
    rw [hB_sq] at hk_le_7
    have hLk34_pos : 0 < Lk ^ ((3 : ℝ) / 4) := by positivity
    have hcancel : 7 * Lk ^ ((3 : ℝ) / 4) * ((k : ℝ) / (9 * Lk ^ ((3 : ℝ) / 4))) = (7 / 9 : ℝ) * (k : ℝ) := by
      field_simp
    rw [hcancel] at hk_le_7
    linarith
private def ramp (L t : ℕ) : ℝ :=
  if t ≤ L then (t : ℝ) / (L : ℝ)
  else if t ≤ 2 * L then 1
  else if t ≤ 3 * L then ((3 * L - t : ℕ) : ℝ) / (L : ℝ)
  else 0
private lemma ramp_nonneg (L t : ℕ) : 0 ≤ ramp L t := by
  unfold ramp; split_ifs <;> positivity
private lemma ramp_le_one {L : ℕ} (hL : 0 < L) (t : ℕ) : ramp L t ≤ 1 := by
  unfold ramp
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  split_ifs with h1 h2 h3
  · rw [div_le_one hLp]; exact_mod_cast h1
  · exact le_rfl
  · rw [div_le_one hLp]; exact_mod_cast (by omega : 3 * L - t ≤ L)
  · norm_num
private lemma ramp_zero (L : ℕ) : ramp L 0 = 0 := by
  simp [ramp]
private lemma ramp_eq_zero_of_ge {L t : ℕ} (ht : 3 * L ≤ t) : ramp L t = 0 := by
  unfold ramp
  split_ifs with h1 h2 h3
  · have : L = 0 := by omega
    subst this; simp
  · have : L = 0 := by omega
    omega
  · have : 3 * L - t = 0 := by omega
    simp [this]
  · rfl
private lemma ramp_eq_one {L t : ℕ} (hL : 0 < L) (h1 : L ≤ t) (h2 : t ≤ 2 * L) : ramp L t = 1 := by
  unfold ramp
  split_ifs with ht1
  · have ht : t = L := by omega
    rw [ht]
    have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    exact div_self hLp.ne'
  · rfl
private lemma ramp_lip_one {L : ℕ} (hL : 0 < L) (t : ℕ) :
    |ramp L (t + 1) - ramp L t| ≤ 1 / (L : ℝ) := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold ramp
  by_cases h1 : t + 1 ≤ L
  · have ht : t ≤ L := by omega
    simp only [h1, ht, ↓reduceIte]
    rw [show ((t + 1 : ℕ) : ℝ) / (L : ℝ) - (t : ℝ) / (L : ℝ) = 1 / (L : ℝ) by push_cast; ring]
    rw [abs_of_pos (by positivity)]
  · by_cases h2 : t + 1 ≤ 2 * L
    · by_cases ht1 : t ≤ L
      · have hteq : t = L := by omega
        rw [hteq]
        simp only [show ¬(L + 1 ≤ L) by omega, le_refl, ↓reduceIte, div_self hLp.ne',
          show (L + 1 ≤ 2 * L) by omega, sub_self, abs_zero]
        positivity
      · have ht2 : t ≤ 2 * L := by omega
        simp only [h1, h2, ht1, ht2, ↓reduceIte, sub_self, abs_zero]
        positivity
    · by_cases h3 : t + 1 ≤ 3 * L
      · by_cases ht2 : t ≤ 2 * L
        · have hteq : t = 2 * L := by omega
          rw [hteq]
          have : 3 * L - (2 * L + 1) = L - 1 := by omega
          have hcast : ((3 * L - (2 * L + 1) : ℕ) : ℝ) = (L : ℝ) - 1 := by
            rw [this]; rw [Nat.cast_sub hL]; simp
          simp only [show ¬(2 * L + 1 ≤ L) by omega, show ¬(2 * L + 1 ≤ 2 * L) by omega,
            show 2 * L + 1 ≤ 3 * L by omega, show ¬(2 * L ≤ L) by omega, le_refl, ↓reduceIte, hcast]
          rw [show ((L : ℝ) - 1) / (L : ℝ) - 1 = -(1 / (L : ℝ)) by field_simp; ring]
          rw [abs_neg, abs_of_pos (by positivity)]
        · have ht1 : ¬(t ≤ L) := by omega
          have ht3 : t ≤ 3 * L := by omega
          have hcast : ((3 * L - (t + 1) : ℕ) : ℝ) = ((3 * L - t : ℕ) : ℝ) - 1 := by
            have : 3 * L - (t + 1) = (3 * L - t) - 1 := by omega
            rw [this, Nat.cast_sub (by omega : 1 ≤ 3 * L - t)]; simp
          simp only [h1, h2, h3, ht1, ht2, ht3, ↓reduceIte, hcast]
          rw [show (((3 * L - t : ℕ) : ℝ) - 1) / (L : ℝ) - ((3 * L - t : ℕ) : ℝ) / (L : ℝ) =
            -(1 / (L : ℝ)) by field_simp; ring]
          rw [abs_neg, abs_of_pos (by positivity)]
      · by_cases ht3 : t ≤ 3 * L
        · have hteq : t = 3 * L := by omega
          rw [hteq]
          simp only [show ¬(3 * L + 1 ≤ L) by omega, show ¬(3 * L + 1 ≤ 2 * L) by omega,
            show ¬(3 * L + 1 ≤ 3 * L) by omega, show ¬(3 * L ≤ L) by omega,
            show ¬(3 * L ≤ 2 * L) by omega, le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
            zero_div, sub_self, abs_zero]
          positivity
        · have ht1 : ¬(t ≤ L) := by omega
          have ht2 : ¬(t ≤ 2 * L) := by omega
          simp only [h1, h2, h3, ht1, ht2, ht3, ↓reduceIte, sub_self, abs_zero]
          positivity
private def rampZ (S t : ℕ) : ℝ :=
  if t ≤ S then 0
  else if t ≤ 2 * S then ((t - S : ℕ) : ℝ) / (S : ℝ)
  else if t ≤ 4 * S then 1
  else if t ≤ 5 * S then ((5 * S - t : ℕ) : ℝ) / (S : ℝ)
  else 0
private lemma rampZ_nonneg (S t : ℕ) : 0 ≤ rampZ S t := by
  unfold rampZ; split_ifs <;> positivity
private lemma rampZ_le_one {S : ℕ} (hS : 0 < S) (t : ℕ) : rampZ S t ≤ 1 := by
  unfold rampZ
  have hSp : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  split_ifs with h1 h2 h3 h4
  · norm_num
  · rw [div_le_one hSp]; exact_mod_cast (by omega : t - S ≤ S)
  · exact le_rfl
  · rw [div_le_one hSp]; exact_mod_cast (by omega : 5 * S - t ≤ S)
  · norm_num
private lemma rampZ_eq_zero_of_le {S t : ℕ} (ht : t ≤ S) : rampZ S t = 0 := by
  simp [rampZ, ht]
private lemma rampZ_eq_zero_of_ge {S t : ℕ} (ht : 5 * S ≤ t) : rampZ S t = 0 := by
  unfold rampZ
  split_ifs with h1 h2 h3 h4
  · rfl
  · have : S = 0 := by omega
    omega
  · have : S = 0 := by omega
    omega
  · have : 5 * S - t = 0 := by omega
    simp [this]
  · rfl
private lemma rampZ_eq_one {S t : ℕ} (hS : 0 < S) (h1 : 2 * S ≤ t) (h2 : t ≤ 4 * S) : rampZ S t = 1 := by
  unfold rampZ
  split_ifs with ht1 ht2
  · omega
  · have : t = 2 * S := by omega
    subst this
    have : 2 * S - S = S := by omega
    rw [this]
    have hSp : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    exact div_self hSp.ne'
  · rfl
private lemma rampZ_lip_one {S : ℕ} (hS : 0 < S) (t : ℕ) :
    |rampZ S (t + 1) - rampZ S t| ≤ 1 / (S : ℝ) := by
  have hSp : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold rampZ
  by_cases h1 : t + 1 ≤ S
  · have ht : t ≤ S := by omega
    simp only [h1, ht, ↓reduceIte, sub_self, abs_zero]; positivity
  · by_cases h2 : t + 1 ≤ 2 * S
    · by_cases ht1 : t ≤ S
      · have hteq : t = S := by omega
        rw [hteq]
        have : S + 1 - S = 1 := by omega
        simp only [show ¬(S + 1 ≤ S) by omega, show S + 1 ≤ 2 * S by omega, le_refl, ↓reduceIte,
          this, Nat.cast_one, sub_zero]
        rw [abs_of_pos (by positivity)]
      · have ht2 : t ≤ 2 * S := by omega
        have hcast : ((t + 1 - S : ℕ) : ℝ) = ((t - S : ℕ) : ℝ) + 1 := by
          have : t + 1 - S = (t - S) + 1 := by omega
          rw [this]; push_cast; ring
        simp only [h1, h2, ht1, ht2, ↓reduceIte, hcast]
        rw [show (((t - S : ℕ) : ℝ) + 1) / (S : ℝ) - ((t - S : ℕ) : ℝ) / (S : ℝ) = 1 / (S : ℝ) by
          field_simp; ring]
        rw [abs_of_pos (by positivity)]
    · by_cases h3 : t + 1 ≤ 4 * S
      · by_cases ht2 : t ≤ 2 * S
        · have hteq : t = 2 * S := by omega
          rw [hteq]
          have : 2 * S - S = S := by omega
          simp only [show ¬(2 * S + 1 ≤ S) by omega, show ¬(2 * S + 1 ≤ 2 * S) by omega,
            show 2 * S + 1 ≤ 4 * S by omega, show ¬(2 * S ≤ S) by omega, le_refl, ↓reduceIte, this,
            div_self hSp.ne', sub_self, abs_zero]
          positivity
        · have ht1 : ¬(t ≤ S) := by omega
          have ht3 : t ≤ 4 * S := by omega
          simp only [h1, h2, h3, ht1, ht2, ht3, ↓reduceIte, sub_self, abs_zero]
          positivity
      · by_cases h4 : t + 1 ≤ 5 * S
        · by_cases ht3 : t ≤ 4 * S
          · have hteq : t = 4 * S := by omega
            rw [hteq]
            have : 5 * S - (4 * S + 1) = S - 1 := by omega
            have hcast : ((5 * S - (4 * S + 1) : ℕ) : ℝ) = (S : ℝ) - 1 := by
              rw [this, Nat.cast_sub hS]; simp
            simp only [show ¬(4 * S + 1 ≤ S) by omega, show ¬(4 * S + 1 ≤ 2 * S) by omega,
              show ¬(4 * S + 1 ≤ 4 * S) by omega, show 4 * S + 1 ≤ 5 * S by omega,
              show ¬(4 * S ≤ S) by omega, show ¬(4 * S ≤ 2 * S) by omega,
              le_refl, ↓reduceIte, hcast]
            rw [show ((S : ℝ) - 1) / (S : ℝ) - 1 = -(1 / (S : ℝ)) by field_simp; ring]
            rw [abs_neg, abs_of_pos (by positivity)]
          · have ht1 : ¬(t ≤ S) := by omega
            have ht2 : ¬(t ≤ 2 * S) := by omega
            have ht4 : t ≤ 5 * S := by omega
            have hcast : ((5 * S - (t + 1) : ℕ) : ℝ) = ((5 * S - t : ℕ) : ℝ) - 1 := by
              have : 5 * S - (t + 1) = (5 * S - t) - 1 := by omega
              rw [this, Nat.cast_sub (by omega : 1 ≤ 5 * S - t)]; simp
            simp only [h1, h2, h3, h4, ht1, ht2, ht3, ht4, ↓reduceIte, hcast]
            rw [show (((5 * S - t : ℕ) : ℝ) - 1) / (S : ℝ) - ((5 * S - t : ℕ) : ℝ) / (S : ℝ) =
              -(1 / (S : ℝ)) by field_simp; ring]
            rw [abs_neg, abs_of_pos (by positivity)]
        · by_cases ht4 : t ≤ 5 * S
          · have hteq : t = 5 * S := by omega
            rw [hteq]
            simp only [show ¬(5 * S + 1 ≤ S) by omega, show ¬(5 * S + 1 ≤ 2 * S) by omega,
              show ¬(5 * S + 1 ≤ 4 * S) by omega, show ¬(5 * S + 1 ≤ 5 * S) by omega,
              show ¬(5 * S ≤ S) by omega, show ¬(5 * S ≤ 2 * S) by omega,
              show ¬(5 * S ≤ 4 * S) by omega, le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
              zero_div, sub_self, abs_zero]
            positivity
          · have ht1 : ¬(t ≤ S) := by omega
            have ht2 : ¬(t ≤ 2 * S) := by omega
            have ht3 : ¬(t ≤ 4 * S) := by omega
            simp only [h1, h2, h3, h4, ht1, ht2, ht3, ht4, ↓reduceIte, sub_self, abs_zero]
            positivity
private lemma rampZ_lip_add {S : ℕ} (hS : 0 < S) (t s : ℕ) :
    |rampZ S (t + s) - rampZ S t| ≤ (s : ℝ) / (S : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := rampZ_lip_one hS (t + s)
    calc |rampZ S (t + (s + 1)) - rampZ S t|
        = |(rampZ S (t + s + 1) - rampZ S (t + s)) + (rampZ S (t + s) - rampZ S t)| := by
          congr 1; ring_nf
      _ ≤ |rampZ S (t + s + 1) - rampZ S (t + s)| + |rampZ S (t + s) - rampZ S t| := abs_add_le _ _
      _ ≤ 1 / (S : ℝ) + (s : ℝ) / (S : ℝ) := add_le_add h1 ih
      _ = ((s + 1 : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring
private lemma nat_rpow_three_fourths_bound (m : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ m' : ℕ, m < m' ∧ C * (103 + (m' : ℝ)) ^ ((3 : ℝ) / 4) < ((m' - m : ℕ) : ℝ) / 2 := by
  let A : ℝ := 2 * C + (m : ℝ) + 104
  have hA_pos : 0 < A := by positivity
  let m' : ℕ := ⌈A ^ (4 : ℕ)⌉₊ + m + 104
  refine ⟨m', by omega, ?_⟩
  have hA4_le : A ^ (4 : ℕ) ≤ (m' : ℝ) := by
    have h := Nat.le_ceil (A ^ (4 : ℕ))
    have : ⌈A ^ (4 : ℕ)⌉₊ ≤ m' := by omega
    exact h.trans (by exact_mod_cast this)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
  have hm'_ge : A ^ (4 : ℕ) ≤ (103 + (m' : ℝ)) := by linarith
  have hsub : ((m' - m : ℕ) : ℝ) = (m' : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub (by omega : m ≤ m')]
  have hbig : (103 + (m' : ℝ)) ^ ((1 : ℝ) / 4) ≥ A := by
    have h := Real.rpow_le_rpow (by positivity) hm'_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
      show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hsplit : (103 + (m' : ℝ)) =
      (103 + (m' : ℝ)) ^ ((1 : ℝ) / 4) * (103 + (m' : ℝ)) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 103 + (m' : ℝ))]
    norm_num
  have h34_ge_one : (1 : ℝ) ≤ (103 + (m' : ℝ)) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hhalf : ((m' : ℝ) - (m : ℝ)) / 2 ≥
      ((103 + (m' : ℝ)) - ((m : ℝ) + 103)) / 2 := by linarith
  rw [hsub]
  have hbound : 2 * C * (103 + (m' : ℝ)) ^ ((3 : ℝ) / 4) <
      (103 + (m' : ℝ)) ^ ((1 : ℝ) / 4) * (103 + (m' : ℝ)) ^ ((3 : ℝ) / 4) - ((m : ℝ) + 103) := by
    nlinarith [show (0 : ℝ) < (103 + (m' : ℝ)) ^ ((3 : ℝ) / 4) by positivity]
  rw [← hsplit] at hbound
  linarith
private lemma harmonic_sum_dyadic_le (r : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (k : ℝ) ≤ 1 + (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsp : Finset.Icc (1 : ℕ) (2 ^ (r + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ r) ∪ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
    have hdj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ r)) (Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsp, Finset.sum_union hdj]
    have hblk : ∑ k ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)), (1 : ℝ) / (k : ℝ) ≤ 1 := by
      calc ∑ k ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)), (1 : ℝ) / (k : ℝ)
          ≤ ∑ _k ∈ Finset.Icc (2 ^ r + 1 : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
            apply Finset.sum_le_sum; intro k hk
            simp only [Finset.mem_Icc] at hk
            exact one_div_le_one_div_of_le (by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2))
              (by exact_mod_cast (by omega : 2 ^ r ≤ k))
        _ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            have hcard : 2 ^ (r + 1) + 1 - (2 ^ r + 1) = 2 ^ r := by omega
            rw [hcard]
            have hne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.pow_pos (by norm_num : 0 < 2)).ne'
            field_simp
    push_cast; linarith only [ih, hblk]
set_option maxHeartbeats 800000 in
theorem not_hasEmbeddingWithDistortionBelow_colbrookM (d : ℕ) (D : ℝ) (hD : 0 < D) :
    ¬ ∃ (f : ColbrookM → EuclideanSpace ℝ (Fin d)) (lower upper : ℝ),
        0 < lower ∧ 0 < upper ∧ upper / lower < D ∧
        ∀ x y : ColbrookM, lower * dist x y ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ upper * dist x y := by
  rintro ⟨f, lower, upper, hlo, hup, hdist, hbilip⟩
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  let C0 : ℝ := 288 / Real.sin (1 / 2) ^ 2 * 45 * 16649
  have hC0_pos : 0 < C0 := by positivity
  let m0 : ℕ := 500
  have hbig_all : ∀ k : ℕ, 2 ^ m0 ≤ k →
      10 * (100 + Real.log (9 * (k : ℝ))) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this
    have h2_500 : (10 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (500 : ℕ) := by
      have h1 : (10 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (150 : ℕ) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num)
      have h2 : (10 : ℝ) ^ (150 : ℕ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (50 : ℕ) := by
        rw [← pow_mul]
      have h3 : ((10 : ℝ) ^ (3 : ℕ)) ^ (50 : ℕ) ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (50 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by norm_num) 50
      have h4 : ((2 : ℝ) ^ (10 : ℕ)) ^ (50 : ℕ) = (2 : ℝ) ^ (500 : ℕ) := by
        rw [← pow_mul]
      calc (10 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (150 : ℕ) := h1
        _ = ((10 : ℝ) ^ (3 : ℕ)) ^ (50 : ℕ) := h2
        _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (50 : ℕ) := h3
        _ = (2 : ℝ) ^ (500 : ℕ) := h4
    have hk_ge_100 : (10 : ℝ) ^ (100 : ℕ) ≤ (k : ℝ) :=
      h2_500.trans (by exact_mod_cast hk)
    have hk_ge_2e6 : (2000000 : ℝ) ≤ (k : ℝ) := by
      have : (2000000 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by
        have h1 : (2000000 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num
        exact h1.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num))
      exact this.trans hk_ge_100
    have hLk_le_small : 100 + Real.log (9 * (k : ℝ)) ≤ (k : ℝ) / 10000 := by
      have h3 : Real.log (9 * (k : ℝ)) = 4 * Real.log ((9 * (k : ℝ)) ^ ((1 : ℝ) / 4)) := by
        rw [Real.log_rpow (by positivity)]; ring
      have h4 : Real.log ((9 * (k : ℝ)) ^ ((1 : ℝ) / 4)) ≤ (9 * (k : ℝ)) ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h5 : (9 * (k : ℝ)) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) / 50000 := by
        have h9k : 9 * (k : ℝ) ≤ ((k : ℝ) / 50000) ^ (4 : ℕ) := by
          have hbig3 : 9 * (50000 : ℝ) ^ 4 ≤ (k : ℝ) ^ 3 := by
            have h1 : 9 * (50000 : ℝ) ^ 4 ≤ (10 : ℝ) ^ (100 : ℕ) := by
              have : 9 * (50000 : ℝ) ^ 4 ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
              exact this.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num))
            have h2 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
              calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
                _ ≤ (k : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hk_pos.le
                _ = (k : ℝ) ^ 3 := by ring
            linarith
          have hmul : 9 * (50000 : ℝ) ^ 4 * (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
          have hdiv_eq : ((k : ℝ) / 50000) ^ (4 : ℕ) = (k : ℝ) ^ 4 / (50000 : ℝ) ^ 4 := by ring
          rw [hdiv_eq, le_div_iff₀ (by positivity)]
          linarith
        have h := Real.rpow_le_rpow (by positivity) h9k (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) / 50000),
          show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h
        exact h
      linarith
    have hpow := Real.rpow_le_self_of_one_le
      (show (1 : ℝ) ≤ 100 + Real.log (9 * (k : ℝ)) by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 9 * (k : ℝ) by linarith)])
      (by norm_num : (3 : ℝ) / 4 ≤ 1)
    linarith
  obtain ⟨m, hm_gt, hm_big⟩ := nat_rpow_three_fourths_bound (2 * m0) (27 * C0 * D ^ 2) (by positivity)
  have hm_gt_m0 : m0 < m := by omega
  let K : ℕ := 2 ^ m
  let M : ℕ := 2 ^ m + 4
  have hM_ge_4 : 4 ≤ M := Nat.le_add_left 4 (2 ^ m)
  have hM_pos : 0 < M := by omega
  have hS_pos : 0 < M * M := by positivity
  have hK_le_S : K ≤ M * M := by
    have : 2 ^ m ≤ M := Nat.le_add_right _ _
    calc K = 2 ^ m := rfl
      _ ≤ M := this
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * M := Nat.mul_le_mul_left M (by nlinarith)
  let N : ℕ := 6 * (M * M)
  have hN : 0 < N := by positivity
  let Φ : H3F N → ColbrookM := fun g => embedColbrook (g.1.val : ℝ) (g.2.1.val : ℝ) (g.2.2.val : ℝ)
  let ψ : H3F N → ℝ := fun g => ramp M g.1.val * ramp M g.2.1.val * rampZ (M * M) g.2.2.val
  let u : H3F N → EuclideanSpace ℝ (Fin d) := fun g => ψ g • (f (Φ g) - f (embedColbrook 0 0 0))
  have hψ_nonneg : ∀ g : H3F N, 0 ≤ ψ g := fun g =>
    mul_nonneg (mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _)) (rampZ_nonneg _ _)
  have hψ_le_one : ∀ g : H3F N, ψ g ≤ 1 := fun g => by
    have ha := ramp_le_one hM_pos g.1.val
    have hb := ramp_le_one hM_pos g.2.1.val
    have hc := rampZ_le_one hS_pos g.2.2.val
    exact mul_le_one₀ (mul_le_one₀ ha (ramp_nonneg _ _) hb) (rampZ_nonneg _ _) hc
  have hf_box : ∀ g : H3F N, g.1.val < 3 * M → g.2.1.val < 3 * M → g.2.2.val < 5 * (M * M) →
      ‖f (Φ g) - f (embedColbrook 0 0 0)‖ ≤ 31 * (M : ℝ) * upper := by
    intro g ha hb hc
    have hsqrt_c : Nat.sqrt g.2.2.val ≤ 3 * M := by
      have : g.2.2.val ≤ (3 * M) * (3 * M) := by nlinarith
      exact (Nat.sqrt_le_sqrt this).trans (by rw [Nat.sqrt_eq])
    have hdist_le : dist (embedColbrook 0 0 0) (Φ g) ≤ 31 * (M : ℝ) := by
      have h := dist_embed_origin_le g.1.val g.2.1.val g.2.2.val
      have ha' : (g.1.val : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast ha.le
      have hb' : (g.2.1.val : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hb.le
      have hs' : (Nat.sqrt g.2.2.val : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hsqrt_c
      have hM' : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_4
      linarith
    have hf_le := (hbilip (Φ g) (embedColbrook 0 0 0)).2
    rw [dist_eq_norm, dist_comm (Φ g)] at hf_le
    nlinarith
  let box : Finset (H3F N) := Finset.univ.filter
    (fun g : H3F N => g.1.val < 3 * M ∧ g.2.1.val < 3 * M ∧ g.2.2.val < 5 * (M * M))
  have hbox_card : (box.card : ℝ) ≤ 45 * (M : ℝ) ^ 4 := by
    have hsub : box.card ≤ (3 * M) * ((3 * M) * (5 * (M * M))) := by
      let f_inj : H3F N → Fin (3 * M) × Fin (3 * M) × Fin (5 * (M * M)) := fun g =>
        (⟨g.1.val % (3 * M), Nat.mod_lt _ (by omega)⟩,
         ⟨g.2.1.val % (3 * M), Nat.mod_lt _ (by omega)⟩,
         ⟨g.2.2.val % (5 * (M * M)), Nat.mod_lt _ (by omega)⟩)
      have hinj : Set.InjOn f_inj (box : Set (H3F N)) := by
        intro g1 hg1 g2 hg2 heq
        simp only [box, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
        have h1 := congrArg (fun p => p.1.val) heq
        have h2 := congrArg (fun p => p.2.1.val) heq
        have h3 := congrArg (fun p => p.2.2.val) heq
        dsimp only [f_inj] at h1 h2 h3
        rw [Nat.mod_eq_of_lt hg1.1, Nat.mod_eq_of_lt hg2.1] at h1
        rw [Nat.mod_eq_of_lt hg1.2.1, Nat.mod_eq_of_lt hg2.2.1] at h2
        rw [Nat.mod_eq_of_lt hg1.2.2, Nat.mod_eq_of_lt hg2.2.2] at h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
      have := Finset.card_le_card_of_injOn f_inj (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_prod, Fintype.card_fin] using this
    have : (box.card : ℝ) ≤ ((3 * M) * ((3 * M) * (5 * (M * M))) : ℕ) := by exact_mod_cast hsub
    push_cast at this
    linarith
  have hshiftX_sum : ∑ g : H3F N, ‖u (shiftX hN g) - u g‖ ^ 2 ≤
      45 * (M : ℝ) ^ 4 * (32 * upper) ^ 2 := by
    have hzero : ∀ g : H3F N, g ∉ box → ‖u (shiftX hN g) - u g‖ ^ 2 = 0 := by
      intro g hg
      simp only [box, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hg
      have hψg : ψ g = 0 := by
        dsimp only [ψ]
        rcases hg with h1 | h2 | h3
        · simp [ramp_eq_zero_of_ge h1]
        · simp [ramp_eq_zero_of_ge h2]
        · simp [rampZ_eq_zero_of_ge h3]
      have hψs : ψ (shiftX hN g) = 0 := by
        dsimp only [ψ, shiftX]
        rcases hg with h1 | h2 | h3
        · by_cases hwrap : g.1.val + 1 < N
          · rw [Nat.mod_eq_of_lt hwrap, ramp_eq_zero_of_ge (by omega : 3 * M ≤ g.1.val + 1)]; simp
          · have : g.1.val + 1 = N := by omega
            rw [this, Nat.mod_self, ramp_zero]; simp
        · simp [ramp_eq_zero_of_ge h2]
        · simp [rampZ_eq_zero_of_ge h3]
      simp [u, hψg, hψs]
    have hstep : ∀ g ∈ box, ‖u (shiftX hN g) - u g‖ ≤ 32 * upper := by
      intro g hg
      simp only [box, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hnowrap : (g.1.val + 1) % N = g.1.val + 1 := Nat.mod_eq_of_lt (by dsimp only [N]; nlinarith)
      have hdiff_f : ‖f (Φ (shiftX hN g)) - f (Φ g)‖ ≤ upper := by
        have h := (hbilip (Φ (shiftX hN g)) (Φ g)).2
        rw [dist_eq_norm, dist_comm (Φ (shiftX hN g))] at h
        have hd : dist (Φ g) (Φ (shiftX hN g)) ≤ 1 := by
          dsimp only [Φ, shiftX]
          rw [hnowrap, Nat.cast_add, Nat.cast_one]
          exact dist_embed_stepX _ _ _
        nlinarith
      have hdiff_ψ : |ψ (shiftX hN g) - ψ g| ≤ 1 / (M : ℝ) := by
        dsimp only [ψ, shiftX]
        rw [hnowrap, show ramp M (g.1.val + 1) * ramp M g.2.1.val * rampZ (M * M) g.2.2.val -
            ramp M g.1.val * ramp M g.2.1.val * rampZ (M * M) g.2.2.val =
            (ramp M (g.1.val + 1) - ramp M g.1.val) * (ramp M g.2.1.val * rampZ (M * M) g.2.2.val) by ring]
        rw [abs_mul, abs_of_nonneg (mul_nonneg (ramp_nonneg _ _) (rampZ_nonneg _ _))]
        calc |ramp M (g.1.val + 1) - ramp M g.1.val| * (ramp M g.2.1.val * rampZ (M * M) g.2.2.val)
            ≤ (1 / (M : ℝ)) * 1 := mul_le_mul (ramp_lip_one hM_pos _)
                (mul_le_one₀ (ramp_le_one hM_pos _) (rampZ_nonneg _ _) (rampZ_le_one hS_pos _))
                (mul_nonneg (ramp_nonneg _ _) (rampZ_nonneg _ _)) (by positivity)
          _ = 1 / (M : ℝ) := mul_one _
      have hsplit : u (shiftX hN g) - u g =
          ψ (shiftX hN g) • (f (Φ (shiftX hN g)) - f (Φ g)) +
          (ψ (shiftX hN g) - ψ g) • (f (Φ g) - f (embedColbrook 0 0 0)) := by
        dsimp only [u]; rw [smul_sub, sub_smul, smul_sub, smul_sub, smul_sub]; abel
      calc ‖u (shiftX hN g) - u g‖
          ≤ ‖ψ (shiftX hN g) • (f (Φ (shiftX hN g)) - f (Φ g))‖ +
            ‖(ψ (shiftX hN g) - ψ g) • (f (Φ g) - f (embedColbrook 0 0 0))‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ = ψ (shiftX hN g) * ‖f (Φ (shiftX hN g)) - f (Φ g)‖ +
            |ψ (shiftX hN g) - ψ g| * ‖f (Φ g) - f (embedColbrook 0 0 0)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hψ_nonneg _), Real.norm_eq_abs]
        _ ≤ 1 * upper + (1 / (M : ℝ)) * (31 * (M : ℝ) * upper) := by
            apply add_le_add
            · exact mul_le_mul (hψ_le_one _) hdiff_f (norm_nonneg _) zero_le_one
            · exact mul_le_mul hdiff_ψ (hf_box g hg.1 hg.2.1 hg.2.2) (norm_nonneg _) (by positivity)
        _ = 32 * upper := by
            have hMp : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
            field_simp; ring
    rw [← Finset.sum_subset (Finset.subset_univ box) (fun g _ hg => hzero g hg)]
    calc ∑ g ∈ box, ‖u (shiftX hN g) - u g‖ ^ 2
        ≤ ∑ _g ∈ box, (32 * upper) ^ 2 :=
          Finset.sum_le_sum fun g hg => pow_le_pow_left₀ (norm_nonneg _) (hstep g hg) 2
      _ = (box.card : ℝ) * (32 * upper) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 45 * (M : ℝ) ^ 4 * (32 * upper) ^ 2 := mul_le_mul_of_nonneg_right hbox_card (sq_nonneg _)
  have hshiftY_sum : ∑ g : H3F N, ‖u (shiftY hN g) - u g‖ ^ 2 ≤
      45 * (M : ℝ) ^ 4 * (125 * upper) ^ 2 := by
    have hzero : ∀ g : H3F N, g ∉ box → ‖u (shiftY hN g) - u g‖ ^ 2 = 0 := by
      intro g hg
      simp only [box, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hg
      have hψg : ψ g = 0 := by
        dsimp only [ψ]
        rcases hg with h1 | h2 | h3
        · simp [ramp_eq_zero_of_ge h1]
        · simp [ramp_eq_zero_of_ge h2]
        · simp [rampZ_eq_zero_of_ge h3]
      have hψs : ψ (shiftY hN g) = 0 := by
        dsimp only [ψ, shiftY]
        by_cases h1 : 3 * M ≤ g.1.val
        · simp [ramp_eq_zero_of_ge h1]
        · rcases hg with h1' | h2 | h3
          · omega
          · by_cases hwrap : g.2.1.val + 1 < N
            · rw [Nat.mod_eq_of_lt hwrap, ramp_eq_zero_of_ge (by omega : 3 * M ≤ g.2.1.val + 1)]; simp
            · have : g.2.1.val + 1 = N := by omega
              rw [this, Nat.mod_self, ramp_zero]; simp
          · by_cases hwrap : g.2.2.val + g.1.val < N
            · rw [Nat.mod_eq_of_lt hwrap, rampZ_eq_zero_of_ge (by omega : 5 * (M * M) ≤ g.2.2.val + g.1.val)]; simp
            · have hrem : (g.2.2.val + g.1.val) % N ≤ M * M := by
                have hlt : g.2.2.val + g.1.val - N < N := by omega
                have heq : g.2.2.val + g.1.val = N + (g.2.2.val + g.1.val - N) := by omega
                rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
                have : 3 * M ≤ M * M := by nlinarith
                omega
              rw [rampZ_eq_zero_of_le hrem]; simp
      simp [u, hψg, hψs]
    have hstep : ∀ g ∈ box, ‖u (shiftY hN g) - u g‖ ≤ 125 * upper := by
      intro g hg
      simp only [box, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hnowrap_b : (g.2.1.val + 1) % N = g.2.1.val + 1 := Nat.mod_eq_of_lt (by dsimp only [N]; nlinarith)
      have hnowrap_c : (g.2.2.val + g.1.val) % N = g.2.2.val + g.1.val :=
        Nat.mod_eq_of_lt (by dsimp only [N]; nlinarith)
      have hdiff_f : ‖f (Φ (shiftY hN g)) - f (Φ g)‖ ≤ upper := by
        have h := (hbilip (Φ (shiftY hN g)) (Φ g)).2
        rw [dist_eq_norm, dist_comm (Φ (shiftY hN g))] at h
        have hd : dist (Φ g) (Φ (shiftY hN g)) ≤ 1 := by
          dsimp only [Φ, shiftY]
          rw [hnowrap_b, hnowrap_c, Nat.cast_add, Nat.cast_one, Nat.cast_add]
          exact dist_embed_stepY _ _ _
        nlinarith
      have hdiff_ψ : |ψ (shiftY hN g) - ψ g| ≤ 4 / (M : ℝ) := by
        dsimp only [ψ, shiftY]
        rw [hnowrap_b, hnowrap_c]
        have hsplit : ramp M g.1.val * ramp M (g.2.1.val + 1) * rampZ (M * M) (g.2.2.val + g.1.val) -
            ramp M g.1.val * ramp M g.2.1.val * rampZ (M * M) g.2.2.val =
            ramp M g.1.val * (ramp M (g.2.1.val + 1) - ramp M g.2.1.val) *
              rampZ (M * M) (g.2.2.val + g.1.val) +
            ramp M g.1.val * ramp M g.2.1.val *
              (rampZ (M * M) (g.2.2.val + g.1.val) - rampZ (M * M) g.2.2.val) := by ring
        rw [hsplit]
        have ht1 : |ramp M g.1.val * (ramp M (g.2.1.val + 1) - ramp M g.2.1.val) *
            rampZ (M * M) (g.2.2.val + g.1.val)| ≤ 1 / (M : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (ramp_nonneg _ _), abs_of_nonneg (rampZ_nonneg _ _)]
          calc ramp M g.1.val * |ramp M (g.2.1.val + 1) - ramp M g.2.1.val| *
                rampZ (M * M) (g.2.2.val + g.1.val)
              ≤ 1 * (1 / (M : ℝ)) * 1 := mul_le_mul
                  (mul_le_mul (ramp_le_one hM_pos _) (ramp_lip_one hM_pos _) (abs_nonneg _) zero_le_one)
                  (rampZ_le_one hS_pos _) (rampZ_nonneg _ _) (by positivity)
            _ = 1 / (M : ℝ) := by ring
        have ht2 : |ramp M g.1.val * ramp M g.2.1.val *
            (rampZ (M * M) (g.2.2.val + g.1.val) - rampZ (M * M) g.2.2.val)| ≤ 3 / (M : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (ramp_nonneg _ _), abs_of_nonneg (ramp_nonneg _ _)]
          have hlip : |rampZ (M * M) (g.2.2.val + g.1.val) - rampZ (M * M) g.2.2.val| ≤ 3 / (M : ℝ) := by
            refine (rampZ_lip_add hS_pos g.2.2.val g.1.val).trans ?_
            have ha' : (g.1.val : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hg.1.le
            have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
            push_cast
            calc (g.1.val : ℝ) / ((M : ℝ) * (M : ℝ))
                ≤ (3 * (M : ℝ)) / ((M : ℝ) * (M : ℝ)) := by gcongr
              _ = 3 / (M : ℝ) := by field_simp
          calc ramp M g.1.val * ramp M g.2.1.val *
                |rampZ (M * M) (g.2.2.val + g.1.val) - rampZ (M * M) g.2.2.val|
              ≤ 1 * 1 * (3 / (M : ℝ)) := mul_le_mul
                  (mul_le_mul (ramp_le_one hM_pos _) (ramp_le_one hM_pos _) (ramp_nonneg _ _) zero_le_one)
                  hlip (abs_nonneg _) (by positivity)
            _ = 3 / (M : ℝ) := by ring
        calc |ramp M g.1.val * (ramp M (g.2.1.val + 1) - ramp M g.2.1.val) *
              rampZ (M * M) (g.2.2.val + g.1.val) +
              ramp M g.1.val * ramp M g.2.1.val *
              (rampZ (M * M) (g.2.2.val + g.1.val) - rampZ (M * M) g.2.2.val)|
            ≤ 1 / (M : ℝ) + 3 / (M : ℝ) := (abs_add_le _ _).trans (add_le_add ht1 ht2)
          _ = 4 / (M : ℝ) := by ring
      have hsplit : u (shiftY hN g) - u g =
          ψ (shiftY hN g) • (f (Φ (shiftY hN g)) - f (Φ g)) +
          (ψ (shiftY hN g) - ψ g) • (f (Φ g) - f (embedColbrook 0 0 0)) := by
        dsimp only [u]; rw [smul_sub, sub_smul, smul_sub, smul_sub, smul_sub]; abel
      calc ‖u (shiftY hN g) - u g‖
          ≤ ‖ψ (shiftY hN g) • (f (Φ (shiftY hN g)) - f (Φ g))‖ +
            ‖(ψ (shiftY hN g) - ψ g) • (f (Φ g) - f (embedColbrook 0 0 0))‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ = ψ (shiftY hN g) * ‖f (Φ (shiftY hN g)) - f (Φ g)‖ +
            |ψ (shiftY hN g) - ψ g| * ‖f (Φ g) - f (embedColbrook 0 0 0)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hψ_nonneg _), Real.norm_eq_abs]
        _ ≤ 1 * upper + (4 / (M : ℝ)) * (31 * (M : ℝ) * upper) := by
            apply add_le_add
            · exact mul_le_mul (hψ_le_one _) hdiff_f (norm_nonneg _) zero_le_one
            · exact mul_le_mul hdiff_ψ (hf_box g hg.1 hg.2.1 hg.2.2) (norm_nonneg _) (by positivity)
        _ = 125 * upper := by
            have hMp : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
            field_simp; ring
    rw [← Finset.sum_subset (Finset.subset_univ box) (fun g _ hg => hzero g hg)]
    calc ∑ g ∈ box, ‖u (shiftY hN g) - u g‖ ^ 2
        ≤ ∑ _g ∈ box, (125 * upper) ^ 2 :=
          Finset.sum_le_sum fun g hg => pow_le_pow_left₀ (norm_nonneg _) (hstep g hg) 2
      _ = (box.card : ℝ) * (125 * upper) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 45 * (M : ℝ) ^ 4 * (125 * upper) ^ 2 := mul_le_mul_of_nonneg_right hbox_card (sq_nonneg _)
  have hpoinc := discrete_vertical_poincare_euclidean hN K u
  let core : Finset (H3F N) := Finset.univ.filter
    (fun g : H3F N => M ≤ g.1.val ∧ g.1.val < 2 * M ∧ M ≤ g.2.1.val ∧ g.2.1.val < 2 * M ∧
      2 * (M * M) ≤ g.2.2.val ∧ g.2.2.val < 3 * (M * M))
  have hcore_card : (core.card : ℝ) = (M : ℝ) ^ 4 := by
    have h2M_lt_N : 2 * M < N := by dsimp only [N]; nlinarith
    let e : (Fin M × Fin M × Fin (M * M)) → H3F N := fun t =>
      (⟨M + t.1.val, by omega⟩, ⟨M + t.2.1.val, by omega⟩, ⟨2 * (M * M) + t.2.2.val, by omega⟩)
    have hbij : core.card = Fintype.card (Fin M × Fin M × Fin (M * M)) := by
      symm
      apply Finset.card_bij (fun t _ => e t)
      · intro t _
        simp only [core, e, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · intro t1 _ t2 _ h
        have h1 := congrArg (fun p => p.1.val) h
        have h2 := congrArg (fun p => p.2.1.val) h
        have h3 := congrArg (fun p => p.2.2.val) h
        dsimp only [e] at h1 h2 h3
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      · intro g hg
        simp only [core, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨(⟨g.1.val - M, by omega⟩, ⟨g.2.1.val - M, by omega⟩,
                 ⟨g.2.2.val - 2 * (M * M), by omega⟩), Finset.mem_univ _, ?_⟩
        exact Prod.ext (Fin.ext (by dsimp [e]; omega))
          (Prod.ext (Fin.ext (by dsimp [e]; omega)) (Fin.ext (by dsimp [e]; omega)))
    have hcast : (core.card : ℝ) = (Fintype.card (Fin M × Fin M × Fin (M * M)) : ℝ) := by
      exact_mod_cast hbij
    rw [hcast, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  let LK : ℝ := 100 + Real.log (9 * (K : ℝ))
  have hLK_pos : 0 < LK := by
    dsimp only [LK]
    have hK_pos : 0 < K := Nat.pow_pos (by norm_num)
    have : (1 : ℝ) ≤ 9 * (K : ℝ) := by exact_mod_cast (show 1 ≤ 9 * K by omega)
    linarith [Real.log_nonneg this]
  have hLK_le_m : LK ≤ 103 + (m : ℝ) := by
    dsimp only [LK, K]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog9 : Real.log 9 ≤ 3 := by
      refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
      have h1 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
      have h2 : (7 / 4 : ℝ) ^ 4 ≤ Real.exp (3 / 4) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) h1 4
      have h3 : Real.exp (3 / 4) ^ 4 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (9 : ℝ) ≤ (7 / 4 : ℝ) ^ 4 := by norm_num
      linarith
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    nlinarith
  have hlhs_ge : (M : ℝ) ^ 4 * lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) *
      (∑ k ∈ Finset.Icc (2 ^ m0) K, (1 : ℝ) / (k : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 K, (∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2) / (k : ℝ) ^ 2 := by
    have hsub : Finset.Icc (2 ^ m0) K ⊆ Finset.Icc 1 K :=
      Finset.Icc_subset_Icc_left (Nat.one_le_pow _ _ (by norm_num))
    calc (M : ℝ) ^ 4 * lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) *
          (∑ k ∈ Finset.Icc (2 ^ m0) K, (1 : ℝ) / (k : ℝ))
        = ∑ k ∈ Finset.Icc (2 ^ m0) K,
            ((M : ℝ) ^ 4 * (lower ^ 2 * (k : ℝ) / (9 * LK ^ ((3 : ℝ) / 4)))) / (k : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          congr 1; ext k
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hkp : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
            field_simp
      _ ≤ ∑ k ∈ Finset.Icc (2 ^ m0) K,
            (∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2) / (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le (Nat.pow_pos (by norm_num : 0 < 2)) hk.1)
          have hinner : (M : ℝ) ^ 4 * (lower ^ 2 * (k : ℝ) / (9 * LK ^ ((3 : ℝ) / 4))) ≤
              ∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2 := by
            have hcore_sum : ∑ g ∈ core, ‖u (shiftZ hN k g) - u g‖ ^ 2 ≤
                ∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
            refine le_trans ?_ hcore_sum
            rw [← hcore_card]
            calc (core.card : ℝ) * (lower ^ 2 * (k : ℝ) / (9 * LK ^ ((3 : ℝ) / 4)))
                = ∑ _g ∈ core, (lower ^ 2 * (k : ℝ) / (9 * LK ^ ((3 : ℝ) / 4))) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ g ∈ core, ‖u (shiftZ hN k g) - u g‖ ^ 2 := by
                  apply Finset.sum_le_sum
                  intro g hg
                  simp only [core, Finset.mem_filter, Finset.mem_univ, true_and] at hg
                  have hnowrap : (g.2.2.val + k) % N = g.2.2.val + k :=
                    Nat.mod_eq_of_lt (by omega)
                  have hψ1 : ψ g = 1 := by
                    dsimp only [ψ]
                    rw [ramp_eq_one hM_pos hg.1 hg.2.1.le, ramp_eq_one hM_pos hg.2.2.1 hg.2.2.2.1.le,
                      rampZ_eq_one hS_pos hg.2.2.2.2.1 (by omega)]
                    ring
                  have hψ2 : ψ (shiftZ hN k g) = 1 := by
                    dsimp only [ψ, shiftZ]
                    rw [hnowrap, ramp_eq_one hM_pos hg.1 hg.2.1.le, ramp_eq_one hM_pos hg.2.2.1 hg.2.2.2.1.le,
                      rampZ_eq_one hS_pos (by omega) (by omega)]
                    ring
                  have hu_eq : u (shiftZ hN k g) - u g = f (Φ (shiftZ hN k g)) - f (Φ g) := by
                    dsimp only [u]; rw [hψ1, hψ2, one_smul, one_smul]; abel
                  rw [hu_eq]
                  have hlow_f : lower * dist (Φ g) (Φ (shiftZ hN k g)) ≤
                      ‖f (Φ (shiftZ hN k g)) - f (Φ g)‖ := by
                    have h := (hbilip (Φ (shiftZ hN k g)) (Φ g)).1
                    rwa [dist_eq_norm, dist_comm (Φ (shiftZ hN k g))] at h
                  have hlow_d : Real.sqrt (k : ℝ) / (3 * LK ^ ((3 : ℝ) / 8)) ≤
                      dist (Φ g) (Φ (shiftZ hN k g)) := by
                    dsimp only [Φ, shiftZ]
                    rw [hnowrap, Nat.cast_add]
                    have hd1 := dist_embed_stepZ_lower (g.1.val : ℝ) (g.2.1.val : ℝ) (g.2.2.val : ℝ) k
                      (le_trans (Nat.one_le_pow _ _ (by norm_num)) hk.1) (hbig_all k hk.1)
                    refine le_trans ?_ hd1
                    have hLk_pos : 0 < 100 + Real.log (9 * (k : ℝ)) := by
                      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
                        exact_mod_cast (le_trans (Nat.one_le_pow _ _ (by norm_num : 0 < 2)) hk.1)
                      have h9k : (1 : ℝ) ≤ 9 * (k : ℝ) := by linarith only [hk1]
                      have hlog_nn := Real.log_nonneg h9k
                      linarith only [hlog_nn]
                    have hLk_le : 100 + Real.log (9 * (k : ℝ)) ≤ LK := by
                      dsimp only [LK]
                      have hk_le_K : (9 : ℝ) * (k : ℝ) ≤ 9 * (K : ℝ) :=
                        mul_le_mul_of_nonneg_left (by exact_mod_cast hk.2) (by norm_num)
                      have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < 9 * (k : ℝ)) hk_le_K
                      linarith only [hlog_le]
                    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
                      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLk_pos.le hLk_le (by norm_num)) (by norm_num))
                  have hfinal : lower * (Real.sqrt (k : ℝ) / (3 * LK ^ ((3 : ℝ) / 8))) ≤
                      ‖f (Φ (shiftZ hN k g)) - f (Φ g)‖ :=
                    (mul_le_mul_of_nonneg_left hlow_d hlo.le).trans hlow_f
                  have hsq := pow_le_pow_left₀ (by positivity) hfinal 2
                  have hsimp : (lower * (Real.sqrt (k : ℝ) / (3 * LK ^ ((3 : ℝ) / 8)))) ^ 2 =
                      lower ^ 2 * (k : ℝ) / (9 * LK ^ ((3 : ℝ) / 4)) := by
                    rw [mul_pow, div_pow, Real.sq_sqrt hk_pos.le, mul_pow,
                      ← Real.rpow_natCast (LK ^ ((3 : ℝ) / 8)) 2, ← Real.rpow_mul hLK_pos.le,
                      show (3 : ℝ) / 8 * (2 : ℕ) = 3 / 4 by norm_num]
                    ring
                  rwa [hsimp] at hsq
          exact div_le_div_of_nonneg_right hinner (sq_nonneg _)
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (∑ g : H3F N, ‖u (shiftZ hN k g) - u g‖ ^ 2) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hharm_tail : ((m - 2 * m0 : ℕ) : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 ^ m0) K, (1 : ℝ) / (k : ℝ) := by
    have hsplit : Finset.Icc 1 K = Finset.Icc 1 (2 ^ m0 - 1) ∪ Finset.Icc (2 ^ m0) K := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ m0 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ m0 ≤ K := Nat.pow_le_pow_right (by norm_num) hm_gt_m0.le
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ m0 - 1)) (Finset.Icc (2 ^ m0) K) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    have h1 := harmonic_sum_dyadic m
    have hhead : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m0 - 1), (1 : ℝ) / (k : ℝ) ≤ 1 + (m0 : ℝ) := by
      have hsub : Finset.Icc (1 : ℕ) (2 ^ m0 - 1) ⊆ Finset.Icc (1 : ℕ) (2 ^ m0) :=
        Finset.Icc_subset_Icc_right (Nat.sub_le _ _)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))).trans (harmonic_sum_dyadic_le m0)
    rw [hsplit, Finset.sum_union hdisj] at h1
    have hcast : ((m - 2 * m0 : ℕ) : ℝ) = (m : ℝ) - 2 * (m0 : ℝ) := by
      rw [Nat.cast_sub hm_gt.le]; push_cast; rfl
    rw [hcast]
    have h1' : 1 + (m : ℝ) / 2 ≤
        (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m0 - 1), (1 : ℝ) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc (2 ^ m0) K, (1 : ℝ) / (k : ℝ)) := h1
    linarith only [h1', hhead]
  have hrhs_le : (288 / Real.sin (1 / 2) ^ 2) *
      (∑ g : H3F N, (‖u (shiftX hN g) - u g‖ ^ 2 + ‖u (shiftY hN g) - u g‖ ^ 2)) ≤
      (M : ℝ) ^ 4 * (3 * C0 * upper ^ 2) := by
    rw [Finset.sum_add_distrib]
    have hsum_xy := add_le_add hshiftX_sum hshiftY_sum
    calc (288 / Real.sin (1 / 2) ^ 2) *
          (∑ g : H3F N, ‖u (shiftX hN g) - u g‖ ^ 2 +
           ∑ g : H3F N, ‖u (shiftY hN g) - u g‖ ^ 2)
        ≤ (288 / Real.sin (1 / 2) ^ 2) *
            (45 * (M : ℝ) ^ 4 * (32 * upper) ^ 2 + 45 * (M : ℝ) ^ 4 * (125 * upper) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_xy (by positivity)
      _ ≤ (M : ℝ) ^ 4 * (3 * C0 * upper ^ 2) := by
          dsimp only [C0]
          have hnn : (0 : ℝ) ≤ (288 / Real.sin (1 / 2) ^ 2) * (M : ℝ) ^ 4 * upper ^ 2 := by positivity
          have heq1 : (288 / Real.sin (1 / 2) ^ 2) *
              (45 * (M : ℝ) ^ 4 * (32 * upper) ^ 2 + 45 * (M : ℝ) ^ 4 * (125 * upper) ^ 2) =
              45 * 16649 * ((288 / Real.sin (1 / 2) ^ 2) * (M : ℝ) ^ 4 * upper ^ 2) := by ring
          have heq2 : (M : ℝ) ^ 4 * (3 * (288 / Real.sin (1 / 2) ^ 2 * 45 * 16649) * upper ^ 2) =
              3 * 45 * 16649 * ((288 / Real.sin (1 / 2) ^ 2) * (M : ℝ) ^ 4 * upper ^ 2) := by ring
          rw [heq1, heq2]; linarith only [hnn]
  have hLK_rpow_pos : 0 < LK ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hLK_pos _
  have hM4_pos : 0 < (M : ℝ) ^ 4 := pow_pos (by exact_mod_cast hM_pos) 4
  have hcomb : (M : ℝ) ^ 4 * lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) *
      (((m - 2 * m0 : ℕ) : ℝ) / 2) ≤ (M : ℝ) ^ 4 * (3 * C0 * upper ^ 2) := by
    have hcoeff_nn : 0 ≤ (M : ℝ) ^ 4 * lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) :=
      div_nonneg (mul_nonneg hM4_pos.le (sq_nonneg _)) (mul_nonneg (by norm_num) hLK_rpow_pos.le)
    have h1 := mul_le_mul_of_nonneg_left hharm_tail hcoeff_nn
    exact h1.trans (hlhs_ge.trans (hpoinc.trans hrhs_le))
  have hD_sq : upper ^ 2 < D ^ 2 * lower ^ 2 := by
    have : upper < D * lower := (div_lt_iff₀ hlo).mp hdist
    nlinarith only [hup, this]
  have hLk_pow : LK ^ ((3 : ℝ) / 4) ≤ (103 + (m : ℝ)) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hLK_pos.le hLK_le_m (by norm_num)
  have hdiv : ((m - 2 * m0 : ℕ) : ℝ) / 2 ≤ 27 * C0 * D ^ 2 * (103 + (m : ℝ)) ^ ((3 : ℝ) / 4) := by
    have h1 : lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) * (((m - 2 * m0 : ℕ) : ℝ) / 2) ≤
        3 * C0 * upper ^ 2 := by
      have heq : (M : ℝ) ^ 4 * (lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) * (((m - 2 * m0 : ℕ) : ℝ) / 2)) =
          (M : ℝ) ^ 4 * lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) * (((m - 2 * m0 : ℕ) : ℝ) / 2) := by ring
      exact le_of_mul_le_mul_left (heq.trans_le hcomb) hM4_pos
    have h2 : lower ^ 2 * (((m - 2 * m0 : ℕ) : ℝ) / 2) ≤
        27 * C0 * LK ^ ((3 : ℝ) / 4) * upper ^ 2 := by
      have hpos : 0 < 9 * LK ^ ((3 : ℝ) / 4) := mul_pos (by norm_num) hLK_rpow_pos
      have heq : lower ^ 2 * (((m - 2 * m0 : ℕ) : ℝ) / 2) / (9 * LK ^ ((3 : ℝ) / 4)) =
          lower ^ 2 / (9 * LK ^ ((3 : ℝ) / 4)) * (((m - 2 * m0 : ℕ) : ℝ) / 2) := by ring
      have hmul := (div_le_iff₀ hpos).mp (heq.trans_le h1)
      linarith only [hmul]
    have h3 : lower ^ 2 * (((m - 2 * m0 : ℕ) : ℝ) / 2) ≤
        lower ^ 2 * (27 * C0 * D ^ 2 * (103 + (m : ℝ)) ^ ((3 : ℝ) / 4)) := by
      calc lower ^ 2 * (((m - 2 * m0 : ℕ) : ℝ) / 2)
          ≤ 27 * C0 * LK ^ ((3 : ℝ) / 4) * upper ^ 2 := h2
        _ ≤ 27 * C0 * (103 + (m : ℝ)) ^ ((3 : ℝ) / 4) * (D ^ 2 * lower ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLk_pow (mul_nonneg (by norm_num) hC0_pos.le))
              hD_sq.le (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hC0_pos.le)
                (Real.rpow_nonneg (by positivity) _))
        _ = lower ^ 2 * (27 * C0 * D ^ 2 * (103 + (m : ℝ)) ^ ((3 : ℝ) / 4)) := by ring
    exact le_of_mul_le_mul_left h3 (sq_pos_of_pos hlo)
  linarith only [hdiv, hm_big]
end
end OMA.MO313888.Colbrook
end Mod_ColbrookDistortion

section Mod_ColbrookRicciBase
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open Filter
noncomputable section
def coordDeriv (f : E13 → ℝ) (x : E13) (i : Fin 13) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
def christoffel13 (g : E13 → Matrix (Fin 13) (Fin 13) ℝ) (x : E13) (k i j : Fin 13) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 13, ((g x)⁻¹) k l *
    (coordDeriv (fun y => g y j l) x i +
      coordDeriv (fun y => g y i l) x j -
      coordDeriv (fun y => g y i j) x l)
def ricci13 (g : E13 → Matrix (Fin 13) (Fin 13) ℝ) (x : E13) (i j : Fin 13) : ℝ :=
  ∑ k : Fin 13,
    (coordDeriv (fun y => christoffel13 g y k i j) x k -
      coordDeriv (fun y => christoffel13 g y k i k) x j +
      ∑ l : Fin 13,
        (christoffel13 g x k k l * christoffel13 g x l i j -
          christoffel13 g x k j l * christoffel13 g x l i k))
def q0 (r : ℝ) : E13 := r • EuclideanSpace.single (baseIdx 0) 1
lemma q0_apply_zero (r : ℝ) : q0 r (baseIdx 0) = r := by
  simp [q0]
lemma q0_apply_ne (r : ℝ) {k : Fin 13} (hk : k ≠ baseIdx 0) : q0 r k = 0 := by
  simp [q0, hk]
def metricMat (q : E13) : Matrix (Fin 13) (Fin 13) ℝ :=
  fun i j => metricMatrix q i j
lemma metricMat_apply (q : E13) (i j : Fin 13) : metricMat q i j = metricMatrix q i j := rfl
lemma metricMat_eq_tensor (q : E13) (i j : Fin 13) :
    metricMat q i j = metricTensor q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [metricTensor_apply_sum]
  simp [metricMat]
lemma metricMat_symm (q : E13) : (metricMat q).IsSymm := by
  ext i j
  change metricMatrix q j i = metricMatrix q i j
  have h1 := metricTensor_apply q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have h2 := metricTensor_apply q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have ht : metricTensor q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      metricTensor q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [h1, h2]
    congr 1; congr 1; congr 1
    · congr 1; apply Finset.sum_congr rfl; intro k _; ring
    · ring
    · ring
    · ring
  rw [← metricMat_eq_tensor, ← metricMat_eq_tensor] at ht
  exact ht
lemma metricMat_det_ne_zero (q : E13) : (metricMat q).det ≠ 0 := by
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv_zero⟩
  let e : E13 := WithLp.toLp 2 v
  have he : e ≠ 0 := by
    intro h; apply hv_ne; ext i; exact congrArg (fun x : E13 => x i) h
  have hpos := metricTensor_self_pos q e he
  have hzero : metricTensor q e e = 0 := by
    rw [metricTensor_apply_sum]
    have : ∑ i : Fin 13, ∑ j : Fin 13, metricMatrix q i j * e i * e j =
        dotProduct v ((metricMat q).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, metricMat, e, WithLp.ofLp_toLp, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [this, hv_zero, dotProduct_zero]
  linarith
lemma metricMat_isUnit_det (q : E13) : IsUnit (metricMat q).det :=
  (metricMat_det_ne_zero q).isUnit
lemma contDiff_metricMat_entry (i j : Fin 13) : ContDiff ℝ ∞ (fun q => metricMat q i j) :=
  contDiff_metricMatrix i j
lemma contDiff_coordDeriv {f : E13 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 13) :
    ContDiff ℝ ∞ (fun x => coordDeriv f x i) := by
  unfold coordDeriv
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma contDiff_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → E13 → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun q => ∏ i ∈ s, f i q) := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun q => ∏ i ∈ insert a s, f i q) =
        fun q => f a q * ∏ i ∈ s, f i q := by
      funext q; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
lemma contDiff_metricMat_inv_entry (k l : Fin 13) :
    ContDiff ℝ ∞ (fun q => ((metricMat q)⁻¹) k l) := by
  have hdet : ContDiff ℝ ∞ (fun q => (metricMat q).det) := by
    have : (fun q => (metricMat q).det) =
        fun q => ∑ σ : Equiv.Perm (Fin 13), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 13, metricMat q (σ i) i := by
      funext q
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
    rw [this]
    refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
    exact contDiff_finset_prod Finset.univ fun i _ => contDiff_metricMat_entry (σ i) i
  have hadj : ContDiff ℝ ∞ (fun q => (metricMat q).adjugate k l) := by
    have : (fun q => (metricMat q).adjugate k l) =
        fun q => ∑ σ : Equiv.Perm (Fin 13), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 13, (if σ i = l then (if i = k then (1 : ℝ) else 0) else metricMat q (σ i) i) := by
      funext q
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      apply Finset.prod_congr rfl; intro i _
      by_cases hi : σ i = l
      · simp [Matrix.updateRow_apply, Pi.single_apply, hi]
      · simp [Matrix.updateRow_apply, hi]
    rw [this]
    refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
    refine contDiff_finset_prod Finset.univ fun i _ => ?_
    by_cases hi : σ i = l
    · simp only [hi, ↓reduceIte]; exact contDiff_const
    · simp only [hi, ↓reduceIte]; exact contDiff_metricMat_entry (σ i) i
  have hinv : (fun q => ((metricMat q)⁻¹) k l) =
      fun q => (metricMat q).det⁻¹ * (metricMat q).adjugate k l := by
    funext q
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv]
  exact (hdet.inv metricMat_det_ne_zero).mul hadj
lemma contDiff_christoffel_metricMat (k i j : Fin 13) :
    ContDiff ℝ ∞ (fun q => christoffel13 metricMat q k i j) := by
  unfold christoffel13
  refine contDiff_const.mul (ContDiff.sum fun l _ => ?_)
  exact (contDiff_metricMat_inv_entry k l).mul
    (((contDiff_coordDeriv (contDiff_metricMat_entry j l) i).add
      (contDiff_coordDeriv (contDiff_metricMat_entry i l) j)).sub
      (contDiff_coordDeriv (contDiff_metricMat_entry i j) l))
lemma continuous_ricci_metricMat (i j : Fin 13) :
    Continuous (fun q => ricci13 metricMat q i j) := by
  unfold ricci13
  refine continuous_finset_sum _ fun k _ => ?_
  have h1 := (contDiff_coordDeriv (contDiff_christoffel_metricMat k i j) k).continuous
  have h2 := (contDiff_coordDeriv (contDiff_christoffel_metricMat k i k) j).continuous
  have h3 : Continuous (fun q => ∑ l : Fin 13,
      (christoffel13 metricMat q k k l * christoffel13 metricMat q l i j -
        christoffel13 metricMat q k j l * christoffel13 metricMat q l i k)) :=
    continuous_finset_sum _ fun l _ =>
      ((contDiff_christoffel_metricMat k k l).continuous.mul
        (contDiff_christoffel_metricMat l i j).continuous).sub
      ((contDiff_christoffel_metricMat k j l).continuous.mul
        (contDiff_christoffel_metricMat l i k).continuous)
  exact (h1.sub h2).add h3
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciBase

section Mod_ColbrookRicciInv
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open Filter
noncomputable section
lemma coordDeriv_comp_affine {f : E13 → ℝ} (hf : Differentiable ℝ f)
    (A : Matrix (Fin 13) (Fin 13) ℝ) (b : E13)
    (Φ : E13 → E13) (hΦ : ∀ y k, Φ y k = (∑ a, A k a * y a) + b k)
    (x : E13) (i : Fin 13) :
    coordDeriv (f ∘ Φ) x i = ∑ a : Fin 13, A a i * coordDeriv f (Φ x) a := by
  let L : E13 →L[ℝ] E13 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => WithLp.toLp 2 (fun k => ∑ a, A k a * y a)
        map_add' := fun y z => by ext k; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by
          ext k; simp [Finset.mul_sum]; congr 1; ext a; ring }
  have hΦ_eq : Φ = fun y => L y + b := by
    funext y; ext k; exact hΦ y k
  have hΦ_hd : HasFDerivAt Φ L x := by
    rw [hΦ_eq]
    have hconst : HasFDerivAt (fun _ : E13 => b) (0 : E13 →L[ℝ] E13) x := hasFDerivAt_const b x
    exact (L.hasFDerivAt.add hconst).congr_fderiv (by ext y; simp)
  have hf_hd : HasFDerivAt f (fderiv ℝ f (Φ x)) (Φ x) := (hf (Φ x)).hasFDerivAt
  have hcomp := (hf_hd.comp x hΦ_hd).fderiv
  unfold coordDeriv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hL_single : L (EuclideanSpace.single i 1) =
      ∑ a : Fin 13, A a i • EuclideanSpace.single a (1 : ℝ) := by
    ext k
    simp [L, Pi.single_apply, Finset.sum_ite_eq]
  rw [hL_single, map_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [map_smul, smul_eq_mul]
lemma christoffel13_affine_inv
    {g : E13 → Matrix (Fin 13) (Fin 13) ℝ}
    (hg_diff : ∀ i j, Differentiable ℝ (fun y => g y i j))
    (hg_inv : ∀ y, IsUnit (g y).det)
    (A : Matrix (Fin 13) (Fin 13) ℝ) (hA : IsUnit A.det) (b : E13)
    (Φ : E13 → E13) (hΦ : ∀ y k, Φ y k = (∑ a, A k a * y a) + b k)
    (hisom : ∀ y, A.transpose * g (Φ y) * A = g y)
    (x : E13) (k i j : Fin 13) :
    christoffel13 g x k i j =
      ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13,
        A⁻¹ k c * A a i * A d j * christoffel13 g (Φ x) c a d := by
  have hinv_rel : (g x)⁻¹ = A⁻¹ * (g (Φ x))⁻¹ * (A.transpose)⁻¹ := by
    have hx := (hisom x).symm
    rw [hx]
    have h1 := Matrix.mul_inv_rev (A.transpose * g (Φ x)) A
    have h2 := Matrix.mul_inv_rev A.transpose (g (Φ x))
    rw [h1, h2, Matrix.mul_assoc]
  have hderiv_rel : ∀ p q r : Fin 13,
      coordDeriv (fun y => g y q r) x p =
        ∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13,
          A a p * A d q * A e r * coordDeriv (fun y => g y d e) (Φ x) a := by
    intro p q r
    have heq : (fun y => g y q r) =
        (fun z => ∑ d : Fin 13, ∑ e : Fin 13, A d q * A e r * g z d e) ∘ Φ := by
      funext y
      have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M q r) (hisom y).symm
      rw [Matrix.mul_apply] at this
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at this
      rw [this, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro e _
      ring
    rw [heq]
    have hfd : Differentiable ℝ (fun z => ∑ d : Fin 13, ∑ e : Fin 13, A d q * A e r * g z d e) :=
      Differentiable.fun_sum fun d _ => Differentiable.fun_sum fun e _ =>
        (hg_diff d e).const_mul _
    rw [coordDeriv_comp_affine hfd A b Φ hΦ x p]
    apply Finset.sum_congr rfl; intro a _
    have hsum_d : coordDeriv (fun z => ∑ d : Fin 13, ∑ e : Fin 13, A d q * A e r * g z d e) (Φ x) a =
        ∑ d : Fin 13, ∑ e : Fin 13, A d q * A e r * coordDeriv (fun z => g z d e) (Φ x) a := by
      unfold coordDeriv
      have h1 : HasFDerivAt (fun z => ∑ d : Fin 13, ∑ e : Fin 13, A d q * A e r * g z d e)
          (∑ d : Fin 13, ∑ e : Fin 13, (A d q * A e r) • fderiv ℝ (fun z => g z d e) (Φ x)) (Φ x) := by
        apply HasFDerivAt.fun_sum; intro d _
        apply HasFDerivAt.fun_sum; intro e _
        exact ((hg_diff d e (Φ x)).hasFDerivAt).const_mul (A d q * A e r)
      rw [h1.fderiv]
      simp [sum_apply, smul_apply, smul_eq_mul]
    rw [hsum_d, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    ring
  have hAt_inv : (A.transpose)⁻¹ = (A⁻¹).transpose := (Matrix.transpose_nonsing_inv A).symm
  unfold christoffel13
  calc (1 / 2 : ℝ) * ∑ l : Fin 13, (g x)⁻¹ k l *
          (coordDeriv (fun y => g y j l) x i + coordDeriv (fun y => g y i l) x j -
            coordDeriv (fun y => g y i j) x l)
      = (1 / 2 : ℝ) * ∑ l : Fin 13, (∑ c : Fin 13, ∑ f : Fin 13, A⁻¹ k c * (g (Φ x))⁻¹ c f * A⁻¹ l f) *
          (∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a i * A d j * A e l *
            (coordDeriv (fun y => g y d e) (Φ x) a +
             coordDeriv (fun y => g y a e) (Φ x) d -
             coordDeriv (fun y => g y a d) (Φ x) e)) := by
        congr 1
        apply Finset.sum_congr rfl; intro l _
        congr 1
        · rw [hinv_rel, hAt_inv]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        · rw [hderiv_rel i j l, hderiv_rel j i l, hderiv_rel l i j]
          have h2 : ∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a j * A d i * A e l * coordDeriv (fun y => g y d e) (Φ x) a =
              ∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a i * A d j * A e l * coordDeriv (fun y => g y a e) (Φ x) d := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro e _
            ring
          have h3 : ∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a l * A d i * A e j * coordDeriv (fun y => g y d e) (Φ x) a =
              ∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a i * A d j * A e l * coordDeriv (fun y => g y a d) (Φ x) e := by
            calc _ = ∑ d : Fin 13, ∑ e : Fin 13, ∑ a : Fin 13, A a l * A d i * A e j * coordDeriv (fun y => g y d e) (Φ x) a := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro d _
                    rw [Finset.sum_comm]
              _ = _ := by
                    apply Finset.sum_congr rfl; intro a _
                    apply Finset.sum_congr rfl; intro d _
                    apply Finset.sum_congr rfl; intro e _
                    ring
          rw [h2, h3]
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro e _
          ring
    _ = ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i * A d j *
          ((1 / 2 : ℝ) * ∑ f : Fin 13, (g (Φ x))⁻¹ c f *
            (coordDeriv (fun y => g y d f) (Φ x) a +
             coordDeriv (fun y => g y a f) (Φ x) d -
             coordDeriv (fun y => g y a d) (Φ x) f)) := by
        have hAA : ∀ e f : Fin 13, ∑ l : Fin 13, A e l * A⁻¹ l f = if e = f then 1 else 0 := by
          intro e f
          have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M e f)
            (Matrix.mul_nonsing_inv A hA)
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        let D : Fin 13 → Fin 13 → Fin 13 → ℝ := fun a d e =>
          coordDeriv (fun y => g y d e) (Φ x) a +
          coordDeriv (fun y => g y a e) (Φ x) d -
          coordDeriv (fun y => g y a d) (Φ x) e
        let Ginv : Fin 13 → Fin 13 → ℝ := fun c f => (g (Φ x))⁻¹ c f
        have hcore :
            ∑ l : Fin 13, (∑ c : Fin 13, ∑ f : Fin 13, A⁻¹ k c * Ginv c f * A⁻¹ l f) *
              (∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a i * A d j * A e l * D a d e) =
            ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13,
              A⁻¹ k c * A a i * A d j * ∑ f : Fin 13, Ginv c f * D a d f := by
          have hstep1 :
              ∑ l : Fin 13, (∑ c : Fin 13, ∑ f : Fin 13, A⁻¹ k c * Ginv c f * A⁻¹ l f) *
                (∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a i * A d j * A e l * D a d e) =
              ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, ∑ f : Fin 13, ∑ e : Fin 13,
                A⁻¹ k c * A a i * A d j * Ginv c f * D a d e * (∑ l : Fin 13, A e l * A⁻¹ l f) := by
            trans ∑ l : Fin 13, ∑ c : Fin 13, ∑ f : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13,
                (A⁻¹ k c * Ginv c f * A⁻¹ l f) * (A a i * A d j * A e l * D a d e)
            · apply Finset.sum_congr rfl; intro l _
              simp_rw [Finset.sum_mul, Finset.mul_sum]
            ·
              have hswap_l : ∀ (F : Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → ℝ),
                  (∑ l, ∑ c, ∑ f, ∑ a, ∑ d, ∑ e, F l c f a d e) =
                  (∑ c, ∑ a, ∑ d, ∑ f, ∑ e, ∑ l, F l c f a d e) := by
                intro F
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                calc ∑ l, ∑ f, ∑ a, ∑ d, ∑ e, F l c f a d e
                    = ∑ f, ∑ l, ∑ a, ∑ d, ∑ e, F l c f a d e := Finset.sum_comm
                  _ = ∑ f, ∑ a, ∑ l, ∑ d, ∑ e, F l c f a d e :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ a, ∑ f, ∑ l, ∑ d, ∑ e, F l c f a d e := Finset.sum_comm
                  _ = ∑ a, ∑ f, ∑ d, ∑ l, ∑ e, F l c f a d e :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ a, ∑ d, ∑ f, ∑ l, ∑ e, F l c f a d e :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ a, ∑ d, ∑ f, ∑ e, ∑ l, F l c f a d e :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              rw [hswap_l]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ =>
                  Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          rw [hstep1]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          have hcollapse :
              ∑ e : Fin 13, A⁻¹ k c * A a i * A d j * Ginv c f * D a d e * (∑ l : Fin 13, A e l * A⁻¹ l f) =
              A⁻¹ k c * A a i * A d j * Ginv c f * D a d f := by
            simp_rw [hAA]
            simp [Finset.sum_ite_eq']
          rw [hcollapse]; ring
        change (1 / 2 : ℝ) * ∑ l : Fin 13, (∑ c : Fin 13, ∑ f : Fin 13, A⁻¹ k c * Ginv c f * A⁻¹ l f) *
            (∑ a : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, A a i * A d j * A e l * D a d e) =
          ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i * A d j *
            ((1 / 2 : ℝ) * ∑ f : Fin 13, Ginv c f * D a d f)
        rw [hcore, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
lemma ricci13_quadForm_affine_inv
    {g : E13 → Matrix (Fin 13) (Fin 13) ℝ}
    (hg_diff : ∀ i j, Differentiable ℝ (fun y => g y i j))
    (hG_diff : ∀ k i j, Differentiable ℝ (fun y => christoffel13 g y k i j))
    (hg_inv : ∀ y, IsUnit (g y).det)
    (A : Matrix (Fin 13) (Fin 13) ℝ) (hA : IsUnit A.det) (b : E13)
    (Φ : E13 → E13) (hΦ : ∀ y k, Φ y k = (∑ a, A k a * y a) + b k)
    (hisom : ∀ y, A.transpose * g (Φ y) * A = g y)
    (x : E13) (v : E13) :
    ∑ i : Fin 13, ∑ j : Fin 13, ricci13 g x i j * v i * v j =
      ∑ a : Fin 13, ∑ d : Fin 13, ricci13 g (Φ x) a d * (∑ i, A a i * v i) * (∑ j, A d j * v j) := by
  have hG_eq : ∀ y k i j, christoffel13 g y k i j =
      ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i * A d j * christoffel13 g (Φ y) c a d :=
    fun y k i j => christoffel13_affine_inv hg_diff hg_inv A hA b Φ hΦ hisom y k i j
  have hAA_inv : ∀ p q : Fin 13, ∑ k : Fin 13, A p k * A⁻¹ k q = if p = q then 1 else 0 := by
    intro p q
    have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M p q)
      (Matrix.mul_nonsing_inv A hA)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hAinv_A : ∀ p q : Fin 13, ∑ k : Fin 13, A⁻¹ p k * A k q = if p = q then 1 else 0 := by
    intro p q
    have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M p q)
      (Matrix.nonsing_inv_mul A hA)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hR_eq : ∀ i j : Fin 13,
      ricci13 g x i j = ∑ a : Fin 13, ∑ d : Fin 13, A a i * A d j * ricci13 g (Φ x) a d := by
    intro i j
    have hdG : ∀ k i' j' m : Fin 13,
        coordDeriv (fun y => christoffel13 g y k i' j') x m =
          ∑ p : Fin 13, ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A p m * A⁻¹ k c * A a i' * A d j' *
            coordDeriv (fun y => christoffel13 g y c a d) (Φ x) p := by
      intro k i' j' m
      have heq : (fun y => christoffel13 g y k i' j') =
          (fun z => ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i' * A d j' * christoffel13 g z c a d) ∘ Φ := by
        funext y; exact hG_eq y k i' j'
      rw [heq]
      have hfd : Differentiable ℝ (fun z =>
          ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i' * A d j' * christoffel13 g z c a d) :=
        Differentiable.fun_sum fun c _ => Differentiable.fun_sum fun a _ =>
          Differentiable.fun_sum fun d _ => (hG_diff c a d).const_mul _
      rw [coordDeriv_comp_affine hfd A b Φ hΦ x m]
      apply Finset.sum_congr rfl; intro p _
      have hs : coordDeriv (fun z =>
          ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i' * A d j' * christoffel13 g z c a d) (Φ x) p =
          ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i' * A d j' *
            coordDeriv (fun z => christoffel13 g z c a d) (Φ x) p := by
        unfold coordDeriv
        have h1 : HasFDerivAt (fun z =>
            ∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, A⁻¹ k c * A a i' * A d j' * christoffel13 g z c a d)
            (∑ c : Fin 13, ∑ a : Fin 13, ∑ d : Fin 13, (A⁻¹ k c * A a i' * A d j') •
              fderiv ℝ (fun z => christoffel13 g z c a d) (Φ x)) (Φ x) := by
          apply HasFDerivAt.fun_sum; intro c _
          apply HasFDerivAt.fun_sum; intro a _
          apply HasFDerivAt.fun_sum; intro d _
          exact ((hG_diff c a d (Φ x)).hasFDerivAt).const_mul _
        rw [h1.fderiv]; simp [sum_apply, smul_apply, smul_eq_mul]
      rw [hs, Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
      ring
    unfold ricci13
    let dG : Fin 13 → Fin 13 → Fin 13 → Fin 13 → ℝ := fun p c a d =>
      coordDeriv (fun y => christoffel13 g y c a d) (Φ x) p
    let G0 : Fin 13 → Fin 13 → Fin 13 → ℝ := fun c a d =>
      christoffel13 g (Φ x) c a d
    have hT1 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 g y k i j) x k =
        ∑ a : Fin 13, ∑ d : Fin 13, A a i * A d j * ∑ c : Fin 13, dG c c a d := by
      simp_rw [hdG _ i j _]
      calc ∑ k, ∑ p, ∑ c, ∑ a, ∑ d, A p k * A⁻¹ k c * A a i * A d j * dG p c a d
          = ∑ p, ∑ c, ∑ a, ∑ d, (∑ k, A p k * A⁻¹ k c) * A a i * A d j * dG p c a d := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
              simp_rw [Finset.sum_mul]
        _ = ∑ c, ∑ a, ∑ d, A a i * A d j * dG c c a d := by
              simp_rw [hAA_inv]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ a, ∑ d, A a i * A d j * ∑ c, dG c c a d := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
    have hT2 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 g y k i k) x j =
        ∑ a : Fin 13, ∑ d : Fin 13, A a i * A d j * ∑ c : Fin 13, dG d c a c := by
      simp_rw [hdG _ i _ j]
      calc ∑ k, ∑ d, ∑ c, ∑ a, ∑ e, A d j * A⁻¹ k c * A a i * A e k * dG d c a e
          = ∑ d, ∑ c, ∑ a, ∑ e, (∑ k, A e k * A⁻¹ k c) * A a i * A d j * dG d c a e := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
              simp_rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ d, ∑ c, ∑ a, A a i * A d j * dG d c a c := by
              simp_rw [hAA_inv]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ a, ∑ d, A a i * A d j * ∑ c, dG d c a c := by
              calc ∑ d, ∑ c, ∑ a, A a i * A d j * dG d c a c
                  = ∑ d, ∑ a, ∑ c, A a i * A d j * dG d c a c :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a, ∑ d, ∑ c, A a i * A d j * dG d c a c := Finset.sum_comm
                _ = ∑ a, ∑ d, A a i * A d j * ∑ c, dG d c a c :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hT3 : ∑ k : Fin 13, ∑ l : Fin 13, christoffel13 g x k k l * christoffel13 g x l i j =
        ∑ a : Fin 13, ∑ d : Fin 13, A a i * A d j * ∑ c : Fin 13, ∑ e : Fin 13, G0 c c e * G0 e a d := by
      have hmid : ∀ l : Fin 13,
          ∑ k : Fin 13, christoffel13 g x k k l = ∑ c : Fin 13, ∑ e : Fin 13, A e l * G0 c c e := by
        intro l
        simp_rw [hG_eq x _ _ _]
        calc ∑ k, ∑ c, ∑ a, ∑ e, A⁻¹ k c * A a k * A e l * G0 c a e
            = ∑ c, ∑ a, ∑ e, (∑ k, A a k * A⁻¹ k c) * A e l * G0 c a e := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
                simp_rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ c, ∑ e, A e l * G0 c c e := by
                simp_rw [hAA_inv]
                simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ k, ∑ l, christoffel13 g x k k l * christoffel13 g x l i j
          = ∑ l, (∑ k, christoffel13 g x k k l) * christoffel13 g x l i j := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ l, (∑ c, ∑ e, A e l * G0 c c e) *
              (∑ f, ∑ a, ∑ d, A⁻¹ l f * A a i * A d j * G0 f a d) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hmid l, hG_eq x l i j]
        _ = ∑ c, ∑ e, ∑ f, ∑ a, ∑ d, (∑ l, A e l * A⁻¹ l f) * A a i * A d j * (G0 c c e * G0 f a d) := by
              have hsw : ∀ (F : Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → ℝ),
                  (∑ l, ∑ c, ∑ e, ∑ f, ∑ a, ∑ d, F l c e f a d) =
                  (∑ c, ∑ e, ∑ f, ∑ a, ∑ d, ∑ l, F l c e f a d) := by
                intro F
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
              calc _ = ∑ l, ∑ c, ∑ e, ∑ f, ∑ a, ∑ d,
                      (A e l * G0 c c e) * (A⁻¹ l f * A a i * A d j * G0 f a d) := by
                      refine Finset.sum_congr rfl fun l _ => ?_
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                _ = ∑ c, ∑ e, ∑ f, ∑ a, ∑ d, ∑ l,
                      (A e l * G0 c c e) * (A⁻¹ l f * A a i * A d j * G0 f a d) := hsw _
                _ = _ := by
                      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
                        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ =>
                          Finset.sum_congr rfl fun d _ => ?_
                      simp_rw [Finset.sum_mul]
                      exact Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ c, ∑ e, ∑ a, ∑ d, A a i * A d j * (G0 c c e * G0 e a d) := by
              simp_rw [hAA_inv]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ a, ∑ d, A a i * A d j * ∑ c, ∑ e, G0 c c e * G0 e a d := by
              calc ∑ c, ∑ e, ∑ a, ∑ d, A a i * A d j * (G0 c c e * G0 e a d)
                  = ∑ c, ∑ a, ∑ e, ∑ d, A a i * A d j * (G0 c c e * G0 e a d) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ c, ∑ a, ∑ d, ∑ e, A a i * A d j * (G0 c c e * G0 e a d) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a, ∑ c, ∑ d, ∑ e, A a i * A d j * (G0 c c e * G0 e a d) := Finset.sum_comm
                _ = ∑ a, ∑ d, ∑ c, ∑ e, A a i * A d j * (G0 c c e * G0 e a d) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a, ∑ d, A a i * A d j * ∑ c, ∑ e, G0 c c e * G0 e a d :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                        simp_rw [Finset.mul_sum]
    have hT4 : ∑ k : Fin 13, ∑ l : Fin 13, christoffel13 g x k j l * christoffel13 g x l i k =
        ∑ a : Fin 13, ∑ d : Fin 13, A a i * A d j * ∑ c : Fin 13, ∑ e : Fin 13, G0 c d e * G0 e a c := by
      have hmid : ∀ l : Fin 13,
          ∑ k : Fin 13, christoffel13 g x k j l * christoffel13 g x l i k =
          ∑ c : Fin 13, ∑ d : Fin 13, ∑ e : Fin 13, ∑ f : Fin 13, ∑ a : Fin 13,
            A d j * A e l * A⁻¹ l f * A a i * (G0 c d e * G0 f a c) := by
        intro l
        simp_rw [hG_eq x _ j l, hG_eq x l i _]
        calc ∑ k, (∑ c, ∑ d, ∑ e, A⁻¹ k c * A d j * A e l * G0 c d e) *
                (∑ f, ∑ a, ∑ b, A⁻¹ l f * A a i * A b k * G0 f a b)
            = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b,
                (∑ k, A b k * A⁻¹ k c) * (A d j * A e l * A⁻¹ l f * A a i * (G0 c d e * G0 f a b)) := by
                have hsw : ∀ (F : Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → ℝ),
                    (∑ k, ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, F k c d e f a b) =
                    (∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ k, F k c d e f a b) := by
                  intro F
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_comm]
                calc _ = ∑ k, ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b,
                        (A⁻¹ k c * A d j * A e l * G0 c d e) * (A⁻¹ l f * A a i * A b k * G0 f a b) := by
                        refine Finset.sum_congr rfl fun k _ => ?_
                        simp_rw [Finset.sum_mul, Finset.mul_sum]
                  _ = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ k,
                        (A⁻¹ k c * A d j * A e l * G0 c d e) * (A⁻¹ l f * A a i * A b k * G0 f a b) := hsw _
                  _ = _ := by
                        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
                          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
                            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                        rw [Finset.sum_mul]
                        exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a,
                A d j * A e l * A⁻¹ l f * A a i * (G0 c d e * G0 f a c) := by
                simp_rw [hAA_inv]
                simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ k, ∑ l, christoffel13 g x k j l * christoffel13 g x l i k
          = ∑ l, ∑ k, christoffel13 g x k j l * christoffel13 g x l i k := Finset.sum_comm
        _ = ∑ l, ∑ c, ∑ d, ∑ e, ∑ f, ∑ a,
              A d j * A e l * A⁻¹ l f * A a i * (G0 c d e * G0 f a c) :=
              Finset.sum_congr rfl fun l _ => hmid l
        _ = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a,
              (∑ l, A e l * A⁻¹ l f) * (A a i * A d j * (G0 c d e * G0 f a c)) := by
              have hsw : ∀ (F : Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → Fin 13 → ℝ),
                  (∑ l, ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, F l c d e f a) =
                  (∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ l, F l c d e f a) := by
                intro F
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
                rw [Finset.sum_comm]
              rw [hsw]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
                Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
                  Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ c, ∑ d, ∑ e, ∑ a, A a i * A d j * (G0 c d e * G0 e a c) := by
              simp_rw [hAA_inv]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ a, ∑ d, A a i * A d j * ∑ c, ∑ e, G0 c d e * G0 e a c := by
              calc ∑ c, ∑ d, ∑ e, ∑ a, A a i * A d j * (G0 c d e * G0 e a c)
                  = ∑ c, ∑ d, ∑ a, ∑ e, A a i * A d j * (G0 c d e * G0 e a c) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ c, ∑ a, ∑ d, ∑ e, A a i * A d j * (G0 c d e * G0 e a c) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a, ∑ c, ∑ d, ∑ e, A a i * A d j * (G0 c d e * G0 e a c) := Finset.sum_comm
                _ = ∑ a, ∑ d, ∑ c, ∑ e, A a i * A d j * (G0 c d e * G0 e a c) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a, ∑ d, A a i * A d j * ∑ c, ∑ e, G0 c d e * G0 e a c :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                        simp_rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hT1, hT2, hT3, hT4]
    have hcombine : ∀ a d : Fin 13,
        A a i * A d j * ∑ c : Fin 13, dG c c a d -
        A a i * A d j * ∑ c : Fin 13, dG d c a c +
        (A a i * A d j * ∑ c : Fin 13, ∑ e : Fin 13, G0 c c e * G0 e a d -
         A a i * A d j * ∑ c : Fin 13, ∑ e : Fin 13, G0 c d e * G0 e a c) =
        A a i * A d j * ∑ c : Fin 13, (dG c c a d - dG d c a c + ∑ e : Fin 13, (G0 c c e * G0 e a d - G0 c d e * G0 e a c)) := by
      intro a d
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    exact hcombine a d
  calc ∑ i, ∑ j, ricci13 g x i j * v i * v j
      = ∑ i, ∑ j, ∑ a, ∑ d, (A a i * A d j * ricci13 g (Φ x) a d) * v i * v j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hR_eq i j]; simp_rw [Finset.sum_mul]
    _ = ∑ a, ∑ d, ricci13 g (Φ x) a d * (∑ i, A a i * v i) * (∑ j, A d j * v j) := by
          have hsw : ∀ (F : Fin 13 → Fin 13 → Fin 13 → Fin 13 → ℝ),
              (∑ i, ∑ j, ∑ a, ∑ d, F i j a d) = (∑ a, ∑ d, ∑ i, ∑ j, F i j a d) := by
            intro F
            calc ∑ i, ∑ j, ∑ a, ∑ d, F i j a d
                = ∑ i, ∑ a, ∑ j, ∑ d, F i j a d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a, ∑ i, ∑ j, ∑ d, F i j a d := Finset.sum_comm
              _ = ∑ a, ∑ i, ∑ d, ∑ j, F i j a d := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a, ∑ d, ∑ i, ∑ j, F i j a d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hsw]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
def heisMat (a : ℝ) : Matrix (Fin 13) (Fin 13) ℝ :=
  fun i j => (if i = j then (1 : ℝ) else 0) + (if i = idxZ ∧ j = idxY then a else 0)
lemma heisMat_isUnit (a : ℝ) : IsUnit (heisMat a).det := by
  have hinv : heisMat a * heisMat (-a) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, heisMat]
    have hzy : idxZ ≠ idxY := by decide
    simp only [mul_add, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    by_cases h1 : i = idxZ ∧ j = idxY
    · rcases h1 with ⟨rfl, rfl⟩; simp [hzy, hzy.symm]
    · by_cases h2 : i = idxZ
      · subst h2
        have hjn : j ≠ idxY := fun hj => h1 ⟨rfl, hj⟩
        simp [hjn, hzy]
      · by_cases h3 : j = idxY <;> simp [h2, h3, hzy, hzy.symm]
  have := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
def heisShift (a b c : ℝ) (q : E13) : E13 :=
  WithLp.toLp 2 fun k =>
    if k = idxX then q idxX + a
    else if k = idxY then q idxY + b
    else if k = idxZ then q idxZ + a * q idxY + c
    else q k
lemma heisShift_affine (a b c : ℝ) (q : E13) (k : Fin 13) :
    heisShift a b c q k = (∑ j, heisMat a k j * q j) +
      (if k = idxX then a else if k = idxY then b else if k = idxZ then c else 0) := by
  have hzy : idxZ ≠ idxY := by decide
  have hzx : idxZ ≠ idxX := by decide
  have hyx : idxY ≠ idxX := by decide
  simp only [heisShift, WithLp.ofLp_toLp, heisMat, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h1 : k = idxX
  · subst h1; simp [hzx.symm]
  · by_cases h2 : k = idxY
    · subst h2; simp [h1, hzy.symm]
    · by_cases h3 : k = idxZ
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]
lemma heisShift_isom (a b c : ℝ) (y : E13) :
    (heisMat a).transpose * metricMat (heisShift a b c y) * heisMat a = metricMat y := by
  ext i j
  let ei : E13 := EuclideanSpace.single i 1
  let ej : E13 := EuclideanSpace.single j 1
  have hA : ∀ v : E13, (WithLp.toLp 2 fun k => ∑ m, heisMat a k m * v m) =
      v + (a * v idxY) • EuclideanSpace.single idxZ 1 := by
    intro v; ext k
    simp only [heisMat, WithLp.ofLp_toLp, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
    by_cases hk : k = idxZ
    · subst hk; simp
    · simp [hk]
  have hrad_eq : radSq (heisShift a b c y) = radSq y := by
    unfold radSq; apply Finset.sum_congr rfl; intro k _
    have h1 : baseIdx k ≠ idxX := by intro h; have := congrArg Fin.val h; dsimp [baseIdx, idxX] at this; omega
    have h2 : baseIdx k ≠ idxY := by intro h; have := congrArg Fin.val h; dsimp [baseIdx, idxY] at this; omega
    have h3 : baseIdx k ≠ idxZ := by intro h; have := congrArg Fin.val h; dsimp [baseIdx, idxZ] at this; omega
    simp [heisShift, h1, h2, h3]
  have hU_eq : baseU (heisShift a b c y) = baseU y := by unfold baseU; rw [hrad_eq]
  have hL_eq : baseL (heisShift a b c y) = baseL y := by unfold baseL; rw [hU_eq]
  have htensor : metricTensor (heisShift a b c y)
      (ei + (a * ei idxY) • EuclideanSpace.single idxZ 1)
      (ej + (a * ej idxY) • EuclideanSpace.single idxZ 1) = metricTensor y ei ej := by
    rw [metricTensor_apply, metricTensor_apply]
    have hs : wSph (heisShift a b c y) = wSph y := by unfold wSph; rw [hU_eq]
    have wa : wAxis (heisShift a b c y) = wAxis y := by unfold wAxis; rw [hU_eq]
    have wh : wHoriz (heisShift a b c y) = wHoriz y := by unfold wHoriz; rw [hL_eq]
    have wc : wCent (heisShift a b c y) = wCent y := by unfold wCent; rw [hU_eq, hL_eq]
    rw [hs, wa, wh, wc]
    have hne : ∀ k : Fin 10, baseIdx k ≠ idxZ := by
      intro k h; have := congrArg Fin.val h; dsimp [baseIdx, idxZ] at this; omega
    have h1 : ∀ k : Fin 10, (heisShift a b c y) (baseIdx k) = y (baseIdx k) := by
      intro k
      have hx : baseIdx k ≠ idxX := by intro h; have := congrArg Fin.val h; dsimp [baseIdx, idxX] at this; omega
      have hy : baseIdx k ≠ idxY := by intro h; have := congrArg Fin.val h; dsimp [baseIdx, idxY] at this; omega
      simp [heisShift, hx, hy, hne k]
    have hcov : ∀ v : E13, radCov (heisShift a b c y) (v + (a * v idxY) • EuclideanSpace.single idxZ 1) =
        radCov y v := by
      intro v; unfold radCov; apply Finset.sum_congr rfl; intro k _
      simp [h1 k, EuclideanSpace.single_apply, hne k]
    have hxz : idxX ≠ idxZ := by decide
    have hyz : idxY ≠ idxZ := by decide
    have hxy : idxX ≠ idxY := by decide
    have hshiftX : (heisShift a b c y) idxX = y idxX + a := by simp [heisShift]
    rw [hcov ei, hcov ej, hshiftX]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply,
      hne, hxz, hyz, ↓reduceIte, mul_zero, add_zero, mul_one]
    congr 1
    · ring
  rw [metricMat_eq_tensor, ← htensor, metricTensor_apply_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h1 := hA ei; have h2 := hA ej
  rw [← h1, ← h2]
  simp only [ei, ej, metricMat, EuclideanSpace.single_apply, Finset.sum_mul, Finset.mul_sum,
    WithLp.ofLp_toLp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _
  apply Finset.sum_congr rfl; intro p _
  have hsym : metricMatrix (heisShift a b c y) q p = metricMatrix (heisShift a b c y) p q :=
    congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M p q) (metricMat_symm (heisShift a b c y))
  rw [hsym]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring
def orthMat (O : Matrix (Fin 10) (Fin 10) ℝ) : Matrix (Fin 13) (Fin 13) ℝ :=
  fun i j =>
    if hi : i.val < 10 then
      if hj : j.val < 10 then O ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0
lemma orthMat_isUnit {O : Matrix (Fin 10) (Fin 10) ℝ} (hO : O.transpose * O = 1) :
    IsUnit (orthMat O).det := by
  have hmul : (orthMat O).transpose * orthMat O = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, orthMat]
    by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
    · simp only [hi, hj, ↓reduceDIte]
      have hsum : ∑ k : Fin 13,
          (if hk : k.val < 10 then O ⟨k.val, hk⟩ ⟨i.val, hi⟩ else 0) *
          (if hk : k.val < 10 then O ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0) =
          ∑ k : Fin 10, O k ⟨i.val, hi⟩ * O k ⟨j.val, hj⟩ := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image baseIdx))]
        · rw [Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa [baseIdx] using congrArg Fin.val h))]
          apply Finset.sum_congr rfl; intro k _; simp [baseIdx, k.isLt]
        · intro k _ hk
          have hge : ¬ k.val < 10 := by
            intro hlt; apply hk
            exact Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
          simp [hge]
      have hOij := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M ⟨i.val, hi⟩ ⟨j.val, hj⟩) hO
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hOij
      convert hsum.trans hOij using 1
      · apply Finset.sum_congr rfl; intro k _
        by_cases hk : k.val < 10
        · simp [hk, hi, hj]
        · have hkj : k ≠ j := by intro h; subst h; exact hk hj
          have hki : k ≠ i := by intro h; subst h; exact hk hi
          simp [hk, hi, hj, hkj, hki]
      · simp [Fin.ext_iff]
    · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun h => hj (h ▸ hi), ↓reduceIte]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k.val < 10
      · simp [hk, hi, hj]
      · have hki : k ≠ i := by intro h; subst h; exact hk hi
        simp [hk, hki]
    · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun h => hi (h ▸ hj), ↓reduceIte]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k.val < 10
      · simp [hk, hi, hj]
      · have hkj : k ≠ j := by intro h; subst h; exact hk hj
        simp [hk, hkj]
    · simp [hi, hj]
      have : ∑ k : Fin 13,
          (if hk : k.val < 10 then (0 : ℝ) else if k = i then 1 else 0) *
          (if hk : k.val < 10 then (0 : ℝ) else if k = j then 1 else 0) =
          if i = j then 1 else 0 := by
        calc _ = ∑ k : Fin 13, if k = i then (if k = j then (1 : ℝ) else 0) else 0 := by
                apply Finset.sum_congr rfl; intro k _
                by_cases hk : k.val < 10
                · have hki : k ≠ i := by intro h; subst h; exact hi hk
                  simp [hk, hki]
                · by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hk, hi, hj, hki, hkj]
          _ = if i = j then 1 else 0 := by simp
      convert this using 1
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k.val < 10 <;> simp [hk, hi, hj]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
lemma orthMat_isom {O : Matrix (Fin 10) (Fin 10) ℝ} (hO : O.transpose * O = 1) (y : E13) :
    let Φ : E13 → E13 := fun z => WithLp.toLp 2 fun k => ∑ a, orthMat O k a * z a
    (orthMat O).transpose * metricMat (Φ y) * orthMat O = metricMat y := by
  intro Φ
  have hO_dot : ∀ a b : Fin 10 → ℝ,
      ∑ k : Fin 10, (∑ m : Fin 10, O k m * a m) * (∑ n : Fin 10, O k n * b n) =
        ∑ m : Fin 10, a m * b m := by
    intro a b
    have hOij : ∀ m n : Fin 10, ∑ k : Fin 10, O k m * O k n = if m = n then 1 else 0 := by
      intro m n
      have := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M m n) hO
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    calc ∑ k : Fin 10, (∑ m : Fin 10, O k m * a m) * (∑ n : Fin 10, O k n * b n)
        = ∑ m : Fin 10, ∑ n : Fin 10, (∑ k : Fin 10, O k m * O k n) * (a m * b n) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n _
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ m : Fin 10, a m * b m := by
            simp_rw [hOij]; simp [Finset.sum_ite_eq']
  have hΦ_base : ∀ (z : E13) (k : Fin 10),
      (∑ a : Fin 13, orthMat O (baseIdx k) a * z a) = ∑ m : Fin 10, O k m * z (baseIdx m) := by
    intro z k
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image baseIdx))]
    · rw [Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa [baseIdx] using congrArg Fin.val h))]
      apply Finset.sum_congr rfl; intro m _
      simp [orthMat, baseIdx, k.isLt, m.isLt]
    · intro a _ ha
      have hge : ¬ a.val < 10 := by
        intro hlt; apply ha
        exact Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
      simp [orthMat, baseIdx, k.isLt, hge]
  have hΦ_tail : ∀ (z : E13) (k : Fin 13), ¬ k.val < 10 →
      (∑ a : Fin 13, orthMat O k a * z a) = z k := by
    intro z k hk
    calc _ = ∑ a : Fin 13, (if k = a then (1 : ℝ) else 0) * z a := by
            apply Finset.sum_congr rfl; intro a _
            simp [orthMat, hk]
      _ = z k := by simp
  have hrad_eq : radSq (Φ y) = radSq y := by
    unfold radSq
    have := hO_dot (fun m => y (baseIdx m)) (fun m => y (baseIdx m))
    convert this using 1
    · apply Finset.sum_congr rfl; intro k _
      change (∑ a : Fin 13, orthMat O (baseIdx k) a * y a) ^ 2 = _
      rw [hΦ_base y k, sq]
    · apply Finset.sum_congr rfl; intro m _; rw [sq]
  have hU_eq : baseU (Φ y) = baseU y := by unfold baseU; rw [hrad_eq]
  have hL_eq : baseL (Φ y) = baseL y := by unfold baseL; rw [hU_eq]
  ext i j
  let ei : E13 := EuclideanSpace.single i 1
  let ej : E13 := EuclideanSpace.single j 1
  let Oei : E13 := WithLp.toLp 2 fun k => ∑ a, orthMat O k a * ei a
  let Oej : E13 := WithLp.toLp 2 fun k => ∑ a, orthMat O k a * ej a
  have htensor : metricTensor (Φ y) Oei Oej = metricTensor y ei ej := by
    rw [metricTensor_apply, metricTensor_apply]
    have hs : wSph (Φ y) = wSph y := by unfold wSph; rw [hU_eq]
    have wa : wAxis (Φ y) = wAxis y := by unfold wAxis; rw [hU_eq]
    have wh : wHoriz (Φ y) = wHoriz y := by unfold wHoriz; rw [hL_eq]
    have wc : wCent (Φ y) = wCent y := by unfold wCent; rw [hU_eq, hL_eq]
    rw [hs, wa, wh, wc]
    have hdot_ee : ∑ k : Fin 10, Oei (baseIdx k) * Oej (baseIdx k) =
        ∑ k : Fin 10, ei (baseIdx k) * ej (baseIdx k) := by
      have := hO_dot (fun m => ei (baseIdx m)) (fun m => ej (baseIdx m))
      convert this using 1
      apply Finset.sum_congr rfl; intro k _
      change (∑ a, orthMat O (baseIdx k) a * ei a) * (∑ a, orthMat O (baseIdx k) a * ej a) = _
      rw [hΦ_base ei k, hΦ_base ej k]
    have hcov_e : ∀ e : E13,
        radCov (Φ y) (WithLp.toLp 2 fun k => ∑ a, orthMat O k a * e a) = radCov y e := by
      intro e; unfold radCov
      have := hO_dot (fun m => y (baseIdx m)) (fun m => e (baseIdx m))
      convert this using 1
      apply Finset.sum_congr rfl; intro k _
      change (∑ a, orthMat O (baseIdx k) a * y a) * (∑ a, orthMat O (baseIdx k) a * e a) = _
      rw [hΦ_base y k, hΦ_base e k]
    rw [hdot_ee, hcov_e ei, hcov_e ej]
    have hx_y : Φ y idxX = y idxX := hΦ_tail y idxX (by decide)
    have hx_ei : Oei idxX = ei idxX := hΦ_tail ei idxX (by decide)
    have hy_ei : Oei idxY = ei idxY := hΦ_tail ei idxY (by decide)
    have hz_ei : Oei idxZ = ei idxZ := hΦ_tail ei idxZ (by decide)
    have hx_ej : Oej idxX = ej idxX := hΦ_tail ej idxX (by decide)
    have hy_ej : Oej idxY = ej idxY := hΦ_tail ej idxY (by decide)
    have hz_ej : Oej idxZ = ej idxZ := hΦ_tail ej idxZ (by decide)
    rw [hx_y, hx_ei, hy_ei, hz_ei, hx_ej, hy_ej, hz_ej]
  rw [metricMat_eq_tensor, ← htensor, metricTensor_apply_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Oei, Oej, ei, ej, metricMat,
    EuclideanSpace.single_apply, Finset.sum_mul, Finset.mul_sum, WithLp.ofLp_toLp,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _
  apply Finset.sum_congr rfl; intro p _
  have hsym : metricMatrix (Φ y) q p = metricMatrix (Φ y) p q :=
    congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M p q) (metricMat_symm (Φ y))
  rw [hsym]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring
lemma exists_orth_map_e0 (u : Fin 10 → ℝ) (hu : 0 < ∑ i : Fin 10, (u i) ^ 2) :
    ∃ (O : Matrix (Fin 10) (Fin 10) ℝ) (r : ℝ),
      0 < r ∧ O.transpose * O = 1 ∧
      ∀ k : Fin 10, O k 0 * r = u k := by
  let r : ℝ := Real.sqrt (∑ i : Fin 10, (u i) ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hu
  have hr_sq : r ^ 2 = ∑ i : Fin 10, (u i) ^ 2 := Real.sq_sqrt hu.le
  let w : Fin 10 → ℝ := fun i => u i - (if i = 0 then r else 0)
  by_cases hw0 : ∑ i : Fin 10, (w i) ^ 2 = 0
  · refine ⟨1, r, hr, by simp, fun k => ?_⟩
    have hwk : w k = 0 := by
      have hle : (w k) ^ 2 ≤ ∑ i : Fin 10, (w i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 10 => (w i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
      have : (w k) ^ 2 = 0 := le_antisymm (hle.trans hw0.le) (sq_nonneg _)
      exact eq_zero_of_pow_eq_zero this
    have huk : u k = if k = 0 then r else 0 := sub_eq_zero.mp hwk
    rw [huk]; simp [Matrix.one_apply]
  · set S := ∑ i : Fin 10, (w i) ^ 2
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0)
    let O : Matrix (Fin 10) (Fin 10) ℝ :=
      fun i j => (if i = j then (1 : ℝ) else 0) - 2 / S * (w i * w j)
    refine ⟨O, r, hr, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply]
      have hterm : ∑ k : Fin 10, O.transpose i k * O k j =
          (if i = j then (1 : ℝ) else 0) - 4 / S * (w i * w j) +
            4 / S ^ 2 * (∑ k : Fin 10, (w k) ^ 2) * (w i * w j) := by
        have : ∀ k : Fin 10, O.transpose i k * O k j =
            ((if k = i then (1 : ℝ) else 0) - 2 / S * (w k * w i)) *
            ((if k = j then (1 : ℝ) else 0) - 2 / S * (w k * w j)) := fun k => rfl
        simp_rw [this, mul_sub, sub_mul, Finset.sum_sub_distrib]
        have h1 : ∑ k : Fin 10, (if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
            if i = j then 1 else 0 := by
          by_cases h : i = j <;> simp [h, eq_comm]
        have h2 : ∑ k : Fin 10, (if k = i then (1 : ℝ) else 0) * (2 / S * (w k * w j)) =
            2 / S * (w i * w j) := by
          simp [ite_mul]
        have h3 : ∑ k : Fin 10, 2 / S * (w k * w i) * (if k = j then (1 : ℝ) else 0) =
            2 / S * (w i * w j) := by
          simp [mul_ite, mul_comm]
        have h4 : ∑ k : Fin 10, 2 / S * (w k * w i) * (2 / S * (w k * w j)) =
            4 / S ^ 2 * (∑ k : Fin 10, (w k) ^ 2) * (w i * w j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
        rw [h1, h2, h3, h4]; ring
      rw [hterm, Matrix.one_apply]
      change (if i = j then 1 else 0) - 4 / S * (w i * w j) + 4 / S ^ 2 * S * (w i * w j) =
        if i = j then 1 else 0
      field_simp [hS_pos.ne']; ring
    · intro k
      have hdot : S = -2 * r * w 0 := by
        have h1 : S = (∑ i : Fin 10, (u i) ^ 2) - 2 * r * u 0 + r ^ 2 := by
          calc S = ∑ i : Fin 10, ((u i) ^ 2 - 2 * u i * (if i = 0 then r else 0) +
                  (if i = 0 then r ^ 2 else 0)) := by
                apply Finset.sum_congr rfl; intro i _
                by_cases hi : i = 0 <;> simp [w, hi] <;> ring
            _ = (∑ i : Fin 10, (u i) ^ 2) - 2 * r * u 0 + r ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                ring
        rw [h1, ← hr_sq]; simp [w]; ring
      simp only [O]
      rw [hdot]
      by_cases hk : k = 0
      · subst hk; simp [w]
        have hw0_ne : u 0 - r ≠ 0 := by
          intro h; apply hw0; rw [hdot]; simp [w, h]
        field_simp [hw0_ne, hr.ne']; ring
      · simp [hk, w]
        have hw0_ne : u 0 - r ≠ 0 := by
          intro h; apply hw0; rw [hdot]; simp [w, h]
        field_simp [hw0_ne, hr.ne']
theorem ricci13_quadForm_nonneg_of_q0
    (hq0 : ∀ (r : ℝ), 0 < r → ∀ (w : E13),
      0 ≤ ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat (q0 r) i j * w i * w j)
    (q v : E13) :
    0 ≤ ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat q i j * v i * v j := by
  have hg_diff : ∀ i j, Differentiable ℝ (fun y => metricMat y i j) :=
    fun i j => (contDiff_metricMat_entry i j).differentiable (by simp)
  have hG_diff : ∀ k i j, Differentiable ℝ (fun y => christoffel13 metricMat y k i j) :=
    fun k i j => (contDiff_christoffel_metricMat k i j).differentiable (by simp)
  have hpos : ∀ q : E13, 0 < radSq q → ∀ v : E13,
      0 ≤ ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat q i j * v i * v j := by
    intro q hrad v
    rcases exists_orth_map_e0 (fun i => q (baseIdx i)) hrad with ⟨O, r, hr, hO, hOr⟩
    let Φ₁ : E13 → E13 := fun z => WithLp.toLp 2 fun k => ∑ a, orthMat O k a * z a
    have hΦ₁_q0 : Φ₁ (q0 r) = WithLp.toLp 2 fun k =>
        if k.val < 10 then q k else 0 := by
      ext k
      simp only [Φ₁, WithLp.ofLp_toLp]
      have hterm : ∑ a : Fin 13, orthMat O k a * q0 r a = orthMat O k (baseIdx 0) * r := by
        calc _ = ∑ a : Fin 13, orthMat O k a * (if a = baseIdx 0 then r else 0) := by
                apply Finset.sum_congr rfl; intro a _
                by_cases ha : a = baseIdx 0
                · subst ha; simp [q0_apply_zero]
                · simp [q0_apply_ne r ha, ha]
          _ = orthMat O k (baseIdx 0) * r := by simp
      rw [hterm]
      by_cases hk : k.val < 10
      · simp only [hk, ↓reduceIte, orthMat, baseIdx, Fin.val_zero, show (0 : ℕ) < 10 by omega,
          ↓reduceDIte]
        exact hOr ⟨k.val, hk⟩
      · simp [hk, orthMat, show k ≠ baseIdx 0 from fun h => hk (by rw [h]; decide)]
    let a := q idxX
    let b := q idxY
    let c := q idxZ
    have hΦ₂_eq : heisShift a b c (Φ₁ (q0 r)) = q := by
      ext k
      have hx0 : Φ₁ (q0 r) idxX = 0 := by rw [hΦ₁_q0]; simp [idxX]
      have hy0 : Φ₁ (q0 r) idxY = 0 := by rw [hΦ₁_q0]; simp [idxY]
      have hz0 : Φ₁ (q0 r) idxZ = 0 := by rw [hΦ₁_q0]; simp [idxZ]
      by_cases h1 : k = idxX
      · subst h1; simp [heisShift, hx0, a]
      · by_cases h2 : k = idxY
        · subst h2; simp [heisShift, h1, hy0, b]
        · by_cases h3 : k = idxZ
          · subst h3; simp [heisShift, h1, h2, hy0, hz0, c]
          · have hlt : k.val < 10 := by
              have hne10 : k.val ≠ 10 := fun h => h1 (Fin.ext h)
              have hne11 : k.val ≠ 11 := fun h => h2 (Fin.ext h)
              have hne12 : k.val ≠ 12 := fun h => h3 (Fin.ext h)
              omega
            simp [heisShift, h1, h2, h3, hΦ₁_q0, hlt]
    let w1 : E13 := WithLp.toLp 2 fun k => ∑ m, (heisMat a)⁻¹ k m * v m
    have hstep2 : ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat (Φ₁ (q0 r)) i j * w1 i * w1 j =
        ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat q i j * v i * v j := by
      rw [← hΦ₂_eq]
      have := ricci13_quadForm_affine_inv hg_diff hG_diff metricMat_isUnit_det
        (heisMat a) (heisMat_isUnit a)
        (WithLp.toLp 2 fun k => if k = idxX then a else if k = idxY then b else if k = idxZ then c else 0)
        (heisShift a b c) (heisShift_affine a b c) (heisShift_isom a b c) (Φ₁ (q0 r)) w1
      convert this using 2
      have hmul : ∀ d : Fin 13, ∑ i : Fin 13, heisMat a d i * w1 i = v d := by
        intro d
        have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => ∑ m, M d m * v m)
          (Matrix.mul_nonsing_inv (heisMat a) (heisMat_isUnit a))
        simp only [Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc] at this
        rw [← this]
        simp_rw [w1, Finset.mul_sum]
        exact Finset.sum_comm
      simp_rw [hmul]
    let w0 : E13 := WithLp.toLp 2 fun k => ∑ m, (orthMat O)⁻¹ k m * w1 m
    have hstep1 : ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat (q0 r) i j * w0 i * w0 j =
        ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat (Φ₁ (q0 r)) i j * w1 i * w1 j := by
      have := ricci13_quadForm_affine_inv hg_diff hG_diff metricMat_isUnit_det
        (orthMat O) (orthMat_isUnit hO) 0 Φ₁ (fun y k => by simp [Φ₁]) (orthMat_isom hO) (q0 r) w0
      convert this using 2
      have hmul : ∀ d : Fin 13, ∑ i : Fin 13, orthMat O d i * w0 i = w1 d := by
        intro d
        have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => ∑ m, M d m * w1 m)
          (Matrix.mul_nonsing_inv (orthMat O) (orthMat_isUnit hO))
        simp only [Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc] at this
        rw [← this]
        simp_rw [w0, Finset.mul_sum]
        exact Finset.sum_comm
      simp_rw [hmul]
    rw [← hstep2, ← hstep1]
    exact hq0 r hr w0
  by_cases hrad : 0 < radSq q
  · exact hpos q hrad v
  · let seq : ℕ → E13 := fun n => q + ((1 : ℝ) / (n + 1)) • EuclideanSpace.single (baseIdx 0) 1
    have hseq_pos : ∀ n : ℕ, 0 < radSq (seq n) := by
      intro n
      have h0 : radSq q = 0 := le_antisymm (le_of_not_gt hrad) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hq0_entry : q (baseIdx 0) = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 10 => (q (baseIdx i)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 10))
        exact eq_zero_of_pow_eq_zero (le_antisymm (hle.trans h0.le) (sq_nonneg _))
      have hterm : (seq n (baseIdx 0)) ^ 2 ≤ radSq (seq n) :=
        Finset.single_le_sum (f := fun i : Fin 10 => (seq n (baseIdx i)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 10))
      have hpos0 : 0 < (seq n (baseIdx 0)) ^ 2 := by
        simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single_apply, ↓reduceIte, mul_one, hq0_entry, zero_add]
        positivity
      linarith
    have htend : Tendsto seq atTop (𝓝 q) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (tendsto_const_nhds (x := q)).add (h1.smul (tendsto_const_nhds (x := EuclideanSpace.single (baseIdx 0) (1 : ℝ))))
      simpa [seq] using h2
    have hcont : Continuous (fun y => ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat y i j * v i * v j) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((continuous_ricci_metricMat i j).mul continuous_const).mul continuous_const
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun n => hpos (seq n) (hseq_pos n) v)
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciInv

section Mod_ColbrookRicciQ0
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
lemma coordDeriv_const (c : ℝ) (x : E13) (i : Fin 13) :
    coordDeriv (fun _ => c) x i = 0 := by
  unfold coordDeriv
  simp
lemma coordDeriv_add {f g : E13 → ℝ} {x : E13} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 13) :
    coordDeriv (fun y => f y + g y) x i = coordDeriv f x i + coordDeriv g x i := by
  unfold coordDeriv
  rw [fderiv_fun_add hf hg]
  rfl
lemma coordDeriv_sub {f g : E13 → ℝ} {x : E13} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 13) :
    coordDeriv (fun y => f y - g y) x i = coordDeriv f x i - coordDeriv g x i := by
  unfold coordDeriv
  rw [fderiv_fun_sub hf hg]
  rfl
lemma coordDeriv_neg {f : E13 → ℝ} {x : E13} (i : Fin 13) :
    coordDeriv (fun y => -f y) x i = -coordDeriv f x i := by
  unfold coordDeriv
  rw [fderiv_fun_neg]
  rfl
lemma coordDeriv_mul {f g : E13 → ℝ} {x : E13} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 13) :
    coordDeriv (fun y => f y * g y) x i =
      coordDeriv f x i * g x + f x * coordDeriv g x i := by
  unfold coordDeriv
  rw [fderiv_fun_mul hf hg]
  simp [add_comm, mul_comm]
lemma coordDeriv_const_mul {f : E13 → ℝ} {x : E13} (c : ℝ) (hf : DifferentiableAt ℝ f x)
    (i : Fin 13) :
    coordDeriv (fun y => c * f y) x i = c * coordDeriv f x i := by
  rw [coordDeriv_mul (differentiableAt_const c) hf, coordDeriv_const, zero_mul, zero_add]
lemma coordDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E13 → ℝ} {x : E13}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 13) :
    coordDeriv (fun y => ∑ a ∈ s, f a y) x i = ∑ a ∈ s, coordDeriv (f a) x i := by
  unfold coordDeriv
  rw [fderiv_fun_sum hf]
  simp
lemma coordDeriv_coord (j : Fin 13) (x : E13) (i : Fin 13) :
    coordDeriv (fun y => y j) x i = if j = i then 1 else 0 := by
  unfold coordDeriv
  have hd : HasFDerivAt (fun y : E13 => y j) (coordCLM j) x := (coordCLM j).hasFDerivAt
  rw [hd.fderiv]
  simp [coordCLM_apply]
lemma coordDeriv_eq_deriv_line {f : E13 → ℝ} {x : E13} (hf : DifferentiableAt ℝ f x) (i : Fin 13) :
    coordDeriv f x i = deriv (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) 0 := by
  unfold coordDeriv
  have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) x).add h1
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1))
      ((fderiv ℝ f x) (EuclideanSpace.single i 1)) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
      simpa using hf.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm
lemma coordDeriv_metricMat_inv (x : E13) (m k l : Fin 13) :
    coordDeriv (fun y => ((metricMat y)⁻¹) k l) x m =
      - ∑ a : Fin 13, ∑ b : Fin 13,
        ((metricMat x)⁻¹) k a * coordDeriv (fun y => metricMat y a b) x m *
          ((metricMat x)⁻¹) b l := by
  have hd_inv : ∀ p q, DifferentiableAt ℝ (fun y => ((metricMat y)⁻¹) p q) x :=
    fun p q => (contDiff_metricMat_inv_entry p q).differentiable (by simp) x
  have hd_g : ∀ p q, DifferentiableAt ℝ (fun y => metricMat y p q) x :=
    fun p q => (contDiff_metricMat_entry p q).differentiable (by simp) x
  have hrow : ∀ j : Fin 13,
      ∑ a : Fin 13,
        (coordDeriv (fun y => ((metricMat y)⁻¹) k a) x m * metricMat x a j +
          ((metricMat x)⁻¹) k a * coordDeriv (fun y => metricMat y a j) x m) = 0 := by
    intro j
    have hfun : (fun y : E13 => ∑ a : Fin 13, ((metricMat y)⁻¹) k a * metricMat y a j) =
        fun _ => if k = j then (1 : ℝ) else 0 := by
      funext y
      have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M k j)
        (Matrix.nonsing_inv_mul (metricMat y) (metricMat_isUnit_det y))
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hzero : coordDeriv (fun y => ∑ a : Fin 13, ((metricMat y)⁻¹) k a * metricMat y a j) x m = 0 := by
      rw [hfun]; exact coordDeriv_const _ x m
    rw [coordDeriv_finset_sum Finset.univ (f := fun a y => ((metricMat y)⁻¹) k a * metricMat y a j) (fun a _ => (hd_inv k a).mul (hd_g a j)) m] at hzero
    rw [← hzero]
    apply Finset.sum_congr rfl; intro a _
    exact (coordDeriv_mul (hd_inv k a) (hd_g a j) m).symm
  have hmul : ∑ j : Fin 13, (∑ a : Fin 13,
      (coordDeriv (fun y => ((metricMat y)⁻¹) k a) x m * metricMat x a j +
        ((metricMat x)⁻¹) k a * coordDeriv (fun y => metricMat y a j) x m)) * ((metricMat x)⁻¹) j l = 0 := by
    simp [hrow]
  simp only [Finset.sum_add_distrib, add_mul, Finset.sum_mul] at hmul
  have hfirst : ∑ j : Fin 13, ∑ a : Fin 13,
      coordDeriv (fun y => ((metricMat y)⁻¹) k a) x m * metricMat x a j * ((metricMat x)⁻¹) j l =
      coordDeriv (fun y => ((metricMat y)⁻¹) k l) x m := by
    rw [Finset.sum_comm]
    calc ∑ a : Fin 13, ∑ j : Fin 13,
          coordDeriv (fun y => ((metricMat y)⁻¹) k a) x m * metricMat x a j * ((metricMat x)⁻¹) j l
        = ∑ a : Fin 13, coordDeriv (fun y => ((metricMat y)⁻¹) k a) x m *
            (∑ j : Fin 13, metricMat x a j * ((metricMat x)⁻¹) j l) := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = coordDeriv (fun y => ((metricMat y)⁻¹) k l) x m := by
            have hinv : ∀ a : Fin 13, ∑ j : Fin 13, metricMat x a j * ((metricMat x)⁻¹) j l =
                if a = l then 1 else 0 := by
              intro a
              have := congrArg (fun M : Matrix (Fin 13) (Fin 13) ℝ => M a l)
                (Matrix.mul_nonsing_inv (metricMat x) (metricMat_isUnit_det x))
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp_rw [hinv]; simp
  have hsecond : ∑ j : Fin 13, ∑ a : Fin 13,
      ((metricMat x)⁻¹) k a * coordDeriv (fun y => metricMat y a j) x m * ((metricMat x)⁻¹) j l =
      ∑ a : Fin 13, ∑ b : Fin 13,
        ((metricMat x)⁻¹) k a * coordDeriv (fun y => metricMat y a b) x m * ((metricMat x)⁻¹) b l :=
    Finset.sum_comm
  linarith
lemma coordDeriv_christoffel13 (x : E13) (m k i j : Fin 13) :
    coordDeriv (fun y => christoffel13 metricMat y k i j) x m =
      (1 / 2 : ℝ) * ∑ l : Fin 13,
        (coordDeriv (fun y => ((metricMat y)⁻¹) k l) x m *
            (coordDeriv (fun y => metricMat y j l) x i +
              coordDeriv (fun y => metricMat y i l) x j -
              coordDeriv (fun y => metricMat y i j) x l) +
          ((metricMat x)⁻¹) k l *
            (coordDeriv (fun y => coordDeriv (fun z => metricMat z j l) y i) x m +
              coordDeriv (fun y => coordDeriv (fun z => metricMat z i l) y j) x m -
              coordDeriv (fun y => coordDeriv (fun z => metricMat z i j) y l) x m)) := by
  have hd_inv : ∀ p q, DifferentiableAt ℝ (fun y => ((metricMat y)⁻¹) p q) x :=
    fun p q => (contDiff_metricMat_inv_entry p q).differentiable (by simp) x
  have hd_dg : ∀ p q s, DifferentiableAt ℝ (fun y => coordDeriv (fun z => metricMat z p q) y s) x :=
    fun p q s => (contDiff_coordDeriv (contDiff_metricMat_entry p q) s).differentiable (by simp) x
  unfold christoffel13
  rw [coordDeriv_const_mul (1 / 2 : ℝ)
    (f := fun y => ∑ l : Fin 13, ((metricMat y)⁻¹) k l *
      (coordDeriv (fun z => metricMat z j l) y i +
        coordDeriv (fun z => metricMat z i l) y j -
        coordDeriv (fun z => metricMat z i j) y l))
    (DifferentiableAt.fun_sum fun l _ =>
      (hd_inv k l).mul (((hd_dg j l i).add (hd_dg i l j)).sub (hd_dg i j l))) m]
  congr 1
  rw [coordDeriv_finset_sum Finset.univ
    (f := fun l y => ((metricMat y)⁻¹) k l *
      (coordDeriv (fun z => metricMat z j l) y i +
        coordDeriv (fun z => metricMat z i l) y j -
        coordDeriv (fun z => metricMat z i j) y l))
    (fun l _ => (hd_inv k l).mul (((hd_dg j l i).add (hd_dg i l j)).sub (hd_dg i j l))) m]
  apply Finset.sum_congr rfl; intro l _
  rw [coordDeriv_mul
    (f := fun y => ((metricMat y)⁻¹) k l)
    (g := fun y => coordDeriv (fun z => metricMat z j l) y i +
      coordDeriv (fun z => metricMat z i l) y j -
      coordDeriv (fun z => metricMat z i j) y l)
    (hd_inv k l) (((hd_dg j l i).add (hd_dg i l j)).sub (hd_dg i j l)) m]
  rw [coordDeriv_sub
    (f := fun y => coordDeriv (fun z => metricMat z j l) y i +
      coordDeriv (fun z => metricMat z i l) y j)
    (g := fun y => coordDeriv (fun z => metricMat z i j) y l)
    ((hd_dg j l i).add (hd_dg i l j)) (hd_dg i j l) m]
  rw [coordDeriv_add (hd_dg j l i) (hd_dg i l j) m]
lemma baseU_q0 (r : ℝ) : baseU (q0 r) = U r := by
  unfold baseU radSq U
  have hsum : ∑ i : Fin 10, (q0 r (baseIdx i)) ^ 2 = r ^ 2 := by
    calc ∑ i : Fin 10, (q0 r (baseIdx i)) ^ 2
        = ∑ i : Fin 10, if i = 0 then r ^ 2 else 0 := by
            apply Finset.sum_congr rfl; intro i _
            by_cases hi : i = 0
            · subst hi; simp [q0_apply_zero]
            · have hne : baseIdx i ≠ baseIdx 0 := by
                intro h; apply hi; exact Fin.ext (by simpa [baseIdx] using congrArg Fin.val h)
              simp [hi, q0_apply_ne r hne]
      _ = r ^ 2 := by simp
  rw [hsum]
lemma baseL_q0 (r : ℝ) : baseL (q0 r) = L r := by
  unfold baseL L; rw [baseU_q0]
lemma wSph_q0 (r : ℝ) : wSph (q0 r) = (U r) ^ (-(1 : ℝ) / 2) := by
  unfold wSph; rw [baseU_q0]
lemma wAxis_q0 (r : ℝ) : wAxis (q0 r) = 1 / (Real.sqrt (U r) * (1 + Real.sqrt (U r))) := by
  unfold wAxis; rw [baseU_q0]
lemma wHoriz_sq_q0 (r : ℝ) : (wHoriz (q0 r)) ^ 2 = (L r) ^ (-(1 : ℝ) / 4) := by
  unfold wHoriz; rw [baseL_q0, ← Real.rpow_natCast, ← Real.rpow_mul (L_pos r).le]
  norm_num
lemma wCent_sq_q0 (r : ℝ) : (wCent (q0 r)) ^ 2 = (1 / 4 : ℝ) * (U r)⁻¹ * (L r) ^ (-(3 : ℝ) / 2) := by
  unfold wCent; rw [baseU_q0, baseL_q0]
  have hU := U_pos r
  have hL := L_pos r
  have h1 : ((U r) ^ (-(1 : ℝ) / 2)) ^ 2 = (U r)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le, show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have h2 : ((L r) ^ (-(3 : ℝ) / 4)) ^ 2 = (L r) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  calc ((1 / 2 : ℝ) * ((U r) ^ (-(1 : ℝ) / 2) * (L r) ^ (-(3 : ℝ) / 4))) ^ 2
      = (1 / 4 : ℝ) * ((U r) ^ (-(1 : ℝ) / 2)) ^ 2 * ((L r) ^ (-(3 : ℝ) / 4)) ^ 2 := by ring
    _ = (1 / 4 : ℝ) * (U r)⁻¹ * (L r) ^ (-(3 : ℝ) / 2) := by rw [h1, h2]
lemma g00_q0_eq_one (r : ℝ) : wSph (q0 r) + wAxis (q0 r) * r ^ 2 = 1 := by
  rw [wSph_q0, wAxis_q0]
  have hU := U_pos r
  have hsq : Real.sqrt (U r) > 0 := Real.sqrt_pos.mpr hU
  have hsq2 : Real.sqrt (U r) ^ 2 = U r := Real.sq_sqrt hU.le
  have hrpow : (U r) ^ (-(1 : ℝ) / 2) = (Real.sqrt (U r))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hU.le, Real.sqrt_eq_rpow]
  rw [hrpow]
  have hr2 : r ^ 2 = U r - 1 := by unfold U; ring
  have hne : 1 + Real.sqrt (U r) ≠ 0 := by linarith
  field_simp [hsq.ne', hne]
  rw [hr2, ← hsq2, Real.sqrt_sq hsq.le]
  ring
lemma metricMat_q0 (r : ℝ) (i j : Fin 13) :
    metricMat (q0 r) i j =
      if i = j then
        if i = baseIdx 0 then 1
        else if i.val < 10 then wSph (q0 r)
        else if i = idxX ∨ i = idxY then (wHoriz (q0 r)) ^ 2
        else (wCent (q0 r)) ^ 2
      else 0 := by
  unfold metricMat metricMatrix
  have hx0 : q0 r idxX = 0 := q0_apply_ne r (by decide)
  have h0_lt : (baseIdx 0).val < 10 := by decide
  have hx_nlt : ¬ idxX.val < 10 := by decide
  have hy_nlt : ¬ idxY.val < 10 := by decide
  have hz_nlt : ¬ idxZ.val < 10 := by decide
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hx0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    by_cases h0 : i = baseIdx 0
    · subst h0
      simp [h0_lt, q0_apply_zero, show baseIdx 0 ≠ idxX by decide,
        show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide,
        mul_assoc, ← sq, g00_q0_eq_one]
    · by_cases hi : i.val < 10
      · simp [h0, hi, q0_apply_ne r h0,
          show i ≠ idxX from fun h => hx_nlt (h ▸ hi),
          show i ≠ idxY from fun h => hy_nlt (h ▸ hi),
          show i ≠ idxZ from fun h => hz_nlt (h ▸ hi)]
      · by_cases hx : i = idxX
        · subst hx; simp [h0, hx_nlt, show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide]
        · by_cases hy : i = idxY
          · subst hy; simp [h0, hy_nlt, show idxY ≠ idxX by decide, show idxY ≠ idxZ by decide]
          · have hz : i = idxZ := by
              have h10 : i.val ≠ 10 := fun h => hx (Fin.ext h)
              have h11 : i.val ≠ 11 := fun h => hy (Fin.ext h)
              exact Fin.ext (by have := i.isLt; dsimp [idxZ]; omega)
            subst hz; simp [h0, hz_nlt, show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide]
  · simp only [hij, ↓reduceIte, hx0, mul_zero, add_zero, ite_self]
    by_cases h : i.val < 10 ∧ j.val < 10
    · rcases h with ⟨hi, hj⟩
      simp only [hi, hj, and_self, ↓reduceIte, zero_add,
        show ¬ (i = idxX ∧ j = idxX) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        show ¬ (i = idxY ∧ j = idxY) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        show ¬ (i = idxZ ∧ j = idxZ) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        add_zero]
      by_cases h0i : i = baseIdx 0
      · have h0j : j ≠ baseIdx 0 := fun heq => hij (h0i.trans heq.symm)
        simp [q0_apply_ne r h0j]
      · simp [q0_apply_ne r h0i]
    · simp [h, show ¬ (i = idxX ∧ j = idxX) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        show ¬ (i = idxY ∧ j = idxY) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        show ¬ (i = idxZ ∧ j = idxZ) from fun ⟨a, b⟩ => hij (a.trans b.symm)]
def diagG (r : ℝ) (i : Fin 13) : ℝ :=
  if i = baseIdx 0 then 1
  else if i.val < 10 then wSph (q0 r)
  else if i = idxX ∨ i = idxY then (wHoriz (q0 r)) ^ 2
  else (wCent (q0 r)) ^ 2
lemma diagG_pos (r : ℝ) (i : Fin 13) : 0 < diagG r i := by
  unfold diagG
  split_ifs
  · exact one_pos
  · exact wSph_pos (q0 r)
  · exact pow_pos (wHoriz_pos (q0 r)) 2
  · exact pow_pos (wCent_pos (q0 r)) 2
lemma diagG_ne_zero (r : ℝ) (i : Fin 13) : diagG r i ≠ 0 := (diagG_pos r i).ne'
lemma metricMat_inv_q0 (r : ℝ) (i j : Fin 13) :
    ((metricMat (q0 r))⁻¹) i j = if i = j then (diagG r i)⁻¹ else 0 := by
  have hmul : (Matrix.diagonal fun k : Fin 13 => (diagG r k)⁻¹) * metricMat (q0 r) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, metricMat_q0]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact inv_mul_cancel₀ (diagG_ne_zero r a)
    · simp [hab]
  have hinv : (metricMat (q0 r))⁻¹ = Matrix.diagonal fun k : Fin 13 => (diagG r k)⁻¹ := by
    calc (metricMat (q0 r))⁻¹
        = (1 : Matrix (Fin 13) (Fin 13) ℝ) * (metricMat (q0 r))⁻¹ := (Matrix.one_mul _).symm
      _ = ((Matrix.diagonal fun k => (diagG r k)⁻¹) * metricMat (q0 r)) * (metricMat (q0 r))⁻¹ := by
            rw [hmul]
      _ = Matrix.diagonal fun k => (diagG r k)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (metricMat_isUnit_det _), Matrix.mul_one]
  rw [hinv, Matrix.diagonal_apply]
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciQ0

section Mod_ColbrookRicciDerivs
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
lemma coordDeriv_radSq (q : E13) (m : Fin 13) :
    coordDeriv radSq q m = if m.val < 10 then 2 * q m else 0 := by
  unfold radSq
  rw [coordDeriv_finset_sum Finset.univ (f := fun i y => (y (baseIdx i)) ^ 2)
    (fun i _ => ((coordCLM (baseIdx i)).differentiableAt).pow 2) m]
  have hterm : ∀ i : Fin 10,
      coordDeriv (fun y => (y (baseIdx i)) ^ 2) q m =
        if baseIdx i = m then 2 * q (baseIdx i) else 0 := by
    intro i
    have heq : (fun y : E13 => (y (baseIdx i)) ^ 2) = fun y => y (baseIdx i) * y (baseIdx i) := by
      funext y; ring
    rw [heq, coordDeriv_mul (f := fun y => y (baseIdx i)) (g := fun y => y (baseIdx i))
      (coordCLM (baseIdx i)).differentiableAt (coordCLM (baseIdx i)).differentiableAt m,
      coordDeriv_coord]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hm : m.val < 10
  · simp only [hm, ↓reduceIte]
    have hbij : ∑ i : Fin 10, (if baseIdx i = m then 2 * q (baseIdx i) else 0) =
        ∑ i : Fin 10, (if i = ⟨m.val, hm⟩ then 2 * q m else 0) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i = ⟨m.val, hm⟩
      · subst h; simp [baseIdx]
      · have hne : baseIdx i ≠ m := fun heq => h (Fin.ext (by simpa [baseIdx] using congrArg Fin.val heq))
        simp [h, hne]
    rw [hbij]; simp
  · simp only [hm, ↓reduceIte]
    apply Finset.sum_eq_zero; intro i _
    have hne : baseIdx i ≠ m := fun h => hm (by rw [← h]; exact i.isLt)
    simp [hne]
lemma coordDeriv_baseU (q : E13) (m : Fin 13) :
    coordDeriv baseU q m = if m.val < 10 then 2 * q m else 0 := by
  unfold baseU
  rw [coordDeriv_add (differentiableAt_const 1) (contDiff_radSq.differentiable (by simp) q) m,
    coordDeriv_const, zero_add, coordDeriv_radSq]
lemma coordDeriv_comp_baseU {φ : ℝ → ℝ} {q : E13} {dφ : ℝ}
    (hφ : HasDerivAt φ dφ (baseU q)) (m : Fin 13) :
    coordDeriv (fun y => φ (baseU y)) q m = dφ * coordDeriv baseU q m := by
  unfold coordDeriv
  have hu : HasFDerivAt baseU (fderiv ℝ baseU q) q :=
    (contDiff_baseU.differentiable (by simp) q).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => φ (baseU y)) (dφ • fderiv ℝ baseU q) q :=
    hφ.comp_hasFDerivAt q hu
  rw [hcomp.fderiv]
  simp [smul_eq_mul]
lemma coordDeriv_baseL (q : E13) (m : Fin 13) :
    coordDeriv baseL q m = (baseU q)⁻¹ * coordDeriv baseU q m := by
  have hL : HasDerivAt (fun t : ℝ => 100 + Real.log t) (baseU q)⁻¹ (baseU q) := by
    have := (hasDerivAt_const (baseU q) (100 : ℝ)).add (Real.hasDerivAt_log (baseU_pos q).ne')
    simpa [Pi.add_def] using this
  exact coordDeriv_comp_baseU hL m
lemma coordDeriv_wSph (q : E13) (m : Fin 13) :
    coordDeriv wSph q m = (-(1 : ℝ) / 2) * (baseU q) ^ (-(3 : ℝ) / 2) * coordDeriv baseU q m := by
  have hφ : HasDerivAt (fun t : ℝ => t ^ (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * (baseU q) ^ (-(3 : ℝ) / 2)) (baseU q) := by
    have := Real.hasDerivAt_rpow_const (x := baseU q) (p := -(1 : ℝ) / 2) (Or.inl (baseU_pos q).ne')
    convert this using 2; norm_num
  exact coordDeriv_comp_baseU hφ m
lemma coordDeriv_wHoriz_sq (q : E13) (m : Fin 13) :
    coordDeriv (fun y => (wHoriz y) ^ 2) q m =
      (-(1 : ℝ) / 4) * (baseL q) ^ (-(5 : ℝ) / 4) * (baseU q)⁻¹ * coordDeriv baseU q m := by
  have heq : (fun y => (wHoriz y) ^ 2) = fun y => (baseL y) ^ (-(1 : ℝ) / 4) := by
    funext y; unfold wHoriz
    rw [← Real.rpow_natCast, ← Real.rpow_mul (baseL_pos y).le]; norm_num
  rw [heq]
  have hL : HasDerivAt (fun t : ℝ => (100 + Real.log t) ^ (-(1 : ℝ) / 4))
      ((-(1 : ℝ) / 4) * (baseL q) ^ (-(5 : ℝ) / 4) * (baseU q)⁻¹) (baseU q) := by
    have hlog : HasDerivAt (fun t : ℝ => 100 + Real.log t) (baseU q)⁻¹ (baseU q) := by
      simpa [Pi.add_def] using (hasDerivAt_const (baseU q) (100 : ℝ)).add (Real.hasDerivAt_log (baseU_pos q).ne')
    have hpow : HasDerivAt (fun s : ℝ => s ^ (-(1 : ℝ) / 4))
        ((-(1 : ℝ) / 4) * (baseL q) ^ (-(5 : ℝ) / 4)) (baseL q) := by
      have := Real.hasDerivAt_rpow_const (x := baseL q) (p := -(1 : ℝ) / 4) (Or.inl (baseL_pos q).ne')
      convert this using 2; norm_num
    have hcomp := hpow.comp (baseU q) hlog
    simpa [Function.comp_def, baseL, mul_assoc] using hcomp
  exact coordDeriv_comp_baseU hL m
lemma coordDeriv_wCent_sq (q : E13) (m : Fin 13) :
    coordDeriv (fun y => (wCent y) ^ 2) q m =
      ((wCent q) ^ 2 * (-(1 : ℝ) - 3 / (2 * baseL q)) * (baseU q)⁻¹) * coordDeriv baseU q m := by
  have heq : (fun y => (wCent y) ^ 2) =
      fun y => (1 / 4 : ℝ) * ((baseU y)⁻¹ * (baseL y) ^ (-(3 : ℝ) / 2)) := by
    funext y; unfold wCent
    have hU := baseU_pos y
    have hL := baseL_pos y
    have h1 : ((baseU y) ^ (-(1 : ℝ) / 2)) ^ 2 = (baseU y)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le,
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have h2 : ((baseL y) ^ (-(3 : ℝ) / 4)) ^ 2 = (baseL y) ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
    calc ((1 / 2 : ℝ) * ((baseU y) ^ (-(1 : ℝ) / 2) * (baseL y) ^ (-(3 : ℝ) / 4))) ^ 2
        = (1 / 4 : ℝ) * (((baseU y) ^ (-(1 : ℝ) / 2)) ^ 2 * ((baseL y) ^ (-(3 : ℝ) / 4)) ^ 2) := by ring
      _ = (1 / 4 : ℝ) * ((baseU y)⁻¹ * (baseL y) ^ (-(3 : ℝ) / 2)) := by rw [h1, h2]
  rw [heq]
  have hdU : DifferentiableAt ℝ (fun y => (baseU y)⁻¹) q :=
    (contDiff_baseU.differentiable (by simp) q).inv (baseU_pos q).ne'
  have hdL : DifferentiableAt ℝ (fun y => (baseL y) ^ (-(3 : ℝ) / 2)) q :=
    ((contDiff_baseL.rpow_const_of_ne (fun y => (baseL_pos y).ne')).differentiable (by simp) q)
  rw [coordDeriv_const_mul (1 / 4 : ℝ) (f := fun y => (baseU y)⁻¹ * (baseL y) ^ (-(3 : ℝ) / 2)) (hdU.mul hdL) m, coordDeriv_mul hdU hdL m]
  have h_invU : coordDeriv (fun y => (baseU y)⁻¹) q m =
      -((baseU q) ^ 2)⁻¹ * coordDeriv baseU q m := by
    have hφ : HasDerivAt (fun t : ℝ => t⁻¹) (-((baseU q) ^ 2)⁻¹) (baseU q) :=
      hasDerivAt_inv (baseU_pos q).ne'
    exact coordDeriv_comp_baseU hφ m
  have h_powL : coordDeriv (fun y => (baseL y) ^ (-(3 : ℝ) / 2)) q m =
      (-(3 : ℝ) / 2) * (baseL q) ^ (-(5 : ℝ) / 2) * (baseU q)⁻¹ * coordDeriv baseU q m := by
    have hlog : HasDerivAt (fun t : ℝ => 100 + Real.log t) (baseU q)⁻¹ (baseU q) := by
      simpa [Pi.add_def] using (hasDerivAt_const (baseU q) (100 : ℝ)).add (Real.hasDerivAt_log (baseU_pos q).ne')
    have hpow : HasDerivAt (fun s : ℝ => s ^ (-(3 : ℝ) / 2))
        ((-(3 : ℝ) / 2) * (baseL q) ^ (-(5 : ℝ) / 2)) (baseL q) := by
      have := Real.hasDerivAt_rpow_const (x := baseL q) (p := -(3 : ℝ) / 2) (Or.inl (baseL_pos q).ne')
      convert this using 2; norm_num
    have hcomp := hpow.comp (baseU q) hlog
    simpa [Function.comp_def, baseL, mul_assoc] using coordDeriv_comp_baseU hcomp m
  have hL_pow : (baseL q) ^ (-(5 : ℝ) / 2) = (baseL q) ^ (-(3 : ℝ) / 2) * (baseL q)⁻¹ := by
    have hLpos := baseL_pos q
    rw [← Real.rpow_neg_one (baseL q), ← Real.rpow_add hLpos]
    congr 1; norm_num
  have hwc_eq : (wCent q) ^ 2 = (1 / 4 : ℝ) * ((baseU q)⁻¹ * (baseL q) ^ (-(3 : ℝ) / 2)) :=
    congrFun heq q
  rw [h_invU, h_powL, hL_pow, hwc_eq]
  have hU_ne := (baseU_pos q).ne'
  have hL_ne := (baseL_pos q).ne'
  field_simp [hU_ne, hL_ne]
  ring
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciDerivs

section Mod_ColbrookRicciDerivs2
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
lemma coordDeriv_baseU_q0 (r : ℝ) (m : Fin 13) :
    coordDeriv baseU (q0 r) m = if m = baseIdx 0 then 2 * r else 0 := by
  rw [coordDeriv_baseU]
  by_cases hm : m = baseIdx 0
  · subst hm
    have hlt : (baseIdx 0).val < 10 := by decide
    simp [hlt, q0_apply_zero]
  · simp [hm, q0_apply_ne r hm]
lemma coordDeriv2_baseU (q : E13) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv baseU y m) q n =
      if m = n ∧ m.val < 10 then 2 else 0 := by
  have heq : (fun y => coordDeriv baseU y m) =
      fun y => if m.val < 10 then 2 * y m else 0 := by
    funext y; exact coordDeriv_baseU y m
  rw [heq]
  by_cases hm : m.val < 10
  · simp only [hm, ↓reduceIte, and_true]
    rw [coordDeriv_const_mul (f := fun y => y m) 2 (coordCLM m).differentiableAt n, coordDeriv_coord]
    split_ifs <;> ring
  · simp only [hm, ↓reduceIte, and_false, coordDeriv_const]
lemma coordDeriv2_comp_baseU_q0 {φ φ' : ℝ → ℝ} {dφ2 : ℝ} {r : ℝ}
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (hφ'_diff : DifferentiableAt ℝ φ' (U r))
    (hφ' : HasDerivAt φ' dφ2 (U r)) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => φ (baseU z)) y m) (q0 r) n =
      if m = baseIdx 0 ∧ n = baseIdx 0 then 4 * r ^ 2 * dφ2 + 2 * φ' (U r)
      else if m = n ∧ m.val < 10 then 2 * φ' (U r)
      else 0 := by
  have h1 : (fun y => coordDeriv (fun z => φ (baseU z)) y m) =
      fun y => φ' (baseU y) * coordDeriv baseU y m := by
    funext y; exact coordDeriv_comp_baseU (hφ (baseU y) (baseU_pos y)) m
  rw [h1]
  have hd_u : DifferentiableAt ℝ baseU (q0 r) := contDiff_baseU.differentiable (by simp) (q0 r)
  have hd_φ'u : DifferentiableAt ℝ (fun y => φ' (baseU y)) (q0 r) := by
    have hdiff : DifferentiableAt ℝ φ' (baseU (q0 r)) := by rw [baseU_q0]; exact hφ'_diff
    exact hdiff.comp (q0 r) hd_u
  have hd_du : DifferentiableAt ℝ (fun y => coordDeriv baseU y m) (q0 r) :=
    (contDiff_coordDeriv contDiff_baseU m).differentiable (by simp) (q0 r)
  rw [coordDeriv_mul hd_φ'u hd_du n]
  have hdu_n : coordDeriv (fun y => φ' (baseU y)) (q0 r) n = dφ2 * coordDeriv baseU (q0 r) n := by
    apply coordDeriv_comp_baseU
    rw [baseU_q0]; exact hφ'
  rw [hdu_n, baseU_q0, coordDeriv_baseU_q0, coordDeriv_baseU_q0, coordDeriv2_baseU]
  by_cases h0m : m = baseIdx 0 <;> by_cases h0n : n = baseIdx 0
  · subst h0m; subst h0n
    have hlt : (baseIdx 0).val < 10 := by decide
    simp [hlt]; ring
  · subst h0m; simp [h0n, Ne.symm h0n]
  · subst h0n; simp [h0m]
  · simp [h0m, h0n] <;> ring
lemma coordDeriv_wAxis (q : E13) (m : Fin 13) :
    coordDeriv wAxis q m =
      (-(1 + 2 * Real.sqrt (baseU q)) /
        (2 * (baseU q) * Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)) ^ 2)) *
      coordDeriv baseU q m := by
  have hU := baseU_pos q
  have hsq : 0 < Real.sqrt (baseU q) := Real.sqrt_pos.mpr hU
  have hsq2 : Real.sqrt (baseU q) ^ 2 = baseU q := Real.sq_sqrt hU.le
  have h1sq : 0 < 1 + Real.sqrt (baseU q) := by linarith
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt t * (1 + Real.sqrt t))
      ((1 / (2 * Real.sqrt (baseU q))) * (1 + Real.sqrt (baseU q)) +
        Real.sqrt (baseU q) * (1 / (2 * Real.sqrt (baseU q)))) (baseU q) := by
    have hs := Real.hasDerivAt_sqrt hU.ne'
    have h1s : HasDerivAt (fun t : ℝ => 1 + Real.sqrt t) (1 / (2 * Real.sqrt (baseU q))) (baseU q) := by
      simpa [Pi.add_def] using (hasDerivAt_const (baseU q) (1 : ℝ)).add hs
    exact hs.mul h1s
  have hne : Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)) ≠ 0 := by positivity
  have hφ : HasDerivAt (fun t : ℝ => 1 / (Real.sqrt t * (1 + Real.sqrt t)))
      (-(1 + 2 * Real.sqrt (baseU q)) /
        (2 * (baseU q) * Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)) ^ 2)) (baseU q) := by
    have hinv := (hasDerivAt_const (baseU q) (1 : ℝ)).div hden hne
    have hsq_ne := hsq.ne'
    have hU_ne := hU.ne'
    have h1sq_ne := h1sq.ne'
    have hval : (0 * (Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q))) -
        1 * (1 / (2 * Real.sqrt (baseU q)) * (1 + Real.sqrt (baseU q)) +
          Real.sqrt (baseU q) * (1 / (2 * Real.sqrt (baseU q))))) /
        (Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q))) ^ 2 =
        -(1 + 2 * Real.sqrt (baseU q)) /
          (2 * (baseU q) * Real.sqrt (baseU q) * (1 + Real.sqrt (baseU q)) ^ 2) := by
      field_simp [hU_ne, hsq_ne, h1sq_ne]
      nlinarith [hsq2]
    rwa [hval] at hinv
  exact coordDeriv_comp_baseU hφ m
lemma coordDeriv_wAxis_q0 (r : ℝ) (m : Fin 13) :
    coordDeriv wAxis (q0 r) m =
      if m = baseIdx 0 then
        -r * (1 + 2 * Real.sqrt (U r)) /
          (U r * Real.sqrt (U r) * (1 + Real.sqrt (U r)) ^ 2)
      else 0 := by
  rw [coordDeriv_wAxis, baseU_q0, coordDeriv_baseU_q0]
  by_cases hm : m = baseIdx 0
  · subst hm; simp only [↓reduceIte]
    have hU := U_pos r
    have hsq : Real.sqrt (U r) > 0 := Real.sqrt_pos.mpr hU
    have h1sq : 1 + Real.sqrt (U r) > 0 := by linarith
    field_simp [hU.ne', hsq.ne', h1sq.ne']
  · simp [hm]
lemma coordDeriv_wSph_q0 (r : ℝ) (m : Fin 13) :
    coordDeriv wSph (q0 r) m =
      if m = baseIdx 0 then -r * (U r) ^ (-(3 : ℝ) / 2) else 0 := by
  rw [coordDeriv_wSph, baseU_q0, coordDeriv_baseU_q0]
  split_ifs <;> ring
lemma coordDeriv2_wSph_q0 (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv wSph y m) (q0 r) n =
      if m = baseIdx 0 ∧ n = baseIdx 0 then
        (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2)
      else if m = n ∧ m.val < 10 then
        -(U r) ^ (-(3 : ℝ) / 2)
      else 0 := by
  have hφ : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => s ^ (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * t ^ (-(3 : ℝ) / 2)) t := fun t ht => by
    have := Real.hasDerivAt_rpow_const (x := t) (p := -(1 : ℝ) / 2) (Or.inl ht.ne')
    convert this using 2; norm_num
  have hφ' : HasDerivAt (fun s : ℝ => (-(1 : ℝ) / 2) * s ^ (-(3 : ℝ) / 2))
      ((3 : ℝ) / 4 * (U r) ^ (-(5 : ℝ) / 2)) (U r) := by
    have h1 := (Real.hasDerivAt_rpow_const (x := U r) (p := -(3 : ℝ) / 2) (Or.inl (U_pos r).ne')).const_mul (-(1 : ℝ) / 2)
    have hpow : (U r) ^ (-(3 : ℝ) / 2 - 1) = (U r) ^ (-(5 : ℝ) / 2) := by
      congr 1; norm_num
    rw [hpow] at h1
    have heq : (-(1 : ℝ) / 2) * (-(3 : ℝ) / 2 * (U r) ^ (-(5 : ℝ) / 2)) =
        (3 : ℝ) / 4 * (U r) ^ (-(5 : ℝ) / 2) := by ring
    rwa [heq] at h1
  have h := coordDeriv2_comp_baseU_q0 hφ hφ'.differentiableAt hφ' m n
  change coordDeriv (fun y => coordDeriv wSph y m) (q0 r) n = _ at h
  rw [h]
  have hpow_rel : (U r) ^ (-(3 : ℝ) / 2) = U r * (U r) ^ (-(5 : ℝ) / 2) := by
    have hU := U_pos r
    rw [← Real.rpow_one_add' hU.le (by norm_num : (1 : ℝ) + -(5 : ℝ) / 2 ≠ 0)]
    norm_num
  split_ifs
  · rw [hpow_rel]; unfold U; ring
  · ring
  · rfl
lemma coordDeriv_wHoriz_sq_q0 (r : ℝ) (m : Fin 13) :
    coordDeriv (fun y => (wHoriz y) ^ 2) (q0 r) m =
      if m = baseIdx 0 then
        -2 * r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv_wHoriz_sq, baseU_q0, baseL_q0, coordDeriv_baseU_q0, wHoriz_sq_q0]
  have hL_pow : (L r) ^ (-(5 : ℝ) / 4) = (L r) ^ (-(1 : ℝ) / 4) * (L r)⁻¹ := by
    have hL := L_pos r
    rw [← Real.rpow_neg_one (L r), ← Real.rpow_add hL]; congr 1; norm_num
  split_ifs
  · rw [hL_pow]; unfold q
    have hL := (L_pos r).ne'
    have hU := (U_pos r).ne'
    field_simp [hL, hU]
  · ring
lemma coordDeriv2_wHoriz_sq_q0 (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => (wHoriz z) ^ 2) y m) (q0 r) n =
      if m = baseIdx 0 ∧ n = baseIdx 0 then
        (2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2) *
          (2 * r ^ 2 * (U r)⁻¹ * (1 + q r + (L r)⁻¹) - 1)
      else if m = n ∧ m.val < 10 then
        -2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
      else 0 := by
  let φ : ℝ → ℝ := fun t => (100 + Real.log t) ^ (-(1 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => (-(1 : ℝ) / 4) * (100 + Real.log t) ^ (-(5 : ℝ) / 4) * t⁻¹
  have heq : (fun z => (wHoriz z) ^ 2) = fun z => φ (baseU z) := by
    funext z; unfold wHoriz baseL φ
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by
      have := baseL_pos z; unfold baseL at this; exact this.le)]; norm_num
  rw [heq]
  have hlog_pos : ∀ t : ℝ, 1 ≤ t → 0 < 100 + Real.log t := fun t ht => by
    linarith [Real.log_nonneg ht]
  have hφ_deriv : ∀ t : ℝ, 1 ≤ t → HasDerivAt φ (φ' t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hlog : HasDerivAt (fun s : ℝ => 100 + Real.log s) t⁻¹ t := by
      simpa [Pi.add_def] using (hasDerivAt_const t (100 : ℝ)).add (Real.hasDerivAt_log ht0.ne')
    have hpow : HasDerivAt (fun s : ℝ => s ^ (-(1 : ℝ) / 4))
        ((-(1 : ℝ) / 4) * (100 + Real.log t) ^ (-(5 : ℝ) / 4)) (100 + Real.log t) := by
      have := Real.hasDerivAt_rpow_const (x := 100 + Real.log t) (p := -(1 : ℝ) / 4)
        (Or.inl (hlog_pos t ht).ne')
      convert this using 2; norm_num
    exact hpow.comp t hlog
  have h1 : (fun y => coordDeriv (fun z => φ (baseU z)) y m) =
      fun y => φ' (baseU y) * coordDeriv baseU y m := by
    funext y; exact coordDeriv_comp_baseU (hφ_deriv (baseU y) (baseU_ge_one y)) m
  rw [h1]
  have hU_pos := U_pos r
  have hL_pos := L_pos r
  have hlog_Ur : HasDerivAt (fun s : ℝ => 100 + Real.log s) (U r)⁻¹ (U r) := by
    simpa [Pi.add_def] using (hasDerivAt_const (U r) (100 : ℝ)).add (Real.hasDerivAt_log hU_pos.ne')
  have hφ'_deriv : HasDerivAt φ'
      ((1 / 4 : ℝ) * (U r)⁻¹ ^ 2 * (L r) ^ (-(5 : ℝ) / 4) * (1 + 5 / (4 * L r))) (U r) := by
    have hpow2 : HasDerivAt (fun s : ℝ => s ^ (-(5 : ℝ) / 4))
        ((-(5 : ℝ) / 4) * (L r) ^ (-(9 : ℝ) / 4)) (L r) := by
      have := Real.hasDerivAt_rpow_const (x := L r) (p := -(5 : ℝ) / 4) (Or.inl hL_pos.ne')
      convert this using 2; norm_num
    have hcomp2 : HasDerivAt (fun s : ℝ => (-(1 : ℝ) / 4) * (100 + Real.log s) ^ (-(5 : ℝ) / 4))
        ((-(1 : ℝ) / 4) * ((-(5 : ℝ) / 4) * (L r) ^ (-(9 : ℝ) / 4) * (U r)⁻¹)) (U r) :=
      (hpow2.comp (U r) hlog_Ur).const_mul (-(1 : ℝ) / 4)
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-((U r) ^ 2)⁻¹) (U r) :=
      hasDerivAt_inv hU_pos.ne'
    have hprod := hcomp2.mul hinv
    have hL9 : (L r) ^ (-(9 : ℝ) / 4) = (L r) ^ (-(5 : ℝ) / 4) * (L r)⁻¹ := by
      rw [← Real.rpow_neg_one (L r), ← Real.rpow_add hL_pos]; congr 1; norm_num
    have hval : (-(1 : ℝ) / 4) * ((-(5 : ℝ) / 4) * (L r) ^ (-(9 : ℝ) / 4) * (U r)⁻¹) * (U r)⁻¹ +
        (-(1 : ℝ) / 4) * (100 + Real.log (U r)) ^ (-(5 : ℝ) / 4) * -((U r) ^ 2)⁻¹ =
        (1 / 4 : ℝ) * (U r)⁻¹ ^ 2 * (L r) ^ (-(5 : ℝ) / 4) * (1 + 5 / (4 * L r)) := by
      rw [hL9, show 100 + Real.log (U r) = L r from rfl]
      field_simp [hL_pos.ne', hU_pos.ne']; ring
    rwa [hval] at hprod
  have hd_u : DifferentiableAt ℝ baseU (q0 r) := contDiff_baseU.differentiable (by simp) (q0 r)
  have hd_φ'u : DifferentiableAt ℝ (fun y => φ' (baseU y)) (q0 r) := by
    have : DifferentiableAt ℝ φ' (baseU (q0 r)) := by rw [baseU_q0]; exact hφ'_deriv.differentiableAt
    exact this.comp (q0 r) hd_u
  have hd_du : DifferentiableAt ℝ (fun y => coordDeriv baseU y m) (q0 r) :=
    (contDiff_coordDeriv contDiff_baseU m).differentiable (by simp) (q0 r)
  rw [coordDeriv_mul hd_φ'u hd_du n]
  have hdu_n : coordDeriv (fun y => φ' (baseU y)) (q0 r) n =
      ((1 / 4 : ℝ) * (U r)⁻¹ ^ 2 * (L r) ^ (-(5 : ℝ) / 4) * (1 + 5 / (4 * L r))) *
        coordDeriv baseU (q0 r) n := by
    apply coordDeriv_comp_baseU; rw [baseU_q0]; exact hφ'_deriv
  rw [hdu_n, baseU_q0, coordDeriv_baseU_q0, coordDeriv_baseU_q0, coordDeriv2_baseU]
  have hφ'_val : φ' (U r) = -(U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 := by
    dsimp [φ']; rw [show 100 + Real.log (U r) = L r from rfl, wHoriz_sq_q0]
    have hL5 : (L r) ^ (-(5 : ℝ) / 4) = (L r) ^ (-(1 : ℝ) / 4) * (L r)⁻¹ := by
      rw [← Real.rpow_neg_one (L r), ← Real.rpow_add hL_pos]; congr 1; norm_num
    rw [hL5]; unfold q; field_simp [hL_pos.ne', hU_pos.ne']
  have hL5 : (L r) ^ (-(5 : ℝ) / 4) = (wHoriz (q0 r)) ^ 2 * (L r)⁻¹ := by
    rw [wHoriz_sq_q0, ← Real.rpow_neg_one (L r), ← Real.rpow_add hL_pos]; congr 1; norm_num
  rw [hφ'_val, hL5]
  by_cases h0m : m = baseIdx 0 <;> by_cases h0n : n = baseIdx 0
  · subst h0m; subst h0n
    have hlt : (baseIdx 0).val < 10 := by decide
    simp only [hlt, and_self, ↓reduceIte]
    unfold q
    field_simp [hL_pos.ne', hU_pos.ne']; ring
  · subst h0m; simp [h0n, Ne.symm h0n]
  · subst h0n; simp [h0m]
  · simp [h0m, h0n] <;> ring
lemma coordDeriv_wCent_sq_q0 (r : ℝ) (m : Fin 13) :
    coordDeriv (fun y => (wCent y) ^ 2) (q0 r) m =
      if m = baseIdx 0 then
        -2 * r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv_wCent_sq, baseU_q0, baseL_q0, coordDeriv_baseU_q0]
  split_ifs
  · unfold h; ring
  · ring
lemma coordDeriv2_wCent_sq_q0 (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => (wCent z) ^ 2) y m) (q0 r) n =
      if m = baseIdx 0 ∧ n = baseIdx 0 then
        (2 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2) *
          (2 * r ^ 2 * (U r)⁻¹ * (1 + h r + dh r / (2 * h r)) - 1)
      else if m = n ∧ m.val < 10 then
        -2 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
      else 0 := by
  have h1 : (fun y => coordDeriv (fun z => (wCent z) ^ 2) y m) =
      fun y => ((wCent y) ^ 2 * (-(1 : ℝ) - 3 / (2 * baseL y)) * (baseU y)⁻¹) * coordDeriv baseU y m := by
    funext y; exact coordDeriv_wCent_sq y m
  rw [h1]
  have hd_wc2 : DifferentiableAt ℝ (fun y => (wCent y) ^ 2) (q0 r) :=
    (contDiff_wCent.pow 2).differentiable (by simp) (q0 r)
  have hd_fac : DifferentiableAt ℝ (fun y => -(1 : ℝ) - 3 / (2 * baseL y)) (q0 r) := by
    have hL : DifferentiableAt ℝ baseL (q0 r) := contDiff_baseL.differentiable (by simp) (q0 r)
    have hden : DifferentiableAt ℝ (fun y => 2 * baseL y) (q0 r) := hL.const_mul (2 : ℝ)
    have hden_ne : 2 * baseL (q0 r) ≠ 0 := by positivity [baseL_pos (q0 r)]
    have hdiv : DifferentiableAt ℝ (fun y => (3 : ℝ) / (2 * baseL y)) (q0 r) := by
      simpa [div_eq_mul_inv] using (hden.inv hden_ne).const_mul (3 : ℝ)
    exact (differentiableAt_const (c := -(1 : ℝ))).sub hdiv
  have hd_invU : DifferentiableAt ℝ (fun y => (baseU y)⁻¹) (q0 r) :=
    (contDiff_baseU.differentiable (by simp) (q0 r)).inv (baseU_pos (q0 r)).ne'
  have hd_coeff : DifferentiableAt ℝ
      (fun y => (wCent y) ^ 2 * (-(1 : ℝ) - 3 / (2 * baseL y)) * (baseU y)⁻¹) (q0 r) :=
    (hd_wc2.mul hd_fac).mul hd_invU
  have hd_du : DifferentiableAt ℝ (fun y => coordDeriv baseU y m) (q0 r) :=
    (contDiff_coordDeriv contDiff_baseU m).differentiable (by simp) (q0 r)
  rw [coordDeriv_mul hd_coeff hd_du n]
  rw [coordDeriv_mul (f := fun y => (wCent y) ^ 2 * (-(1 : ℝ) - 3 / (2 * baseL y)))
    (g := fun y => (baseU y)⁻¹) (hd_wc2.mul hd_fac) hd_invU n,
    coordDeriv_mul (f := fun y => (wCent y) ^ 2)
      (g := fun y => -(1 : ℝ) - 3 / (2 * baseL y)) hd_wc2 hd_fac n]
  have h_dfac : coordDeriv (fun y => -(1 : ℝ) - 3 / (2 * baseL y)) (q0 r) n =
      if n = baseIdx 0 then 2 * r * (U r)⁻¹ * (dh r / 2) else 0 := by
    have hL_d : HasDerivAt (fun t : ℝ => -(1 : ℝ) - 3 / (2 * (100 + Real.log t)))
        (3 / (2 * (L r) ^ 2) * (U r)⁻¹) (U r) := by
      have hlog : HasDerivAt (fun t : ℝ => 100 + Real.log t) (U r)⁻¹ (U r) := by
        simpa [Pi.add_def] using (hasDerivAt_const (U r) (100 : ℝ)).add (Real.hasDerivAt_log (U_pos r).ne')
      have hdiv := (hasDerivAt_const (U r) (3 : ℝ)).div (hlog.const_mul 2) (by positivity [L_pos r])
      have hsub := (hasDerivAt_const (U r) (-(1 : ℝ))).sub hdiv
      have hval : 0 - (0 * (2 * (100 + Real.log (U r))) - 3 * (2 * (U r)⁻¹)) /
          (2 * (100 + Real.log (U r))) ^ 2 = 3 / (2 * (L r) ^ 2) * (U r)⁻¹ := by
        change 0 - (0 * (2 * L r) - 3 * (2 * (U r)⁻¹)) / (2 * L r) ^ 2 = _
        field_simp [(L_pos r).ne', (U_pos r).ne']; ring
      rwa [hval] at hsub
    have hc : coordDeriv (fun y => -(1 : ℝ) - 3 / (2 * baseL y)) (q0 r) n =
        3 / (2 * (L r) ^ 2) * (U r)⁻¹ * coordDeriv baseU (q0 r) n :=
      coordDeriv_comp_baseU (φ := fun t => -(1 : ℝ) - 3 / (2 * (100 + Real.log t)))
        (by rw [baseU_q0]; exact hL_d) n
    rw [hc, coordDeriv_baseU_q0]
    split_ifs
    · unfold dh h; field_simp [(L_pos r).ne', (U_pos r).ne']; ring
    · ring
  have h_dinvU : coordDeriv (fun y => (baseU y)⁻¹) (q0 r) n =
      if n = baseIdx 0 then -2 * r * (U r)⁻¹ ^ 2 else 0 := by
    have hc : coordDeriv (fun y => (baseU y)⁻¹) (q0 r) n =
        -((U r) ^ 2)⁻¹ * coordDeriv baseU (q0 r) n := by
      apply coordDeriv_comp_baseU; rw [baseU_q0]; exact hasDerivAt_inv (U_pos r).ne'
    rw [hc, coordDeriv_baseU_q0]
    split_ifs
    · field_simp [(U_pos r).ne']
    · ring
  rw [coordDeriv_wCent_sq_q0, h_dfac, h_dinvU, baseU_q0, baseL_q0,
    coordDeriv_baseU_q0, coordDeriv2_baseU]
  have hfac_val : -(1 : ℝ) - 3 / (2 * L r) = -h r := by unfold h; ring
  rw [hfac_val]
  by_cases h0m : m = baseIdx 0 <;> by_cases h0n : n = baseIdx 0
  · subst h0m; subst h0n
    have hlt : (baseIdx 0).val < 10 := by decide
    simp only [hlt, and_self, ↓reduceIte]
    have h_ne := (h_pos r).ne'
    have hU_ne := (U_pos r).ne'
    field_simp [h_ne, hU_ne]; ring
  · subst h0m; simp [h0n, Ne.symm h0n]
  · subst h0n; simp [h0m]
  · simp [h0m, h0n]; split_ifs <;> ring
lemma metricMat_entry_unfold (i j : Fin 13) :
    (fun q => metricMat q i j) =
      fun q =>
        (if i.val < 10 ∧ j.val < 10 then
          (if i = j then wSph q else 0) + wAxis q * q i * q j
        else 0) +
        (if i = idxX ∧ j = idxX then (wHoriz q) ^ 2 else 0) +
        (if i = idxY ∧ j = idxY then (wHoriz q) ^ 2 + (wCent q) ^ 2 * (q idxX) ^ 2 else 0) +
        (if i = idxZ ∧ j = idxZ then (wCent q) ^ 2 else 0) +
        (if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent q) ^ 2 * q idxX else 0) :=
  rfl
private lemma coordDeriv_axisTerm_q0 (r : ℝ) {i j : Fin 13} (m : Fin 13) :
    coordDeriv (fun y => wAxis y * y i * y j) (q0 r) m =
      if i = baseIdx 0 ∧ j = baseIdx 0 then
        if m = baseIdx 0 then r * (U r) ^ (-(3 : ℝ) / 2) else 0
      else if i = baseIdx 0 ∧ j = m then r * wAxis (q0 r)
      else if j = baseIdx 0 ∧ i = m then r * wAxis (q0 r)
      else 0 := by
  have hd_wa := contDiff_wAxis.differentiable (by simp) (q0 r)
  have hd_i := (coordCLM i).differentiableAt (x := q0 r)
  have hd_j := (coordCLM j).differentiableAt (x := q0 r)
  rw [coordDeriv_mul (f := fun y => wAxis y * y i) (g := fun y => y j) (hd_wa.mul hd_i) hd_j m,
    coordDeriv_mul (f := wAxis) (g := fun y => y i) hd_wa hd_i m,
    coordDeriv_wAxis_q0, coordDeriv_coord, coordDeriv_coord]
  by_cases hi : i = baseIdx 0 <;> by_cases hj : j = baseIdx 0
  · subst hi; subst hj
    simp only [and_self, ↓reduceIte, q0_apply_zero]
    by_cases hm : m = baseIdx 0
    · subst hm; simp only [↓reduceIte]
      have hU := U_pos r
      have hsq : Real.sqrt (U r) > 0 := Real.sqrt_pos.mpr hU
      have hsq2 : Real.sqrt (U r) ^ 2 = U r := Real.sq_sqrt hU.le
      have h1sq : 1 + Real.sqrt (U r) > 0 := by linarith
      have hrpow : (U r) ^ (-(3 : ℝ) / 2) = (U r * Real.sqrt (U r))⁻¹ := by
        rw [show (-(3 : ℝ) / 2) = -(1 + (1 : ℝ) / 2) by ring, Real.rpow_neg hU.le,
          Real.rpow_add hU, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [wAxis_q0, hrpow]
      have hr2 : r ^ 2 = U r - 1 := by unfold U; ring
      field_simp [hU.ne', hsq.ne', h1sq.ne']
      rw [hr2, ← hsq2, Real.sqrt_sq hsq.le]
      ring
    · simp [hm, Ne.symm hm]
  · subst hi
    simp only [hj, and_false, false_and, ↓reduceIte, q0_apply_zero, q0_apply_ne r hj]
    by_cases hjm : j = m <;> by_cases h0m : m = baseIdx 0 <;> simp [hjm, h0m] <;> ring
  · subst hj
    simp only [hi, and_false, false_and, ↓reduceIte, q0_apply_zero, q0_apply_ne r hi]
    by_cases him : i = m <;> by_cases h0m : m = baseIdx 0 <;> simp [him, h0m] <;> ring
  · simp [hi, hj, q0_apply_ne r hi, q0_apply_ne r hj]
lemma coordDeriv_metricMat_q0 (r : ℝ) (i j m : Fin 13) :
    coordDeriv (fun y => metricMat y i j) (q0 r) m =
      if i = j then
        if i = baseIdx 0 then 0
        else if i.val < 10 then
          if m = baseIdx 0 then -r * (U r) ^ (-(3 : ℝ) / 2) else 0
        else if i = idxX ∨ i = idxY then
          if m = baseIdx 0 then -2 * r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 else 0
        else
          if m = baseIdx 0 then -2 * r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 else 0
      else if (i = baseIdx 0 ∧ j.val < 10 ∧ j = m) ∨ (j = baseIdx 0 ∧ i.val < 10 ∧ i = m) then
        r * wAxis (q0 r)
      else if ((i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)) ∧ m = idxX then
        -(wCent (q0 r)) ^ 2
      else 0 := by
  let f1 : E13 → ℝ := fun y =>
    if i.val < 10 ∧ j.val < 10 then (if i = j then wSph y else 0) + wAxis y * y i * y j else 0
  let f2 : E13 → ℝ := fun y => if i = idxX ∧ j = idxX then (wHoriz y) ^ 2 else 0
  let f3 : E13 → ℝ := fun y => if i = idxY ∧ j = idxY then (wHoriz y) ^ 2 + (wCent y) ^ 2 * (y idxX) ^ 2 else 0
  let f4 : E13 → ℝ := fun y => if i = idxZ ∧ j = idxZ then (wCent y) ^ 2 else 0
  let f5 : E13 → ℝ := fun y => if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent y) ^ 2 * y idxX else 0
  have h1 : DifferentiableAt ℝ f1 (q0 r) := by
    dsimp [f1]
    by_cases h : i.val < 10 ∧ j.val < 10
    · simp only [h, and_self, ↓reduceIte]
      have ha : DifferentiableAt ℝ (fun y => if i = j then wSph y else 0) (q0 r) := by
        split_ifs <;> [exact contDiff_wSph.differentiable (by simp) _; exact differentiableAt_const 0]
      exact ha.add (((contDiff_wAxis.differentiable (by simp) _).mul (coordCLM i).differentiableAt).mul
        (coordCLM j).differentiableAt)
    · simp only [h, ↓reduceIte]; exact differentiableAt_const 0
  have h2 : DifferentiableAt ℝ f2 (q0 r) := by
    dsimp [f2]; split_ifs <;> [exact (contDiff_wHoriz.pow 2).differentiable (by simp) _; exact differentiableAt_const 0]
  have h3 : DifferentiableAt ℝ f3 (q0 r) := by
    dsimp [f3]; split_ifs <;> [exact ((contDiff_wHoriz.pow 2).add ((contDiff_wCent.pow 2).mul ((coordCLM idxX).contDiff.pow 2))).differentiable (by simp) _; exact differentiableAt_const 0]
  have h4 : DifferentiableAt ℝ f4 (q0 r) := by
    dsimp [f4]; split_ifs <;> [exact (contDiff_wCent.pow 2).differentiable (by simp) _; exact differentiableAt_const 0]
  have h5 : DifferentiableAt ℝ f5 (q0 r) := by
    dsimp [f5]; split_ifs <;> [exact ((contDiff_wCent.pow 2).neg.mul (coordCLM idxX).contDiff).differentiable (by simp) _; exact differentiableAt_const 0]
  have hsplit : coordDeriv (fun y => metricMat y i j) (q0 r) m =
      coordDeriv f1 (q0 r) m + coordDeriv f2 (q0 r) m + coordDeriv f3 (q0 r) m +
      coordDeriv f4 (q0 r) m + coordDeriv f5 (q0 r) m := by
    change coordDeriv (fun y => (((f1 y + f2 y) + f3 y) + f4 y) + f5 y) (q0 r) m = _
    rw [coordDeriv_add (f := fun y => ((f1 y + f2 y) + f3 y) + f4 y) (g := f5)
      (((h1.add h2).add h3).add h4) h5 m,
      coordDeriv_add (f := fun y => (f1 y + f2 y) + f3 y) (g := f4) ((h1.add h2).add h3) h4 m,
      coordDeriv_add (f := fun y => f1 y + f2 y) (g := f3) (h1.add h2) h3 m,
      coordDeriv_add (f := f1) (g := f2) h1 h2 m]
  rw [hsplit]
  dsimp [f1, f2, f3, f4, f5]
  have hx0 : q0 r idxX = 0 := q0_apply_ne r (by decide)
  have hd_term5 : coordDeriv (fun y => (wCent y) ^ 2 * (y idxX) ^ 2) (q0 r) m = 0 := by
    have heq : (fun y : E13 => (y idxX) ^ 2) = fun y => y idxX * y idxX := by funext y; ring
    rw [coordDeriv_mul (f := fun y => (wCent y) ^ 2) (g := fun y => (y idxX) ^ 2)
      ((contDiff_wCent.pow 2).differentiable (by simp) _)
      ((coordCLM idxX).differentiableAt.pow 2) m, heq,
      coordDeriv_mul (f := fun y => y idxX) (g := fun y => y idxX)
        (coordCLM idxX).differentiableAt (coordCLM idxX).differentiableAt m, hx0]
    simp
  have hd_term6 : coordDeriv (fun y => -(wCent y) ^ 2 * y idxX) (q0 r) m =
      if m = idxX then -(wCent (q0 r)) ^ 2 else 0 := by
    rw [coordDeriv_mul (f := fun y => -(wCent y) ^ 2) (g := fun y => y idxX)
      ((contDiff_wCent.pow 2).neg.differentiable (by simp) _)
      (coordCLM idxX).differentiableAt m, coordDeriv_coord, hx0]
    by_cases hm : m = idxX <;> simp [hm, eq_comm]
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = baseIdx 0
    · subst h0
      have hlt : (baseIdx 0).val < 10 := by decide
      simp only [hlt, and_self, ↓reduceIte, show baseIdx 0 ≠ idxX by decide,
        show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide,
        and_false, or_self, coordDeriv_const, add_zero]
      rw [coordDeriv_add (f := wSph) (g := fun y => wAxis y * y (baseIdx 0) * y (baseIdx 0))
        (contDiff_wSph.differentiable (by simp) _)
        (((contDiff_wAxis.differentiable (by simp) _).mul (coordCLM _).differentiableAt).mul
          (coordCLM _).differentiableAt) m,
        coordDeriv_wSph_q0, coordDeriv_axisTerm_q0]
      by_cases hm : m = baseIdx 0 <;> simp [hm]
    · by_cases hi : i.val < 10
      · have hneX : i ≠ idxX := fun h => by rw [h] at hi; simp [idxX] at hi
        have hneY : i ≠ idxY := fun h => by rw [h] at hi; simp [idxY] at hi
        have hneZ : i ≠ idxZ := fun h => by rw [h] at hi; simp [idxZ] at hi
        simp only [h0, hi, and_self, ↓reduceIte, hneX, hneY, hneZ, or_self,
          coordDeriv_const, add_zero]
        rw [coordDeriv_add (f := wSph) (g := fun y => wAxis y * y i * y i)
          (contDiff_wSph.differentiable (by simp) _)
          (((contDiff_wAxis.differentiable (by simp) _).mul (coordCLM _).differentiableAt).mul
            (coordCLM _).differentiableAt) m,
          coordDeriv_wSph_q0, coordDeriv_axisTerm_q0]
        simp [h0]
      · by_cases hx : i = idxX
        · subst hx
          simp [h0, show ¬ idxX.val < 10 by decide,
            show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide,
            coordDeriv_wHoriz_sq_q0, coordDeriv_const]
        · by_cases hy : i = idxY
          · subst hy
            simp only [h0, show ¬ idxY.val < 10 by decide,
              show idxY ≠ idxX by decide, show idxY ≠ idxZ by decide,
              and_self, and_false, or_self, ↓reduceIte, coordDeriv_const, zero_add, add_zero, or_true]
            rw [coordDeriv_add (f := fun y => (wHoriz y) ^ 2) (g := fun y => (wCent y) ^ 2 * (y idxX) ^ 2)
              ((contDiff_wHoriz.pow 2).differentiable (by simp) _)
              (((contDiff_wCent.pow 2).differentiable (by simp) _).mul
                ((coordCLM idxX).differentiableAt.pow 2)) m,
              coordDeriv_wHoriz_sq_q0, hd_term5, add_zero]
            simp [coordDeriv_const]
          · have hz : i = idxZ := by
              have h10 : i.val ≠ 10 := fun h => hx (Fin.ext h)
              have h11 : i.val ≠ 11 := fun h => hy (Fin.ext h)
              exact Fin.ext (by have := i.isLt; dsimp [idxZ]; omega)
            subst hz
            simp [h0, show ¬ idxZ.val < 10 by decide,
              show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide,
              coordDeriv_wCent_sq_q0, coordDeriv_const]
  · simp only [hij, ↓reduceIte,
      show ¬ (i = idxX ∧ j = idxX) from fun ⟨a, b⟩ => hij (a.trans b.symm),
      show ¬ (i = idxY ∧ j = idxY) from fun ⟨a, b⟩ => hij (a.trans b.symm),
      show ¬ (i = idxZ ∧ j = idxZ) from fun ⟨a, b⟩ => hij (a.trans b.symm),
      coordDeriv_const, add_zero]
    by_cases h10 : i.val < 10 ∧ j.val < 10
    · rcases h10 with ⟨hi, hj⟩
      have hnotyz : ¬ ((i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp [idxY, idxZ] at hi
      simp only [hi, hj, and_self, ↓reduceIte, hnotyz, zero_add, add_zero, coordDeriv_const,
        coordDeriv_axisTerm_q0]
      by_cases h0i : i = baseIdx 0
      · have h0j : j ≠ baseIdx 0 := fun heq => hij (h0i.trans heq.symm)
        simp [h0i, h0j]
      · by_cases h0j : j = baseIdx 0
        · simp [h0i, h0j]
        · simp [h0i, h0j]
    · simp only [h10, ↓reduceIte, coordDeriv_const, zero_add]
      have hnot_ax : ¬ ((i = baseIdx 0 ∧ j.val < 10 ∧ j = m) ∨ (j = baseIdx 0 ∧ i.val < 10 ∧ i = m)) := by
        rintro (⟨rfl, hj, _⟩ | ⟨rfl, hi, _⟩)
        · exact h10 ⟨by decide, hj⟩
        · exact h10 ⟨hi, by decide⟩
      simp only [hnot_ax, ↓reduceIte]
      by_cases hyz : (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)
      · simp only [hyz, ↓reduceIte, true_and]
        exact hd_term6
      · simp [hyz, coordDeriv_const]
lemma coordDeriv_metricMat_inv_q0 (r : ℝ) (m k l : Fin 13) :
    coordDeriv (fun y => ((metricMat y)⁻¹) k l) (q0 r) m =
      -(diagG r k)⁻¹ * coordDeriv (fun y => metricMat y k l) (q0 r) m * (diagG r l)⁻¹ := by
  rw [coordDeriv_metricMat_inv]
  simp_rw [metricMat_inv_q0]
  simp [ite_mul, mul_ite]
lemma christoffel13_q0 (r : ℝ) (k i j : Fin 13) :
    christoffel13 metricMat (q0 r) k i j =
      (1 / 2 : ℝ) * (diagG r k)⁻¹ *
        (coordDeriv (fun y => metricMat y j k) (q0 r) i +
          coordDeriv (fun y => metricMat y i k) (q0 r) j -
          coordDeriv (fun y => metricMat y i j) (q0 r) k) := by
  unfold christoffel13
  simp_rw [metricMat_inv_q0]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciDerivs2

section Mod_ColbrookRicciPos
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
def wAxisPrime (r : ℝ) : ℝ :=
  -(1 + 2 * Real.sqrt (U r)) / (2 * U r * Real.sqrt (U r) * (1 + Real.sqrt (U r)) ^ 2)
lemma coordDeriv_wAxis_q0' (r : ℝ) (m : Fin 13) :
    coordDeriv wAxis (q0 r) m = if m = baseIdx 0 then 2 * r * wAxisPrime r else 0 := by
  rw [coordDeriv_wAxis_q0, wAxisPrime]
  have hU := U_pos r
  have hsq : Real.sqrt (U r) > 0 := Real.sqrt_pos.mpr hU
  have h1sq : 1 + Real.sqrt (U r) > 0 := by linarith
  split_ifs
  · field_simp [hU.ne', hsq.ne', h1sq.ne']
  · rfl
lemma coordDeriv2_metricMat_00_00 (r : ℝ) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z (baseIdx 0) (baseIdx 0)) y (baseIdx 0))
      (q0 r) (baseIdx 0) = 0 := by
  have hdiff : DifferentiableAt ℝ
      (fun y => coordDeriv (fun z => metricMat z (baseIdx 0) (baseIdx 0)) y (baseIdx 0)) (q0 r) :=
    (contDiff_coordDeriv (contDiff_metricMat_entry (baseIdx 0) (baseIdx 0)) (baseIdx 0)).differentiable
      (by simp) (q0 r)
  rw [coordDeriv_eq_deriv_line hdiff (baseIdx 0)]
  have hline : ∀ t : ℝ, q0 r + t • EuclideanSpace.single (baseIdx 0) (1 : ℝ) = q0 (r + t) := by
    intro t; ext k; simp [q0, add_smul]
  have hfun : (fun t : ℝ => coordDeriv (fun z => metricMat z (baseIdx 0) (baseIdx 0))
      (q0 r + t • EuclideanSpace.single (baseIdx 0) 1) (baseIdx 0)) = fun _ => (0 : ℝ) := by
    funext t
    rw [hline t, coordDeriv_metricMat_q0]
    simp
  rw [hfun]
  exact deriv_const 0 0
lemma coordDeriv2_wAxis_q0_ne (r : ℝ) {m n : Fin 13} (hmn : ¬ (m = baseIdx 0 ∧ n = baseIdx 0)) :
    coordDeriv (fun y => coordDeriv wAxis y m) (q0 r) n =
      if m = n ∧ m.val < 10 then 2 * wAxisPrime r else 0 := by
  let φ' : ℝ → ℝ := fun t =>
    -(1 + 2 * Real.sqrt t) / (2 * t * Real.sqrt t * (1 + Real.sqrt t) ^ 2)
  have h1 : (fun y => coordDeriv wAxis y m) =
      fun y => φ' (baseU y) * coordDeriv baseU y m := by
    funext y; exact coordDeriv_wAxis y m
  rw [h1]
  have hφ'_diff : DifferentiableAt ℝ φ' (U r) := by
    have hU := U_pos r
    have hsq : Real.sqrt (U r) > 0 := Real.sqrt_pos.mpr hU
    have h1sq : 1 + Real.sqrt (U r) > 0 := by linarith
    have hs : DifferentiableAt ℝ Real.sqrt (U r) := (Real.hasDerivAt_sqrt hU.ne').differentiableAt
    have hnum : DifferentiableAt ℝ (fun t => -(1 + 2 * Real.sqrt t)) (U r) :=
      ((differentiableAt_const (1 : ℝ)).add (hs.const_mul 2)).neg
    have hden : DifferentiableAt ℝ (fun t => 2 * t * Real.sqrt t * (1 + Real.sqrt t) ^ 2) (U r) :=
      (((differentiableAt_id.const_mul 2).mul hs).mul
        (((differentiableAt_const (1 : ℝ)).add hs).pow 2))
    exact hnum.div hden (by positivity)
  have hd_u : DifferentiableAt ℝ baseU (q0 r) := contDiff_baseU.differentiable (by simp) (q0 r)
  have hd_φ'u : DifferentiableAt ℝ (fun y => φ' (baseU y)) (q0 r) := by
    have : DifferentiableAt ℝ φ' (baseU (q0 r)) := by rw [baseU_q0]; exact hφ'_diff
    exact this.comp (q0 r) hd_u
  have hd_du : DifferentiableAt ℝ (fun y => coordDeriv baseU y m) (q0 r) :=
    (contDiff_coordDeriv contDiff_baseU m).differentiable (by simp) (q0 r)
  rw [coordDeriv_mul hd_φ'u hd_du n]
  have hdu_n : coordDeriv (fun y => φ' (baseU y)) (q0 r) n =
      deriv φ' (U r) * coordDeriv baseU (q0 r) n := by
    apply coordDeriv_comp_baseU
    rw [baseU_q0]; exact hφ'_diff.hasDerivAt
  rw [hdu_n, baseU_q0, coordDeriv_baseU_q0, coordDeriv_baseU_q0, coordDeriv2_baseU]
  by_cases h0m : m = baseIdx 0
  · subst h0m
    have h0n : n ≠ baseIdx 0 := fun h => hmn ⟨rfl, h⟩
    simp [h0n, Ne.symm h0n]
  · by_cases h0n : n = baseIdx 0
    · subst h0n; simp [h0m]
    · simp only [h0m, h0n, ↓reduceIte, mul_zero, zero_add]
      split_ifs
      · change wAxisPrime r * 2 = 2 * wAxisPrime r; ring
      · ring
lemma coordDeriv_axisTerm_all (y : E13) (i j m : Fin 13) :
    coordDeriv (fun z => wAxis z * z i * z j) y m =
      coordDeriv wAxis y m * y i * y j +
      wAxis y * ((if i = m then (1 : ℝ) else 0) * y j + y i * (if j = m then (1 : ℝ) else 0)) := by
  have hd_wa := contDiff_wAxis.differentiable (by simp) y
  have hd_i := (coordCLM i).differentiableAt (x := y)
  have hd_j := (coordCLM j).differentiableAt (x := y)
  rw [coordDeriv_mul (f := fun z => wAxis z * z i) (g := fun z => z j) (hd_wa.mul hd_i) hd_j m,
    coordDeriv_mul (f := wAxis) (g := fun z => z i) hd_wa hd_i m,
    coordDeriv_coord, coordDeriv_coord]
  ring
lemma coordDeriv2_axisTerm_q0 (r : ℝ) {i j m n : Fin 13}
    (hne : ¬ (i = baseIdx 0 ∧ j = baseIdx 0 ∧ m = baseIdx 0 ∧ n = baseIdx 0)) :
    coordDeriv (fun y => coordDeriv (fun z => wAxis z * z i * z j) y m) (q0 r) n =
      if i = baseIdx 0 ∧ j = baseIdx 0 then
        if m = n ∧ m.val < 10 then 2 * r ^ 2 * wAxisPrime r else 0
      else if (i = baseIdx 0 ∧ j = m ∧ n = baseIdx 0) ∨
              (i = baseIdx 0 ∧ j = n ∧ m = baseIdx 0) ∨
              (j = baseIdx 0 ∧ i = m ∧ n = baseIdx 0) ∨
              (j = baseIdx 0 ∧ i = n ∧ m = baseIdx 0) then
        2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)
      else if (i = m ∧ j = n) ∨ (i = n ∧ j = m) then
        if m = n then 2 * wAxis (q0 r) else wAxis (q0 r)
      else 0 := by
  have heq : (fun y => coordDeriv (fun z => wAxis z * z i * z j) y m) =
      fun y =>
        coordDeriv wAxis y m * y i * y j +
        wAxis y * ((if i = m then (1 : ℝ) else 0) * y j + y i * (if j = m then (1 : ℝ) else 0)) := by
    funext y; exact coordDeriv_axisTerm_all y i j m
  rw [heq]
  have hd_dwa := (contDiff_coordDeriv contDiff_wAxis m).differentiable (by simp) (q0 r)
  have hd_wa := contDiff_wAxis.differentiable (by simp) (q0 r)
  have hd_i := (coordCLM i).differentiableAt (x := q0 r)
  have hd_j := (coordCLM j).differentiableAt (x := q0 r)
  have hd_lin : DifferentiableAt ℝ
      (fun y => (if i = m then (1 : ℝ) else 0) * y j + y i * (if j = m then (1 : ℝ) else 0)) (q0 r) :=
    (hd_j.const_mul _).add (hd_i.mul_const _)
  rw [coordDeriv_add (f := fun y => coordDeriv wAxis y m * y i * y j)
      (g := fun y => wAxis y * ((if i = m then (1 : ℝ) else 0) * y j + y i * (if j = m then (1 : ℝ) else 0)))
      ((hd_dwa.mul hd_i).mul hd_j) (hd_wa.mul hd_lin) n,
    coordDeriv_mul (f := fun y => coordDeriv wAxis y m * y i) (g := fun y => y j)
      (hd_dwa.mul hd_i) hd_j n,
    coordDeriv_mul (f := fun y => coordDeriv wAxis y m) (g := fun y => y i) hd_dwa hd_i n,
    coordDeriv_mul (f := wAxis)
      (g := fun y => (if i = m then (1 : ℝ) else 0) * y j + y i * (if j = m then (1 : ℝ) else 0))
      hd_wa hd_lin n,
    coordDeriv_add (f := fun y => (if i = m then (1 : ℝ) else 0) * y j)
      (g := fun y => y i * (if j = m then (1 : ℝ) else 0))
      (hd_j.const_mul _) (hd_i.mul_const _) n,
    coordDeriv_const_mul (f := fun y => y j) _ hd_j n,
    coordDeriv_mul (f := fun y => y i) (g := fun _ => if j = m then (1 : ℝ) else 0)
      hd_i (differentiableAt_const _) n,
    coordDeriv_const, mul_zero, add_zero,
    coordDeriv_coord, coordDeriv_coord]
  by_cases hi : i = baseIdx 0 <;> by_cases hj : j = baseIdx 0
  · subst hi; subst hj
    have hmn : ¬ (m = baseIdx 0 ∧ n = baseIdx 0) := fun ⟨hm, hn⟩ => hne ⟨rfl, rfl, hm, hn⟩
    simp only [coordDeriv2_wAxis_q0_ne r hmn, coordDeriv_wAxis_q0', and_self, ↓reduceIte, q0_apply_zero]
    by_cases hm : m = baseIdx 0 <;> by_cases hn : n = baseIdx 0
    · exact absurd ⟨hm, hn⟩ hmn
    · subst hm; simp [hn, Ne.symm hn]
    · subst hn; simp [hm, Ne.symm hm]
    · simp only [hm, hn, ↓reduceIte, Ne.symm hm, Ne.symm hn, zero_mul, mul_zero, add_zero]
      split_ifs <;> ring
  · subst hi
    simp only [coordDeriv_wAxis_q0', hj, and_false, false_and, ↓reduceIte, q0_apply_zero,
      q0_apply_ne r hj, mul_zero, zero_add]
    by_cases hjm : j = m <;> by_cases hjn : j = n <;>
      by_cases hm0 : m = baseIdx 0 <;> by_cases hn0 : n = baseIdx 0
    all_goals simp_all [eq_comm] <;> ring
  · subst hj
    simp only [coordDeriv_wAxis_q0', hi, false_and, ↓reduceIte, q0_apply_zero, q0_apply_ne r hi,
      mul_zero, zero_mul, add_zero, zero_add]
    by_cases him : i = m <;> by_cases hin : i = n <;>
      by_cases hm0 : m = baseIdx 0 <;> by_cases hn0 : n = baseIdx 0
    all_goals simp_all [eq_comm] <;> ring
  · simp only [coordDeriv_wAxis_q0', hi, hj, false_and, ↓reduceIte, q0_apply_ne r hi,
      q0_apply_ne r hj, mul_zero, zero_mul, add_zero, zero_add]
    by_cases him : i = m <;> by_cases hin : i = n <;>
      by_cases hjm : j = m <;> by_cases hjn : j = n <;>
      by_cases hmn : m = n
    all_goals simp_all [eq_comm] <;> ring
lemma coordDeriv2_metricMat_q0 (r : ℝ) (i j m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z i j) y m) (q0 r) n =
      if i = j then
        if i = baseIdx 0 then
          if m = n ∧ m.val < 10 ∧ m ≠ baseIdx 0 then
            -(U r) ^ (-(3 : ℝ) / 2) + 2 * r ^ 2 * wAxisPrime r
          else 0
        else if i.val < 10 then
          (if m = baseIdx 0 ∧ n = baseIdx 0 then (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2)
           else if m = n ∧ m.val < 10 then -(U r) ^ (-(3 : ℝ) / 2)
           else 0) +
          (if m = i ∧ n = i then 2 * wAxis (q0 r) else 0)
        else if i = idxX then
          if m = baseIdx 0 ∧ n = baseIdx 0 then
            (2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2) *
              (2 * r ^ 2 * (U r)⁻¹ * (1 + q r + (L r)⁻¹) - 1)
          else if m = n ∧ m.val < 10 then -2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
          else 0
        else if i = idxY then
          (if m = baseIdx 0 ∧ n = baseIdx 0 then
             (2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2) *
               (2 * r ^ 2 * (U r)⁻¹ * (1 + q r + (L r)⁻¹) - 1)
           else if m = n ∧ m.val < 10 then -2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
           else 0) +
          (if m = idxX ∧ n = idxX then 2 * (wCent (q0 r)) ^ 2 else 0)
        else
          if m = baseIdx 0 ∧ n = baseIdx 0 then
            (2 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2) *
              (2 * r ^ 2 * (U r)⁻¹ * (1 + h r + dh r / (2 * h r)) - 1)
          else if m = n ∧ m.val < 10 then -2 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
          else 0
      else if i.val < 10 ∧ j.val < 10 then
        if (i = baseIdx 0 ∧ j = m ∧ n = baseIdx 0) ∨
           (i = baseIdx 0 ∧ j = n ∧ m = baseIdx 0) ∨
           (j = baseIdx 0 ∧ i = m ∧ n = baseIdx 0) ∨
           (j = baseIdx 0 ∧ i = n ∧ m = baseIdx 0) then
          2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)
        else if (i = m ∧ j = n) ∨ (i = n ∧ j = m) then wAxis (q0 r)
        else 0
      else if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then
        if (m = idxX ∧ n = baseIdx 0) ∨ (m = baseIdx 0 ∧ n = idxX) then
          2 * r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
        else 0
      else 0 := by
  have hd_term5_d : ∀ y : E13,
      coordDeriv (fun z => (wCent z) ^ 2 * (z idxX) ^ 2) y m =
        coordDeriv (fun z => (wCent z) ^ 2) y m * (y idxX) ^ 2 +
        (wCent y) ^ 2 * (2 * y idxX * (if idxX = m then (1 : ℝ) else 0)) := by
    intro y
    have hsq_eq : (fun z : E13 => (z idxX) ^ 2) = fun z => z idxX * z idxX := by funext z; ring
    rw [coordDeriv_mul (f := fun z => (wCent z) ^ 2) (g := fun z => (z idxX) ^ 2)
      ((contDiff_wCent.pow 2).differentiable (by simp) y)
      ((coordCLM idxX).differentiableAt.pow 2) m, hsq_eq,
      coordDeriv_mul (f := fun z => z idxX) (g := fun z => z idxX)
        (coordCLM idxX).differentiableAt (coordCLM idxX).differentiableAt m,
      coordDeriv_coord]
    ring
  have hd2_term5 :
      coordDeriv (fun y => coordDeriv (fun z => (wCent z) ^ 2 * (z idxX) ^ 2) y m) (q0 r) n =
        if m = idxX ∧ n = idxX then 2 * (wCent (q0 r)) ^ 2 else 0 := by
    have heq : (fun y => coordDeriv (fun z => (wCent z) ^ 2 * (z idxX) ^ 2) y m) =
        fun y =>
          coordDeriv (fun z => (wCent z) ^ 2) y m * (y idxX) ^ 2 +
          (wCent y) ^ 2 * (2 * y idxX * (if idxX = m then (1 : ℝ) else 0)) := by
      funext y; exact hd_term5_d y
    rw [heq]
    have hx0 : q0 r idxX = 0 := q0_apply_ne r (by decide)
    have hd_dwc : DifferentiableAt ℝ (fun y => coordDeriv (fun z => (wCent z) ^ 2) y m) (q0 r) :=
      (contDiff_coordDeriv (contDiff_wCent.pow 2) m).differentiable (by simp) (q0 r)
    have hd_wc : DifferentiableAt ℝ (fun y => (wCent y) ^ 2) (q0 r) :=
      (contDiff_wCent.pow 2).differentiable (by simp) (q0 r)
    have hd_x : DifferentiableAt ℝ (fun y => y idxX) (q0 r) := (coordCLM idxX).differentiableAt
    have hd_x2 : DifferentiableAt ℝ (fun y => (y idxX) ^ 2) (q0 r) := hd_x.pow 2
    have hsq_eq : (fun z : E13 => (z idxX) ^ 2) = fun z => z idxX * z idxX := by funext z; ring
    have hd_lin : DifferentiableAt ℝ (fun y => 2 * y idxX * (if idxX = m then (1 : ℝ) else 0)) (q0 r) :=
      (hd_x.const_mul 2).mul_const _
    rw [coordDeriv_add
        (f := fun y => coordDeriv (fun z => (wCent z) ^ 2) y m * (y idxX) ^ 2)
        (g := fun y => (wCent y) ^ 2 * (2 * y idxX * (if idxX = m then (1 : ℝ) else 0)))
        (hd_dwc.mul hd_x2) (hd_wc.mul hd_lin) n,
      coordDeriv_mul (f := fun y => coordDeriv (fun z => (wCent z) ^ 2) y m)
        (g := fun y => (y idxX) ^ 2) hd_dwc hd_x2 n,
      coordDeriv_mul (f := fun y => (wCent y) ^ 2)
        (g := fun y => 2 * y idxX * (if idxX = m then (1 : ℝ) else 0)) hd_wc hd_lin n,
      hsq_eq,
      coordDeriv_mul (f := fun y => y idxX) (g := fun y => y idxX) hd_x hd_x n,
      coordDeriv_mul (f := fun y => 2 * y idxX) (g := fun _ => if idxX = m then (1 : ℝ) else 0)
        (hd_x.const_mul 2) (differentiableAt_const _) n,
      coordDeriv_const_mul (f := fun y => y idxX) 2 hd_x n,
      coordDeriv_const, coordDeriv_coord, hx0]
    by_cases hm : m = idxX <;> by_cases hn : n = idxX <;> simp [hm, hn, eq_comm] <;> ring
  have hd2_term6 :
      coordDeriv (fun y => coordDeriv (fun z => -(wCent z) ^ 2 * z idxX) y m) (q0 r) n =
        if (m = idxX ∧ n = baseIdx 0) ∨ (m = baseIdx 0 ∧ n = idxX) then
          2 * r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
        else 0 := by
    have heq : (fun y => coordDeriv (fun z => -(wCent z) ^ 2 * z idxX) y m) =
        fun y =>
          -(coordDeriv (fun z => (wCent z) ^ 2) y m) * y idxX +
          -(wCent y) ^ 2 * (if idxX = m then (1 : ℝ) else 0) := by
      funext y
      rw [coordDeriv_mul (f := fun z => -(wCent z) ^ 2) (g := fun z => z idxX)
        ((contDiff_wCent.pow 2).neg.differentiable (by simp) y)
        (coordCLM idxX).differentiableAt m,
        coordDeriv_neg, coordDeriv_coord]
    rw [heq]
    have hx0 : q0 r idxX = 0 := q0_apply_ne r (by decide)
    have hd_dwc : DifferentiableAt ℝ (fun y => -(coordDeriv (fun z => (wCent z) ^ 2) y m)) (q0 r) :=
      ((contDiff_coordDeriv (contDiff_wCent.pow 2) m).differentiable (by simp) (q0 r)).neg
    have hd_wc : DifferentiableAt ℝ (fun y => -(wCent y) ^ 2) (q0 r) :=
      ((contDiff_wCent.pow 2).neg.differentiable (by simp) (q0 r))
    have hd_x : DifferentiableAt ℝ (fun y => y idxX) (q0 r) := (coordCLM idxX).differentiableAt
    rw [coordDeriv_add
        (f := fun y => -(coordDeriv (fun z => (wCent z) ^ 2) y m) * y idxX)
        (g := fun y => -(wCent y) ^ 2 * (if idxX = m then (1 : ℝ) else 0))
        (hd_dwc.mul hd_x) (hd_wc.mul_const _) n,
      coordDeriv_mul (f := fun y => -(coordDeriv (fun z => (wCent z) ^ 2) y m))
        (g := fun y => y idxX) hd_dwc hd_x n,
      coordDeriv_mul (f := fun y => -(wCent y) ^ 2)
        (g := fun _ => if idxX = m then (1 : ℝ) else 0) hd_wc (differentiableAt_const _) n,
      coordDeriv_neg, coordDeriv_neg, coordDeriv_const, coordDeriv_coord,
      coordDeriv_wCent_sq_q0, coordDeriv_wCent_sq_q0, hx0]
    by_cases hmX : m = idxX
    · subst hmX
      by_cases hn0 : n = baseIdx 0
      · subst hn0; simp [show idxX ≠ baseIdx 0 by decide]
      · simp [hn0, show idxX ≠ baseIdx 0 by decide]
    · by_cases hnX : n = idxX
      · subst hnX
        by_cases hm0 : m = baseIdx 0
        · subst hm0; simp [hmX, show idxX ≠ baseIdx 0 by decide]
        · simp [hmX, hm0, show idxX ≠ baseIdx 0 by decide]
      · simp [hmX, hnX, Ne.symm hmX, Ne.symm hnX]
  let f1 : E13 → ℝ := fun y =>
    if i.val < 10 ∧ j.val < 10 then (if i = j then wSph y else 0) + wAxis y * y i * y j else 0
  let f2 : E13 → ℝ := fun y => if i = idxX ∧ j = idxX then (wHoriz y) ^ 2 else 0
  let f3 : E13 → ℝ := fun y => if i = idxY ∧ j = idxY then (wHoriz y) ^ 2 + (wCent y) ^ 2 * (y idxX) ^ 2 else 0
  let f4 : E13 → ℝ := fun y => if i = idxZ ∧ j = idxZ then (wCent y) ^ 2 else 0
  let f5 : E13 → ℝ := fun y => if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then -(wCent y) ^ 2 * y idxX else 0
  have hd_f : ∀ y : E13,
      DifferentiableAt ℝ f1 y ∧ DifferentiableAt ℝ f2 y ∧ DifferentiableAt ℝ f3 y ∧
      DifferentiableAt ℝ f4 y ∧ DifferentiableAt ℝ f5 y := by
    intro y
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [f1]; by_cases h : i.val < 10 ∧ j.val < 10
      · simp only [h, and_self, ↓reduceIte]
        have ha : DifferentiableAt ℝ (fun y => if i = j then wSph y else 0) y := by
          split_ifs <;> [exact contDiff_wSph.differentiable (by simp) y; exact differentiableAt_const 0]
        exact ha.add (((contDiff_wAxis.differentiable (by simp) y).mul (coordCLM i).differentiableAt).mul
          (coordCLM j).differentiableAt)
      · simp only [h, ↓reduceIte]; exact differentiableAt_const 0
    · dsimp [f2]; split_ifs <;> [exact (contDiff_wHoriz.pow 2).differentiable (by simp) y; exact differentiableAt_const 0]
    · dsimp [f3]; split_ifs <;> [exact ((contDiff_wHoriz.pow 2).add ((contDiff_wCent.pow 2).mul ((coordCLM idxX).contDiff.pow 2))).differentiable (by simp) y; exact differentiableAt_const 0]
    · dsimp [f4]; split_ifs <;> [exact (contDiff_wCent.pow 2).differentiable (by simp) y; exact differentiableAt_const 0]
    · dsimp [f5]; split_ifs <;> [exact ((contDiff_wCent.pow 2).neg.mul (coordCLM idxX).contDiff).differentiable (by simp) y; exact differentiableAt_const 0]
  have hdf_smooth :
      DifferentiableAt ℝ (fun y => coordDeriv f1 y m) (q0 r) ∧
      DifferentiableAt ℝ (fun y => coordDeriv f2 y m) (q0 r) ∧
      DifferentiableAt ℝ (fun y => coordDeriv f3 y m) (q0 r) ∧
      DifferentiableAt ℝ (fun y => coordDeriv f4 y m) (q0 r) ∧
      DifferentiableAt ℝ (fun y => coordDeriv f5 y m) (q0 r) := by
    have hc1 : ContDiff ℝ ∞ f1 := by
      dsimp [f1]; by_cases h : i.val < 10 ∧ j.val < 10
      · simp only [h, and_self, ↓reduceIte]
        have ha : ContDiff ℝ ∞ (fun y => if i = j then wSph y else 0) := by
          split_ifs <;> [exact contDiff_wSph; exact contDiff_const]
        exact ha.add ((contDiff_wAxis.mul (coordCLM i).contDiff).mul (coordCLM j).contDiff)
      · simp only [h, ↓reduceIte]; exact contDiff_const
    have hc2 : ContDiff ℝ ∞ f2 := by
      dsimp [f2]; split_ifs <;> [exact contDiff_wHoriz.pow 2; exact contDiff_const]
    have hc3 : ContDiff ℝ ∞ f3 := by
      dsimp [f3]; split_ifs <;> [exact (contDiff_wHoriz.pow 2).add ((contDiff_wCent.pow 2).mul ((coordCLM idxX).contDiff.pow 2)); exact contDiff_const]
    have hc4 : ContDiff ℝ ∞ f4 := by
      dsimp [f4]; split_ifs <;> [exact contDiff_wCent.pow 2; exact contDiff_const]
    have hc5 : ContDiff ℝ ∞ f5 := by
      dsimp [f5]; split_ifs <;> [exact (contDiff_wCent.pow 2).neg.mul (coordCLM idxX).contDiff; exact contDiff_const]
    exact ⟨(contDiff_coordDeriv hc1 m).differentiable (by simp) _,
           (contDiff_coordDeriv hc2 m).differentiable (by simp) _,
           (contDiff_coordDeriv hc3 m).differentiable (by simp) _,
           (contDiff_coordDeriv hc4 m).differentiable (by simp) _,
           (contDiff_coordDeriv hc5 m).differentiable (by simp) _⟩
  by_cases h0000 : i = baseIdx 0 ∧ j = baseIdx 0 ∧ m = baseIdx 0 ∧ n = baseIdx 0
  · rcases h0000 with ⟨rfl, rfl, rfl, rfl⟩
    simpa using coordDeriv2_metricMat_00_00 r
  · have hsplit1 : (fun y => coordDeriv (fun z => metricMat z i j) y m) =
        fun y => coordDeriv f1 y m + coordDeriv f2 y m + coordDeriv f3 y m +
          coordDeriv f4 y m + coordDeriv f5 y m := by
      funext y
      obtain ⟨h1, h2, h3, h4, h5⟩ := hd_f y
      change coordDeriv (fun z => (((f1 z + f2 z) + f3 z) + f4 z) + f5 z) y m = _
      rw [coordDeriv_add (f := fun z => ((f1 z + f2 z) + f3 z) + f4 z) (g := f5)
        (((h1.add h2).add h3).add h4) h5 m,
        coordDeriv_add (f := fun z => (f1 z + f2 z) + f3 z) (g := f4) ((h1.add h2).add h3) h4 m,
        coordDeriv_add (f := fun z => f1 z + f2 z) (g := f3) (h1.add h2) h3 m,
        coordDeriv_add (f := f1) (g := f2) h1 h2 m]
    obtain ⟨g1, g2, g3, g4, g5⟩ := hdf_smooth
    have hsplit2 : coordDeriv (fun y => coordDeriv (fun z => metricMat z i j) y m) (q0 r) n =
        coordDeriv (fun y => coordDeriv f1 y m) (q0 r) n +
        coordDeriv (fun y => coordDeriv f2 y m) (q0 r) n +
        coordDeriv (fun y => coordDeriv f3 y m) (q0 r) n +
        coordDeriv (fun y => coordDeriv f4 y m) (q0 r) n +
        coordDeriv (fun y => coordDeriv f5 y m) (q0 r) n := by
      rw [hsplit1]
      rw [coordDeriv_add
        (f := fun y => coordDeriv f1 y m + coordDeriv f2 y m + coordDeriv f3 y m + coordDeriv f4 y m)
        (g := fun y => coordDeriv f5 y m) (((g1.add g2).add g3).add g4) g5 n,
        coordDeriv_add
        (f := fun y => coordDeriv f1 y m + coordDeriv f2 y m + coordDeriv f3 y m)
        (g := fun y => coordDeriv f4 y m) ((g1.add g2).add g3) g4 n,
        coordDeriv_add
        (f := fun y => coordDeriv f1 y m + coordDeriv f2 y m)
        (g := fun y => coordDeriv f3 y m) (g1.add g2) g3 n,
        coordDeriv_add (f := fun y => coordDeriv f1 y m) (g := fun y => coordDeriv f2 y m) g1 g2 n]
    rw [hsplit2]
    dsimp [f1, f2, f3, f4, f5]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = baseIdx 0
      · subst h0
        have hlt : (baseIdx 0).val < 10 := by decide
        have hmn0 : ¬ (m = baseIdx 0 ∧ n = baseIdx 0) := fun ⟨hm, hn⟩ => h0000 ⟨rfl, rfl, hm, hn⟩
        simp only [hlt, and_self, ↓reduceIte, show baseIdx 0 ≠ idxX by decide,
          show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide,
          or_self, coordDeriv_const, add_zero]
        have hsum_eq : (fun y => coordDeriv (fun z => wSph z + wAxis z * z (baseIdx 0) * z (baseIdx 0)) y m) =
            fun y => coordDeriv wSph y m + coordDeriv (fun z => wAxis z * z (baseIdx 0) * z (baseIdx 0)) y m := by
          funext y
          exact coordDeriv_add (f := wSph) (g := fun z => wAxis z * z (baseIdx 0) * z (baseIdx 0))
            (contDiff_wSph.differentiable (by simp) y)
            (((contDiff_wAxis.differentiable (by simp) y).mul (coordCLM _).differentiableAt).mul
              (coordCLM _).differentiableAt) m
        rw [hsum_eq, coordDeriv_add
          (f := fun y => coordDeriv wSph y m)
          (g := fun y => coordDeriv (fun z => wAxis z * z (baseIdx 0) * z (baseIdx 0)) y m)
          ((contDiff_coordDeriv contDiff_wSph m).differentiable (by simp) _)
          ((contDiff_coordDeriv ((contDiff_wAxis.mul (coordCLM _).contDiff).mul (coordCLM _).contDiff) m).differentiable (by simp) _) n,
          coordDeriv2_wSph_q0, coordDeriv2_axisTerm_q0 r h0000]
        by_cases hm0 : m = baseIdx 0
        · subst hm0
          have hn0 : n ≠ baseIdx 0 := fun h => hmn0 ⟨rfl, h⟩
          simp [hn0, Ne.symm hn0]
        · by_cases hmn : m = n
          · subst hmn; simp [hm0]; split_ifs <;> ring
          · simp [hm0, hmn]
      · by_cases hi : i.val < 10
        · have hneX : i ≠ idxX := fun h => by rw [h] at hi; simp [idxX] at hi
          have hneY : i ≠ idxY := fun h => by rw [h] at hi; simp [idxY] at hi
          have hneZ : i ≠ idxZ := fun h => by rw [h] at hi; simp [idxZ] at hi
          simp only [h0, hi, and_self, ↓reduceIte, hneX, hneY, hneZ, or_self,
            coordDeriv_const, add_zero]
          have hsum_eq : (fun y => coordDeriv (fun z => wSph z + wAxis z * z i * z i) y m) =
              fun y => coordDeriv wSph y m + coordDeriv (fun z => wAxis z * z i * z i) y m := by
            funext y
            exact coordDeriv_add (f := wSph) (g := fun z => wAxis z * z i * z i)
              (contDiff_wSph.differentiable (by simp) y)
              (((contDiff_wAxis.differentiable (by simp) y).mul (coordCLM _).differentiableAt).mul
                (coordCLM _).differentiableAt) m
          rw [hsum_eq, coordDeriv_add
            (f := fun y => coordDeriv wSph y m)
            (g := fun y => coordDeriv (fun z => wAxis z * z i * z i) y m)
            ((contDiff_coordDeriv contDiff_wSph m).differentiable (by simp) _)
            ((contDiff_coordDeriv ((contDiff_wAxis.mul (coordCLM _).contDiff).mul (coordCLM _).contDiff) m).differentiable (by simp) _) n,
            coordDeriv2_wSph_q0, coordDeriv2_axisTerm_q0 r h0000]
          congr 1
          by_cases hmi : m = i <;> by_cases hni : n = i
          · subst hmi; subst hni; simp [h0]
          · subst hmi; simp [h0, hni, Ne.symm hni]
          · subst hni; simp [h0, hmi, Ne.symm hmi]
          · simp [h0, hmi, hni, Ne.symm hmi, Ne.symm hni]
        · by_cases hx : i = idxX
          · subst hx
            simp [h0, show ¬ idxX.val < 10 by decide,
              show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide,
              coordDeriv_const, coordDeriv2_wHoriz_sq_q0]
          · by_cases hy : i = idxY
            · subst hy
              simp only [h0, show ¬ idxY.val < 10 by decide,
                show idxY ≠ idxX by decide, show idxY ≠ idxZ by decide,
                and_self, and_false, false_and, or_self, ↓reduceIte, coordDeriv_const, zero_add, add_zero]
              have hsum_eq : (fun y => coordDeriv (fun z => (wHoriz z) ^ 2 + (wCent z) ^ 2 * (z idxX) ^ 2) y m) =
                  fun y => coordDeriv (fun z => (wHoriz z) ^ 2) y m +
                    coordDeriv (fun z => (wCent z) ^ 2 * (z idxX) ^ 2) y m := by
                funext y
                exact coordDeriv_add (f := fun z => (wHoriz z) ^ 2)
                  (g := fun z => (wCent z) ^ 2 * (z idxX) ^ 2)
                  ((contDiff_wHoriz.pow 2).differentiable (by simp) y)
                  (((contDiff_wCent.pow 2).differentiable (by simp) y).mul
                    ((coordCLM idxX).differentiableAt.pow 2)) m
              rw [hsum_eq, coordDeriv_add
                (f := fun y => coordDeriv (fun z => (wHoriz z) ^ 2) y m)
                (g := fun y => coordDeriv (fun z => (wCent z) ^ 2 * (z idxX) ^ 2) y m)
                ((contDiff_coordDeriv (contDiff_wHoriz.pow 2) m).differentiable (by simp) _)
                ((contDiff_coordDeriv ((contDiff_wCent.pow 2).mul ((coordCLM idxX).contDiff.pow 2)) m).differentiable (by simp) _) n,
                coordDeriv2_wHoriz_sq_q0, hd2_term5]
            · have hz : i = idxZ := by
                have h10 : i.val ≠ 10 := fun h => hx (Fin.ext h)
                have h11 : i.val ≠ 11 := fun h => hy (Fin.ext h)
                exact Fin.ext (by have := i.isLt; dsimp [idxZ]; omega)
              subst hz
              simp [h0, show ¬ idxZ.val < 10 by decide,
                show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide,
                coordDeriv_const, coordDeriv2_wCent_sq_q0]
    · simp only [hij, ↓reduceIte,
        show ¬ (i = idxX ∧ j = idxX) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        show ¬ (i = idxY ∧ j = idxY) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        show ¬ (i = idxZ ∧ j = idxZ) from fun ⟨a, b⟩ => hij (a.trans b.symm),
        coordDeriv_const, add_zero]
      by_cases h10 : i.val < 10 ∧ j.val < 10
      · rcases h10 with ⟨hi, hj⟩
        have hnotyz : ¬ ((i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)) := by
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp [idxY, idxZ] at hi
        simp only [hi, hj, and_self, ↓reduceIte, hnotyz, zero_add, add_zero, coordDeriv_const,
          coordDeriv2_axisTerm_q0 r h0000]
        by_cases h0i : i = baseIdx 0
        · have h0j : j ≠ baseIdx 0 := fun heq => hij (h0i.trans heq.symm)
          simp only [h0i, h0j, and_self, and_false, false_and, ↓reduceIte, true_and, false_or, or_false]
          by_cases hc : (j = m ∧ n = baseIdx 0) ∨ (j = n ∧ m = baseIdx 0)
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            by_cases hc2 : (baseIdx 0 = m ∧ j = n) ∨ (baseIdx 0 = n ∧ j = m)
            · rcases hc2 with ⟨hm, hn⟩ | ⟨hn, hm⟩
              · exact absurd (Or.inr ⟨hn, hm.symm⟩) hc
              · exact absurd (Or.inl ⟨hm, hn.symm⟩) hc
            · simp [hc2]
        · by_cases h0j : j = baseIdx 0
          · simp only [h0i, h0j, and_self, and_false, false_and, ↓reduceIte, true_and, false_or, or_false]
            by_cases hc : (i = m ∧ n = baseIdx 0) ∨ (i = n ∧ m = baseIdx 0)
            · simp [hc]
            · simp only [hc, ↓reduceIte]
              by_cases hc2 : (i = m ∧ baseIdx 0 = n) ∨ (i = n ∧ baseIdx 0 = m)
              · rcases hc2 with ⟨hm, hn⟩ | ⟨hn, hm⟩
                · exact absurd (Or.inl ⟨hm, hn.symm⟩) hc
                · exact absurd (Or.inr ⟨hn, hm.symm⟩) hc
              · simp [hc2]
          · simp only [h0i, h0j, false_and, and_false, or_self, ↓reduceIte]
            by_cases hmn : m = n
            · subst hmn
              have hnot' : ¬ (i = m ∧ j = m) := fun ⟨hi, hj'⟩ => hij (hi.trans hj'.symm)
              simp [hnot']
            · simp [hmn]
      · simp only [h10, ↓reduceIte, coordDeriv_const, zero_add]
        by_cases hyz : (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)
        · simp only [hyz, ↓reduceIte]
          exact hd2_term6
        · simp [hyz, coordDeriv_const]
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciPos

section Mod_ColbrookRicciPos2
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
lemma wSph_q0_inv (r : ℝ) : (wSph (q0 r))⁻¹ = (U r) ^ ((1 : ℝ) / 2) := by
  rw [wSph_q0]
  have hU := U_pos r
  rw [← Real.rpow_neg hU.le]
  norm_num
lemma wAxis_mul_r_sq (r : ℝ) : r ^ 2 * wAxis (q0 r) = 1 - (U r) ^ (-(1 : ℝ) / 2) := by
  have hU := U_pos r
  have hsq : Real.sqrt (U r) > 0 := Real.sqrt_pos.mpr hU
  have h1sq : 1 + Real.sqrt (U r) > 0 := by linarith
  have hU_rpow : (U r) ^ (-(1 : ℝ) / 2) = (Real.sqrt (U r))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hU.le, Real.sqrt_eq_rpow]
  rw [wAxis_q0, hU_rpow]
  have hsq_sq : Real.sqrt (U r) ^ 2 = 1 + r ^ 2 := by
    rw [Real.sq_sqrt hU.le]; simp [U]
  field_simp [hsq.ne', h1sq.ne']
  nlinarith [hsq_sq]
lemma dg_q0_zero (r : ℝ) (i m : Fin 13) :
    coordDeriv (fun y => metricMat y i (baseIdx 0)) (q0 r) m =
      if i ≠ baseIdx 0 ∧ i.val < 10 ∧ i = m then r * wAxis (q0 r) else 0 := by
  rw [coordDeriv_metricMat_q0]
  by_cases hi0 : i = baseIdx 0
  · subst hi0; simp
  · simp only [hi0, ne_eq, not_false_eq_true, true_and, ↓reduceIte,
      show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide,
      and_false, false_and, or_self]
    by_cases h1 : i.val < 10
    · by_cases h2 : i = m <;> simp [h1, h2]
    · simp [h1]
lemma dg_q0_sph (r : ℝ) {k : Fin 13} (hk0 : k ≠ baseIdx 0) (hk10 : k.val < 10)
    (i m : Fin 13) :
    coordDeriv (fun y => metricMat y i k) (q0 r) m =
      if i = k ∧ m = baseIdx 0 then -r * (U r) ^ (-(3 : ℝ) / 2)
      else if i = baseIdx 0 ∧ m = k then r * wAxis (q0 r)
      else 0 := by
  have hkY : k ≠ idxY := fun h => by rw [h] at hk10; simp [idxY] at hk10
  have hkZ : k ≠ idxZ := fun h => by rw [h] at hk10; simp [idxZ] at hk10
  rw [coordDeriv_metricMat_q0]
  by_cases hik : i = k
  · subst hik; simp [hk0, hk10]
  · simp only [hik, hk0, hk10, hkY, hkZ, false_and, and_false, or_false, ↓reduceIte]
    by_cases hi0 : i = baseIdx 0
    · subst hi0
      by_cases hmk : m = k
      · subst hmk; simp [Ne.symm hk0]
      · simp [hmk, Ne.symm hmk]
    · simp [hi0]
lemma dg_q0_X (r : ℝ) (i m : Fin 13) :
    coordDeriv (fun y => metricMat y i idxX) (q0 r) m =
      if i = idxX ∧ m = baseIdx 0 then -2 * r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 else 0 := by
  rw [coordDeriv_metricMat_q0]
  by_cases hiX : i = idxX
  · subst hiX; simp [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide]
  · simp [hiX, show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
      show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide]
lemma dg_q0_Y (r : ℝ) (i m : Fin 13) :
    coordDeriv (fun y => metricMat y i idxY) (q0 r) m =
      if i = idxY ∧ m = baseIdx 0 then -2 * r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
      else if i = idxZ ∧ m = idxX then -(wCent (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv_metricMat_q0]
  by_cases hiY : i = idxY
  · subst hiY; simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
      show idxY ≠ idxX by decide, show idxY ≠ idxZ by decide]
  · by_cases hiZ : i = idxZ
    · subst hiZ; simp [hiY, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
        show idxY ≠ idxZ by decide]
    · simp [hiY, hiZ, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide]
lemma dg_q0_Z (r : ℝ) (i m : Fin 13) :
    coordDeriv (fun y => metricMat y i idxZ) (q0 r) m =
      if i = idxZ ∧ m = baseIdx 0 then -2 * r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
      else if i = idxY ∧ m = idxX then -(wCent (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv_metricMat_q0]
  by_cases hiZ : i = idxZ
  · subst hiZ; simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
      show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide]
  · by_cases hiY : i = idxY
    · subst hiY; simp [hiZ, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
        show idxZ ≠ idxY by decide]
    · simp [hiZ, hiY, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide]
lemma dg_q0_eq_zero_of_ne (r : ℝ) {i j m : Fin 13}
    (hij : i ≠ j)
    (h0 : ¬ ((i = baseIdx 0 ∧ j.val < 10 ∧ j = m) ∨ (j = baseIdx 0 ∧ i.val < 10 ∧ i = m)))
    (hyz : ¬ (((i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)) ∧ m = idxX)) :
    coordDeriv (fun y => metricMat y i j) (q0 r) m = 0 := by
  rw [coordDeriv_metricMat_q0, if_neg hij, if_neg h0, if_neg hyz]
lemma christoffel13_q0_zero (r : ℝ) (i j : Fin 13) :
    christoffel13 metricMat (q0 r) (baseIdx 0) i j =
      if i = j then
        if i = baseIdx 0 then 0
        else if i.val < 10 then
          r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)
        else if i = idxX ∨ i = idxY then
          r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
        else
          r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
      else 0 := by
  rw [christoffel13_q0]
  simp only [diagG, ↓reduceIte, inv_one, mul_one, dg_q0_zero]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = baseIdx 0
    · subst hi0; simp [dg_q0_zero]
    · by_cases hi10 : i.val < 10
      · simp [hi0, hi10, dg_q0_sph r hi0 hi10]; ring
      · by_cases hiX : i = idxX
        · subst hiX; simp [hi0, hi10, dg_q0_X]; ring
        · by_cases hiY : i = idxY
          · subst hiY; simp [hi0, hi10, dg_q0_Y]; ring
          · have hiZ : i = idxZ := by
              have hlt : i.val < 13 := i.isLt
              have hge : 10 ≤ i.val := by omega
              exact Fin.ext (by
                have hx : i.val ≠ 10 := fun h => hiX (Fin.ext h)
                have hy : i.val ≠ 11 := fun h => hiY (Fin.ext h)
                change i.val = 12; omega)
            subst hiZ; simp [hi0, hi10, hiX, hiY, dg_q0_Z]; ring
  · rw [if_neg hij]
    have hd : coordDeriv (fun y => metricMat y i j) (q0 r) (baseIdx 0) = 0 := by
      apply dg_q0_eq_zero_of_ne r hij
      · rintro (⟨hi, _, heq⟩ | ⟨hj, _, heq⟩)
        · exact hij (hi.trans heq.symm)
        · exact hij (heq.trans hj.symm)
      · rintro ⟨_, heq⟩; exact absurd heq (by decide)
    rw [hd, sub_zero]
    by_cases hi0 : i = baseIdx 0
    · subst hi0; simp [Ne.symm hij]
    · by_cases hj0 : j = baseIdx 0
      · subst hj0; simp [hi0]
      · simp [hi0, hj0, hij, Ne.symm hij]
lemma christoffel13_q0_sph (r : ℝ) {k : Fin 13} (hk0 : k ≠ baseIdx 0) (hk10 : k.val < 10)
    (i j : Fin 13) :
    christoffel13 metricMat (q0 r) k i j =
      if (i = baseIdx 0 ∧ j = k) ∨ (j = baseIdx 0 ∧ i = k) then
        -(1 / 2 : ℝ) * r * (U r)⁻¹
      else 0 := by
  have hU := U_pos r
  have hpow : (wSph (q0 r))⁻¹ * (U r) ^ (-(3 : ℝ) / 2) = (U r)⁻¹ := by
    rw [wSph_q0_inv, ← Real.rpow_add hU, show (1 : ℝ) / 2 + -(3 : ℝ) / 2 = -1 by ring,
      Real.rpow_neg_one]
  rw [christoffel13_q0]
  simp only [diagG, hk0, hk10, ↓reduceIte, dg_q0_sph r hk0 hk10]
  by_cases h1 : (i = baseIdx 0 ∧ j = k) ∨ (j = baseIdx 0 ∧ i = k)
  · rw [if_pos h1]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dg_q0_sph r hk0 hk10 (baseIdx 0) j]
      simp only [hk0, Ne.symm hk0, hk10, and_self, ↓reduceIte]
      calc (1 / 2 : ℝ) * (wSph (q0 r))⁻¹ * (-r * (U r) ^ (-(3 : ℝ) / 2) + r * wAxis (q0 r) - r * wAxis (q0 r))
          = -(1 / 2 : ℝ) * r * ((wSph (q0 r))⁻¹ * (U r) ^ (-(3 : ℝ) / 2)) := by ring
        _ = -(1 / 2 : ℝ) * r * (U r)⁻¹ := by rw [hpow]
    · rw [dg_q0_zero r i i]
      simp only [hk0, Ne.symm hk0, ne_eq, not_false_eq_true, hk10, and_self, ↓reduceIte]
      calc (1 / 2 : ℝ) * (wSph (q0 r))⁻¹ * (r * wAxis (q0 r) + -r * (U r) ^ (-(3 : ℝ) / 2) - r * wAxis (q0 r))
          = -(1 / 2 : ℝ) * r * ((wSph (q0 r))⁻¹ * (U r) ^ (-(3 : ℝ) / 2)) := by ring
        _ = -(1 / 2 : ℝ) * r * (U r)⁻¹ := by rw [hpow]
  · rw [if_neg h1]
    have hA : ¬ (j = k ∧ i = baseIdx 0) := fun ⟨hj, hi⟩ => h1 (Or.inl ⟨hi, hj⟩)
    have hB : ¬ (i = k ∧ j = baseIdx 0) := fun ⟨hi, hj⟩ => h1 (Or.inr ⟨hj, hi⟩)
    have hA2 : ¬ (j = baseIdx 0 ∧ i = k) := fun h => h1 (Or.inr h)
    have hB2 : ¬ (i = baseIdx 0 ∧ j = k) := fun h => h1 (Or.inl h)
    rw [if_neg hA, if_neg hA2, if_neg hB, if_neg hB2, add_zero, zero_sub]
    have hC : coordDeriv (fun y => metricMat y i j) (q0 r) k = 0 := by
      by_cases hij : i = j
      · subst hij; rw [coordDeriv_metricMat_q0]; simp [hk0]
      · apply dg_q0_eq_zero_of_ne r hij
        · rintro (⟨hi, _, hj⟩ | ⟨hj, _, hi⟩)
          · exact h1 (Or.inl ⟨hi, hj⟩)
          · exact h1 (Or.inr ⟨hj, hi⟩)
        · rintro ⟨_, hkX⟩; rw [hkX] at hk10; simp [idxX] at hk10
    rw [hC, neg_zero, mul_zero]
lemma christoffel13_q0_X (r : ℝ) (i j : Fin 13) :
    christoffel13 metricMat (q0 r) idxX i j =
      if (i = baseIdx 0 ∧ j = idxX) ∨ (j = baseIdx 0 ∧ i = idxX) then
        -r * (U r)⁻¹ * q r
      else if (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY) then
        (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹
      else 0 := by
  have hwh : wHoriz (q0 r) ≠ 0 := (wHoriz_pos (q0 r)).ne'
  rw [christoffel13_q0]
  simp only [diagG, show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
    true_or, ↓reduceIte, dg_q0_X]
  by_cases h1 : (i = baseIdx 0 ∧ j = idxX) ∨ (j = baseIdx 0 ∧ i = idxX)
  · rw [if_pos h1]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [dg_q0_zero, dg_q0_X, show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide] <;>
      field_simp [hwh]
  · rw [if_neg h1]
    by_cases h2 : (i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)
    · rw [if_pos h2]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dg_q0_Y, dg_q0_Z, show idxY ≠ idxX by decide, show idxZ ≠ idxX by decide,
          show idxY ≠ baseIdx 0 by decide, show idxZ ≠ baseIdx 0 by decide,
          show idxY ≠ idxZ by decide, show idxZ ≠ idxY by decide] <;>
        ring
    · rw [if_neg h2]
      have hA : ¬ (j = idxX ∧ i = baseIdx 0) := fun ⟨hj, hi⟩ => h1 (Or.inl ⟨hi, hj⟩)
      have hB : ¬ (i = idxX ∧ j = baseIdx 0) := fun ⟨hi, hj⟩ => h1 (Or.inr ⟨hj, hi⟩)
      rw [if_neg hA, if_neg hB, add_zero, zero_sub]
      have hC : coordDeriv (fun y => metricMat y i j) (q0 r) idxX = 0 := by
        by_cases hij : i = j
        · subst hij; rw [coordDeriv_metricMat_q0]; simp [show idxX ≠ baseIdx 0 by decide]
        · apply dg_q0_eq_zero_of_ne r hij
          · rintro (⟨_, hlt, hj⟩ | ⟨_, hlt, hi⟩)
            · rw [hj] at hlt; simp [idxX] at hlt
            · rw [hi] at hlt; simp [idxX] at hlt
          · rintro ⟨hyz, _⟩; exact h2 hyz
      rw [hC, neg_zero, mul_zero]
lemma christoffel13_q0_Y (r : ℝ) (i j : Fin 13) :
    christoffel13 metricMat (q0 r) idxY i j =
      if (i = baseIdx 0 ∧ j = idxY) ∨ (j = baseIdx 0 ∧ i = idxY) then
        -r * (U r)⁻¹ * q r
      else if (i = idxX ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxX) then
        -(1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹
      else 0 := by
  have hwh : wHoriz (q0 r) ≠ 0 := (wHoriz_pos (q0 r)).ne'
  rw [christoffel13_q0]
  simp only [diagG, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
    show idxY ≠ idxX by decide, or_true, ↓reduceIte, dg_q0_Y]
  by_cases h1 : (i = baseIdx 0 ∧ j = idxY) ∨ (j = baseIdx 0 ∧ i = idxY)
  · rw [if_pos h1]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [dg_q0_zero, dg_q0_Y, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
        show baseIdx 0 ≠ idxZ by decide] <;>
      field_simp [hwh]
  · rw [if_neg h1]
    by_cases h2 : (i = idxX ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxX)
    · rw [if_pos h2]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dg_q0_X, dg_q0_Z, show idxX ≠ idxY by decide, show idxZ ≠ idxY by decide,
          show idxX ≠ idxZ by decide, show idxZ ≠ idxX by decide] <;>
        ring
    · rw [if_neg h2]
      have hA : ¬ (j = idxY ∧ i = baseIdx 0) := fun ⟨hj, hi⟩ => h1 (Or.inl ⟨hi, hj⟩)
      have hB : ¬ (i = idxY ∧ j = baseIdx 0) := fun ⟨hi, hj⟩ => h1 (Or.inr ⟨hj, hi⟩)
      have hA2 : ¬ (j = idxZ ∧ i = idxX) := fun ⟨hj, hi⟩ => h2 (Or.inl ⟨hi, hj⟩)
      have hB2 : ¬ (i = idxZ ∧ j = idxX) := fun ⟨hi, hj⟩ => h2 (Or.inr ⟨hi, hj⟩)
      rw [if_neg hA, if_neg hA2, if_neg hB, if_neg hB2, add_zero, zero_sub]
      have hC : coordDeriv (fun y => metricMat y i j) (q0 r) idxY = 0 := by
        by_cases hij : i = j
        · subst hij; rw [coordDeriv_metricMat_q0]; simp [show idxY ≠ baseIdx 0 by decide]
        · apply dg_q0_eq_zero_of_ne r hij
          · rintro (⟨_, hlt, hj⟩ | ⟨_, hlt, hi⟩)
            · rw [hj] at hlt; simp [idxY] at hlt
            · rw [hi] at hlt; simp [idxY] at hlt
          · rintro ⟨_, h⟩; exact absurd h (by decide)
      rw [hC, neg_zero, mul_zero]
lemma christoffel13_q0_Z (r : ℝ) (i j : Fin 13) :
    christoffel13 metricMat (q0 r) idxZ i j =
      if (i = baseIdx 0 ∧ j = idxZ) ∨ (j = baseIdx 0 ∧ i = idxZ) then
        -r * (U r)⁻¹ * h r
      else if (i = idxX ∧ j = idxY) ∨ (i = idxY ∧ j = idxX) then
        -(1 / 2 : ℝ)
      else 0 := by
  have hwc : wCent (q0 r) ≠ 0 := (wCent_pos (q0 r)).ne'
  rw [christoffel13_q0]
  simp only [diagG, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
    show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide, or_self, ↓reduceIte, dg_q0_Z]
  by_cases h1 : (i = baseIdx 0 ∧ j = idxZ) ∨ (j = baseIdx 0 ∧ i = idxZ)
  · rw [if_pos h1]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [dg_q0_zero, dg_q0_Z, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
        show baseIdx 0 ≠ idxY by decide] <;>
      field_simp [hwc]
  · rw [if_neg h1]
    by_cases h2 : (i = idxX ∧ j = idxY) ∨ (i = idxY ∧ j = idxX)
    · rw [if_pos h2]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dg_q0_X, dg_q0_Y, show idxX ≠ idxZ by decide, show idxY ≠ idxZ by decide,
          show idxX ≠ idxY by decide, show idxY ≠ idxX by decide] <;>
        field_simp [hwc]
    · rw [if_neg h2]
      have hA : ¬ (j = idxZ ∧ i = baseIdx 0) := fun ⟨hj, hi⟩ => h1 (Or.inl ⟨hi, hj⟩)
      have hB : ¬ (i = idxZ ∧ j = baseIdx 0) := fun ⟨hi, hj⟩ => h1 (Or.inr ⟨hj, hi⟩)
      have hA2 : ¬ (j = idxY ∧ i = idxX) := fun ⟨hj, hi⟩ => h2 (Or.inl ⟨hi, hj⟩)
      have hB2 : ¬ (i = idxY ∧ j = idxX) := fun ⟨hi, hj⟩ => h2 (Or.inr ⟨hi, hj⟩)
      rw [if_neg hA, if_neg hA2, if_neg hB, if_neg hB2, add_zero, zero_sub]
      have hC : coordDeriv (fun y => metricMat y i j) (q0 r) idxZ = 0 := by
        by_cases hij : i = j
        · subst hij; rw [coordDeriv_metricMat_q0]; simp [show idxZ ≠ baseIdx 0 by decide]
        · apply dg_q0_eq_zero_of_ne r hij
          · rintro (⟨_, hlt, hj⟩ | ⟨_, hlt, hi⟩)
            · rw [hj] at hlt; simp [idxZ] at hlt
            · rw [hi] at hlt; simp [idxZ] at hlt
          · rintro ⟨_, h⟩; exact absurd h (by decide)
      rw [hC, neg_zero, mul_zero]
lemma coordDeriv_christoffel13_q0 (r : ℝ) (m k i j : Fin 13) :
    coordDeriv (fun y => christoffel13 metricMat y k i j) (q0 r) m =
      (1 / 2 : ℝ) * (diagG r k)⁻¹ *
        (coordDeriv (fun y => coordDeriv (fun z => metricMat z j k) y i) (q0 r) m +
          coordDeriv (fun y => coordDeriv (fun z => metricMat z i k) y j) (q0 r) m -
          coordDeriv (fun y => coordDeriv (fun z => metricMat z i j) y k) (q0 r) m) -
      ∑ l : Fin 13,
        (diagG r k)⁻¹ * coordDeriv (fun y => metricMat y k l) (q0 r) m *
          christoffel13 metricMat (q0 r) l i j := by
  rw [coordDeriv_christoffel13]
  have h1 : ∀ l : Fin 13,
      coordDeriv (fun y => ((metricMat y)⁻¹) k l) (q0 r) m *
          (coordDeriv (fun y => metricMat y j l) (q0 r) i +
            coordDeriv (fun y => metricMat y i l) (q0 r) j -
            coordDeriv (fun y => metricMat y i j) (q0 r) l) =
        -2 * ((diagG r k)⁻¹ * coordDeriv (fun y => metricMat y k l) (q0 r) m *
          christoffel13 metricMat (q0 r) l i j) := by
    intro l
    rw [coordDeriv_metricMat_inv_q0, christoffel13_q0]
    ring
  simp_rw [h1, metricMat_inv_q0]
  rw [Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciPos2

section Mod_ColbrookRicciPos3
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
def sphSet : Finset (Fin 13) :=
  Finset.univ.filter (fun k : Fin 13 => k.val < 10 ∧ k ≠ baseIdx 0)
lemma card_sphSet : sphSet.card = 9 := by
  decide
lemma sum_fin13_eq (f : Fin 13 → ℝ) :
    ∑ k : Fin 13, f k =
      f (baseIdx 0) + (∑ k ∈ sphSet, f k) + f idxX + f idxY + f idxZ := by
  have h1 : ∀ k : Fin 13, k = baseIdx 0 ∨ k ∈ sphSet ∨ k = idxX ∨ k = idxY ∨ k = idxZ := by
    intro k
    by_cases h0 : k = baseIdx 0
    · exact Or.inl h0
    · by_cases h10 : k.val < 10
      · exact Or.inr (Or.inl (by simp [sphSet, h0, h10]))
      · by_cases hX : k = idxX
        · exact Or.inr (Or.inr (Or.inl hX))
        · by_cases hY : k = idxY
          · exact Or.inr (Or.inr (Or.inr (Or.inl hY)))
          · right; right; right; right
            have hlt : k.val < 13 := k.isLt
            have hx : k.val ≠ 10 := fun h => hX (Fin.ext h)
            have hy : k.val ≠ 11 := fun h => hY (Fin.ext h)
            exact Fin.ext (by change k.val = 12; omega)
  have hsplit : (Finset.univ : Finset (Fin 13)) =
      insert (baseIdx 0) (insert idxX (insert idxY (insert idxZ sphSet))) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    rcases h1 k with h | h | h | h | h <;> simp [h]
  rw [hsplit]
  have hn0 : baseIdx 0 ∉ insert idxX (insert idxY (insert idxZ sphSet)) := by
    simp [sphSet, show baseIdx 0 ≠ idxX by decide,
      show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide]
  have hnX : idxX ∉ insert idxY (insert idxZ sphSet) := by
    simp [sphSet, show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide,
      show ¬idxX.val < 10 by decide]
  have hnY : idxY ∉ insert idxZ sphSet := by
    simp [sphSet, show idxY ≠ idxZ by decide, show ¬idxY.val < 10 by decide]
  have hnZ : idxZ ∉ sphSet := by
    simp [sphSet, show ¬idxZ.val < 10 by decide]
  rw [Finset.sum_insert hn0, Finset.sum_insert hnX, Finset.sum_insert hnY, Finset.sum_insert hnZ]
  ring
lemma christoffel13_q0_trace (r : ℝ) (l : Fin 13) :
    ∑ k : Fin 13, christoffel13 metricMat (q0 r) k k l =
      if l = baseIdx 0 then
        -(9 / 2 : ℝ) * r * (U r)⁻¹ - 2 * r * (U r)⁻¹ * q r - r * (U r)⁻¹ * h r
      else 0 := by
  rw [sum_fin13_eq]
  rw [christoffel13_q0_zero, christoffel13_q0_X, christoffel13_q0_Y, christoffel13_q0_Z]
  have hsph : ∑ k ∈ sphSet, christoffel13 metricMat (q0 r) k k l =
      if l = baseIdx 0 then -(9 / 2 : ℝ) * r * (U r)⁻¹ else 0 := by
    have hterm : ∀ k ∈ sphSet, christoffel13 metricMat (q0 r) k k l =
        if l = baseIdx 0 then -(1 / 2 : ℝ) * r * (U r)⁻¹ else 0 := by
      intro k hk
      simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [christoffel13_q0_sph r hk.2 hk.1]
      by_cases hl : l = baseIdx 0
      · subst hl; simp [hk.2]
      · simp [hl, hk.2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hl : l = baseIdx 0
    · subst hl; simp [card_sphSet]; ring
    · simp [hl]
  rw [hsph]
  by_cases hl : l = baseIdx 0
  · subst hl
    simp [show idxX ≠ baseIdx 0 by decide, show idxY ≠ baseIdx 0 by decide,
      show idxZ ≠ baseIdx 0 by decide, show baseIdx 0 ≠ idxX by decide,
      show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide]
    ring
  · simp [hl, show idxX ≠ baseIdx 0 by decide, show idxY ≠ baseIdx 0 by decide,
      show idxZ ≠ baseIdx 0 by decide, show idxX ≠ idxY by decide,
      show idxX ≠ idxZ by decide, show idxY ≠ idxZ by decide,
      show idxY ≠ idxX by decide, show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide]
lemma ddg_q0_zero_sph (r : ℝ) {a : Fin 13} (ha0 : a ≠ baseIdx 0) (ha10 : a.val < 10)
    (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z (baseIdx 0) a) y m) (q0 r) n =
      if (a = m ∧ n = baseIdx 0) ∨ (a = n ∧ m = baseIdx 0) then
        2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)
      else 0 := by
  rw [coordDeriv2_metricMat_q0]
  have h0a : baseIdx 0 ≠ a := Ne.symm ha0
  simp only [h0a, show (baseIdx 0).val < 10 by decide, ha10, and_self, ↓reduceIte,
    true_and, ha0, false_and, or_false]
  by_cases h1 : (a = m ∧ n = baseIdx 0) ∨ (a = n ∧ m = baseIdx 0)
  · simp [h1]
  · have h2 : ¬ ((baseIdx 0 = m ∧ a = n) ∨ (baseIdx 0 = n ∧ a = m)) := by
      rintro (⟨hm, hn⟩ | ⟨hn, hm⟩)
      · exact h1 (Or.inr ⟨hn, hm.symm⟩)
      · exact h1 (Or.inl ⟨hm, hn.symm⟩)
    simp [h1, h2]
lemma ddg_q0_zero_zero_ne (r : ℝ) {m n : Fin 13} (hmn : ¬ (m = baseIdx 0 ∧ n = baseIdx 0)) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z (baseIdx 0) (baseIdx 0)) y m) (q0 r) n =
      if m = n ∧ m.val < 10 ∧ m ≠ baseIdx 0 then
        -(U r) ^ (-(3 : ℝ) / 2) + 2 * r ^ 2 * wAxisPrime r
      else 0 := by
  rw [coordDeriv2_metricMat_q0]; simp
lemma ddg_q0_sph_sph (r : ℝ) {a : Fin 13} (ha0 : a ≠ baseIdx 0) (ha10 : a.val < 10)
    (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z a a) y m) (q0 r) n =
      (if m = baseIdx 0 ∧ n = baseIdx 0 then (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2)
       else if m = n ∧ m.val < 10 then -(U r) ^ (-(3 : ℝ) / 2)
       else 0) +
      (if m = a ∧ n = a then 2 * wAxis (q0 r) else 0) := by
  rw [coordDeriv2_metricMat_q0]; simp [ha0, ha10]
lemma ddg_q0_sph_ne (r : ℝ) {a b : Fin 13} (hab : a ≠ b)
    (ha0 : a ≠ baseIdx 0) (ha10 : a.val < 10) (hb0 : b ≠ baseIdx 0) (hb10 : b.val < 10)
    (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z a b) y m) (q0 r) n =
      if (a = m ∧ b = n) ∨ (a = n ∧ b = m) then wAxis (q0 r) else 0 := by
  rw [coordDeriv2_metricMat_q0]
  simp [hab, ha0, ha10, hb0, hb10]
lemma ddg_q0_X (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z idxX idxX) y m) (q0 r) n =
      if m = baseIdx 0 ∧ n = baseIdx 0 then
        (2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2) *
          (2 * r ^ 2 * (U r)⁻¹ * (1 + q r + (L r)⁻¹) - 1)
      else if m = n ∧ m.val < 10 then -2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv2_metricMat_q0]
  simp [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide]
lemma ddg_q0_Y (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z idxY idxY) y m) (q0 r) n =
      (if m = baseIdx 0 ∧ n = baseIdx 0 then
         (2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2) *
           (2 * r ^ 2 * (U r)⁻¹ * (1 + q r + (L r)⁻¹) - 1)
       else if m = n ∧ m.val < 10 then -2 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2
       else 0) +
      (if m = idxX ∧ n = idxX then 2 * (wCent (q0 r)) ^ 2 else 0) := by
  rw [coordDeriv2_metricMat_q0]
  simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
    show idxY ≠ idxX by decide]
lemma ddg_q0_Z (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z idxZ idxZ) y m) (q0 r) n =
      if m = baseIdx 0 ∧ n = baseIdx 0 then
        (2 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2) *
          (2 * r ^ 2 * (U r)⁻¹ * (1 + h r + dh r / (2 * h r)) - 1)
      else if m = n ∧ m.val < 10 then -2 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv2_metricMat_q0]
  simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
    show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide]
lemma ddg_q0_YZ (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z idxY idxZ) y m) (q0 r) n =
      if (m = idxX ∧ n = baseIdx 0) ∨ (m = baseIdx 0 ∧ n = idxX) then
        2 * r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv2_metricMat_q0]
  simp [show idxY ≠ idxZ by decide, show ¬idxY.val < 10 by decide]
lemma ddg_q0_ZY (r : ℝ) (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z idxZ idxY) y m) (q0 r) n =
      if (m = idxX ∧ n = baseIdx 0) ∨ (m = baseIdx 0 ∧ n = idxX) then
        2 * r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2
      else 0 := by
  rw [coordDeriv2_metricMat_q0]
  simp [show idxZ ≠ idxY by decide, show ¬idxZ.val < 10 by decide]
lemma ddg_q0_eq_zero_of_cross (r : ℝ) {i j : Fin 13}
    (hij : i ≠ j)
    (h1 : ¬ (i.val < 10 ∧ j.val < 10))
    (h2 : ¬ ((i = idxY ∧ j = idxZ) ∨ (i = idxZ ∧ j = idxY)))
    (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z i j) y m) (q0 r) n = 0 := by
  rw [coordDeriv2_metricMat_q0]
  simp [hij, h1, h2]
lemma ddg_q0_sph_zero (r : ℝ) {a : Fin 13} (ha0 : a ≠ baseIdx 0) (ha10 : a.val < 10)
    (m n : Fin 13) :
    coordDeriv (fun y => coordDeriv (fun z => metricMat z a (baseIdx 0)) y m) (q0 r) n =
      if (a = m ∧ n = baseIdx 0) ∨ (a = n ∧ m = baseIdx 0) then
        2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)
      else 0 := by
  rw [coordDeriv2_metricMat_q0]
  simp only [ha0, show (baseIdx 0).val < 10 by decide, ha10, and_self, ↓reduceIte,
    false_and, true_and, false_or]
  by_cases h1 : (a = m ∧ n = baseIdx 0) ∨ (a = n ∧ m = baseIdx 0)
  · simp [h1]
  · have h2 : ¬ ((a = m ∧ baseIdx 0 = n) ∨ (a = n ∧ baseIdx 0 = m)) := by
      rintro (⟨hm, hn⟩ | ⟨hn, hm⟩)
      · exact h1 (Or.inl ⟨hm, hn.symm⟩)
      · exact h1 (Or.inr ⟨hn, hm.symm⟩)
    simp [h1, h2]
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciPos3

section Mod_ColbrookRicciPos4
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
lemma wAxisPrime_id (r : ℝ) :
    2 * r ^ 2 * wAxisPrime r + 2 * wAxis (q0 r) = (U r) ^ (-(3 : ℝ) / 2) := by
  have hU := U_pos r
  have hs_pos : 0 < Real.sqrt (U r) := Real.sqrt_pos.mpr hU
  have hs_sq : Real.sqrt (U r) ^ 2 = U r := Real.sq_sqrt hU.le
  have h1s_pos : 0 < 1 + Real.sqrt (U r) := by linarith
  have hpow : (U r) ^ (-(3 : ℝ) / 2) = (U r * Real.sqrt (U r))⁻¹ := by
    rw [show (-(3 : ℝ) / 2) = -((1 : ℝ) + (1 : ℝ) / 2) by ring,
      Real.rpow_neg hU.le, Real.rpow_add hU, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [wAxisPrime, wAxis_q0, hpow]
  set s := Real.sqrt (U r) with hs_def
  have hU_eq : U r = s ^ 2 := hs_sq.symm
  have hr2 : r ^ 2 = s ^ 2 - 1 := by
    have : U r = 1 + r ^ 2 := rfl
    linarith [hs_sq]
  rw [hr2, hU_eq]
  field_simp [hs_pos.ne', h1s_pos.ne']
  ring
lemma U_rpow_neg_half_eq (r : ℝ) :
    (U r) ^ (-(1 : ℝ) / 2) = (Real.sqrt (U r))⁻¹ := by
  have hU := U_pos r
  rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hU.le, Real.sqrt_eq_rpow]
lemma U_rpow_neg_three_halves_eq (r : ℝ) :
    (U r) ^ (-(3 : ℝ) / 2) = (U r)⁻¹ * (U r) ^ (-(1 : ℝ) / 2) := by
  have hU := U_pos r
  rw [← Real.rpow_neg_one, ← Real.rpow_add hU]
  congr 1; ring
lemma U_rpow_neg_five_halves_eq (r : ℝ) :
    (U r) ^ (-(5 : ℝ) / 2) = (U r)⁻¹ * (U r) ^ (-(3 : ℝ) / 2) := by
  have hU := U_pos r
  rw [← Real.rpow_neg_one, ← Real.rpow_add hU]
  congr 1; ring
lemma U_rpow_half_mul_neg_three_halves (r : ℝ) :
    (U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(3 : ℝ) / 2) = (U r)⁻¹ := by
  have hU := U_pos r
  rw [← Real.rpow_add hU, show (1 : ℝ) / 2 + -(3 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
lemma U_rpow_half_mul_neg_five_halves (r : ℝ) :
    (U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(5 : ℝ) / 2) = ((U r) ^ 2)⁻¹ := by
  have hU := U_pos r
  rw [← Real.rpow_add hU, show (1 : ℝ) / 2 + -(5 : ℝ) / 2 = -2 by ring,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hU.le, Real.rpow_natCast]
lemma wHoriz_sq_q0_inv (r : ℝ) : ((wHoriz (q0 r)) ^ 2)⁻¹ = (L r) ^ ((1 : ℝ) / 4) := by
  rw [wHoriz_sq_q0, ← Real.rpow_neg (L_pos r).le]; norm_num
lemma wCent_sq_q0_inv (r : ℝ) :
    ((wCent (q0 r)) ^ 2)⁻¹ = 4 * U r * (L r) ^ ((3 : ℝ) / 2) := by
  rw [wCent_sq_q0]
  have hL := L_pos r
  rw [mul_inv, mul_inv, inv_inv, ← Real.rpow_neg hL.le]
  norm_num
lemma wCent_sq_div_wHoriz_sq_sq (r : ℝ) :
    (wCent (q0 r)) ^ 2 / ((wHoriz (q0 r)) ^ 2) ^ 2 = (U r)⁻¹ * q r := by
  have hU := U_pos r
  have hL := L_pos r
  rw [wCent_sq_q0, wHoriz_sq_q0, q, div_eq_mul_inv]
  have h1 : (((L r) ^ (-(1 : ℝ) / 4)) ^ 2)⁻¹ = (L r) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
    norm_num
  rw [h1]
  have h2 : (L r) ^ (-(3 : ℝ) / 2) * (L r) ^ ((1 : ℝ) / 2) = (L r)⁻¹ := by
    rw [← Real.rpow_add hL, show (-(3 : ℝ) / 2) + (1 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
  calc (1 / 4 : ℝ) * (U r)⁻¹ * (L r) ^ (-(3 : ℝ) / 2) * (L r) ^ ((1 : ℝ) / 2)
      = (1 / 4 : ℝ) * (U r)⁻¹ * ((L r) ^ (-(3 : ℝ) / 2) * (L r) ^ ((1 : ℝ) / 2)) := by ring
    _ = (1 / 4 : ℝ) * (U r)⁻¹ * (L r)⁻¹ := by rw [h2]
    _ = (U r)⁻¹ * (1 / (4 * L r)) := by field_simp [hU.ne', hL.ne']
lemma r_mul_G0_sph (r : ℝ) :
    r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) =
      1 - (U r) ^ (-(1 : ℝ) / 2) * (1 - (1 / 2 : ℝ) * v r) := by
  have h1 := wAxis_mul_r_sq r
  have h2 := U_rpow_neg_three_halves_eq r
  calc r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))
      = r ^ 2 * wAxis (q0 r) + (1 / 2 : ℝ) * r ^ 2 * (U r) ^ (-(3 : ℝ) / 2) := by ring
    _ = (1 - (U r) ^ (-(1 : ℝ) / 2)) + (1 / 2 : ℝ) * (r ^ 2 * (U r)⁻¹) * (U r) ^ (-(1 : ℝ) / 2) := by
          rw [h1, h2]; ring
    _ = 1 - (U r) ^ (-(1 : ℝ) / 2) * (1 - (1 / 2 : ℝ) * v r) := by
          rw [show r ^ 2 * (U r)⁻¹ = v r by simp [v, div_eq_mul_inv]]; ring
lemma r_mul_G0_sph_le_one (r : ℝ) :
    r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) ≤ 1 := by
  rw [r_mul_G0_sph]
  have h1 : 0 ≤ (U r) ^ (-(1 : ℝ) / 2) := (Real.rpow_pos_of_pos (U_pos r) _).le
  have h2 : 0 ≤ 1 - (1 / 2 : ℝ) * v r := by linarith [v_lt_one r]
  nlinarith
def dGsub (r : ℝ) (m k i j : Fin 13) : ℝ :=
  ∑ l : Fin 13,
    (diagG r k)⁻¹ * coordDeriv (fun y => metricMat y k l) (q0 r) m *
      christoffel13 metricMat (q0 r) l i j
lemma dGsub_zero_m (r : ℝ) (k i j : Fin 13) :
    dGsub r (baseIdx 0) k i j =
      if k = baseIdx 0 then 0
      else if k.val < 10 then
        -r * (U r)⁻¹ * christoffel13 metricMat (q0 r) k i j
      else if k = idxX ∨ k = idxY then
        -2 * r * (U r)⁻¹ * q r * christoffel13 metricMat (q0 r) k i j
      else
        -2 * r * (U r)⁻¹ * h r * christoffel13 metricMat (q0 r) k i j := by
  unfold dGsub
  by_cases hk0 : k = baseIdx 0
  · subst hk0; simp only [↓reduceIte]
    apply Finset.sum_eq_zero; intro l _
    rw [coordDeriv_metricMat_q0]
    by_cases h0l : baseIdx 0 = l
    · subst h0l; simp
    · simp [h0l, Ne.symm h0l, show baseIdx 0 ≠ idxX by decide]
  · by_cases hk10 : k.val < 10
    · simp only [hk0, hk10, ↓reduceIte]
      have hterm : ∀ l : Fin 13,
          (diagG r k)⁻¹ * coordDeriv (fun y => metricMat y k l) (q0 r) (baseIdx 0) *
            christoffel13 metricMat (q0 r) l i j =
          if l = k then -r * (U r)⁻¹ * christoffel13 metricMat (q0 r) k i j else 0 := by
        intro l
        by_cases hlk : l = k
        · subst hlk
          simp only [↓reduceIte, diagG, hk0, hk10]
          rw [dg_q0_sph r hk0 hk10 l (baseIdx 0)]
          simp only [and_self, ↓reduceIte, wSph_q0_inv]
          have hpow := U_rpow_half_mul_neg_three_halves r
          calc (U r) ^ ((1 : ℝ) / 2) * (-r * (U r) ^ (-(3 : ℝ) / 2)) *
                christoffel13 metricMat (q0 r) l i j
              = -r * ((U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(3 : ℝ) / 2)) *
                christoffel13 metricMat (q0 r) l i j := by ring
            _ = -r * (U r)⁻¹ * christoffel13 metricMat (q0 r) l i j := by rw [hpow]
        · rw [if_neg hlk]
          have h0 : coordDeriv (fun y => metricMat y k l) (q0 r) (baseIdx 0) = 0 := by
            apply dg_q0_eq_zero_of_ne r (Ne.symm hlk)
            · rintro (⟨h1, _, _⟩ | ⟨_, _, h2⟩)
              · exact hk0 h1
              · exact hk0 h2
            · rintro ⟨_, h⟩; exact absurd h (by decide)
          rw [h0, mul_zero, zero_mul]
      simp_rw [hterm]; simp
    · by_cases hkX : k = idxX
      · subst hkX
        simp only [hk0, hk10, true_or, ↓reduceIte]
        have hterm : ∀ l : Fin 13,
            (diagG r idxX)⁻¹ * coordDeriv (fun y => metricMat y idxX l) (q0 r) (baseIdx 0) *
              christoffel13 metricMat (q0 r) l i j =
            if l = idxX then -2 * r * (U r)⁻¹ * q r * christoffel13 metricMat (q0 r) idxX i j else 0 := by
          intro l
          by_cases hl : l = idxX
          · subst hl
            simp only [↓reduceIte, diagG, show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
              true_or]
            rw [dg_q0_X r idxX (baseIdx 0)]
            simp only [and_self, ↓reduceIte]
            have hwh : wHoriz (q0 r) ≠ 0 := (wHoriz_pos (q0 r)).ne'
            field_simp [hwh]
          · rw [if_neg hl]
            have h0 : coordDeriv (fun y => metricMat y idxX l) (q0 r) (baseIdx 0) = 0 := by
              apply dg_q0_eq_zero_of_ne r (Ne.symm hl)
              · rintro (⟨h1, _, _⟩ | ⟨_, _, h2⟩)
                · exact absurd h1 (by decide)
                · exact absurd h2 (by decide)
              · rintro ⟨_, h⟩; exact absurd h (by decide)
            rw [h0, mul_zero, zero_mul]
        simp_rw [hterm]; simp
      · by_cases hkY : k = idxY
        · subst hkY
          simp only [hk0, hk10, or_true, ↓reduceIte]
          have hterm : ∀ l : Fin 13,
              (diagG r idxY)⁻¹ * coordDeriv (fun y => metricMat y idxY l) (q0 r) (baseIdx 0) *
                christoffel13 metricMat (q0 r) l i j =
              if l = idxY then -2 * r * (U r)⁻¹ * q r * christoffel13 metricMat (q0 r) idxY i j else 0 := by
            intro l
            by_cases hl : l = idxY
            · subst hl
              simp only [↓reduceIte, diagG, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
                show idxY ≠ idxX by decide, or_true]
              rw [dg_q0_Y r idxY (baseIdx 0)]
              simp only [and_self, ↓reduceIte]
              have hwh : wHoriz (q0 r) ≠ 0 := (wHoriz_pos (q0 r)).ne'
              field_simp [hwh]
            · rw [if_neg hl]
              have h0 : coordDeriv (fun y => metricMat y idxY l) (q0 r) (baseIdx 0) = 0 := by
                apply dg_q0_eq_zero_of_ne r (Ne.symm hl)
                · rintro (⟨h1, _, _⟩ | ⟨_, _, h2⟩)
                  · exact absurd h1 (by decide)
                  · exact absurd h2 (by decide)
                · rintro ⟨_, h⟩; exact absurd h (by decide)
              rw [h0, mul_zero, zero_mul]
          simp_rw [hterm]; simp
        · have hkZ : k = idxZ := by
            have hlt : k.val < 13 := k.isLt
            have hx : k.val ≠ 10 := fun h => hkX (Fin.ext h)
            have hy : k.val ≠ 11 := fun h => hkY (Fin.ext h)
            exact Fin.ext (by change k.val = 12; omega)
          subst hkZ
          simp only [hk0, hk10, hkX, hkY, or_self, ↓reduceIte]
          have hterm : ∀ l : Fin 13,
              (diagG r idxZ)⁻¹ * coordDeriv (fun y => metricMat y idxZ l) (q0 r) (baseIdx 0) *
                christoffel13 metricMat (q0 r) l i j =
              if l = idxZ then -2 * r * (U r)⁻¹ * h r * christoffel13 metricMat (q0 r) idxZ i j else 0 := by
            intro l
            by_cases hl : l = idxZ
            · subst hl
              simp only [↓reduceIte, diagG, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
                show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide, or_self]
              rw [dg_q0_Z r idxZ (baseIdx 0)]
              simp only [and_self, ↓reduceIte]
              have hwc : wCent (q0 r) ≠ 0 := (wCent_pos (q0 r)).ne'
              field_simp [hwc]
            · rw [if_neg hl]
              have h0 : coordDeriv (fun y => metricMat y idxZ l) (q0 r) (baseIdx 0) = 0 := by
                apply dg_q0_eq_zero_of_ne r (Ne.symm hl)
                · rintro (⟨h1, _, _⟩ | ⟨_, _, h2⟩)
                  · exact absurd h1 (by decide)
                  · exact absurd h2 (by decide)
                · rintro ⟨_, h⟩; exact absurd h (by decide)
              rw [h0, mul_zero, zero_mul]
          simp_rw [hterm]; simp
lemma dGsub_sph_m (r : ℝ) {m : Fin 13} (hm0 : m ≠ baseIdx 0) (hm10 : m.val < 10)
    (k i j : Fin 13) :
    dGsub r m k i j =
      if k = baseIdx 0 then
        r * wAxis (q0 r) * christoffel13 metricMat (q0 r) m i j
      else if k = m then
        (U r) ^ ((1 : ℝ) / 2) * r * wAxis (q0 r) * christoffel13 metricMat (q0 r) (baseIdx 0) i j
      else 0 := by
  unfold dGsub
  by_cases hk0 : k = baseIdx 0
  · subst hk0
    simp only [↓reduceIte]
    have hterm : ∀ l : Fin 13,
        (diagG r (baseIdx 0))⁻¹ * coordDeriv (fun y => metricMat y (baseIdx 0) l) (q0 r) m *
          christoffel13 metricMat (q0 r) l i j =
        if l = m then r * wAxis (q0 r) * christoffel13 metricMat (q0 r) m i j else 0 := by
      intro l
      rw [show (diagG r (baseIdx 0))⁻¹ = 1 by simp [diagG], one_mul]
      rw [coordDeriv_metricMat_q0]
      by_cases hlm : l = m
      · subst hlm
        simp [hm0, Ne.symm hm0, hm10]
      · simp only [if_neg hlm]
        by_cases h0l : baseIdx 0 = l
        · subst h0l; simp [hm0]
        · simp [h0l, hlm, Ne.symm hm0, show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide]
    simp_rw [hterm]; simp
  · by_cases hkm : k = m
    · rw [if_neg hk0, if_pos hkm, hkm]
      have hterm : ∀ l : Fin 13,
          (diagG r m)⁻¹ * coordDeriv (fun y => metricMat y m l) (q0 r) m *
            christoffel13 metricMat (q0 r) l i j =
          if l = baseIdx 0 then
            (U r) ^ ((1 : ℝ) / 2) * r * wAxis (q0 r) * christoffel13 metricMat (q0 r) (baseIdx 0) i j
          else 0 := by
        intro l
        by_cases hl0 : l = baseIdx 0
        · rw [if_pos hl0, hl0]
          simp only [diagG, hm0, hm10, ↓reduceIte, wSph_q0_inv]
          rw [dg_q0_zero r m m]
          simp only [hm0, hm10, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
          ring
        · rw [if_neg hl0]
          have h0 : coordDeriv (fun y => metricMat y m l) (q0 r) m = 0 := by
            by_cases hml : m = l
            · subst hml; rw [coordDeriv_metricMat_q0]; simp [hm0]
            · apply dg_q0_eq_zero_of_ne r hml
              · rintro (⟨h1, _, _⟩ | ⟨h2, _, _⟩)
                · exact hm0 h1
                · exact hl0 h2
              · rintro ⟨_, h⟩; rw [h] at hm10; simp [idxX] at hm10
          rw [h0, mul_zero, zero_mul]
      simp_rw [hterm]; simp
    · simp only [hk0, hkm, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l _
      have h0 : coordDeriv (fun y => metricMat y k l) (q0 r) m = 0 := by
        by_cases hkl : k = l
        · subst hkl; rw [coordDeriv_metricMat_q0]; simp [hm0]
        · apply dg_q0_eq_zero_of_ne r hkl
          · rintro (⟨h1, _, _⟩ | ⟨_, _, h2⟩)
            · exact hk0 h1
            · exact hkm h2
          · rintro ⟨_, h⟩; rw [h] at hm10; simp [idxX] at hm10
      rw [h0, mul_zero, zero_mul]
lemma dGsub_X_m (r : ℝ) (k i j : Fin 13) :
    dGsub r idxX k i j =
      if k = idxY then
        -(wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ * christoffel13 metricMat (q0 r) idxZ i j
      else if k = idxZ then
        -christoffel13 metricMat (q0 r) idxY i j
      else 0 := by
  unfold dGsub
  by_cases hkY : k = idxY
  · subst hkY
    simp only [↓reduceIte]
    have hterm : ∀ l : Fin 13,
        (diagG r idxY)⁻¹ * coordDeriv (fun y => metricMat y idxY l) (q0 r) idxX *
          christoffel13 metricMat (q0 r) l i j =
        if l = idxZ then
          -(wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ * christoffel13 metricMat (q0 r) idxZ i j
        else 0 := by
      intro l
      by_cases hl : l = idxZ
      · rw [if_pos hl, hl]
        simp only [diagG, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
          show idxY ≠ idxX by decide, or_true, ↓reduceIte]
        rw [dg_q0_Z r idxY idxX]
        simp only [and_self, ↓reduceIte, show idxY ≠ idxZ by decide, false_and]
        ring
      · rw [if_neg hl]
        have h0 : coordDeriv (fun y => metricMat y idxY l) (q0 r) idxX = 0 := by
          by_cases hyl : idxY = l
          · rw [← hyl, coordDeriv_metricMat_q0]; simp [show idxX ≠ baseIdx 0 by decide]
          · apply dg_q0_eq_zero_of_ne r hyl
            · rintro (⟨h1, _, _⟩ | ⟨_, _, h3⟩)
              · exact absurd h1 (by decide)
              · exact absurd h3 (by decide)
            · rintro ⟨(⟨_, h⟩ | ⟨h, _⟩), _⟩
              · exact hl h
              · exact absurd h (by decide)
        rw [h0, mul_zero, zero_mul]
    simp_rw [hterm]; simp
  · by_cases hkZ : k = idxZ
    · subst hkZ
      simp only [hkY, ↓reduceIte]
      have hterm : ∀ l : Fin 13,
          (diagG r idxZ)⁻¹ * coordDeriv (fun y => metricMat y idxZ l) (q0 r) idxX *
            christoffel13 metricMat (q0 r) l i j =
          if l = idxY then -christoffel13 metricMat (q0 r) idxY i j else 0 := by
        intro l
        by_cases hl : l = idxY
        · rw [if_pos hl, hl]
          simp only [diagG, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
            show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide, or_self, ↓reduceIte]
          rw [dg_q0_Y r idxZ idxX]
          simp only [and_self, ↓reduceIte, show idxZ ≠ idxY by decide, false_and]
          have hwc : wCent (q0 r) ≠ 0 := (wCent_pos (q0 r)).ne'
          field_simp [hwc]
        · rw [if_neg hl]
          have h0 : coordDeriv (fun y => metricMat y idxZ l) (q0 r) idxX = 0 := by
            by_cases hzl : idxZ = l
            · rw [← hzl, coordDeriv_metricMat_q0]; simp [show idxX ≠ baseIdx 0 by decide]
            · apply dg_q0_eq_zero_of_ne r hzl
              · rintro (⟨h1, _, _⟩ | ⟨_, _, h3⟩)
                · exact absurd h1 (by decide)
                · exact absurd h3 (by decide)
              · rintro ⟨(⟨h, _⟩ | ⟨_, h⟩), _⟩
                · exact absurd h (by decide)
                · exact hl h
          rw [h0, mul_zero, zero_mul]
      simp_rw [hterm]; simp
    · simp only [hkY, hkZ, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l _
      have h0 : coordDeriv (fun y => metricMat y k l) (q0 r) idxX = 0 := by
        by_cases hkl : k = l
        · subst hkl; rw [coordDeriv_metricMat_q0]; simp [show idxX ≠ baseIdx 0 by decide]
        · apply dg_q0_eq_zero_of_ne r hkl
          · rintro (⟨_, hlt, h⟩ | ⟨_, hlt, h⟩)
            · rw [h] at hlt; simp [idxX] at hlt
            · rw [h] at hlt; simp [idxX] at hlt
          · rintro ⟨(⟨h, _⟩ | ⟨h, _⟩), _⟩
            · exact hkY h
            · exact hkZ h
      rw [h0, mul_zero, zero_mul]
lemma dGsub_YZ_m (r : ℝ) {m : Fin 13} (hm : m = idxY ∨ m = idxZ) (k i j : Fin 13) :
    dGsub r m k i j = 0 := by
  unfold dGsub
  apply Finset.sum_eq_zero; intro l _
  have hm0 : m ≠ baseIdx 0 := by rcases hm with rfl | rfl <;> decide
  have hmX : m ≠ idxX := by rcases hm with rfl | rfl <;> decide
  have hm10 : ¬ m.val < 10 := by rcases hm with rfl | rfl <;> decide
  have h0 : coordDeriv (fun y => metricMat y k l) (q0 r) m = 0 := by
    by_cases hkl : k = l
    · subst hkl; rw [coordDeriv_metricMat_q0]; simp [hm0]
    · apply dg_q0_eq_zero_of_ne r hkl
      · rintro (⟨_, hlt, h⟩ | ⟨_, hlt, h⟩)
        · rw [h] at hlt; exact hm10 hlt
        · rw [h] at hlt; exact hm10 hlt
      · rintro ⟨_, h⟩; exact hmX h
  rw [h0, mul_zero, zero_mul]
lemma ricci13_q0_split (r : ℝ) (i j : Fin 13) :
    ricci13 metricMat (q0 r) i j =
      (∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k i j) (q0 r) k) -
      (∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k i k) (q0 r) j) +
      (∑ l : Fin 13, (∑ k : Fin 13, christoffel13 metricMat (q0 r) k k l) *
        christoffel13 metricMat (q0 r) l i j) -
      (∑ k : Fin 13, ∑ l : Fin 13,
        christoffel13 metricMat (q0 r) k j l * christoffel13 metricMat (q0 r) l i k) := by
  unfold ricci13
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h3 : (∑ k : Fin 13, ∑ l : Fin 13,
      christoffel13 metricMat (q0 r) k k l * christoffel13 metricMat (q0 r) l i j) =
      ∑ l : Fin 13, (∑ k : Fin 13, christoffel13 metricMat (q0 r) k k l) *
        christoffel13 metricMat (q0 r) l i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.sum_mul]
  rw [h3]
  ring
lemma ricci13_q0_T3 (r : ℝ) (i j : Fin 13) :
    (∑ l : Fin 13, (∑ k : Fin 13, christoffel13 metricMat (q0 r) k k l) *
      christoffel13 metricMat (q0 r) l i j) =
    (-(9 / 2 : ℝ) * r * (U r)⁻¹ - 2 * r * (U r)⁻¹ * q r - r * (U r)⁻¹ * h r) *
      christoffel13 metricMat (q0 r) (baseIdx 0) i j := by
  simp_rw [christoffel13_q0_trace]
  simp [ite_mul]
lemma ricci13_q0_T4_offdiag (r : ℝ) {i j : Fin 13} (hij : i ≠ j) :
    ∑ k : Fin 13, ∑ l : Fin 13,
      christoffel13 metricMat (q0 r) k j l * christoffel13 metricMat (q0 r) l i k = 0 := by
  have hinner : ∀ k l : Fin 13,
      christoffel13 metricMat (q0 r) k j l * christoffel13 metricMat (q0 r) l i k = 0 := by
    intro k l
    by_cases hk0 : k = baseIdx 0
    · subst hk0
      rw [christoffel13_q0_zero]
      by_cases hjl : j = l
      · subst hjl
        by_cases hj0 : j = baseIdx 0
        · subst hj0; simp
        · by_cases hj10 : j.val < 10
          · rw [christoffel13_q0_sph r hj0 hj10]
            have : ¬ ((i = baseIdx 0 ∧ baseIdx 0 = j) ∨ (baseIdx 0 = baseIdx 0 ∧ i = j)) := by
              rintro (⟨_, h⟩ | ⟨_, h⟩)
              · exact hj0 h.symm
              · exact hij h
            rw [if_neg this, mul_zero]
          · by_cases hjX : j = idxX
            · subst hjX
              rw [christoffel13_q0_X]
              have h1 : ¬ ((i = baseIdx 0 ∧ baseIdx 0 = idxX) ∨ (baseIdx 0 = baseIdx 0 ∧ i = idxX)) := by
                rintro (⟨_, h⟩ | ⟨_, h⟩)
                · exact absurd h (by decide)
                · exact hij h
              have h2 : ¬ ((i = idxY ∧ baseIdx 0 = idxZ) ∨ (i = idxZ ∧ baseIdx 0 = idxY)) := by
                rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
              rw [if_neg h1, if_neg h2, mul_zero]
            · by_cases hjY : j = idxY
              · subst hjY
                rw [christoffel13_q0_Y]
                have h1 : ¬ ((i = baseIdx 0 ∧ baseIdx 0 = idxY) ∨ (baseIdx 0 = baseIdx 0 ∧ i = idxY)) := by
                  rintro (⟨_, h⟩ | ⟨_, h⟩)
                  · exact absurd h (by decide)
                  · exact hij h
                have h2 : ¬ ((i = idxX ∧ baseIdx 0 = idxZ) ∨ (i = idxZ ∧ baseIdx 0 = idxX)) := by
                  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
                rw [if_neg h1, if_neg h2, mul_zero]
              · have hjZ : j = idxZ := by
                  have hlt : j.val < 13 := j.isLt
                  have hx : j.val ≠ 10 := fun h => hjX (Fin.ext h)
                  have hy : j.val ≠ 11 := fun h => hjY (Fin.ext h)
                  exact Fin.ext (by change j.val = 12; omega)
                subst hjZ
                rw [christoffel13_q0_Z]
                have h1 : ¬ ((i = baseIdx 0 ∧ baseIdx 0 = idxZ) ∨ (baseIdx 0 = baseIdx 0 ∧ i = idxZ)) := by
                  rintro (⟨_, h⟩ | ⟨_, h⟩)
                  · exact absurd h (by decide)
                  · exact hij h
                have h2 : ¬ ((i = idxX ∧ baseIdx 0 = idxY) ∨ (i = idxY ∧ baseIdx 0 = idxX)) := by
                  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
                rw [if_neg h1, if_neg h2, mul_zero]
      · simp [hjl]
    · by_cases hk10 : k.val < 10
      · rw [christoffel13_q0_sph r hk0 hk10]
        by_cases hc : (j = baseIdx 0 ∧ l = k) ∨ (l = baseIdx 0 ∧ j = k)
        · rcases hc with ⟨hj0, hlk⟩ | ⟨hl0, hjk⟩
          · subst hlk
            rw [christoffel13_q0_sph r hk0 hk10]
            have : ¬ ((i = baseIdx 0 ∧ l = l) ∨ (l = baseIdx 0 ∧ i = l)) := by
              rintro (⟨hi0, _⟩ | ⟨h, _⟩)
              · exact hij (hi0.trans hj0.symm)
              · exact hk0 h
            rw [if_neg this, mul_zero]
          · subst hl0
            rw [christoffel13_q0_zero]
            have : i ≠ k := fun h => hij (h.trans hjk.symm)
            rw [if_neg this, mul_zero]
        · rw [if_neg hc, zero_mul]
      · by_cases hkX : k = idxX
        · subst hkX
          rw [christoffel13_q0_X]
          by_cases hc1 : (j = baseIdx 0 ∧ l = idxX) ∨ (l = baseIdx 0 ∧ j = idxX)
          · rcases hc1 with ⟨hj0, rfl⟩ | ⟨rfl, hjX⟩
            · rw [christoffel13_q0_X]
              have h1 : ¬ ((i = baseIdx 0 ∧ idxX = idxX) ∨ (idxX = baseIdx 0 ∧ i = idxX)) := by
                rintro (⟨hi0, _⟩ | ⟨h, _⟩)
                · exact hij (hi0.trans hj0.symm)
                · exact absurd h (by decide)
              have h2 : ¬ ((i = idxY ∧ idxX = idxZ) ∨ (i = idxZ ∧ idxX = idxY)) := by
                rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
              rw [if_neg h1, if_neg h2, mul_zero]
            · rw [christoffel13_q0_zero]
              have : i ≠ idxX := fun h => hij (h.trans hjX.symm)
              rw [if_neg this, mul_zero]
          · by_cases hc2 : (j = idxY ∧ l = idxZ) ∨ (j = idxZ ∧ l = idxY)
            · rcases hc2 with ⟨hjY, rfl⟩ | ⟨hjZ, rfl⟩
              · rw [christoffel13_q0_Z]
                have h1 : ¬ ((i = baseIdx 0 ∧ idxX = idxZ) ∨ (idxX = baseIdx 0 ∧ i = idxZ)) := by
                  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
                have h2 : ¬ ((i = idxX ∧ idxX = idxY) ∨ (i = idxY ∧ idxX = idxX)) := by
                  rintro (⟨_, h⟩ | ⟨hiY, _⟩)
                  · exact absurd h (by decide)
                  · exact hij (hiY.trans hjY.symm)
                rw [if_neg h1, if_neg h2, mul_zero]
              · rw [christoffel13_q0_Y]
                have h1 : ¬ ((i = baseIdx 0 ∧ idxX = idxY) ∨ (idxX = baseIdx 0 ∧ i = idxY)) := by
                  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
                have h2 : ¬ ((i = idxX ∧ idxX = idxZ) ∨ (i = idxZ ∧ idxX = idxX)) := by
                  rintro (⟨_, h⟩ | ⟨hiZ, _⟩)
                  · exact absurd h (by decide)
                  · exact hij (hiZ.trans hjZ.symm)
                rw [if_neg h1, if_neg h2, mul_zero]
            · rw [if_neg hc1, if_neg hc2, zero_mul]
        · by_cases hkY : k = idxY
          · subst hkY
            rw [christoffel13_q0_Y]
            by_cases hc1 : (j = baseIdx 0 ∧ l = idxY) ∨ (l = baseIdx 0 ∧ j = idxY)
            · rcases hc1 with ⟨hj0, rfl⟩ | ⟨rfl, hjY⟩
              · rw [christoffel13_q0_Y]
                have h1 : ¬ ((i = baseIdx 0 ∧ idxY = idxY) ∨ (idxY = baseIdx 0 ∧ i = idxY)) := by
                  rintro (⟨hi0, _⟩ | ⟨h, _⟩)
                  · exact hij (hi0.trans hj0.symm)
                  · exact absurd h (by decide)
                have h2 : ¬ ((i = idxX ∧ idxY = idxZ) ∨ (i = idxZ ∧ idxY = idxX)) := by
                  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
                rw [if_neg h1, if_neg h2, mul_zero]
              · rw [christoffel13_q0_zero]
                have : i ≠ idxY := fun h => hij (h.trans hjY.symm)
                rw [if_neg this, mul_zero]
            · by_cases hc2 : (j = idxX ∧ l = idxZ) ∨ (j = idxZ ∧ l = idxX)
              · rcases hc2 with ⟨hjX, rfl⟩ | ⟨hjZ, rfl⟩
                · rw [christoffel13_q0_Z]
                  have h1 : ¬ ((i = baseIdx 0 ∧ idxY = idxZ) ∨ (idxY = baseIdx 0 ∧ i = idxZ)) := by
                    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
                  have h2 : ¬ ((i = idxX ∧ idxY = idxY) ∨ (i = idxY ∧ idxY = idxX)) := by
                    rintro (⟨hiX, _⟩ | ⟨_, h⟩)
                    · exact hij (hiX.trans hjX.symm)
                    · exact absurd h (by decide)
                  rw [if_neg h1, if_neg h2, mul_zero]
                · rw [christoffel13_q0_X]
                  have h1 : ¬ ((i = baseIdx 0 ∧ idxY = idxX) ∨ (idxY = baseIdx 0 ∧ i = idxX)) := by
                    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
                  have h2 : ¬ ((i = idxY ∧ idxY = idxZ) ∨ (i = idxZ ∧ idxY = idxY)) := by
                    rintro (⟨_, h⟩ | ⟨hiZ, _⟩)
                    · exact absurd h (by decide)
                    · exact hij (hiZ.trans hjZ.symm)
                  rw [if_neg h1, if_neg h2, mul_zero]
              · rw [if_neg hc1, if_neg hc2, zero_mul]
          · have hkZ : k = idxZ := by
              have hlt : k.val < 13 := k.isLt
              have hx : k.val ≠ 10 := fun h => hkX (Fin.ext h)
              have hy : k.val ≠ 11 := fun h => hkY (Fin.ext h)
              exact Fin.ext (by change k.val = 12; omega)
            subst hkZ
            rw [christoffel13_q0_Z]
            by_cases hc1 : (j = baseIdx 0 ∧ l = idxZ) ∨ (l = baseIdx 0 ∧ j = idxZ)
            · rcases hc1 with ⟨hj0, rfl⟩ | ⟨rfl, hjZ⟩
              · rw [christoffel13_q0_Z]
                have h1 : ¬ ((i = baseIdx 0 ∧ idxZ = idxZ) ∨ (idxZ = baseIdx 0 ∧ i = idxZ)) := by
                  rintro (⟨hi0, _⟩ | ⟨h, _⟩)
                  · exact hij (hi0.trans hj0.symm)
                  · exact absurd h (by decide)
                have h2 : ¬ ((i = idxX ∧ idxZ = idxY) ∨ (i = idxY ∧ idxZ = idxX)) := by
                  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
                rw [if_neg h1, if_neg h2, mul_zero]
              · rw [christoffel13_q0_zero]
                have : i ≠ idxZ := fun h => hij (h.trans hjZ.symm)
                rw [if_neg this, mul_zero]
            · by_cases hc2 : (j = idxX ∧ l = idxY) ∨ (j = idxY ∧ l = idxX)
              · rcases hc2 with ⟨hjX, rfl⟩ | ⟨hjY, rfl⟩
                · rw [christoffel13_q0_Y]
                  have h1 : ¬ ((i = baseIdx 0 ∧ idxZ = idxY) ∨ (idxZ = baseIdx 0 ∧ i = idxY)) := by
                    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
                  have h2 : ¬ ((i = idxX ∧ idxZ = idxZ) ∨ (i = idxZ ∧ idxZ = idxX)) := by
                    rintro (⟨hiX, _⟩ | ⟨_, h⟩)
                    · exact hij (hiX.trans hjX.symm)
                    · exact absurd h (by decide)
                  rw [if_neg h1, if_neg h2, mul_zero]
                · rw [christoffel13_q0_X]
                  have h1 : ¬ ((i = baseIdx 0 ∧ idxZ = idxX) ∨ (idxZ = baseIdx 0 ∧ i = idxX)) := by
                    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
                  have h2 : ¬ ((i = idxY ∧ idxZ = idxZ) ∨ (i = idxZ ∧ idxZ = idxY)) := by
                    rintro (⟨hiY, _⟩ | ⟨_, h⟩)
                    · exact hij (hiY.trans hjY.symm)
                    · exact absurd h (by decide)
                  rw [if_neg h1, if_neg h2, mul_zero]
              · rw [if_neg hc1, if_neg hc2, zero_mul]
  simp [hinner]
lemma coordDeriv_christoffel_kk_offdiag (r : ℝ) {i j : Fin 13} (hij : i ≠ j) (k : Fin 13) :
    coordDeriv (fun y => christoffel13 metricMat y k i j) (q0 r) k = 0 := by
  rw [coordDeriv_christoffel13_q0]
  change (1 / 2 : ℝ) * (diagG r k)⁻¹ *
      (coordDeriv (fun y => coordDeriv (fun z => metricMat z j k) y i) (q0 r) k +
        coordDeriv (fun y => coordDeriv (fun z => metricMat z i k) y j) (q0 r) k -
        coordDeriv (fun y => coordDeriv (fun z => metricMat z i j) y k) (q0 r) k) -
    dGsub r k k i j = 0
  have hdsub : dGsub r k k i j = 0 := by
    by_cases hk0 : k = baseIdx 0
    · subst hk0; rw [dGsub_zero_m]; simp
    · by_cases hk10 : k.val < 10
      · rw [dGsub_sph_m r hk0 hk10, if_neg hk0, if_pos rfl, christoffel13_q0_zero]
        simp [hij]
      · by_cases hkX : k = idxX
        · subst hkX; rw [dGsub_X_m]; simp [show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide]
        · have hkYZ : k = idxY ∨ k = idxZ := by
            have hlt : k.val < 13 := k.isLt
            have hx : k.val ≠ 10 := fun h => hkX (Fin.ext h)
            by_cases hy : k.val = 11
            · exact Or.inl (Fin.ext hy)
            · exact Or.inr (Fin.ext (by change k.val = 12; omega))
          exact dGsub_YZ_m r hkYZ k i j
  rw [hdsub, sub_zero]
  suffices h : coordDeriv (fun y => coordDeriv (fun z => metricMat z j k) y i) (q0 r) k +
      coordDeriv (fun y => coordDeriv (fun z => metricMat z i k) y j) (q0 r) k -
      coordDeriv (fun y => coordDeriv (fun z => metricMat z i j) y k) (q0 r) k = 0 by
    rw [h, mul_zero]
  have hddg_diag_ne : ∀ a m n : Fin 13, m ≠ n →
      coordDeriv (fun y => coordDeriv (fun z => metricMat z a a) y m) (q0 r) n = 0 := by
    intro a m n hmn
    rw [coordDeriv2_metricMat_q0]
    simp only [↓reduceIte]
    by_cases ha0 : a = baseIdx 0
    · subst ha0; simp [hmn]
    · by_cases ha10 : a.val < 10
      · simp only [ha0, ha10, ↓reduceIte]
        have h1 : ¬ (m = baseIdx 0 ∧ n = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hmn rfl
        have h2 : ¬ (m = a ∧ n = a) := by rintro ⟨rfl, rfl⟩; exact hmn rfl
        simp [h1, h2, hmn]
      · by_cases haX : a = idxX
        · subst haX; simp only [ha0, ha10, ↓reduceIte]
          have h1 : ¬ (m = baseIdx 0 ∧ n = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hmn rfl
          simp [h1, hmn]
        · by_cases haY : a = idxY
          · subst haY; simp only [ha0, ha10, haX, ↓reduceIte]
            have h1 : ¬ (m = baseIdx 0 ∧ n = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hmn rfl
            have h2 : ¬ (m = idxX ∧ n = idxX) := by rintro ⟨rfl, rfl⟩; exact hmn rfl
            simp [h1, h2, hmn]
          · simp only [ha0, ha10, haX, haY, ↓reduceIte]
            have h1 : ¬ (m = baseIdx 0 ∧ n = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hmn rfl
            simp [h1, hmn]
  have hddg_ne_diag : ∀ a b m : Fin 13, a ≠ b →
      coordDeriv (fun y => coordDeriv (fun z => metricMat z a b) y m) (q0 r) m = 0 := by
    intro a b m hab
    rw [coordDeriv2_metricMat_q0]
    simp only [if_neg hab]
    by_cases h10 : a.val < 10 ∧ b.val < 10
    · simp only [if_pos h10]
      have h1 : ¬ ((a = baseIdx 0 ∧ b = m ∧ m = baseIdx 0) ∨ (a = baseIdx 0 ∧ b = m ∧ m = baseIdx 0) ∨
          (b = baseIdx 0 ∧ a = m ∧ m = baseIdx 0) ∨ (b = baseIdx 0 ∧ a = m ∧ m = baseIdx 0)) := by
        rintro (⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩ | ⟨hb, ha, hm⟩ | ⟨hb, ha, hm⟩) <;>
          exact hab (by simp_all)
      have h2 : ¬ ((a = m ∧ b = m) ∨ (a = m ∧ b = m)) := by
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> exact hab (ha.trans hb.symm)
      rw [if_neg h1, if_neg h2]
    · simp only [if_neg h10]
      by_cases hyz : (a = idxY ∧ b = idxZ) ∨ (a = idxZ ∧ b = idxY)
      · simp only [if_pos hyz]
        have h1 : ¬ ((m = idxX ∧ m = baseIdx 0) ∨ (m = baseIdx 0 ∧ m = idxX)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact absurd (h1.symm.trans h2) (by decide)
        rw [if_neg h1]
      · rw [if_neg hyz]
  by_cases hkj : k = j
  · subst hkj
    rw [hddg_diag_ne k i k hij, hddg_ne_diag i k k hij, zero_add, sub_self]
  · by_cases hki : k = i
    · subst hki
      rw [hddg_diag_ne k j k (Ne.symm hij), hddg_ne_diag j k k (Ne.symm hij), add_zero]
      rw [hddg_ne_diag k j k hij, sub_self]
    · rw [hddg_ne_diag i j k hij, sub_zero]
      have hpair : ∀ a b : Fin 13, a ≠ b → a ≠ k → b ≠ k →
          coordDeriv (fun y => coordDeriv (fun z => metricMat z b k) y a) (q0 r) k = 0 := by
        intro a b hab hak hbk
        rw [coordDeriv2_metricMat_q0]
        rw [if_neg hbk]
        by_cases h10 : b.val < 10 ∧ k.val < 10
        · rw [if_pos h10]
          have h1 : ¬ ((b = baseIdx 0 ∧ k = a ∧ k = baseIdx 0) ∨ (b = baseIdx 0 ∧ k = k ∧ a = baseIdx 0) ∨
              (k = baseIdx 0 ∧ b = a ∧ k = baseIdx 0) ∨ (k = baseIdx 0 ∧ b = k ∧ a = baseIdx 0)) := by
            rintro (⟨_, h, _⟩ | ⟨hb, _, ha⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
            · exact hak h.symm
            · exact hab (ha.trans hb.symm)
            · exact hab h.symm
            · exact hbk h
          have h2 : ¬ ((b = a ∧ k = k) ∨ (b = k ∧ k = a)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hab h.symm
            · exact hbk h
          rw [if_neg h1, if_neg h2]
        · rw [if_neg h10]
          by_cases hyz : (b = idxY ∧ k = idxZ) ∨ (b = idxZ ∧ k = idxY)
          · rw [if_pos hyz]
            have h1 : ¬ ((a = idxX ∧ k = baseIdx 0) ∨ (a = baseIdx 0 ∧ k = idxX)) := by
              rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;>
                rcases hyz with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd (h.symm.trans hk) (by decide)
            rw [if_neg h1]
          · rw [if_neg hyz]
      rw [hpair i j hij (Ne.symm hki) (Ne.symm hkj), hpair j i (Ne.symm hij) (Ne.symm hkj) (Ne.symm hki), add_zero]
lemma coordDeriv_christoffel_ik_offdiag (r : ℝ) {i j : Fin 13} (hij : i ≠ j) (k : Fin 13) :
    coordDeriv (fun y => christoffel13 metricMat y k i k) (q0 r) j = 0 := by
  rw [coordDeriv_christoffel13_q0]
  change (1 / 2 : ℝ) * (diagG r k)⁻¹ *
      (coordDeriv (fun y => coordDeriv (fun z => metricMat z k k) y i) (q0 r) j +
        coordDeriv (fun y => coordDeriv (fun z => metricMat z i k) y k) (q0 r) j -
        coordDeriv (fun y => coordDeriv (fun z => metricMat z i k) y k) (q0 r) j) -
    dGsub r j k i k = 0
  have hcancel : ∀ a b : ℝ, a + b - b = a := fun a b => by ring
  rw [hcancel]
  have hdsub : dGsub r j k i k = 0 := by
    have classify : ∀ a : Fin 13, a = baseIdx 0 ∨ (a ≠ baseIdx 0 ∧ a.val < 10) ∨ a = idxX ∨ a = idxY ∨ a = idxZ := by
      intro a
      by_cases h0 : a = baseIdx 0
      · exact Or.inl h0
      · by_cases h10 : a.val < 10
        · exact Or.inr (Or.inl ⟨h0, h10⟩)
        · by_cases hX : a = idxX
          · exact Or.inr (Or.inr (Or.inl hX))
          · by_cases hY : a = idxY
            · exact Or.inr (Or.inr (Or.inr (Or.inl hY)))
            · right; right; right; right
              have hlt : a.val < 13 := a.isLt
              have hx : a.val ≠ 10 := fun h => hX (Fin.ext h)
              have hy : a.val ≠ 11 := fun h => hY (Fin.ext h)
              exact Fin.ext (by change a.val = 12; omega)
    rcases classify j with rfl | ⟨hj0, hj10⟩ | rfl | rfl | rfl
    · rw [dGsub_zero_m]
      split_ifs with hk0 hk10 hkXY
      · rfl
      · rw [christoffel13_q0_sph r hk0 hk10]
        have h : ¬ ((i = baseIdx 0 ∧ k = k) ∨ (k = baseIdx 0 ∧ i = k)) := by
          rintro (⟨hi0, _⟩ | ⟨h, _⟩)
          · exact hij hi0
          · exact hk0 h
        rw [if_neg h, mul_zero]
      · rcases hkXY with rfl | rfl
        · rw [christoffel13_q0_X]
          have h1 : ¬ ((i = baseIdx 0 ∧ idxX = idxX) ∨ (idxX = baseIdx 0 ∧ i = idxX)) := by
            rintro (⟨hi0, _⟩ | ⟨h, _⟩)
            · exact hij hi0
            · exact absurd h (by decide)
          have h2 : ¬ ((i = idxY ∧ idxX = idxZ) ∨ (i = idxZ ∧ idxX = idxY)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, mul_zero]
        · rw [christoffel13_q0_Y]
          have h1 : ¬ ((i = baseIdx 0 ∧ idxY = idxY) ∨ (idxY = baseIdx 0 ∧ i = idxY)) := by
            rintro (⟨hi0, _⟩ | ⟨h, _⟩)
            · exact hij hi0
            · exact absurd h (by decide)
          have h2 : ¬ ((i = idxX ∧ idxY = idxZ) ∨ (i = idxZ ∧ idxY = idxX)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, mul_zero]
      · have hkZ : k = idxZ := by
          have hlt : k.val < 13 := k.isLt
          have hx : k.val ≠ 10 := fun h => hkXY (Or.inl (Fin.ext h))
          have hy : k.val ≠ 11 := fun h => hkXY (Or.inr (Fin.ext h))
          exact Fin.ext (by change k.val = 12; omega)
        subst hkZ
        rw [christoffel13_q0_Z]
        have h1 : ¬ ((i = baseIdx 0 ∧ idxZ = idxZ) ∨ (idxZ = baseIdx 0 ∧ i = idxZ)) := by
          rintro (⟨hi0, _⟩ | ⟨h, _⟩)
          · exact hij hi0
          · exact absurd h (by decide)
        have h2 : ¬ ((i = idxX ∧ idxZ = idxY) ∨ (i = idxY ∧ idxZ = idxX)) := by
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
        rw [if_neg h1, if_neg h2, mul_zero]
    · rw [dGsub_sph_m r hj0 hj10]
      split_ifs with hk0 hkj
      · subst hk0; rw [christoffel13_q0_sph r hj0 hj10]
        have h : ¬ ((i = baseIdx 0 ∧ baseIdx 0 = j) ∨ (baseIdx 0 = baseIdx 0 ∧ i = j)) := by
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact hj0 h.symm
          · exact hij h
        rw [if_neg h, mul_zero]
      · subst hkj; rw [christoffel13_q0_zero]; rw [if_neg hij, mul_zero]
      · rfl
    · rw [dGsub_X_m]
      split_ifs with hkY hkZ
      · subst hkY; rw [christoffel13_q0_Z]
        have h1 : ¬ ((i = baseIdx 0 ∧ idxY = idxZ) ∨ (idxY = baseIdx 0 ∧ i = idxZ)) := by
          rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
        have h2 : ¬ ((i = idxX ∧ idxY = idxY) ∨ (i = idxY ∧ idxY = idxX)) := by
          rintro (⟨hiX, _⟩ | ⟨_, h⟩)
          · exact hij hiX
          · exact absurd h (by decide)
        rw [if_neg h1, if_neg h2, mul_zero]
      · subst hkZ; rw [christoffel13_q0_Y]
        have h1 : ¬ ((i = baseIdx 0 ∧ idxZ = idxY) ∨ (idxZ = baseIdx 0 ∧ i = idxY)) := by
          rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
        have h2 : ¬ ((i = idxX ∧ idxZ = idxZ) ∨ (i = idxZ ∧ idxZ = idxX)) := by
          rintro (⟨hiX, _⟩ | ⟨_, h⟩)
          · exact hij hiX
          · exact absurd h (by decide)
        rw [if_neg h1, if_neg h2, neg_zero]
      · rfl
    · exact dGsub_YZ_m r (Or.inl rfl) k i k
    · exact dGsub_YZ_m r (Or.inr rfl) k i k
  rw [hdsub, sub_zero]
  suffices h : coordDeriv (fun y => coordDeriv (fun z => metricMat z k k) y i) (q0 r) j = 0 by
    rw [h, mul_zero]
  rw [coordDeriv2_metricMat_q0]
  simp only [↓reduceIte]
  by_cases hk0 : k = baseIdx 0
  · subst hk0; simp only [↓reduceIte]
    have : ¬ (i = j ∧ i.val < 10 ∧ i ≠ baseIdx 0) := fun h => hij h.1
    rw [if_neg this]
  · by_cases hk10 : k.val < 10
    · simp only [hk0, hk10, ↓reduceIte]
      have h1 : ¬ (i = baseIdx 0 ∧ j = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hij rfl
      have h2 : ¬ (i = j ∧ i.val < 10) := fun h => hij h.1
      have h3 : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact hij rfl
      rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
    · by_cases hkX : k = idxX
      · subst hkX; simp only [hk0, hk10, ↓reduceIte]
        have h1 : ¬ (i = baseIdx 0 ∧ j = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hij rfl
        have h2 : ¬ (i = j ∧ i.val < 10) := fun h => hij h.1
        rw [if_neg h1, if_neg h2]
      · by_cases hkY : k = idxY
        · subst hkY; simp only [hk0, hk10, hkX, ↓reduceIte]
          have h1 : ¬ (i = baseIdx 0 ∧ j = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hij rfl
          have h2 : ¬ (i = j ∧ i.val < 10) := fun h => hij h.1
          have h3 : ¬ (i = idxX ∧ j = idxX) := by rintro ⟨rfl, rfl⟩; exact hij rfl
          rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
        · simp only [hk0, hk10, hkX, hkY, ↓reduceIte]
          have h1 : ¬ (i = baseIdx 0 ∧ j = baseIdx 0) := by rintro ⟨rfl, rfl⟩; exact hij rfl
          have h2 : ¬ (i = j ∧ i.val < 10) := fun h => hij h.1
          rw [if_neg h1, if_neg h2]
theorem ricci13_q0_offdiag (r : ℝ) {i j : Fin 13} (hij : i ≠ j) :
    ricci13 metricMat (q0 r) i j = 0 := by
  rw [ricci13_q0_split, ricci13_q0_T3, ricci13_q0_T4_offdiag r hij]
  have h1 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k i j) (q0 r) k = 0 :=
    Finset.sum_eq_zero fun k _ => coordDeriv_christoffel_kk_offdiag r hij k
  have h2 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k i k) (q0 r) j = 0 :=
    Finset.sum_eq_zero fun k _ => coordDeriv_christoffel_ik_offdiag r hij k
  have h3 : christoffel13 metricMat (q0 r) (baseIdx 0) i j = 0 := by
    rw [christoffel13_q0_zero, if_neg hij]
  rw [h1, h2, h3]
  ring
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciPos4

section Mod_ColbrookRicciPos5
namespace OMA.MO313888.Colbrook
open scoped BigOperators ContDiff Matrix Topology
open OMA.MO313888.RicciBounds
noncomputable section
lemma ricci13_q0_zero_nonneg (r : ℝ) :
    0 ≤ ricci13 metricMat (q0 r) (baseIdx 0) (baseIdx 0) := by
  have hU := U_pos r
  have hL := L_pos r
  have hv0 := v_nonneg r
  have hv1 := v_lt_one r
  have hq0_pos := q_pos r
  have hh0_pos := h_pos r
  have hdq0 := dq_nonneg r
  have hdh0 := dh_nonneg r
  have hwh_ne : wHoriz (q0 r) ≠ 0 := (wHoriz_pos (q0 r)).ne'
  have hwc_ne : wCent (q0 r) ≠ 0 := (wCent_pos (q0 r)).ne'
  have hr2U : r ^ 2 * (U r)⁻¹ = v r := by simp [v, div_eq_mul_inv]
  have h2qL : 2 * q r * (L r)⁻¹ = dq r := by simp [dq, div_eq_mul_inv]
  have h2hdh : 2 * h r * (dh r / (2 * h r)) = dh r := by field_simp [hh0_pos.ne']
  rw [ricci13_q0_split, ricci13_q0_T3]
  have hT3 : christoffel13 metricMat (q0 r) (baseIdx 0) (baseIdx 0) (baseIdx 0) = 0 := by
    rw [christoffel13_q0_zero]; simp
  rw [hT3, mul_zero, add_zero]
  have hT1 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k (baseIdx 0) (baseIdx 0)) (q0 r) k =
      9 * (U r)⁻¹ := by
    rw [sum_fin13_eq]
    have h0 : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) (baseIdx 0) (baseIdx 0)) (q0 r) (baseIdx 0) = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) (baseIdx 0) (baseIdx 0) (baseIdx 0) = 0
      rw [dGsub_zero_m]; simp only [↓reduceIte, sub_zero]
      rw [coordDeriv2_metricMat_00_00]; ring
    have hX : coordDeriv (fun y => christoffel13 metricMat y idxX (baseIdx 0) (baseIdx 0)) (q0 r) idxX = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX idxX (baseIdx 0) (baseIdx 0) = 0
      rw [dGsub_X_m]; simp [show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide]
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_zero_zero_ne r (by rintro ⟨h, _⟩; exact absurd h (by decide))]
      simp [show ¬idxX.val < 10 by decide]
    have hY : coordDeriv (fun y => christoffel13 metricMat y idxY (baseIdx 0) (baseIdx 0)) (q0 r) idxY = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxY idxY (baseIdx 0) (baseIdx 0) = 0
      rw [dGsub_YZ_m r (Or.inl rfl)]; simp
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_zero_zero_ne r (by rintro ⟨h, _⟩; exact absurd h (by decide))]
      simp [show ¬idxY.val < 10 by decide]
    have hZ : coordDeriv (fun y => christoffel13 metricMat y idxZ (baseIdx 0) (baseIdx 0)) (q0 r) idxZ = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxZ idxZ (baseIdx 0) (baseIdx 0) = 0
      rw [dGsub_YZ_m r (Or.inr rfl)]; simp
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_zero_zero_ne r (by rintro ⟨h, _⟩; exact absurd h (by decide))]
      simp [show ¬idxZ.val < 10 by decide]
    have hsph : ∑ k ∈ sphSet, coordDeriv (fun y => christoffel13 metricMat y k (baseIdx 0) (baseIdx 0)) (q0 r) k =
        9 * (U r)⁻¹ := by
      have hterm : ∀ k ∈ sphSet,
          coordDeriv (fun y => christoffel13 metricMat y k (baseIdx 0) (baseIdx 0)) (q0 r) k = (U r)⁻¹ := by
        intro k hk
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r k k (baseIdx 0) (baseIdx 0) = (U r)⁻¹
        rw [dGsub_sph_m r hk.2 hk.1, if_neg hk.2, if_pos rfl, christoffel13_q0_zero]
        simp only [↓reduceIte, mul_zero, sub_zero, diagG, hk.2, hk.1, wSph_q0_inv]
        rw [ddg_q0_zero_sph r hk.2 hk.1 (baseIdx 0) k,
          ddg_q0_zero_zero_ne r (by rintro ⟨h, _⟩; exact hk.2 h)]
        simp only [and_self, or_true, ↓reduceIte, hk.1, hk.2, ne_eq, not_false_eq_true]
        have hid := wAxisPrime_id r
        have hpow := U_rpow_half_mul_neg_three_halves r
        calc (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) *
              ((2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)) + (2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)) -
                (-(U r) ^ (-(3 : ℝ) / 2) + 2 * r ^ 2 * wAxisPrime r))
            = (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) *
              ((2 * r ^ 2 * wAxisPrime r + 2 * wAxis (q0 r)) + (U r) ^ (-(3 : ℝ) / 2)) := by ring
          _ = (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) * ((U r) ^ (-(3 : ℝ) / 2) + (U r) ^ (-(3 : ℝ) / 2)) := by
                rw [hid]
          _ = (U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(3 : ℝ) / 2) := by ring
          _ = (U r)⁻¹ := hpow
      rw [Finset.sum_congr rfl hterm]; simp [card_sphSet]
    rw [h0, hX, hY, hZ, hsph]; ring
  have hT2 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k (baseIdx 0) k) (q0 r) (baseIdx 0) =
      9 * ((1 / 2 : ℝ) * (2 * r ^ 2 - 1) * ((U r) ^ 2)⁻¹ - (1 / 2 : ℝ) * r ^ 2 * ((U r) ^ 2)⁻¹) +
      2 * ((U r)⁻¹ * q r * (2 * v r * (1 + q r + (L r)⁻¹) - 1) - 2 * v r * (U r)⁻¹ * (q r) ^ 2) +
      ((U r)⁻¹ * h r * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) - 2 * v r * (U r)⁻¹ * (h r) ^ 2) := by
    rw [sum_fin13_eq]
    have h0 : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) (baseIdx 0) (baseIdx 0)) (q0 r) (baseIdx 0) = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) (baseIdx 0) (baseIdx 0) (baseIdx 0) = 0
      rw [dGsub_zero_m]; simp only [↓reduceIte, sub_zero]
      rw [coordDeriv2_metricMat_00_00]; ring
    have hsph : ∑ k ∈ sphSet, coordDeriv (fun y => christoffel13 metricMat y k (baseIdx 0) k) (q0 r) (baseIdx 0) =
        9 * ((1 / 2 : ℝ) * (2 * r ^ 2 - 1) * ((U r) ^ 2)⁻¹ - (1 / 2 : ℝ) * r ^ 2 * ((U r) ^ 2)⁻¹) := by
      have hterm : ∀ k ∈ sphSet,
          coordDeriv (fun y => christoffel13 metricMat y k (baseIdx 0) k) (q0 r) (baseIdx 0) =
            (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * ((U r) ^ 2)⁻¹ - (1 / 2 : ℝ) * r ^ 2 * ((U r) ^ 2)⁻¹ := by
        intro k hk
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r (baseIdx 0) k (baseIdx 0) k = _
        rw [dGsub_zero_m, if_neg hk.2, if_pos hk.1, christoffel13_q0_sph r hk.2 hk.1,
          if_pos (Or.inl ⟨rfl, rfl⟩)]
        simp only [diagG, hk.2, hk.1, ↓reduceIte, wSph_q0_inv]
        rw [ddg_q0_sph_sph r hk.2 hk.1 (baseIdx 0) (baseIdx 0),
          ddg_q0_zero_sph r hk.2 hk.1 k (baseIdx 0)]
        simp only [and_self, ↓reduceIte, Ne.symm hk.2, false_and, add_zero, true_or]
        have hpow := U_rpow_half_mul_neg_five_halves r
        calc (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) *
              ((2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2) + (2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)) -
                (2 * r ^ 2 * wAxisPrime r + wAxis (q0 r))) -
            -r * (U r)⁻¹ * (-(1 / 2 : ℝ) * r * (U r)⁻¹)
            = (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * ((U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(5 : ℝ) / 2)) -
              (1 / 2 : ℝ) * r ^ 2 * ((U r) ^ 2)⁻¹ := by ring
          _ = (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * ((U r) ^ 2)⁻¹ -
              (1 / 2 : ℝ) * r ^ 2 * ((U r) ^ 2)⁻¹ := by rw [hpow]
      rw [Finset.sum_congr rfl hterm]; simp [card_sphSet]; ring
    have hX : coordDeriv (fun y => christoffel13 metricMat y idxX (baseIdx 0) idxX) (q0 r) (baseIdx 0) =
        (U r)⁻¹ * q r * (2 * v r * (1 + q r + (L r)⁻¹) - 1) - 2 * v r * (U r)⁻¹ * (q r) ^ 2 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) idxX (baseIdx 0) idxX = _
      rw [dGsub_zero_m]; simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
        true_or, ↓reduceIte, diagG]
      rw [christoffel13_q0_X, if_pos (Or.inl ⟨rfl, rfl⟩)]
      rw [ddg_q0_X r (baseIdx 0) (baseIdx 0),
        ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide)]
      simp only [and_self, ↓reduceIte, add_sub_cancel_right]
      rw [← hr2U]; field_simp [hwh_ne, hU.ne']
    have hY : coordDeriv (fun y => christoffel13 metricMat y idxY (baseIdx 0) idxY) (q0 r) (baseIdx 0) =
        (U r)⁻¹ * q r * (2 * v r * (1 + q r + (L r)⁻¹) - 1) - 2 * v r * (U r)⁻¹ * (q r) ^ 2 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) idxY (baseIdx 0) idxY = _
      rw [dGsub_zero_m]; simp only [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
        show idxY ≠ idxX by decide, or_true, ↓reduceIte, diagG]
      rw [christoffel13_q0_Y, if_pos (Or.inl ⟨rfl, rfl⟩)]
      rw [ddg_q0_Y r (baseIdx 0) (baseIdx 0),
        ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide)]
      simp only [and_self, ↓reduceIte, show baseIdx 0 ≠ idxX by decide, add_zero]
      rw [← hr2U]; field_simp [hwh_ne, hU.ne']; ring
    have hZ : coordDeriv (fun y => christoffel13 metricMat y idxZ (baseIdx 0) idxZ) (q0 r) (baseIdx 0) =
        (U r)⁻¹ * h r * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) - 2 * v r * (U r)⁻¹ * (h r) ^ 2 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) idxZ (baseIdx 0) idxZ = _
      rw [dGsub_zero_m]; simp only [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
        show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide, or_self, ↓reduceIte, diagG]
      rw [christoffel13_q0_Z, if_pos (Or.inl ⟨rfl, rfl⟩)]
      rw [ddg_q0_Z r (baseIdx 0) (baseIdx 0),
        ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide)]
      simp only [and_self, ↓reduceIte, add_sub_cancel_right]
      rw [← hr2U]; field_simp [hwc_ne, hU.ne']
    rw [h0, hsph, hX, hY, hZ]; ring
  have hT4 : ∑ k : Fin 13, ∑ l : Fin 13,
      christoffel13 metricMat (q0 r) k (baseIdx 0) l * christoffel13 metricMat (q0 r) l (baseIdx 0) k =
      9 * ((1 / 4 : ℝ) * v r * (U r)⁻¹) + 2 * (v r * (U r)⁻¹ * (q r) ^ 2) +
        v r * (U r)⁻¹ * (h r) ^ 2 := by
    rw [sum_fin13_eq]
    have h0 : ∑ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) (baseIdx 0) l *
        christoffel13 metricMat (q0 r) l (baseIdx 0) (baseIdx 0) = 0 := by
      apply Finset.sum_eq_zero; intro l _
      rw [christoffel13_q0_zero]; simp
    have hsph : ∑ k ∈ sphSet, ∑ l : Fin 13, christoffel13 metricMat (q0 r) k (baseIdx 0) l *
        christoffel13 metricMat (q0 r) l (baseIdx 0) k = 9 * ((1 / 4 : ℝ) * v r * (U r)⁻¹) := by
      have hterm : ∀ k ∈ sphSet, ∑ l : Fin 13, christoffel13 metricMat (q0 r) k (baseIdx 0) l *
          christoffel13 metricMat (q0 r) l (baseIdx 0) k = (1 / 4 : ℝ) * v r * (U r)⁻¹ := by
        intro k hk
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) k (baseIdx 0) l *
            christoffel13 metricMat (q0 r) l (baseIdx 0) k =
            if l = k then (1 / 4 : ℝ) * v r * (U r)⁻¹ else 0 := by
          intro l
          rw [christoffel13_q0_sph r hk.2 hk.1]
          by_cases hlk : l = k
          · rw [if_pos hlk, hlk, if_pos (Or.inl ⟨rfl, rfl⟩), christoffel13_q0_sph r hk.2 hk.1,
              if_pos (Or.inl ⟨rfl, rfl⟩)]
            rw [← hr2U]; ring
          · rw [if_neg hlk]
            have : ¬ ((baseIdx 0 = baseIdx 0 ∧ l = k) ∨ (l = baseIdx 0 ∧ baseIdx 0 = k)) := by
              rintro (⟨_, h⟩ | ⟨_, h⟩)
              · exact hlk h
              · exact hk.2 h.symm
            rw [if_neg this, zero_mul]
        simp_rw [hl]; simp
      rw [Finset.sum_congr rfl hterm]; simp [card_sphSet]
    have hX : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxX (baseIdx 0) l *
        christoffel13 metricMat (q0 r) l (baseIdx 0) idxX = v r * (U r)⁻¹ * (q r) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxX (baseIdx 0) l *
          christoffel13 metricMat (q0 r) l (baseIdx 0) idxX =
          if l = idxX then v r * (U r)⁻¹ * (q r) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_X]
        by_cases hlx : l = idxX
        · rw [if_pos hlx, hlx, if_pos (Or.inl ⟨rfl, rfl⟩), christoffel13_q0_X,
            if_pos (Or.inl ⟨rfl, rfl⟩), ← hr2U]; ring
        · rw [if_neg hlx]
          have h1 : ¬ ((baseIdx 0 = baseIdx 0 ∧ l = idxX) ∨ (l = baseIdx 0 ∧ baseIdx 0 = idxX)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact hlx h
            · exact absurd h (by decide)
          have h2 : ¬ ((baseIdx 0 = idxY ∧ l = idxZ) ∨ (baseIdx 0 = idxZ ∧ l = idxY)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hY : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxY (baseIdx 0) l *
        christoffel13 metricMat (q0 r) l (baseIdx 0) idxY = v r * (U r)⁻¹ * (q r) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxY (baseIdx 0) l *
          christoffel13 metricMat (q0 r) l (baseIdx 0) idxY =
          if l = idxY then v r * (U r)⁻¹ * (q r) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_Y]
        by_cases hly : l = idxY
        · rw [if_pos hly, hly, if_pos (Or.inl ⟨rfl, rfl⟩), christoffel13_q0_Y,
            if_pos (Or.inl ⟨rfl, rfl⟩), ← hr2U]; ring
        · rw [if_neg hly]
          have h1 : ¬ ((baseIdx 0 = baseIdx 0 ∧ l = idxY) ∨ (l = baseIdx 0 ∧ baseIdx 0 = idxY)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact hly h
            · exact absurd h (by decide)
          have h2 : ¬ ((baseIdx 0 = idxX ∧ l = idxZ) ∨ (baseIdx 0 = idxZ ∧ l = idxX)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hZ : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxZ (baseIdx 0) l *
        christoffel13 metricMat (q0 r) l (baseIdx 0) idxZ = v r * (U r)⁻¹ * (h r) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxZ (baseIdx 0) l *
          christoffel13 metricMat (q0 r) l (baseIdx 0) idxZ =
          if l = idxZ then v r * (U r)⁻¹ * (h r) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_Z]
        by_cases hlz : l = idxZ
        · rw [if_pos hlz, hlz, if_pos (Or.inl ⟨rfl, rfl⟩), christoffel13_q0_Z,
            if_pos (Or.inl ⟨rfl, rfl⟩), ← hr2U]; ring
        · rw [if_neg hlz]
          have h1 : ¬ ((baseIdx 0 = baseIdx 0 ∧ l = idxZ) ∨ (l = baseIdx 0 ∧ baseIdx 0 = idxZ)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact hlz h
            · exact absurd h (by decide)
          have h2 : ¬ ((baseIdx 0 = idxX ∧ l = idxY) ∨ (baseIdx 0 = idxY ∧ l = idxX)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    rw [h0, hsph, hX, hY, hZ]; ring
  rw [hT1, hT2, hT4]
  have hrad := radial_ricci_pos (m := 1) (p := 9) (by omega) (by omega) r
  have h2r2_eq : (2 * r ^ 2 - 1) * ((U r) ^ 2)⁻¹ = (U r)⁻¹ * (2 * v r - (U r)⁻¹) := by
    field_simp [hU.ne']; rw [← hr2U]; field_simp [hU.ne']
  have hr2_eq : r ^ 2 * ((U r) ^ 2)⁻¹ = (U r)⁻¹ * v r := by
    field_simp [hU.ne']; rw [← hr2U]; field_simp [hU.ne']
  have hsimp_eq :
      9 * (U r)⁻¹ -
        (9 * ((1 / 2 : ℝ) * (2 * r ^ 2 - 1) * ((U r) ^ 2)⁻¹ - (1 / 2 : ℝ) * r ^ 2 * ((U r) ^ 2)⁻¹) +
          2 * ((U r)⁻¹ * q r * (2 * v r * (1 + q r + (L r)⁻¹) - 1) - 2 * v r * (U r)⁻¹ * (q r) ^ 2) +
          ((U r)⁻¹ * h r * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) - 2 * v r * (U r)⁻¹ * (h r) ^ 2)) -
        (9 * ((1 / 4 : ℝ) * v r * (U r)⁻¹) + 2 * (v r * (U r)⁻¹ * (q r) ^ 2) + v r * (U r)⁻¹ * (h r) ^ 2) =
      (U r)⁻¹ * (9 * (1 + (1 / 2 : ℝ) * (U r)⁻¹ - (3 / 4 : ℝ) * v r) +
        2 * (q r * (1 - 2 * v r) - (q r) ^ 2 * v r - dq r * v r) +
        (h r * (1 - 2 * v r) - (h r) ^ 2 * v r - dh r * v r)) := by
    have hq_exp : q r * (2 * v r * (1 + q r + (L r)⁻¹)) =
        2 * q r * v r + 2 * (q r) ^ 2 * v r + dq r * v r := by
      rw [← h2qL]; ring
    have hh_exp : h r * (2 * v r * (1 + h r + dh r / (2 * h r))) =
        2 * h r * v r + 2 * (h r) ^ 2 * v r + dh r * v r := by
      field_simp [hh0_pos.ne']
    have hq_rw : (U r)⁻¹ * q r * (2 * v r * (1 + q r + (L r)⁻¹) - 1) =
        (U r)⁻¹ * (q r * (2 * v r * (1 + q r + (L r)⁻¹)) - q r) := by ring
    have hh_rw : (U r)⁻¹ * h r * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) =
        (U r)⁻¹ * (h r * (2 * v r * (1 + h r + dh r / (2 * h r))) - h r) := by ring
    rw [hq_rw, hh_rw, hq_exp, hh_exp]
    have h9 : (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * ((U r) ^ 2)⁻¹ - (1 / 2 : ℝ) * r ^ 2 * ((U r) ^ 2)⁻¹ =
        (1 / 2 : ℝ) * (U r)⁻¹ * (v r - (U r)⁻¹) := by
      rw [← hr2U]; field_simp [hU.ne']; ring
    rw [h9]
    ring
  rw [hsimp_eq]
  refine mul_nonneg (inv_nonneg.mpr hU.le) ?_
  have h1 : 1 / 4 ≤ 1 + (1 / 2 : ℝ) * (U r)⁻¹ - (3 / 4 : ℝ) * v r := by
    have : 0 ≤ (U r)⁻¹ := inv_nonneg.mpr hU.le
    linarith
  have h2 : -(q r + (q r) ^ 2 + dq r) ≤ q r * (1 - 2 * v r) - (q r) ^ 2 * v r - dq r * v r := by
    nlinarith
  have h3 : -(h r + (h r) ^ 2 + dh r) ≤ h r * (1 - 2 * v r) - (h r) ^ 2 * v r - dh r * v r := by
    nlinarith
  have hrad' : 0 < (9 : ℝ) / 4 - 2 * (q r + (q r) ^ 2 + dq r) - (h r + (h r) ^ 2 + dh r) := by
    simpa using hrad
  linarith
private lemma sum_sph_dG_ii (r : ℝ) {i : Fin 13} (_hi10 : ¬ i.val < 10)
    (coeff gii : ℝ)
    (hG0 : christoffel13 metricMat (q0 r) (baseIdx 0) i i = r * (U r)⁻¹ * coeff * gii)
    (hddg : ∀ k : Fin 13, k ∈ sphSet →
      coordDeriv (fun y => coordDeriv (fun z => metricMat z i i) y k) (q0 r) k =
        -2 * (U r)⁻¹ * coeff * gii)
    (hddg_ik : ∀ k : Fin 13, k ∈ sphSet →
      coordDeriv (fun y => coordDeriv (fun z => metricMat z i k) y i) (q0 r) k = 0) :
    ∑ k ∈ sphSet, coordDeriv (fun y => christoffel13 metricMat y k i i) (q0 r) k =
      9 * (U r)⁻¹ * coeff * gii := by
  have hterm : ∀ k ∈ sphSet,
      coordDeriv (fun y => christoffel13 metricMat y k i i) (q0 r) k =
        (U r)⁻¹ * coeff * gii := by
    intro k hk
    have hk' := hk
    simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    rw [coordDeriv_christoffel13_q0]
    change _ - dGsub r k k i i = _
    rw [dGsub_sph_m r hk'.2 hk'.1, if_neg hk'.2, if_pos rfl, hG0]
    rw [hddg_ik k hk, hddg k hk]
    simp only [diagG, hk'.2, hk'.1, ↓reduceIte, wSph_q0_inv]
    have hpow := U_rpow_half_mul_neg_three_halves r
    have hwa := wAxis_mul_r_sq r
    have hU := U_pos r
    have hpow2 : (U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hU]; norm_num
    calc (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) * (0 + 0 - (-2 * (U r)⁻¹ * coeff * gii)) -
          (U r) ^ ((1 : ℝ) / 2) * r * wAxis (q0 r) * (r * (U r)⁻¹ * coeff * gii)
        = (U r) ^ ((1 : ℝ) / 2) * (U r)⁻¹ * coeff * gii * (1 - r ^ 2 * wAxis (q0 r)) := by ring
      _ = (U r) ^ ((1 : ℝ) / 2) * (U r)⁻¹ * coeff * gii * (U r) ^ (-(1 : ℝ) / 2) := by
            rw [hwa]; ring
      _ = ((U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(1 : ℝ) / 2)) * ((U r)⁻¹ * coeff * gii) := by ring
      _ = (U r)⁻¹ * coeff * gii := by rw [hpow2, one_mul]
  rw [Finset.sum_congr rfl hterm]; simp [card_sphSet]; ring
lemma ricci13_q0_X_nonneg (r : ℝ) :
    0 ≤ ricci13 metricMat (q0 r) idxX idxX := by
  have hU := U_pos r
  have hL := L_pos r
  have hwh_pos := wHoriz_pos (q0 r)
  have hr2U : r ^ 2 * (U r)⁻¹ = v r := by simp [v, div_eq_mul_inv]
  have h2qL : 2 * q r * (L r)⁻¹ = dq r := by simp [dq, div_eq_mul_inv]
  rw [ricci13_q0_split, ricci13_q0_T3]
  have hG0 : christoffel13 metricMat (q0 r) (baseIdx 0) idxX idxX =
      r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 := by
    rw [christoffel13_q0_zero]; simp [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide]
  rw [hG0]
  have hT1 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k idxX idxX) (q0 r) k =
      -(U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 * (2 * v r * (1 + q r + (L r)⁻¹) - 1) +
        9 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 := by
    rw [sum_fin13_eq]
    have h0 : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) idxX idxX) (q0 r) (baseIdx 0) =
        -(U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 * (2 * v r * (1 + q r + (L r)⁻¹) - 1) := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) (baseIdx 0) idxX idxX = _
      rw [dGsub_zero_m]; simp only [↓reduceIte, sub_zero, diagG, inv_one, mul_one]
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_X r (baseIdx 0) (baseIdx 0)]
      simp only [and_self, ↓reduceIte]; rw [← hr2U]; ring
    have hsph := sum_sph_dG_ii r (show ¬idxX.val < 10 by decide) (q r) ((wHoriz (q0 r)) ^ 2) hG0
      (fun k hk => by
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [ddg_q0_X r k k]
        simp [hk.2, hk.1])
      (fun k hk => ddg_q0_eq_zero_of_cross r (by
          intro h; subst h; simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact absurd hk.1 (by decide))
        (by rintro ⟨h, _⟩; exact absurd h (by decide))
        (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)) idxX k)
    have hX : coordDeriv (fun y => christoffel13 metricMat y idxX idxX idxX) (q0 r) idxX = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX idxX idxX idxX = 0
      rw [dGsub_X_m]; simp only [show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide, ↓reduceIte, sub_zero]
      rw [ddg_q0_X r idxX idxX]
      simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide, and_false, false_and, ↓reduceIte]
      ring
    have hY : coordDeriv (fun y => christoffel13 metricMat y idxY idxX idxX) (q0 r) idxY = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxY idxY idxX idxX = 0
      rw [dGsub_YZ_m r (Or.inl rfl)]; simp
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_X r idxY idxY]
      simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide]
    have hZ : coordDeriv (fun y => christoffel13 metricMat y idxZ idxX idxX) (q0 r) idxZ = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxZ idxZ idxX idxX = 0
      rw [dGsub_YZ_m r (Or.inr rfl)]; simp
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_X r idxZ idxZ]
      simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide]
    rw [h0, hsph, hX, hY, hZ]; ring
  have hT2 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k idxX k) (q0 r) idxX = 0 := by
    rw [sum_fin13_eq]
    have h0 : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) idxX (baseIdx 0)) (q0 r) idxX = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX (baseIdx 0) idxX (baseIdx 0) = 0
      rw [dGsub_X_m]; simp only [show baseIdx 0 ≠ idxY by decide, show baseIdx 0 ≠ idxZ by decide, ↓reduceIte, sub_zero]
      rw [ddg_q0_zero_zero_ne r (by rintro ⟨h, _⟩; exact absurd h (by decide))]
      simp only [show ¬idxX.val < 10 by decide, and_false, false_and, ↓reduceIte]
      ring
    have hsph : ∑ k ∈ sphSet, coordDeriv (fun y => christoffel13 metricMat y k idxX k) (q0 r) idxX = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX k idxX k = 0
      rw [dGsub_X_m]
      have hkY : k ≠ idxY := fun h => by rw [h] at hk; simp [idxY] at hk
      have hkZ : k ≠ idxZ := fun h => by rw [h] at hk; simp [idxZ] at hk
      simp only [hkY, hkZ, ↓reduceIte, sub_zero]
      rw [ddg_q0_sph_sph r hk.2 hk.1 idxX idxX]
      simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide, and_false,
        show idxX ≠ k from fun h => by rw [← h] at hk; exact absurd hk.1 (by simp [idxX]),
        false_and, ↓reduceIte, add_zero]
      ring
    have hX : coordDeriv (fun y => christoffel13 metricMat y idxX idxX idxX) (q0 r) idxX = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX idxX idxX idxX = 0
      rw [dGsub_X_m]; simp only [show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide, ↓reduceIte, sub_zero]
      rw [ddg_q0_X r idxX idxX]
      simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide, and_false, false_and, ↓reduceIte]
      ring
    have hY : coordDeriv (fun y => christoffel13 metricMat y idxY idxX idxY) (q0 r) idxX =
        (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX idxY idxX idxY = _
      rw [dGsub_X_m]; simp only [↓reduceIte, diagG, show idxY ≠ baseIdx 0 by decide,
        show ¬idxY.val < 10 by decide, show idxY ≠ idxX by decide, or_true]
      rw [christoffel13_q0_Z]
      simp only [show ¬((idxX = baseIdx 0 ∧ idxY = idxZ) ∨ (idxY = baseIdx 0 ∧ idxX = idxZ)) by decide,
        ↓reduceIte, show (idxX = idxX ∧ idxY = idxY) ∨ (idxX = idxY ∧ idxY = idxX) by simp]
      rw [ddg_q0_Y r idxX idxX]
      simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide, and_self,
        true_and, and_false, false_and, true_or, ↓reduceIte, zero_add, add_sub_cancel_right]
      ring
    have hZ : coordDeriv (fun y => christoffel13 metricMat y idxZ idxX idxZ) (q0 r) idxX =
        -(1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX idxZ idxX idxZ = _
      rw [dGsub_X_m]; simp only [show idxZ ≠ idxY by decide, ↓reduceIte, diagG,
        show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
        show idxZ ≠ idxX by decide, or_self]
      rw [christoffel13_q0_Y]
      simp only [show ¬((idxX = baseIdx 0 ∧ idxZ = idxY) ∨ (idxZ = baseIdx 0 ∧ idxX = idxY)) by decide,
        ↓reduceIte, show (idxX = idxX ∧ idxZ = idxZ) ∨ (idxX = idxZ ∧ idxZ = idxX) by simp]
      rw [ddg_q0_Z r idxX idxX]
      simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide, and_self,
        true_and, and_false, false_and, true_or, ↓reduceIte]
      ring
    rw [h0, hsph, hX, hY, hZ]; ring
  have hT4 : ∑ k : Fin 13, ∑ l : Fin 13,
      christoffel13 metricMat (q0 r) k idxX l * christoffel13 metricMat (q0 r) l idxX k =
      -2 * v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 +
        (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
    rw [sum_fin13_eq]
    have h0 : ∑ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) idxX l *
        christoffel13 metricMat (q0 r) l idxX (baseIdx 0) =
        -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) idxX l *
          christoffel13 metricMat (q0 r) l idxX (baseIdx 0) =
          if l = idxX then -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_zero]
        by_cases hlx : l = idxX
        · rw [if_pos hlx, hlx]
          simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
            ↓reduceIte, christoffel13_q0_X, true_or, or_true, and_self]
          rw [← hr2U]; ring
        · rw [if_neg hlx]
          have hne : ¬ (idxX = l) := Ne.symm hlx
          simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
            hne, ↓reduceIte, zero_mul]
      simp_rw [hl]; simp
    have hsph : ∑ k ∈ sphSet, ∑ l : Fin 13, christoffel13 metricMat (q0 r) k idxX l *
        christoffel13 metricMat (q0 r) l idxX k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      apply Finset.sum_eq_zero; intro l _
      rw [christoffel13_q0_sph r hk.2 hk.1]
      have : ¬ ((idxX = baseIdx 0 ∧ l = k) ∨ (l = baseIdx 0 ∧ idxX = k)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h (by decide)
        · rw [← h] at hk; exact absurd hk.1 (by simp [idxX])
      rw [if_neg this, zero_mul]
    have hX : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxX idxX l *
        christoffel13 metricMat (q0 r) l idxX idxX =
        -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxX idxX l *
          christoffel13 metricMat (q0 r) l idxX idxX =
          if l = baseIdx 0 then -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_X]
        by_cases hl0 : l = baseIdx 0
        · rw [if_pos hl0, hl0, if_pos (Or.inr ⟨rfl, rfl⟩), christoffel13_q0_zero]
          simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
            true_or, or_true, ↓reduceIte]; rw [← hr2U]; ring
        · rw [if_neg hl0]
          have h1 : ¬ ((idxX = baseIdx 0 ∧ l = idxX) ∨ (l = baseIdx 0 ∧ idxX = idxX)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h (by decide)
            · exact hl0 h
          have h2 : ¬ ((idxX = idxY ∧ l = idxZ) ∨ (idxX = idxZ ∧ l = idxY)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hY : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxY idxX l *
        christoffel13 metricMat (q0 r) l idxX idxY =
        (1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxY idxX l *
          christoffel13 metricMat (q0 r) l idxX idxY =
          if l = idxZ then (1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ else 0 := by
        intro l
        rw [christoffel13_q0_Y]
        by_cases hlz : l = idxZ
        · rw [if_pos hlz, hlz,
            if_neg (show ¬((idxX = baseIdx 0 ∧ idxZ = idxY) ∨ (idxZ = baseIdx 0 ∧ idxX = idxY)) by decide),
            if_pos (Or.inl ⟨rfl, rfl⟩), christoffel13_q0_Z]
          simp only [show ¬((idxX = baseIdx 0 ∧ idxY = idxZ) ∨ (idxY = baseIdx 0 ∧ idxX = idxZ)) by decide,
            ↓reduceIte, show (idxX = idxX ∧ idxY = idxY) ∨ (idxX = idxY ∧ idxY = idxX) by simp]
          simp only [true_and, and_self, true_or, ↓reduceIte]; ring
        · rw [if_neg hlz]
          have h1 : ¬ ((idxX = baseIdx 0 ∧ l = idxY) ∨ (l = baseIdx 0 ∧ idxX = idxY)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          have h2 : ¬ ((idxX = idxX ∧ l = idxZ) ∨ (idxX = idxZ ∧ l = idxX)) := by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact hlz h
            · exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hZ : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxZ idxX l *
        christoffel13 metricMat (q0 r) l idxX idxZ =
        (1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxZ idxX l *
          christoffel13 metricMat (q0 r) l idxX idxZ =
          if l = idxY then (1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ else 0 := by
        intro l
        rw [christoffel13_q0_Z]
        by_cases hly : l = idxY
        · rw [if_pos hly, hly,
            if_neg (show ¬((idxX = baseIdx 0 ∧ idxY = idxZ) ∨ (idxY = baseIdx 0 ∧ idxX = idxZ)) by decide),
            if_pos (Or.inl ⟨rfl, rfl⟩), christoffel13_q0_Y]
          simp only [show ¬((idxX = baseIdx 0 ∧ idxZ = idxY) ∨ (idxZ = baseIdx 0 ∧ idxX = idxY)) by decide,
            ↓reduceIte, show (idxX = idxX ∧ idxZ = idxZ) ∨ (idxX = idxZ ∧ idxZ = idxX) by simp]
          simp only [true_and, and_self, true_or, ↓reduceIte]; ring
        · rw [if_neg hly]
          have h1 : ¬ ((idxX = baseIdx 0 ∧ l = idxZ) ∨ (l = baseIdx 0 ∧ idxX = idxZ)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          have h2 : ¬ ((idxX = idxX ∧ l = idxY) ∨ (idxX = idxY ∧ l = idxX)) := by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact hly h
            · exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    rw [h0, hsph, hX, hY, hZ]; ring
  rw [hT1, hT2, hT4]
  have hwc_rel : (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r))⁻¹) ^ 2 =
      (wHoriz (q0 r)) ^ 2 * (U r)⁻¹ * q r := by
    have h1 := wCent_sq_div_wHoriz_sq_sq r
    have hwh_ne : (wHoriz (q0 r)) ^ 2 ≠ 0 := pow_ne_zero 2 hwh_pos.ne'
    have := congrArg (fun x => x * (wHoriz (q0 r)) ^ 2) h1
    rw [div_eq_mul_inv] at this
    field_simp [hwh_ne] at this ⊢
    nlinarith [this]
  have hsimp_eq :
      -(U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 * (2 * v r * (1 + q r + (L r)⁻¹) - 1) +
        9 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 - 0 +
        (-(9 / 2 : ℝ) * r * (U r)⁻¹ - 2 * r * (U r)⁻¹ * q r - r * (U r)⁻¹ * h r) *
          (r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2) -
        (-2 * v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 +
          (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) =
      (wHoriz (q0 r)) ^ 2 * (U r)⁻¹ *
        (((9 : ℝ) + 1) * q r - ((2 + (9 : ℝ) / 2 + A 1 r) * q r + dq r) * v r - q r / 2) := by
    have hwc_rel' : (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ = (wHoriz (q0 r)) ^ 2 * (U r)⁻¹ * q r := by
      rw [← inv_pow]; exact hwc_rel
    have hA1 : A 1 r = 2 * q r + h r := by unfold A; push_cast; ring
    rw [hA1]
    have hwc_half : (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ =
        (1 / 2 : ℝ) * ((wHoriz (q0 r)) ^ 2 * (U r)⁻¹ * q r) := by
      have := congrArg ((1 / 2 : ℝ) * ·) hwc_rel'; linarith
    rw [hwc_half, ← h2qL, ← hr2U]; ring
  rw [hsimp_eq]
  have hhor := horizontal_ricci_pos (m := 1) (p := 9) (by omega) (by omega) r
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hU.le)) (by linarith)
lemma ricci13_q0_Y_nonneg (r : ℝ) :
    0 ≤ ricci13 metricMat (q0 r) idxY idxY := by
  have hU := U_pos r
  have hL := L_pos r
  have hwh_pos := wHoriz_pos (q0 r)
  have hr2U : r ^ 2 * (U r)⁻¹ = v r := by simp [v, div_eq_mul_inv]
  have h2qL : 2 * q r * (L r)⁻¹ = dq r := by simp [dq, div_eq_mul_inv]
  rw [ricci13_q0_split, ricci13_q0_T3]
  have hG0 : christoffel13 metricMat (q0 r) (baseIdx 0) idxY idxY =
      r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 := by
    rw [christoffel13_q0_zero]; simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide]
  rw [hG0]
  have hT1 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k idxY idxY) (q0 r) k =
      -(U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 * (2 * v r * (1 + q r + (L r)⁻¹) - 1) +
        9 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 -
        (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
    rw [sum_fin13_eq]
    have h0 : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) idxY idxY) (q0 r) (baseIdx 0) =
        -(U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 * (2 * v r * (1 + q r + (L r)⁻¹) - 1) := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) (baseIdx 0) idxY idxY = _
      rw [dGsub_zero_m]; simp only [↓reduceIte, sub_zero, diagG, inv_one, mul_one]
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_Y r (baseIdx 0) (baseIdx 0)]
      simp only [and_self, ↓reduceIte, show baseIdx 0 ≠ idxX by decide, false_and, add_zero]; rw [← hr2U]
      ring
    have hsph := sum_sph_dG_ii r (show ¬idxY.val < 10 by decide) (q r) ((wHoriz (q0 r)) ^ 2) hG0
      (fun k hk => by
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [ddg_q0_Y r k k]
        simp [hk.2, hk.1, show k ≠ idxX from fun h => by rw [h] at hk; exact absurd hk.1 (by simp [idxX])])
      (fun k hk => ddg_q0_eq_zero_of_cross r (by
          intro h; subst h; simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact absurd hk.1 (by decide))
        (by rintro ⟨h, _⟩; exact absurd h (by decide))
        (by rintro (⟨_, h⟩ | ⟨h, _⟩)
            · simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [h] at hk; simp [idxZ] at hk
            · exact absurd h (by decide)) idxY k)
    have hX : coordDeriv (fun y => christoffel13 metricMat y idxX idxY idxY) (q0 r) idxX =
        -(wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX idxX idxY idxY = _
      rw [dGsub_X_m]; simp only [show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide,
        ↓reduceIte, sub_zero, diagG, show idxX ≠ baseIdx 0 by decide,
        show ¬idxX.val < 10 by decide, true_or]
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_Y r idxX idxX]
      simp only [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide, and_self,
        true_and, and_false, false_and, true_or, ↓reduceIte, zero_add, add_sub_cancel_right]
      ring
    have hY : coordDeriv (fun y => christoffel13 metricMat y idxY idxY idxY) (q0 r) idxY = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxY idxY idxY idxY = 0
      rw [dGsub_YZ_m r (Or.inl rfl)]; simp
      rw [ddg_q0_Y r idxY idxY]
      simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide, show idxY ≠ idxX by decide]
    have hZ : coordDeriv (fun y => christoffel13 metricMat y idxZ idxY idxY) (q0 r) idxZ = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxZ idxZ idxY idxY = 0
      rw [dGsub_YZ_m r (Or.inr rfl)]; simp
      rw [ddg_q0_YZ r idxY idxZ]
      simp [show idxY ≠ idxX by decide, show idxZ ≠ baseIdx 0 by decide,
        show idxY ≠ baseIdx 0 by decide, show idxZ ≠ idxX by decide]
      rw [ddg_q0_Y r idxZ idxZ]
      simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide, show idxZ ≠ idxX by decide]
    rw [h0, hsph, hX, hY, hZ]; ring
  have hT2 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k idxY k) (q0 r) idxY = 0 := by
    apply Finset.sum_eq_zero; intro k _
    rw [coordDeriv_christoffel13_q0]
    change _ - dGsub r idxY k idxY k = 0
    rw [dGsub_YZ_m r (Or.inl rfl), sub_zero]
    have hcancel : ∀ a b : ℝ, a + b - b = a := fun a b => by ring
    rw [hcancel]
    have hddg : coordDeriv (fun y => coordDeriv (fun z => metricMat z k k) y idxY) (q0 r) idxY = 0 := by
      rw [coordDeriv2_metricMat_q0]
      simp only [and_self, ↓reduceIte]
      by_cases hk0 : k = baseIdx 0
      · subst hk0; simp [show ¬idxY.val < 10 by decide]
      · by_cases hk10 : k.val < 10
        · simp [hk0, hk10, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
            show idxY ≠ k from fun h => by rw [← h] at hk10; simp [idxY] at hk10]
        · by_cases hkX : k = idxX
          · subst hkX; simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide, show ¬idxX.val < 10 by decide]
          · by_cases hkY : k = idxY
            · subst hkY; simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
                show idxY ≠ idxX by decide]
            · simp [hk0, hk10, hkX, hkY, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide]
    rw [hddg, mul_zero]
  have hT4 : ∑ k : Fin 13, ∑ l : Fin 13,
      christoffel13 metricMat (q0 r) k idxY l * christoffel13 metricMat (q0 r) l idxY k =
      -2 * v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 -
        (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r))⁻¹) ^ 2 := by
    rw [sum_fin13_eq]
    have h0 : ∑ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) idxY l *
        christoffel13 metricMat (q0 r) l idxY (baseIdx 0) =
        -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) idxY l *
          christoffel13 metricMat (q0 r) l idxY (baseIdx 0) =
          if l = idxY then -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_zero]
        by_cases hly : l = idxY
        · rw [if_pos hly, hly]
          simp only [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
            ↓reduceIte, christoffel13_q0_Y, or_true, and_self]
          rw [← hr2U]; ring
        · rw [if_neg hly]
          have hne : ¬ (idxY = l) := Ne.symm hly
          simp only [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
            hne, ↓reduceIte, zero_mul]
      simp_rw [hl]; simp
    have hsph : ∑ k ∈ sphSet, ∑ l : Fin 13, christoffel13 metricMat (q0 r) k idxY l *
        christoffel13 metricMat (q0 r) l idxY k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      apply Finset.sum_eq_zero; intro l _
      rw [christoffel13_q0_sph r hk.2 hk.1]
      have : ¬ ((idxY = baseIdx 0 ∧ l = k) ∨ (l = baseIdx 0 ∧ idxY = k)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h (by decide)
        · rw [← h] at hk; exact absurd hk.1 (by simp [idxY])
      rw [if_neg this, zero_mul]
    have hX : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxX idxY l *
        christoffel13 metricMat (q0 r) l idxY idxX =
        -(1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxX idxY l *
          christoffel13 metricMat (q0 r) l idxY idxX =
          if l = idxZ then -(1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ else 0 := by
        intro l
        rw [christoffel13_q0_X]
        by_cases hlz : l = idxZ
        · rw [if_pos hlz, hlz,
            if_neg (show ¬((idxY = baseIdx 0 ∧ idxZ = idxX) ∨ (idxZ = baseIdx 0 ∧ idxY = idxX)) by decide),
            if_pos (Or.inl ⟨rfl, rfl⟩), christoffel13_q0_Z]
          simp only [show ¬((idxY = baseIdx 0 ∧ idxX = idxZ) ∨ (idxX = baseIdx 0 ∧ idxY = idxZ)) by decide,
            ↓reduceIte, show (idxY = idxX ∧ idxX = idxY) ∨ (idxY = idxY ∧ idxX = idxX) by simp]
          simp only [true_and, and_self, true_or, or_true, ↓reduceIte]; ring
        · rw [if_neg hlz]
          have h1 : ¬ ((idxY = baseIdx 0 ∧ l = idxX) ∨ (l = baseIdx 0 ∧ idxY = idxX)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          have h2 : ¬ ((idxY = idxY ∧ l = idxZ) ∨ (idxY = idxZ ∧ l = idxY)) := by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact hlz h
            · exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hY : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxY idxY l *
        christoffel13 metricMat (q0 r) l idxY idxY =
        -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxY idxY l *
          christoffel13 metricMat (q0 r) l idxY idxY =
          if l = baseIdx 0 then -v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_Y]
        by_cases hl0 : l = baseIdx 0
        · rw [if_pos hl0, hl0, if_pos (Or.inr ⟨rfl, rfl⟩), christoffel13_q0_zero]
          simp only [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
            true_or, or_true, ↓reduceIte]; rw [← hr2U]; ring
        · rw [if_neg hl0]
          have h1 : ¬ ((idxY = baseIdx 0 ∧ l = idxY) ∨ (l = baseIdx 0 ∧ idxY = idxY)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h (by decide)
            · exact hl0 h
          have h2 : ¬ ((idxY = idxX ∧ l = idxZ) ∨ (idxY = idxZ ∧ l = idxX)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hZ : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxZ idxY l *
        christoffel13 metricMat (q0 r) l idxY idxZ =
        -(1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxZ idxY l *
          christoffel13 metricMat (q0 r) l idxY idxZ =
          if l = idxX then -(1 / 4 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ else 0 := by
        intro l
        rw [christoffel13_q0_Z]
        by_cases hlx : l = idxX
        · rw [if_pos hlx, hlx,
            if_neg (show ¬((idxY = baseIdx 0 ∧ idxX = idxZ) ∨ (idxX = baseIdx 0 ∧ idxY = idxZ)) by decide),
            if_pos (Or.inr ⟨rfl, rfl⟩), christoffel13_q0_X]
          simp only [show ¬((idxY = baseIdx 0 ∧ idxZ = idxX) ∨ (idxZ = baseIdx 0 ∧ idxY = idxX)) by decide,
            ↓reduceIte, show (idxY = idxY ∧ idxZ = idxZ) ∨ (idxY = idxZ ∧ idxZ = idxY) by simp]
          simp only [true_and, and_self, true_or, or_true, ↓reduceIte]; ring
        · rw [if_neg hlx]
          have h1 : ¬ ((idxY = baseIdx 0 ∧ l = idxZ) ∨ (l = baseIdx 0 ∧ idxY = idxZ)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          have h2 : ¬ ((idxY = idxX ∧ l = idxY) ∨ (idxY = idxY ∧ l = idxX)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact absurd h (by decide)
            · exact hlx h
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    rw [h0, hsph, hX, hY, hZ]; ring
  rw [hT1, hT2, hT4]
  have hwc_rel : (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r))⁻¹) ^ 2 =
      (wHoriz (q0 r)) ^ 2 * (U r)⁻¹ * q r := by
    have h1 := wCent_sq_div_wHoriz_sq_sq r
    have hwh_ne : (wHoriz (q0 r)) ^ 2 ≠ 0 := pow_ne_zero 2 hwh_pos.ne'
    have := congrArg (fun x => x * (wHoriz (q0 r)) ^ 2) h1
    rw [div_eq_mul_inv] at this
    field_simp [hwh_ne] at this ⊢
    nlinarith [this]
  have hsimp_eq :
      -(U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 * (2 * v r * (1 + q r + (L r)⁻¹) - 1) +
        9 * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2 -
        (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r))⁻¹) ^ 2 - 0 +
        (-(9 / 2 : ℝ) * r * (U r)⁻¹ - 2 * r * (U r)⁻¹ * q r - r * (U r)⁻¹ * h r) *
          (r * (U r)⁻¹ * q r * (wHoriz (q0 r)) ^ 2) -
        (-2 * v r * (U r)⁻¹ * (q r) ^ 2 * (wHoriz (q0 r)) ^ 2 -
          (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) =
      (wHoriz (q0 r)) ^ 2 * (U r)⁻¹ *
        (((9 : ℝ) + 1) * q r - ((2 + (9 : ℝ) / 2 + A 1 r) * q r + dq r) * v r - q r / 2) := by
    have hA1 : A 1 r = 2 * q r + h r := by unfold A; push_cast; ring
    rw [hA1]
    have hwc_half : (1 / 2 : ℝ) * (wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹ =
        (1 / 2 : ℝ) * ((wHoriz (q0 r)) ^ 2 * (U r)⁻¹ * q r) := by
      have hinv_eq : ((wHoriz (q0 r)) ^ 2)⁻¹ = ((wHoriz (q0 r))⁻¹) ^ 2 := by rw [inv_pow]
      rw [hinv_eq]
      have := congrArg ((1 / 2 : ℝ) * ·) hwc_rel; linarith
    rw [hwc_half, hwc_rel, ← h2qL, ← hr2U]; ring
  simp only [inv_pow] at hsimp_eq ⊢
  rw [hsimp_eq]
  have hhor := horizontal_ricci_pos (m := 1) (p := 9) (by omega) (by omega) r
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hU.le)) (by linarith)
lemma ricci13_q0_Z_nonneg (r : ℝ) :
    0 ≤ ricci13 metricMat (q0 r) idxZ idxZ := by
  have hU := U_pos r
  have hh0_pos := h_pos r
  have hwc_pos := wCent_pos (q0 r)
  have hr2U : r ^ 2 * (U r)⁻¹ = v r := by simp [v, div_eq_mul_inv]
  have h2hdh : 2 * h r * (dh r / (2 * h r)) = dh r := by field_simp [hh0_pos.ne']
  rw [ricci13_q0_split, ricci13_q0_T3]
  have hG0 : christoffel13 metricMat (q0 r) (baseIdx 0) idxZ idxZ =
      r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 := by
    rw [christoffel13_q0_zero]; simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide, show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide]
  rw [hG0]
  have hT1 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k idxZ idxZ) (q0 r) k =
      -(U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) +
        9 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 := by
    rw [sum_fin13_eq]
    have h0 : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) idxZ idxZ) (q0 r) (baseIdx 0) =
        -(U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r (baseIdx 0) (baseIdx 0) idxZ idxZ = _
      rw [dGsub_zero_m]; simp only [↓reduceIte, sub_zero, diagG, inv_one, mul_one]
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_Z r (baseIdx 0) (baseIdx 0)]
      simp only [and_self, ↓reduceIte]; rw [← hr2U]; ring
    have hsph := sum_sph_dG_ii r (show ¬idxZ.val < 10 by decide) (h r) ((wCent (q0 r)) ^ 2) hG0
      (fun k hk => by
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [ddg_q0_Z r k k]
        simp [hk.2, hk.1])
      (fun k hk => ddg_q0_eq_zero_of_cross r (by
          intro h; subst h; simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact absurd hk.1 (by decide))
        (by rintro ⟨h, _⟩; exact absurd h (by decide))
        (by rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact absurd h (by decide)
            · simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [h] at hk; simp [idxY] at hk) idxZ k)
    have hX : coordDeriv (fun y => christoffel13 metricMat y idxX idxZ idxZ) (q0 r) idxX = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxX idxX idxZ idxZ = 0
      rw [dGsub_X_m]; simp [show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide]
      rw [ddg_q0_eq_zero_of_cross r (by decide) (by decide) (by decide),
        ddg_q0_Z r idxX idxX]
      simp [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide]
    have hY : coordDeriv (fun y => christoffel13 metricMat y idxY idxZ idxZ) (q0 r) idxY = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxY idxY idxZ idxZ = 0
      rw [dGsub_YZ_m r (Or.inl rfl)]; simp
      rw [ddg_q0_ZY r idxZ idxY]
      simp [show idxY ≠ idxX by decide, show idxZ ≠ baseIdx 0 by decide,
        show idxY ≠ baseIdx 0 by decide, show idxZ ≠ idxX by decide]
      rw [ddg_q0_Z r idxY idxY]
      simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide]
    have hZ : coordDeriv (fun y => christoffel13 metricMat y idxZ idxZ idxZ) (q0 r) idxZ = 0 := by
      rw [coordDeriv_christoffel13_q0]
      change _ - dGsub r idxZ idxZ idxZ idxZ = 0
      rw [dGsub_YZ_m r (Or.inr rfl)]; simp
      rw [ddg_q0_Z r idxZ idxZ]
      simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide]
    rw [h0, hsph, hX, hY, hZ]; ring
  have hT2 : ∑ k : Fin 13, coordDeriv (fun y => christoffel13 metricMat y k idxZ k) (q0 r) idxZ = 0 := by
    apply Finset.sum_eq_zero; intro k _
    rw [coordDeriv_christoffel13_q0]
    change _ - dGsub r idxZ k idxZ k = 0
    rw [dGsub_YZ_m r (Or.inr rfl), sub_zero]
    have hcancel : ∀ a b : ℝ, a + b - b = a := fun a b => by ring
    rw [hcancel]
    have hddg : coordDeriv (fun y => coordDeriv (fun z => metricMat z k k) y idxZ) (q0 r) idxZ = 0 := by
      rw [coordDeriv2_metricMat_q0]
      simp only [and_self, ↓reduceIte]
      by_cases hk0 : k = baseIdx 0
      · subst hk0; simp [show ¬idxZ.val < 10 by decide]
      · by_cases hk10 : k.val < 10
        · simp [hk0, hk10, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
            show idxZ ≠ k from fun h => by rw [← h] at hk10; simp [idxZ] at hk10]
        · by_cases hkX : k = idxX
          · subst hkX; simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide, show ¬idxX.val < 10 by decide]
          · by_cases hkY : k = idxY
            · subst hkY; simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
                show ¬idxY.val < 10 by decide, show idxZ ≠ idxX by decide]
            · simp [hk0, hk10, hkX, hkY, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide]
    rw [hddg, mul_zero]
  have hT4 : ∑ k : Fin 13, ∑ l : Fin 13,
      christoffel13 metricMat (q0 r) k idxZ l * christoffel13 metricMat (q0 r) l idxZ k =
      -2 * v r * (U r)⁻¹ * (h r) ^ 2 * (wCent (q0 r)) ^ 2 -
        (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by
    rw [sum_fin13_eq]
    have h0 : ∑ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) idxZ l *
        christoffel13 metricMat (q0 r) l idxZ (baseIdx 0) =
        -v r * (U r)⁻¹ * (h r) ^ 2 * (wCent (q0 r)) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) idxZ l *
          christoffel13 metricMat (q0 r) l idxZ (baseIdx 0) =
          if l = idxZ then -v r * (U r)⁻¹ * (h r) ^ 2 * (wCent (q0 r)) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_zero]
        by_cases hlz : l = idxZ
        · rw [if_pos hlz, hlz]
          simp only [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
            show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide,
            ↓reduceIte, christoffel13_q0_Z, true_or, or_true, or_self, and_self]
          rw [← hr2U]; ring
        · rw [if_neg hlz]
          have hne : ¬ (idxZ = l) := Ne.symm hlz
          simp only [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
            hne, ↓reduceIte, zero_mul]
      simp_rw [hl]; simp
    have hsph : ∑ k ∈ sphSet, ∑ l : Fin 13, christoffel13 metricMat (q0 r) k idxZ l *
        christoffel13 metricMat (q0 r) l idxZ k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      apply Finset.sum_eq_zero; intro l _
      rw [christoffel13_q0_sph r hk.2 hk.1]
      have : ¬ ((idxZ = baseIdx 0 ∧ l = k) ∨ (l = baseIdx 0 ∧ idxZ = k)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h (by decide)
        · rw [← h] at hk; exact absurd hk.1 (by simp [idxZ])
      rw [if_neg this, zero_mul]
    have hX : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxX idxZ l *
        christoffel13 metricMat (q0 r) l idxZ idxX =
        -(1 / 4 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxX idxZ l *
          christoffel13 metricMat (q0 r) l idxZ idxX =
          if l = idxY then -(1 / 4 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_X]
        by_cases hly : l = idxY
        · rw [if_pos hly, hly,
            if_neg (show ¬((idxZ = baseIdx 0 ∧ idxY = idxX) ∨ (idxY = baseIdx 0 ∧ idxZ = idxX)) by decide),
            if_pos (Or.inr ⟨rfl, rfl⟩), christoffel13_q0_Y]
          simp only [show ¬((idxZ = baseIdx 0 ∧ idxX = idxY) ∨ (idxX = baseIdx 0 ∧ idxZ = idxY)) by decide,
            ↓reduceIte, show (idxZ = idxX ∧ idxX = idxZ) ∨ (idxZ = idxZ ∧ idxX = idxX) by simp]
          simp only [true_and, and_self, true_or, or_true, ↓reduceIte]; ring
        · rw [if_neg hly]
          have h1 : ¬ ((idxZ = baseIdx 0 ∧ l = idxX) ∨ (l = baseIdx 0 ∧ idxZ = idxX)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          have h2 : ¬ ((idxZ = idxY ∧ l = idxZ) ∨ (idxZ = idxZ ∧ l = idxY)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact absurd h (by decide)
            · exact hly h
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hY : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxY idxZ l *
        christoffel13 metricMat (q0 r) l idxZ idxY =
        -(1 / 4 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxY idxZ l *
          christoffel13 metricMat (q0 r) l idxZ idxY =
          if l = idxX then -(1 / 4 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_Y]
        by_cases hlx : l = idxX
        · rw [if_pos hlx, hlx,
            if_neg (show ¬((idxZ = baseIdx 0 ∧ idxX = idxY) ∨ (idxX = baseIdx 0 ∧ idxZ = idxY)) by decide),
            if_pos (Or.inr ⟨rfl, rfl⟩), christoffel13_q0_X]
          simp only [show ¬((idxZ = baseIdx 0 ∧ idxY = idxX) ∨ (idxY = baseIdx 0 ∧ idxZ = idxX)) by decide,
            ↓reduceIte, show (idxZ = idxY ∧ idxY = idxZ) ∨ (idxZ = idxZ ∧ idxY = idxY) by simp]
          simp only [true_and, and_self, true_or, or_true, ↓reduceIte]; ring
        · rw [if_neg hlx]
          have h1 : ¬ ((idxZ = baseIdx 0 ∧ l = idxY) ∨ (l = baseIdx 0 ∧ idxZ = idxY)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
          have h2 : ¬ ((idxZ = idxX ∧ l = idxZ) ∨ (idxZ = idxZ ∧ l = idxX)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact absurd h (by decide)
            · exact hlx h
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    have hZ : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxZ idxZ l *
        christoffel13 metricMat (q0 r) l idxZ idxZ =
        -v r * (U r)⁻¹ * (h r) ^ 2 * (wCent (q0 r)) ^ 2 := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) idxZ idxZ l *
          christoffel13 metricMat (q0 r) l idxZ idxZ =
          if l = baseIdx 0 then -v r * (U r)⁻¹ * (h r) ^ 2 * (wCent (q0 r)) ^ 2 else 0 := by
        intro l
        rw [christoffel13_q0_Z]
        by_cases hl0 : l = baseIdx 0
        · rw [if_pos hl0, hl0, if_pos (Or.inr ⟨rfl, rfl⟩), christoffel13_q0_zero]
          simp only [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
            show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide, true_or, or_true, or_self, ↓reduceIte]; rw [← hr2U]; ring
        · rw [if_neg hl0]
          have h1 : ¬ ((idxZ = baseIdx 0 ∧ l = idxZ) ∨ (l = baseIdx 0 ∧ idxZ = idxZ)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h (by decide)
            · exact hl0 h
          have h2 : ¬ ((idxZ = idxX ∧ l = idxY) ∨ (idxZ = idxY ∧ l = idxX)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
          rw [if_neg h1, if_neg h2, zero_mul]
      simp_rw [hl]; simp
    rw [h0, hsph, hX, hY, hZ]; ring
  rw [hT1, hT2, hT4]
  have hsimp_eq :
      -(U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) +
        9 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 - 0 +
        (-(9 / 2 : ℝ) * r * (U r)⁻¹ - 2 * r * (U r)⁻¹ * q r - r * (U r)⁻¹ * h r) *
          (r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2) -
        (-2 * v r * (U r)⁻¹ * (h r) ^ 2 * (wCent (q0 r)) ^ 2 -
          (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2) =
      (wCent (q0 r)) ^ 2 * (U r)⁻¹ *
        (((9 : ℝ) + 1) * h r - ((2 + (9 : ℝ) / 2 + A 1 r) * h r + dh r) * v r) +
        (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by
    have hh_exp : h r * (2 * v r * (1 + h r + dh r / (2 * h r))) =
        2 * h r * v r + 2 * (h r) ^ 2 * v r + dh r * v r := by
      field_simp [hh0_pos.ne']
    have hA1 : A 1 r = 2 * q r + h r := by unfold A; push_cast; ring
    rw [hA1]
    have : -(U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 * (2 * v r * (1 + h r + dh r / (2 * h r)) - 1) =
        -(U r)⁻¹ * (wCent (q0 r)) ^ 2 * (h r * (2 * v r * (1 + h r + dh r / (2 * h r))) - h r) := by ring
    rw [this, hh_exp]
    calc -(U r)⁻¹ * (wCent (q0 r)) ^ 2 * (2 * h r * v r + 2 * (h r) ^ 2 * v r + dh r * v r - h r) +
          9 * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2 - 0 +
          (-(9 / 2 : ℝ) * r * (U r)⁻¹ - 2 * r * (U r)⁻¹ * q r - r * (U r)⁻¹ * h r) *
            (r * (U r)⁻¹ * h r * (wCent (q0 r)) ^ 2) -
          (-2 * v r * (U r)⁻¹ * (h r) ^ 2 * (wCent (q0 r)) ^ 2 -
            (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2)
        = (wCent (q0 r)) ^ 2 * (U r)⁻¹ * (10 * h r - 2 * h r * v r - dh r * v r) -
          ((9 / 2 : ℝ) + 2 * q r + h r) * h r * (wCent (q0 r)) ^ 2 *
            (r * (U r)⁻¹ * (r * (U r)⁻¹)) +
          (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by ring
      _ = (wCent (q0 r)) ^ 2 * (U r)⁻¹ * (10 * h r - 2 * h r * v r - dh r * v r) -
          ((9 / 2 : ℝ) + 2 * q r + h r) * h r * (wCent (q0 r)) ^ 2 * (v r * (U r)⁻¹) +
          (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by
            have hstep : r * (U r)⁻¹ * (r * (U r)⁻¹) = v r * (U r)⁻¹ := by rw [← hr2U]; ring
            rw [hstep]
      _ = (wCent (q0 r)) ^ 2 * (U r)⁻¹ *
            ((9 + 1) * h r - ((2 + 9 / 2 + (2 * q r + h r)) * h r + dh r) * v r) +
          (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by ring
  rw [hsimp_eq]
  have hcent := central_ricci_pos (m := 1) (p := 9) (by omega) (by omega) r
  have h1 : 0 ≤ (wCent (q0 r)) ^ 2 * (U r)⁻¹ *
      (((9 : ℝ) + 1) * h r - ((2 + (9 : ℝ) / 2 + A 1 r) * h r + dh r) * v r) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hU.le)) (by linarith)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ((wCent (q0 r)) ^ 2 * ((wHoriz (q0 r)) ^ 2)⁻¹) ^ 2 := by positivity
  linarith
lemma ricci13_q0_sph_nonneg (r : ℝ) {s : Fin 13} (hs0 : s ≠ baseIdx 0) (hs10 : s.val < 10) :
    0 ≤ ricci13 metricMat (q0 r) s s := by
  have hU := U_pos r
  have hU1 := U_ge_one r
  have hwa_pos : 0 < wAxis (q0 r) := wAxis_pos (q0 r)
  have hq0_pos := q_pos r
  have hh0_pos := h_pos r
  have hwh_ne : wHoriz (q0 r) ≠ 0 := (wHoriz_pos (q0 r)).ne'
  have hwc_ne : wCent (q0 r) ≠ 0 := (wCent_pos (q0 r)).ne'
  have hG0_sph : christoffel13 metricMat (q0 r) (baseIdx 0) s s =
      r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2) := by
    rw [christoffel13_q0_zero]; simp [hs0, hs10]
  have hG0_le : r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) ≤ 1 :=
    r_mul_G0_sph_le_one r
  have hG0_nonneg : 0 ≤ r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) := by
    have hrpow_pos : 0 < (U r) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hU _
    nlinarith [sq_nonneg r]
  have hpow_3_2 : (U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(3 : ℝ) / 2) = (U r)⁻¹ :=
    U_rpow_half_mul_neg_three_halves r
  have hsX : s ≠ idxX := fun h => by rw [h] at hs10; simp [idxX] at hs10
  have hsY : s ≠ idxY := fun h => by rw [h] at hs10; simp [idxY] at hs10
  have hsZ : s ≠ idxZ := fun h => by rw [h] at hs10; simp [idxZ] at hs10
  have hric : ricci13 metricMat (q0 r) s s =
      (∑ k : Fin 13,
        (coordDeriv (fun y => christoffel13 metricMat y k s s) (q0 r) k -
         coordDeriv (fun y => christoffel13 metricMat y k s k) (q0 r) s)) +
      (-(9 / 2 : ℝ) * r * (U r)⁻¹ - 2 * r * (U r)⁻¹ * q r - r * (U r)⁻¹ * h r) *
        christoffel13 metricMat (q0 r) (baseIdx 0) s s -
      ∑ k : Fin 13, ∑ l : Fin 13,
        christoffel13 metricMat (q0 r) k s l * christoffel13 metricMat (q0 r) l s k := by
    rw [ricci13_q0_split, ricci13_q0_T3, ← Finset.sum_sub_distrib]
  rw [hric, hG0_sph]
  have hT12 : ∑ k : Fin 13,
      (coordDeriv (fun y => christoffel13 metricMat y k s s) (q0 r) k -
       coordDeriv (fun y => christoffel13 metricMat y k s k) (q0 r) s) =
      (r ^ 2 * wAxisPrime r + wAxis (q0 r) * (1 - (1 / 2 : ℝ) * r ^ 2 * (U r)⁻¹) +
        (1 / 2 : ℝ) * (U r) ^ (-(3 : ℝ) / 2) -
        (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2)) +
      8 * ((U r) ^ ((1 : ℝ) / 2) * wAxis (q0 r) *
        (1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))) + (U r)⁻¹) +
      (U r)⁻¹ * (2 * q r + h r) := by
    rw [sum_fin13_eq]
    have h0 : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) s s) (q0 r) (baseIdx 0) -
        coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) s (baseIdx 0)) (q0 r) s =
        r ^ 2 * wAxisPrime r + wAxis (q0 r) * (1 - (1 / 2 : ℝ) * r ^ 2 * (U r)⁻¹) +
          (1 / 2 : ℝ) * (U r) ^ (-(3 : ℝ) / 2) -
          (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2) := by
      have ha : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) s s) (q0 r) (baseIdx 0) =
          (1 / 2 : ℝ) * (2 * (2 * r ^ 2 * wAxisPrime r + wAxis (q0 r)) -
            (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2)) := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r (baseIdx 0) (baseIdx 0) s s = _
        rw [dGsub_zero_m]; simp only [↓reduceIte, sub_zero, diagG, inv_one, mul_one]
        rw [ddg_q0_sph_zero r hs0 hs10 s (baseIdx 0),
          ddg_q0_sph_sph r hs0 hs10 (baseIdx 0) (baseIdx 0)]
        simp only [true_and, and_self, true_or, or_true, or_self, ↓reduceIte, Ne.symm hs0, false_and, add_zero]
        ring
      have hb : coordDeriv (fun y => christoffel13 metricMat y (baseIdx 0) s (baseIdx 0)) (q0 r) s =
          (1 / 2 : ℝ) * (-(U r) ^ (-(3 : ℝ) / 2) + 2 * r ^ 2 * wAxisPrime r) +
            (1 / 2 : ℝ) * r ^ 2 * wAxis (q0 r) * (U r)⁻¹ := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r s (baseIdx 0) s (baseIdx 0) = _
        rw [dGsub_sph_m r hs0 hs10, if_pos rfl, christoffel13_q0_sph r hs0 hs10]
        simp only [true_and, or_false, ↓reduceIte, diagG, inv_one, mul_one]
        rw [ddg_q0_sph_zero r hs0 hs10 (baseIdx 0) s,
          ddg_q0_zero_zero_ne r (by rintro ⟨h, _⟩; exact hs0 h)]
        simp only [true_and, and_self, or_true, ↓reduceIte, hs0, hs10, ne_eq, not_false_eq_true]
        ring
      rw [ha, hb]; ring
    have hsph : ∑ k ∈ sphSet,
        (coordDeriv (fun y => christoffel13 metricMat y k s s) (q0 r) k -
         coordDeriv (fun y => christoffel13 metricMat y k s k) (q0 r) s) =
        8 * ((U r) ^ ((1 : ℝ) / 2) * wAxis (q0 r) *
          (1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))) + (U r)⁻¹) := by
      have hs_mem : s ∈ sphSet := by simp [sphSet, hs0, hs10]
      have hterm : ∀ k ∈ sphSet,
          coordDeriv (fun y => christoffel13 metricMat y k s s) (q0 r) k -
          coordDeriv (fun y => christoffel13 metricMat y k s k) (q0 r) s =
          if k = s then 0 else (U r) ^ ((1 : ℝ) / 2) * wAxis (q0 r) *
            (1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))) + (U r)⁻¹ := by
        intro k hk
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases hks : k = s
        · subst hks; simp
        · rw [if_neg hks]
          have ha : coordDeriv (fun y => christoffel13 metricMat y k s s) (q0 r) k =
              (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) * (2 * wAxis (q0 r) + (U r) ^ (-(3 : ℝ) / 2)) -
                (U r) ^ ((1 : ℝ) / 2) * r * wAxis (q0 r) *
                  (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) := by
            rw [coordDeriv_christoffel13_q0]
            change _ - dGsub r k k s s = _
            rw [dGsub_sph_m r hk.2 hk.1, if_neg hk.2, if_pos rfl, hG0_sph]
            simp only [diagG, hk.2, hk.1, ↓reduceIte, wSph_q0_inv]
            rw [ddg_q0_sph_ne r (Ne.symm hks) hs0 hs10 hk.2 hk.1 s k,
              ddg_q0_sph_sph r hs0 hs10 k k]
            simp only [true_and, and_self, true_or, or_true, or_self, hk.2, hk.1, hks, ↓reduceIte]
            ring
          have hb : coordDeriv (fun y => christoffel13 metricMat y k s k) (q0 r) s =
              (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) * (-(U r) ^ (-(3 : ℝ) / 2)) := by
            rw [coordDeriv_christoffel13_q0]
            change _ - dGsub r s k s k = _
            rw [dGsub_sph_m r hs0 hs10, if_neg hk.2, if_neg hks, sub_zero]
            simp only [diagG, hk.2, hk.1, ↓reduceIte, wSph_q0_inv]
            rw [ddg_q0_sph_sph r hk.2 hk.1 s s]
            simp only [hs0, hs10, hks, and_self, ↓reduceIte, Ne.symm hks, add_zero]
            ring
          rw [ha, hb]
          calc (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) * (2 * wAxis (q0 r) + (U r) ^ (-(3 : ℝ) / 2)) -
                (U r) ^ ((1 : ℝ) / 2) * r * wAxis (q0 r) *
                  (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) -
                (1 / 2 : ℝ) * (U r) ^ ((1 : ℝ) / 2) * (-(U r) ^ (-(3 : ℝ) / 2))
              = (U r) ^ ((1 : ℝ) / 2) * wAxis (q0 r) *
                  (1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))) +
                (U r) ^ ((1 : ℝ) / 2) * (U r) ^ (-(3 : ℝ) / 2) := by ring
            _ = (U r) ^ ((1 : ℝ) / 2) * wAxis (q0 r) *
                  (1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))) +
                (U r)⁻¹ := by rw [hpow_3_2]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hcard : (sphSet.filter (fun k => ¬ k = s)).card = 8 := by
        have hfilt : sphSet.filter (fun k => ¬ k = s) = sphSet.erase s := by
          ext k; simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem hs_mem, card_sphSet]
      simp [hcard]; ring
    have hX : coordDeriv (fun y => christoffel13 metricMat y idxX s s) (q0 r) idxX -
        coordDeriv (fun y => christoffel13 metricMat y idxX s idxX) (q0 r) s = (U r)⁻¹ * q r := by
      have ha : coordDeriv (fun y => christoffel13 metricMat y idxX s s) (q0 r) idxX = 0 := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r idxX idxX s s = 0
        rw [dGsub_X_m]; simp [show idxX ≠ idxY by decide, show idxX ≠ idxZ by decide]
        rw [ddg_q0_eq_zero_of_cross r hsX (by rintro ⟨_, h⟩; exact absurd h (by decide))
              (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hsY h; exact hsZ h]),
          ddg_q0_sph_sph r hs0 hs10 idxX idxX]
        simp [show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide, Ne.symm hsX]
      have hb : coordDeriv (fun y => christoffel13 metricMat y idxX s idxX) (q0 r) s =
          -(U r)⁻¹ * q r := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r s idxX s idxX = _
        rw [dGsub_sph_m r hs0 hs10, if_neg (show idxX ≠ baseIdx 0 by decide), if_neg (Ne.symm hsX),
          sub_zero]
        simp only [diagG, show idxX ≠ baseIdx 0 by decide, show ¬idxX.val < 10 by decide,
          true_or, ↓reduceIte]
        rw [ddg_q0_X r s s]
        simp only [hs0, hs10, hsX, and_self, ↓reduceIte, add_sub_cancel_right]
        field_simp [hwh_ne]
      rw [ha, hb]; ring
    have hY : coordDeriv (fun y => christoffel13 metricMat y idxY s s) (q0 r) idxY -
        coordDeriv (fun y => christoffel13 metricMat y idxY s idxY) (q0 r) s = (U r)⁻¹ * q r := by
      have ha : coordDeriv (fun y => christoffel13 metricMat y idxY s s) (q0 r) idxY = 0 := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r idxY idxY s s = 0
        rw [dGsub_YZ_m r (Or.inl rfl)]; simp
        rw [ddg_q0_eq_zero_of_cross r hsY (by rintro ⟨_, h⟩; exact absurd h (by decide))
              (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact absurd h (by decide); exact hsZ h]),
          ddg_q0_sph_sph r hs0 hs10 idxY idxY]
        simp [show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide, Ne.symm hsY]
      have hb : coordDeriv (fun y => christoffel13 metricMat y idxY s idxY) (q0 r) s =
          -(U r)⁻¹ * q r := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r s idxY s idxY = _
        rw [dGsub_sph_m r hs0 hs10, if_neg (show idxY ≠ baseIdx 0 by decide), if_neg (Ne.symm hsY),
          sub_zero]
        simp only [diagG, show idxY ≠ baseIdx 0 by decide, show ¬idxY.val < 10 by decide,
          show idxY ≠ idxX by decide, or_true, ↓reduceIte]
        rw [ddg_q0_Y r s s]
        simp only [hs0, hs10, hsX, and_self, false_and, add_zero, ↓reduceIte,
          add_sub_cancel_right]
        field_simp [hwh_ne]
      rw [ha, hb]; ring
    have hZ : coordDeriv (fun y => christoffel13 metricMat y idxZ s s) (q0 r) idxZ -
        coordDeriv (fun y => christoffel13 metricMat y idxZ s idxZ) (q0 r) s = (U r)⁻¹ * h r := by
      have ha : coordDeriv (fun y => christoffel13 metricMat y idxZ s s) (q0 r) idxZ = 0 := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r idxZ idxZ s s = 0
        rw [dGsub_YZ_m r (Or.inr rfl)]; simp
        rw [ddg_q0_eq_zero_of_cross r hsZ (by rintro ⟨_, h⟩; exact absurd h (by decide))
              (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hsY h; exact absurd h (by decide)]),
          ddg_q0_sph_sph r hs0 hs10 idxZ idxZ]
        simp [show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide, Ne.symm hsZ]
      have hb : coordDeriv (fun y => christoffel13 metricMat y idxZ s idxZ) (q0 r) s =
          -(U r)⁻¹ * h r := by
        rw [coordDeriv_christoffel13_q0]
        change _ - dGsub r s idxZ s idxZ = _
        rw [dGsub_sph_m r hs0 hs10, if_neg (show idxZ ≠ baseIdx 0 by decide), if_neg (Ne.symm hsZ),
          sub_zero]
        simp only [diagG, show idxZ ≠ baseIdx 0 by decide, show ¬idxZ.val < 10 by decide,
          show idxZ ≠ idxX by decide, show idxZ ≠ idxY by decide, or_self, ↓reduceIte]
        rw [ddg_q0_Z r s s]
        simp only [hs0, hs10, and_self, ↓reduceIte, add_sub_cancel_right]
        field_simp [hwc_ne]
      rw [ha, hb]; ring
    rw [h0, hsph, hX, hY, hZ]; ring
  have hT4 : ∑ k : Fin 13, ∑ l : Fin 13,
      christoffel13 metricMat (q0 r) k s l * christoffel13 metricMat (q0 r) l s k =
      -r * (U r)⁻¹ * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) := by
    rw [sum_fin13_eq]
    have h0 : ∑ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) s l *
        christoffel13 metricMat (q0 r) l s (baseIdx 0) =
        -(1 / 2 : ℝ) * r * (U r)⁻¹ *
          (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) := by
      have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) (baseIdx 0) s l *
          christoffel13 metricMat (q0 r) l s (baseIdx 0) =
          if l = s then -(1 / 2 : ℝ) * r * (U r)⁻¹ *
            (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) else 0 := by
        intro l
        rw [christoffel13_q0_zero]
        by_cases hls : l = s
        · rw [if_pos hls, hls]
          simp only [hs0, hs10, ↓reduceIte, christoffel13_q0_sph r hs0 hs10, or_true, and_self]
          ring
        · rw [if_neg hls]
          have hne : ¬ (s = l) := Ne.symm hls
          simp only [hs0, hs10, hne, ↓reduceIte, zero_mul]
      simp_rw [hl]; simp
    have hsph : ∑ k ∈ sphSet, ∑ l : Fin 13, christoffel13 metricMat (q0 r) k s l *
        christoffel13 metricMat (q0 r) l s k =
        -(1 / 2 : ℝ) * r * (U r)⁻¹ *
          (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) := by
      have hs_mem : s ∈ sphSet := by simp [sphSet, hs0, hs10]
      have hterm : ∀ k ∈ sphSet, ∑ l : Fin 13, christoffel13 metricMat (q0 r) k s l *
          christoffel13 metricMat (q0 r) l s k =
          if k = s then -(1 / 2 : ℝ) * r * (U r)⁻¹ *
            (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) else 0 := by
        intro k hk
        simp only [sphSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases hks : k = s
        · subst hks; rw [if_pos rfl]
          have hl : ∀ l : Fin 13, christoffel13 metricMat (q0 r) k k l *
              christoffel13 metricMat (q0 r) l k k =
              if l = baseIdx 0 then -(1 / 2 : ℝ) * r * (U r)⁻¹ *
                (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) else 0 := by
            intro l
            rw [christoffel13_q0_sph r hk.2 hk.1]
            by_cases hl0 : l = baseIdx 0
            · rw [if_pos hl0, hl0, if_pos (Or.inr ⟨rfl, rfl⟩), christoffel13_q0_zero]
              simp only [hk.2, hk.1, ↓reduceIte]
            · rw [if_neg hl0]
              have : ¬ ((k = baseIdx 0 ∧ l = k) ∨ (l = baseIdx 0 ∧ k = k)) := by
                rintro (⟨h, _⟩ | ⟨h, _⟩)
                · exact hk.2 h
                · exact hl0 h
              rw [if_neg this, zero_mul]
          simp_rw [hl]; simp
        · rw [if_neg hks]
          apply Finset.sum_eq_zero; intro l _
          rw [christoffel13_q0_sph r hk.2 hk.1]
          have : ¬ ((s = baseIdx 0 ∧ l = k) ∨ (l = baseIdx 0 ∧ s = k)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hs0 h
            · exact hks h.symm
          rw [if_neg this, zero_mul]
      rw [Finset.sum_congr rfl hterm]; simp [hs_mem]
    have hX : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxX s l *
        christoffel13 metricMat (q0 r) l s idxX = 0 := by
      apply Finset.sum_eq_zero; intro l _
      rw [christoffel13_q0_X]
      have h1 : ¬ ((s = baseIdx 0 ∧ l = idxX) ∨ (l = baseIdx 0 ∧ s = idxX)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hs0 h; exact hsX h]
      have h2 : ¬ ((s = idxY ∧ l = idxZ) ∨ (s = idxZ ∧ l = idxY)) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hsY h; exact hsZ h]
      rw [if_neg h1, if_neg h2, zero_mul]
    have hY : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxY s l *
        christoffel13 metricMat (q0 r) l s idxY = 0 := by
      apply Finset.sum_eq_zero; intro l _
      rw [christoffel13_q0_Y]
      have h1 : ¬ ((s = baseIdx 0 ∧ l = idxY) ∨ (l = baseIdx 0 ∧ s = idxY)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hs0 h; exact hsY h]
      have h2 : ¬ ((s = idxX ∧ l = idxZ) ∨ (s = idxZ ∧ l = idxX)) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hsX h; exact hsZ h]
      rw [if_neg h1, if_neg h2, zero_mul]
    have hZ : ∑ l : Fin 13, christoffel13 metricMat (q0 r) idxZ s l *
        christoffel13 metricMat (q0 r) l s idxZ = 0 := by
      apply Finset.sum_eq_zero; intro l _
      rw [christoffel13_q0_Z]
      have h1 : ¬ ((s = baseIdx 0 ∧ l = idxZ) ∨ (l = baseIdx 0 ∧ s = idxZ)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hs0 h; exact hsZ h]
      have h2 : ¬ ((s = idxX ∧ l = idxY) ∨ (s = idxY ∧ l = idxX)) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hsX h; exact hsY h]
      rw [if_neg h1, if_neg h2, zero_mul]
    rw [h0, hsph, hX, hY, hZ]; ring
  rw [hT12, hT4]
  have hterm0 : -(1 / 2 : ℝ) * (U r)⁻¹ ≤
      r ^ 2 * wAxisPrime r + wAxis (q0 r) * (1 - (1 / 2 : ℝ) * r ^ 2 * (U r)⁻¹) +
        (1 / 2 : ℝ) * (U r) ^ (-(3 : ℝ) / 2) -
        (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2) := by
    have hwp : r ^ 2 * wAxisPrime r = (1 / 2 : ℝ) * (U r) ^ (-(3 : ℝ) / 2) - wAxis (q0 r) := by
      linarith [wAxisPrime_id r]
    have hU5 : (U r) ^ (-(5 : ℝ) / 2) * U r = (U r) ^ (-(3 : ℝ) / 2) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (U r)]
      rw [← Real.rpow_add hU]; norm_num
    have heq : r ^ 2 * wAxisPrime r + wAxis (q0 r) * (1 - (1 / 2 : ℝ) * r ^ 2 * (U r)⁻¹) +
        (1 / 2 : ℝ) * (U r) ^ (-(3 : ℝ) / 2) -
        (1 / 2 : ℝ) * (2 * r ^ 2 - 1) * (U r) ^ (-(5 : ℝ) / 2) =
        (3 / 2 : ℝ) * (U r) ^ (-(5 : ℝ) / 2) -
          (1 / 2 : ℝ) * (r ^ 2 * wAxis (q0 r)) * (U r)⁻¹ := by
      have h2r : (2 * r ^ 2 - 1) = 2 * U r - 3 := by simp [U]; ring
      rw [hwp, h2r]
      calc (1 / 2 : ℝ) * (U r) ^ (-(3 : ℝ) / 2) - wAxis (q0 r) +
            wAxis (q0 r) * (1 - (1 / 2 : ℝ) * r ^ 2 * (U r)⁻¹) +
            (1 / 2 : ℝ) * (U r) ^ (-(3 : ℝ) / 2) -
            (1 / 2 : ℝ) * (2 * U r - 3) * (U r) ^ (-(5 : ℝ) / 2)
          = (U r) ^ (-(3 : ℝ) / 2) - ((U r) ^ (-(5 : ℝ) / 2) * U r) +
              (3 / 2 : ℝ) * (U r) ^ (-(5 : ℝ) / 2) -
              (1 / 2 : ℝ) * (r ^ 2 * wAxis (q0 r)) * (U r)⁻¹ := by ring
        _ = (3 / 2 : ℝ) * (U r) ^ (-(5 : ℝ) / 2) -
              (1 / 2 : ℝ) * (r ^ 2 * wAxis (q0 r)) * (U r)⁻¹ := by rw [hU5]; ring
    rw [heq]
    have hpos5 : 0 ≤ (U r) ^ (-(5 : ℝ) / 2) := (Real.rpow_pos_of_pos hU _).le
    have hr2wA_le : r ^ 2 * wAxis (q0 r) ≤ 1 := by
      have : 0 ≤ (1 / 2 : ℝ) * r ^ 2 * (U r) ^ (-(3 : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (Real.rpow_pos_of_pos hU _).le
      linarith [hG0_le]
    have hinv_pos : 0 ≤ (U r)⁻¹ := inv_nonneg.mpr hU.le
    nlinarith [mul_le_mul_of_nonneg_right hr2wA_le hinv_pos]
  have hwa_term : 0 ≤ 8 * ((U r) ^ ((1 : ℝ) / 2) * wAxis (q0 r) *
      (1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)))) := by
    have hpow_pos : 0 ≤ (U r) ^ ((1 : ℝ) / 2) := (Real.rpow_pos_of_pos hU _).le
    have hprod : 0 ≤ (U r) ^ ((1 : ℝ) / 2) * wAxis (q0 r) := mul_nonneg hpow_pos hwa_pos.le
    have hsub : 0 ≤ 1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2)) := by
      linarith
    nlinarith [mul_nonneg hprod hsub]
  have hxyz_nonneg : 0 ≤ (U r)⁻¹ * (2 * q r + h r) *
      (1 - r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hU.le) (by linarith)) (by linarith)
  have hinv_pos : 0 ≤ (U r)⁻¹ := inv_nonneg.mpr hU.le
  have hG0_bound : -(7 / 2 : ℝ) * (U r)⁻¹ ≤
      -(7 / 2 : ℝ) * (U r)⁻¹ * (r * (r * wAxis (q0 r) + (1 / 2 : ℝ) * r * (U r) ^ (-(3 : ℝ) / 2))) := by
    nlinarith [mul_le_mul_of_nonneg_left hG0_le hinv_pos]
  linarith
lemma ricci13_q0_diag_nonneg (r : ℝ) (i : Fin 13) :
    0 ≤ ricci13 metricMat (q0 r) i i := by
  by_cases h0 : i = baseIdx 0
  · subst h0; exact ricci13_q0_zero_nonneg r
  · by_cases h10 : i.val < 10
    · exact ricci13_q0_sph_nonneg r h0 h10
    · by_cases hX : i = idxX
      · subst hX; exact ricci13_q0_X_nonneg r
      · by_cases hY : i = idxY
        · subst hY; exact ricci13_q0_Y_nonneg r
        · have hZ : i = idxZ := by
            have hX' : i.val ≠ 10 := fun h => hX (Fin.ext h)
            have hY' : i.val ≠ 11 := fun h => hY (Fin.ext h)
            exact Fin.ext (show i.val = 12 by omega)
          subst hZ; exact ricci13_q0_Z_nonneg r
theorem ricci13_metricMat_nonneg (q v : E13) :
    0 ≤ ∑ i : Fin 13, ∑ j : Fin 13, ricci13 metricMat q i j * v i * v j := by
  apply ricci13_quadForm_nonneg_of_q0
  intro r _hr w
  refine Finset.sum_nonneg fun i _ => ?_
  have hi : ∑ j : Fin 13, ricci13 metricMat (q0 r) i j * w i * w j =
      ricci13 metricMat (q0 r) i i * w i * w i := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [ricci13_q0_offdiag r (Ne.symm hji), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hi]
  have := ricci13_q0_diag_nonneg r i
  nlinarith [sq_nonneg (w i)]
end
end OMA.MO313888.Colbrook
end Mod_ColbrookRicciPos5

section Mod_DisproofU
namespace OMA.MO313888.Colbrook
open Bundle Manifold OMA.S_mo_313888
open scoped BigOperators Bundle ContDiff
universe u
structure ColbrookMU : Type u where
  down : ColbrookM
instance : TopologicalSpace ColbrookMU.{u} :=
  TopologicalSpace.induced ColbrookMU.down inferInstance
def colbrookHomeomorphU : ColbrookMU.{u} ≃ₜ E13 where
  toFun p := p.down.val
  invFun x := ⟨⟨x⟩⟩
  left_inv p := by rcases p with ⟨⟨x⟩⟩; rfl
  right_inv _ := rfl
  continuous_toFun := colbrookHomeomorph.continuous.comp continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr colbrookHomeomorph.symm.continuous
def colbrookDownHomeo : ColbrookMU.{u} ≃ₜ ColbrookM where
  toFun := ColbrookMU.down
  invFun := ColbrookMU.mk
  left_inv p := by cases p; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
instance : SecondCountableTopology ColbrookMU.{u} :=
  colbrookHomeomorphU.secondCountableTopology
instance : T1Space ColbrookMU.{u} where
  t1 x := by
    have heq : ({x} : Set ColbrookMU.{u}) = colbrookHomeomorphU ⁻¹' {colbrookHomeomorphU x} := by
      ext y; rcases x with ⟨⟨a⟩⟩; rcases y with ⟨⟨b⟩⟩; simp [colbrookHomeomorphU]
    rw [heq]
    exact isClosed_singleton.preimage colbrookHomeomorphU.continuous
instance : RegularSpace ColbrookMU.{u} :=
  colbrookHomeomorphU.isInducing.regularSpace
def globalChartU : OpenPartialHomeomorph ColbrookMU.{u} E13 :=
  colbrookHomeomorphU.toOpenPartialHomeomorph
instance : ChartedSpace E13 ColbrookMU.{u} where
  atlas := {globalChartU}
  chartAt _ := globalChartU
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _
instance : IsManifold 𝓘(ℝ, E13) ∞ ColbrookMU.{u} where
  compatible := by
    rintro e₁ e₂ he₁ he₂
    simp only [atlas] at he₁ he₂
    subst he₁; subst he₂
    have hrefl : globalChartU.{u}.symm ≫ₕ globalChartU.{u} = OpenPartialHomeomorph.refl E13 := by
      ext x <;> simp [globalChartU, colbrookHomeomorphU]
    rw [hrefl]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, E13)).id_mem
noncomputable def metricTensorTangentU (p : ColbrookMU.{u}) :
    TangentSpace 𝓘(ℝ, E13) p →L[ℝ] TangentSpace 𝓘(ℝ, E13) p →L[ℝ] ℝ :=
  metricTensor p.down.val
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def colbrookRiemannianMetricU :
    ContMDiffRiemannianMetric 𝓘(ℝ, E13) ∞ E13 (fun p : ColbrookMU.{u} ↦ TangentSpace 𝓘(ℝ, E13) p) where
  inner := metricTensorTangentU
  symm p v w := metricTensor_symm p.down.val v w
  pos p v hv := metricTensor_self_pos p.down.val v hv
  isVonNBounded p := colbrookRiemannianMetric.isVonNBounded p.down
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    have hcomp : ContMDiffAt 𝓘(ℝ, E13) 𝓘(ℝ, E13 →L[ℝ] E13 →L[ℝ] ℝ) ∞
        (fun q : ColbrookMU.{u} => metricTensor q.down.val) p := by
      rw [contMDiffAt_iff]
      refine ⟨(contDiff_metricTensor.continuous.comp colbrookHomeomorphU.continuous).continuousAt, ?_⟩
      rw [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, Set.range_id]
      exact contDiff_metricTensor.contDiffAt.contDiffWithinAt
    convert! hcomp using 1
    ext q v w
    have hsymm : ∀ z : E13, (trivializationAt E13 (TangentSpace 𝓘(ℝ, E13)) p).symm q z = z := fun z => by
      erw [VectorBundleCore.localTriv_symm_apply (tangentBundleCore 𝓘(ℝ, E13) ColbrookMU.{u})
        ⟨globalChartU, Set.mem_singleton _⟩ (Set.mem_univ q) z]
      simp [globalChartU, colbrookHomeomorphU, Function.comp_def]; rfl
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply, metricTensorTangentU]
    simp [globalChartU, colbrookHomeomorphU]
    erw [ContinuousLinearMap.comp_apply, Trivialization.symmL_apply]
    · rw [hsymm, hsymm]; rfl
    · exact Set.mem_univ q
noncomputable instance :
    RiemannianBundle (fun p : ColbrookMU.{u} ↦ TangentSpace 𝓘(ℝ, E13) p) :=
  ⟨colbrookRiemannianMetricU.toRiemannianMetric⟩
instance :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E13) ∞ E13
      (fun p : ColbrookMU.{u} ↦ TangentSpace 𝓘(ℝ, E13) p) :=
  ⟨⟨colbrookRiemannianMetricU.inner, colbrookRiemannianMetricU.contMDiff, fun _ _ _ => rfl⟩⟩
instance :
    IsContinuousRiemannianBundle E13 (fun p : ColbrookMU.{u} ↦ TangentSpace 𝓘(ℝ, E13) p) :=
  ⟨⟨colbrookRiemannianMetricU.inner, colbrookRiemannianMetricU.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
noncomputable instance : EMetricSpace ColbrookMU.{u} :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E13) ColbrookMU.{u}
instance : IsRiemannianManifold 𝓘(ℝ, E13) ColbrookMU.{u} :=
  ⟨fun _ _ => rfl⟩
private lemma pathELength_down_eq (σ : ℝ → ColbrookMU.{u}) (a b : ℝ) :
    pathELength 𝓘(ℝ, E13) (fun t => (σ t).down) a b = pathELength 𝓘(ℝ, E13) σ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => (σ s).down) t 1 =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t 1 := by
    by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t
    · have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => (σ s).down) t := by
        rw [mdifferentiableAt_iff] at hd ⊢
        exact ⟨colbrookDownHomeo.continuous.continuousAt.comp hd.1, hd.2⟩
      rw [hd.mfderiv, hd2.mfderiv]; rfl
    · have hd2 : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => (σ s).down) t := by
        intro h
        apply hd
        rw [mdifferentiableAt_iff] at h ⊢
        exact ⟨colbrookDownHomeo.symm.continuous.continuousAt.comp h.1, h.2⟩
      rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd2]; rfl
  change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => (σ s).down) t 1‖ₑ =
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t 1‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  change ENNReal.ofReal (Real.sqrt (metricTensor (σ t).down.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => (σ s).down) t 1)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) (fun s => (σ s).down) t 1))) =
    ENNReal.ofReal (Real.sqrt (metricTensor (σ t).down.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t 1)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) σ t 1)))
  rw [h1]
private lemma riemannianEDist_down_eq (p q : ColbrookMU.{u}) :
    riemannianEDist 𝓘(ℝ, E13) p.down q.down = riemannianEDist 𝓘(ℝ, E13) p q := by
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    rcases exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one with
      ⟨σ, h0, h1, hσ, hlen, _⟩
    have hσ' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 (fun t => (σ t).down) (Set.Icc 0 1) := by
      have hσon := hσ.contMDiffOn (s := Set.Icc 0 1)
      rw [contMDiffOn_iff] at hσon ⊢
      exact ⟨colbrookDownHomeo.continuous.comp_continuousOn hσon.1, fun x y => hσon.2 x ⟨y⟩⟩
    have hle := riemannianEDist_le_pathELength hσ' (congrArg ColbrookMU.down h0)
      (congrArg ColbrookMU.down h1) zero_le_one
    rw [pathELength_down_eq] at hle
    exact not_lt_of_ge hle hlen
  · by_contra hlt; push Not at hlt
    rcases exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one with
      ⟨σ, h0, h1, hσ, hlen, _⟩
    let σ' : ℝ → ColbrookMU.{u} := fun t => ColbrookMU.mk (σ t)
    have hσ' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E13) 1 σ' (Set.Icc 0 1) := by
      have hσon := hσ.contMDiffOn (s := Set.Icc 0 1)
      rw [contMDiffOn_iff] at hσon ⊢
      exact ⟨colbrookDownHomeo.symm.continuous.comp_continuousOn hσon.1, fun x y => hσon.2 x y.down⟩
    have hle := riemannianEDist_le_pathELength hσ'
      (by show ColbrookMU.mk (σ 0) = p; cases p; exact congrArg ColbrookMU.mk h0)
      (by show ColbrookMU.mk (σ 1) = q; cases q; exact congrArg ColbrookMU.mk h1)
      zero_le_one
    have hlen_eq : pathELength 𝓘(ℝ, E13) σ' 0 1 = pathELength 𝓘(ℝ, E13) σ 0 1 :=
      (pathELength_down_eq σ' 0 1).symm
    rw [hlen_eq] at hle
    exact not_lt_of_ge hle hlen
noncomputable instance : MetricSpace ColbrookMU.{u} :=
  EMetricSpace.toMetricSpace (fun p q => by
    change riemannianEDist 𝓘(ℝ, E13) p q ≠ ⊤
    rw [← riemannianEDist_down_eq]
    exact (riemannianEDist_lt_top p.down q.down).ne)
private def colbrookDownIsometry : ColbrookMU.{u} ≃ᵢ ColbrookM where
  toEquiv := colbrookDownHomeo.toEquiv
  isometry_toFun p q := by
    change riemannianEDist 𝓘(ℝ, E13) p.down q.down = riemannianEDist 𝓘(ℝ, E13) p q
    exact riemannianEDist_down_eq p q
instance : CompleteSpace ColbrookMU.{u} :=
  (colbrookDownIsometry.{u}.completeSpace_iff).mpr inferInstance
private lemma mfderiv_globalChartU_symm (x : E13) (v : E13) :
    mfderiv 𝓘(ℝ, E13) 𝓘(ℝ, E13) (globalChartU.{u}.symm : E13 → ColbrookMU.{u}) x v = v := by
  have hm : MDifferentiableAt 𝓘(ℝ, E13) 𝓘(ℝ, E13) (globalChartU.{u}.symm : E13 → ColbrookMU.{u}) x := by
    rw [mdifferentiableAt_iff]
    exact ⟨colbrookHomeomorphU.symm.continuous.continuousAt,
      differentiableAt_id.differentiableWithinAt⟩
  rw [hm.mfderiv]
  have hw : writtenInExtChartAt 𝓘(ℝ, E13) 𝓘(ℝ, E13) x
      (globalChartU.{u}.symm : E13 → ColbrookMU.{u}) = id := rfl
  rw [hw, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, fderiv_id]
  rfl
private lemma metricInChart_colbrookMU (p : ColbrookMU.{u}) :
    metricInChart (n := 13) p = metricMat := by
  funext x i j
  change inner ℝ
    (mfderiv 𝓘(ℝ, E13) 𝓘(ℝ, E13) (globalChartU.{u}.symm : E13 → ColbrookMU.{u}) x (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, E13) 𝓘(ℝ, E13) (globalChartU.{u}.symm : E13 → ColbrookMU.{u}) x (EuclideanSpace.single j 1)) =
    metricMat x i j
  rw [mfderiv_globalChartU_symm, mfderiv_globalChartU_symm, metricMat_eq_tensor]
  rfl
theorem hasNonnegativeRicci_colbrookMU : HasNonnegativeRicci 13 ColbrookMU.{u} := by
  intro p v
  change 0 ≤ ∑ i : Fin 13, ∑ j : Fin 13, ricci (metricInChart p) (globalChartU p) i j * v i * v j
  rw [metricInChart_colbrookMU]
  exact ricci13_metricMat_nonneg (globalChartU p) v
theorem no_embedding_colbrookMU (N : ℕ) (D : ℝ) (hD : 0 < D) :
    ¬ HasEmbeddingWithDistortionBelow ColbrookMU.{u} N D := by
  rintro ⟨f, lower, upper, hlow, hupp, hratio, hbounds⟩
  refine not_hasEmbeddingWithDistortionBelow_colbrookM N D hD
    ⟨fun x => f ⟨x⟩, lower, upper, hlow, hupp, hratio, fun x y => ?_⟩
  have hxy : dist (ColbrookMU.mk.{u} x) (ColbrookMU.mk.{u} y) = dist x y := by
    simpa [colbrookDownIsometry, colbrookDownHomeo] using
      (colbrookDownIsometry.{u}.dist_eq (ColbrookMU.mk x) (ColbrookMU.mk y)).symm
  simpa [hxy] using hbounds ⟨x⟩ ⟨y⟩
end OMA.MO313888.Colbrook
end Mod_DisproofU
open Bundle Manifold OMA.S_mo_313888 OMA.MO313888.Colbrook in
open scoped BigOperators Bundle ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313888.main) := by
  intro h
  rcases h 13 with ⟨N, D, _, hD, hEmb⟩
  exact no_embedding_colbrookMU N D hD (hEmb ColbrookMU hasNonnegativeRicci_colbrookMU)

