import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base Expression)
open JetPolynomial.Perturbation
local instance polyRepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polyRepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polyRepDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polyRepDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polyRepSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polyRepSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensorChartRead_sum {ι : Type*} [Fintype ι] (i : A.centers)
    (u : ι → ∀ p : M, CovariantTwoTensor p) :
    A.tensorChartRead i (∑ k, u k) = ∑ k, A.tensorChartRead i (u k) := by
  classical
  funext x
  by_cases hx : x ∈ (chart (i : M)).target
  · simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
      indicator_of_mem hx,bundleComponent,Finset.sum_apply,map_sum,Finset.smul_sum]
  · simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
      indicator_of_notMem hx,map_zero,Finset.sum_apply,Finset.sum_const_zero]
theorem atlas_polynomial_representation {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) (i : A.centers) :
    ∃ Q : Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ k r, (Q k r).SmoothCoeffs univ) ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ∀ (x : Base), A.chartWeight i x ≠ 0 → ∀ ε : ℝ,
          coordinatePolynomialValue Q ε (A.jetChartMap i F) 0 (JetPolynomial.planeCoordinateIsometry x) =
            A.tensorChartRead i (A.atlasPolynomialValue P ε F) x := by
  classical
  choose Q hQ hvalue using fun j : A.centers =>
    A.restored_polynomial_representation i j (P j) (hP j)
  refine ⟨sumTensorPolynomials Q,sumTensorPolynomials_smooth hQ,?_⟩
  intro F hF x hx ε
  have hrestore : A.atlasPolynomialValue P ε F =
      ∑ j : A.centers, A.bundleRestore A.tensorTriv j
        (fun y => fiberFromThree (coordinatePolynomialValue (P j) ε (A.jetChartMap j F) 0
          (JetPolynomial.planeCoordinateIsometry y))) := by
    funext p
    simp only [atlasPolynomialValue,tensorPlaneRestore,Finset.sum_apply]
  rw [sumTensorPolynomials_value,hrestore,A.tensorChartRead_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact hvalue j F hF x hx ε 0
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
namespace ClosedSurfaceR4.ExactCorrection
open Filter
open scoped Topology
theorem affine_tail_bound {x : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (N : ℕ)
    (hstep : ∀ n, N ≤ n → x (n + 1) ≤ a * x n + b) (j : ℕ) :
    x (N + j) ≤ arithGeom a b (x N) j := by
  induction j with
  | zero => simp
  | succ j hj =>
    calc
      x (N + (j + 1)) ≤ a * x (N + j) + b := hstep (N + j) (by omega)
      _ ≤ a * arithGeom a b (x N) j + b := by gcongr
      _ = arithGeom a b (x N) (j + 1) := rfl
theorem eventually_lt_of_affine_tail {x : ℕ → ℝ} {a b L : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hL : b / (1 - a) < L) (N : ℕ)
    (hstep : ∀ n, N ≤ n → x (n + 1) ≤ a * x n + b) :
    ∀ᶠ n in atTop, x n < L := by
  have ht : Tendsto (arithGeom a b (x N)) atTop (𝓝 (b / (1 - a))) :=
    tendsto_arithGeom_nhds_of_lt_one ha ha1
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hL))
  filter_upwards [eventually_ge_atTop (N + K)] with n hn
  have hNK : N + (n - N) = n := by omega
  have hbound := affine_tail_bound ha N hstep (n - N)
  rw [hNK] at hbound
  exact lt_of_le_of_lt hbound (hK (n - N) (by omega))
theorem eventually_lt_of_vanishing_recurrence {x c : ℕ → ℝ} {A L : ℝ}
    (hx : ∀ n, 0 ≤ x n) (hA : 0 ≤ A)
    (hc : Tendsto c atTop (𝓝 0))
    (hstep : ∀ n, x (n + 1) ≤ A + c n * (1 + x n)) (hAL : A < L) :
    ∀ᶠ n in atTop, x n < L := by
  let a : ℝ := (L - A) / (2 * (L + 1))
  have hL : 0 < L := lt_of_le_of_lt hA hAL
  have hden : 0 < 2 * (L + 1) := by positivity
  have ha : 0 < a := div_pos (sub_pos.mpr hAL) hden
  have ha1 : a < 1 := by
    dsimp [a]
    apply (div_lt_one hden).mpr
    linarith
  have hafix : (A + a) / (1 - a) < L := by
    apply (div_lt_iff₀ (sub_pos.mpr ha1)).mpr
    have heq : a * (L + 1) = (L - A) / 2 := by
      dsimp [a]
      field_simp
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.eventually (gt_mem_nhds ha))
  apply eventually_lt_of_affine_tail ha.le ha1 hafix N
  intro n hn
  calc
    x (n + 1) ≤ A + c n * (1 + x n) := hstep n
    _ ≤ A + a * (1 + x n) := by
      have hn0 : 0 ≤ 1 + x n := by linarith [hx n]
      have hm := mul_le_mul_of_nonneg_right (hN n hn).le hn0
      exact add_le_add_right hm A
    _ = a * x n + (A + a) := by ring
theorem eventually_below_budget {x c : ℕ → ℝ} {B : ℝ}
    (hB : 0 < B) (hx : ∀ n, 0 ≤ x n) (hc : Tendsto c atTop (𝓝 0))
    (hstep : ∀ n, x (n + 1) ≤ B / 4 + c n * (1 + x n)) :
    ∀ᶠ n in atTop, x n < B :=
  eventually_lt_of_vanishing_recurrence hx (by positivity) hc hstep (by linarith)
theorem error_exponents_pos {k : ℝ} (hk : 10 ≤ k) :
    0 < (13 * k + 8) / 5 ∧
    0 < (3 * k - 18) / 5 ∧
    0 < (18 * k + 8) / 5 ∧
    0 < (38 * k + 28) / 5 ∧
    0 < (13 * k + 8) / 5 ∧
    0 < (33 * k + 28) / 5 := by
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> linarith
end ClosedSurfaceR4.ExactCorrection
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
lemma scale_quotient_product {t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    (t ^ a * t ^ b) / t ^ c = t ^ (a + b - c) := by
  rw [← Real.rpow_add ht, Real.rpow_sub ht]
lemma scale_ratio_power {t : ℝ} (ht : 0 < t) (a b c d e : ℝ) :
    (t ^ a * (t ^ b / t ^ c) ^ d) / (t ^ e) ^ (2 : ℕ) =
      t ^ (a + (b - c) * d - 2 * e) := by
  rw [← Real.rpow_sub ht, ← Real.rpow_mul ht.le]
  rw [← Real.rpow_natCast (t ^ e) 2, ← Real.rpow_mul ht.le]
  rw [scale_quotient_product ht]
  congr 1
  ring
lemma scale_ratio_power_linear {t : ℝ} (ht : 0 < t) (a b d e : ℝ) :
    (t ^ a * (t ^ b / t) ^ d) / (t ^ e) ^ (2 : ℕ) =
      t ^ (a + (b - 1) * d - 2 * e) := by
  simpa only [Real.rpow_one] using scale_ratio_power ht a b 1 d e
lemma scale_cubic_quotient {t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    ((t ^ a) ^ (3 : ℕ) / t ^ b) / (t ^ c) ^ (2 : ℕ) =
      t ^ (3 * a - b - 2 * c) := by
  rw [← Real.rpow_natCast (t ^ a) 3, ← Real.rpow_mul ht.le]
  rw [← Real.rpow_natCast (t ^ c) 2, ← Real.rpow_mul ht.le]
  rw [← Real.rpow_sub ht, ← Real.rpow_sub ht]
  congr 1
  ring
theorem error_exponents_ge_common {k : ℝ} (hk : 10 ≤ k) :
    (1 / 5 : ℝ) ≤ (13 * k + 8) / 5 ∧
    (1 / 5 : ℝ) ≤ (3 * k - 18) / 5 ∧
    (1 / 5 : ℝ) ≤ (18 * k + 8) / 5 ∧
    (1 / 5 : ℝ) ≤ (38 * k + 28) / 5 ∧
    (1 / 5 : ℝ) ≤ (13 * k + 8) / 5 ∧
    (1 / 5 : ℝ) ≤ (33 * k + 28) / 5 := by
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> [linarith; skip]
  constructor <;> linarith
theorem normalized_mode_scale {t : ℝ} (ht : 0 < t) (k : ℝ) :
    (t ^ k * (t ^ (6 / 5 : ℝ) / t ^ (11 / 10 : ℝ)) ^ (40 * (k + 1))) /
      (t ^ ((6 / 5 : ℝ) * (k + 1))) ^ (2 : ℕ) = t ^ ((13 * k + 8) / 5) := by
  rw [scale_ratio_power ht]
  congr 1
  ring
theorem normalized_cubic_scale {t : ℝ} (ht : 0 < t) (k : ℝ) :
    ((t ^ k) ^ (3 : ℕ) / t ^ (6 / 5 : ℝ)) /
      (t ^ ((6 / 5 : ℝ) * (k + 1))) ^ (2 : ℕ) = t ^ ((3 * k - 18) / 5) := by
  rw [scale_cubic_quotient ht]
  congr 1
  ring
theorem normalized_defect_tail_scales {t : ℝ} (ht : 0 < t) (k : ℝ) :
    ((t ^ k) ^ (2 : ℕ) * (t ^ (11 / 10 : ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5 : ℝ) * (k + 1))) ^ (2 : ℕ) = t ^ ((18 * k + 8) / 5) ∧
    ((t ^ k) ^ (2 : ℕ) * (t ^ (6 / 5 : ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5 : ℝ) * (k + 1))) ^ (2 : ℕ) = t ^ ((38 * k + 28) / 5) := by
  rw [← Real.rpow_natCast (t ^ k) 2, ← Real.rpow_mul ht.le]
  constructor
  · rw [scale_ratio_power_linear ht]
    congr 1
    ring
  · rw [scale_ratio_power_linear ht]
    congr 1
    ring
theorem normalized_cross_tail_scales {t : ℝ} (ht : 0 < t) (k : ℝ) :
    (t ^ k * (t ^ (11 / 10 : ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5 : ℝ) * (k + 1))) ^ (2 : ℕ) = t ^ ((13 * k + 8) / 5) ∧
    (t ^ k * (t ^ (6 / 5 : ℝ) / t) ^ (40 * (k + 1))) /
        (t ^ ((6 / 5 : ℝ) * (k + 1))) ^ (2 : ℕ) = t ^ ((33 * k + 28) / 5) := by
  constructor
  · rw [scale_ratio_power_linear ht]
    congr 1
    ring
  · rw [scale_ratio_power_linear ht]
    congr 1
    ring
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace ClosedSurfaceR4.ExactCorrection
lemma positive_power_threshold (c p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < ε → c*t^p < b := by
  have hf : ContinuousAt (fun t : ℝ => c*t^p) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr hp.le))
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), c*t^p < b :=
    hf.eventually (gt_mem_nhds (by simpa only [Real.zero_rpow hp.ne',mul_zero] using hb))
  obtain ⟨ε,hε,heε⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,?_⟩
  intro t ht hsmall
  apply heε
  simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using hsmall.trans_le (min_le_left ε 1)
theorem fixed_order_threshold (k : ℕ) (hk : 10 ≤ k)
    (ρ a η D B K : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hη : 0 < η)
    (_hD : 0 ≤ D) (_hB : 0 ≤ B) (_hK : 0 ≤ K) (C : ℕ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < ε →
      t^(6/5 : ℝ)/t^(11/10 : ℝ) ≤ η ∧
      D*B*(t^(11/10 : ℝ)/t)^(40*(k+1)) ≤ min (ρ/4) (a/8) ∧
      (t^((6/5 : ℝ)*((k : ℝ)+1))/t^(k : ℝ))^(2 : ℕ)*K ≤ a/8 ∧
      ∀ m ≤ k/2, C m*(t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^m ≤ ρ*t := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  let M := 1 + ∑ m ∈ Finset.range (k/2+1), |C m|
  have hM : 0 < M := by
    have hh : 0 ≤ ∑ m ∈ Finset.range (k/2+1), |C m| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp [M]
    linarith
  have hCM (m : ℕ) (hm : m ≤ k/2) : C m ≤ M := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (k/2+1)) => abs_nonneg (C j))
      (Finset.mem_range.mpr (by omega : m < k/2+1))
    have hc := le_abs_self (C m)
    dsimp [M]
    linarith
  obtain ⟨ε₁,hε₁,hε₁1,h₁⟩ := positive_power_threshold 1 (1/10) η (by norm_num) hη
  obtain ⟨ε₂,hε₂,_,h₂⟩ := positive_power_threshold (D*B) (4*((k : ℝ)+1))
    (min (ρ/4) (a/8)) (by linarith) (lt_min (by positivity) (by positivity))
  obtain ⟨ε₃,hε₃,_,h₃⟩ := positive_power_threshold K ((2*(k : ℝ)+12)/5)
    (a/8) (by linarith) (by positivity)
  obtain ⟨ε₄,hε₄,_,h₄⟩ := positive_power_threshold M (1/10) ρ (by norm_num) hρ
  let ε := min ε₁ (min ε₂ (min ε₃ ε₄))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄))
  have hε1 : ε ≤ ε₁ := min_le_left _ _
  have hε2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,hε1.trans hε₁1,?_⟩
  intro t ht hsmall
  have ht1 : t ≤ 1 := (hsmall.trans_le hε1).le.trans hε₁1
  have hr : t^(6/5 : ℝ)/t^(11/10 : ℝ) = t^(1/10 : ℝ) := by
    rw [← Real.rpow_sub ht]
    norm_num
  have hs : t^(11/10 : ℝ)/t = t^(1/10 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_sub ht]
    norm_num
  have hpow : (t^(11/10 : ℝ)/t)^(40*(k+1)) = t^(4*((k : ℝ)+1)) := by
    rw [hs,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have hδ : (t^((6/5 : ℝ)*((k : ℝ)+1))/t^(k : ℝ))^(2 : ℕ) =
      t^((2*(k : ℝ)+12)/5) := by
    rw [← Real.rpow_sub ht,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hr]
    simpa only [one_mul] using (h₁ t ht (hsmall.trans_le hε1)).le
  · rw [hpow]
    exact (h₂ t ht (hsmall.trans_le hε2)).le
  · rw [hδ,mul_comm]
    exact (h₃ t ht (hsmall.trans_le hε3)).le
  · intro m hm
    let e : ℝ := (k : ℝ) + (1/5 : ℝ) - (6/5 : ℝ)*(m : ℝ)
    have hmk : 2*m ≤ k := by omega
    have hmk' : (2 : ℝ)*(m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    have he : (1/10 : ℝ) ≤ e := by dsimp [e]; linarith
    have hratio : (t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^m = t^e*t := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,scale_quotient_product ht]
      conv_rhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
      congr 1
      dsimp [e]
      ring
    have hbound : C m*t^e ≤ ρ := by
      calc
        _ ≤ M*t^e := mul_le_mul_of_nonneg_right (hCM m hm) (Real.rpow_nonneg ht.le _)
        _ ≤ M*t^(1/10 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht ht1 he) hM.le
        _ ≤ ρ := (h₄ t ht (hsmall.trans_le hε4)).le
    calc
      _ = C m*((t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^m) := by ring
      _ = (C m*t^e)*t := by rw [hratio]; ring
      _ ≤ ρ*t := mul_le_mul_of_nonneg_right hbound ht.le
theorem fixed_order_threshold_hold_advance (k : ℕ) (hk : 10 ≤ k)
    (ρ a η D B K : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hη : 0 < η)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hK : 0 ≤ K) (C : ℕ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < ε →
      ∀ j : ℕ, k ≤ j → j ≤ k+1 →
      t^(6/5 : ℝ)/t^(11/10 : ℝ) ≤ η ∧
      D*B*(t^(11/10 : ℝ)/t)^(40*(k+1)) ≤ min (ρ/4) (a/8) ∧
      (t^((6/5 : ℝ)*(j : ℝ))/t^(k : ℝ))^(2 : ℕ)*K ≤ a/8 ∧
      (∀ m ≤ k/2, C m*(t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^m ≤ ρ*t) ∧
      t^((6/5 : ℝ)*(j : ℝ)) ≤ t^(k : ℝ) ∧
      t^((6/5 : ℝ)*((k : ℝ)+1)) ≤ t^((6/5 : ℝ)*(j : ℝ)) := by
  obtain ⟨ε₀,hε₀,hε₀1,hbase⟩ := fixed_order_threshold k hk ρ a η D B K
    hρ ha hη hD hB hK C
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨ε₁,hε₁,_,hhold⟩ := positive_power_threshold K ((2/5 : ℝ)*(k : ℝ))
    (a/8) (by linarith) (by positivity)
  refine ⟨min ε₀ ε₁,lt_min hε₀ hε₁,(min_le_left _ _).trans hε₀1,?_⟩
  intro t ht htε j hkj hjk
  have htε₀ : t < ε₀ := htε.trans_le (min_le_left _ _)
  have htε₁ : t < ε₁ := htε.trans_le (min_le_right _ _)
  have ht1 : t ≤ 1 := htε₀.le.trans hε₀1
  obtain ⟨hηt,htail,_,hderiv⟩ := hbase t ht htε₀
  have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have hjk' : (j : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hjk
  have hamplitude : t^((6/5 : ℝ)*(j : ℝ)) ≤ t^((6/5 : ℝ)*(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hratio : t^((6/5 : ℝ)*(j : ℝ))/t^(k : ℝ) ≤
      t^((6/5 : ℝ)*(k : ℝ))/t^(k : ℝ) :=
    div_le_div_of_nonneg_right hamplitude (Real.rpow_nonneg ht.le _)
  have hholdpow : (t^((6/5 : ℝ)*(k : ℝ))/t^(k : ℝ))^(2 : ℕ) =
      t^((2/5 : ℝ)*(k : ℝ)) := by
    rw [← Real.rpow_sub ht,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    ring
  refine ⟨hηt,htail,?_,hderiv,?_,?_⟩
  · calc
      _ ≤ (t^((6/5 : ℝ)*(k : ℝ))/t^(k : ℝ))^(2 : ℕ)*K :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (div_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)) hratio 2) hK
      _ = K*t^((2/5 : ℝ)*(k : ℝ)) := by rw [hholdpow,mul_comm]
      _ ≤ a/8 := (hhold t ht htε₁).le
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
theorem correction_budget_threshold {A B a N L : ℝ} (hAB : A < B) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < ε →
      A+N*t^(1/5 : ℝ)*(1+B) ≤ B ∧ L*(1+2*B)*t^(1/5 : ℝ) ≤ a/8 := by
  obtain ⟨ε₁,hε₁,hε₁1,h₁⟩ := positive_power_threshold (N*(1+B)) (1/5) (B-A)
    (by norm_num) (sub_pos.mpr hAB)
  obtain ⟨ε₂,hε₂,_,h₂⟩ := positive_power_threshold (L*(1+2*B)) (1/5) (a/8)
    (by norm_num) (by positivity)
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,(min_le_left _ _).trans hε₁1,?_⟩
  intro t ht htε
  have hb := (h₁ t ht (htε.trans_le (min_le_left _ _))).le
  have hm := (h₂ t ht (htε.trans_le (min_le_right _ _))).le
  exact ⟨by nlinarith,hm⟩
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation
local instance correctionGeometryFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance correctionGeometryFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance correctionGeometryDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance correctionGeometryDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance correctionGeometrySectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance correctionGeometrySectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public structure CorrectionGeometry (_g : SmoothMetric M) (_F : M → Space) where
  A : SmoothingAtlas M
  outer_locally_one : ∀ i x, x ∈ tsupport (A.weight i) →
    A.outer i =ᶠ[𝓝 x] (fun _ => 1)
namespace MetricGoodPhaseData
public abbrev toCorrectionGeometry {g : SmoothMetric M} {F : M → Space}
    (d : MetricGoodPhaseData g F) : CorrectionGeometry g F :=
  ⟨d.A,d.outer_locally_one⟩
public instance {g : SmoothMetric M} {F : M → Space} :
    Coe (MetricGoodPhaseData g F) (CorrectionGeometry g F) := ⟨toCorrectionGeometry⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.WeightedEstimates
lemma norm_iteratedFDerivWithin_inv (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ‖iteratedFDerivWithin ℝ j (fun y : ℝ => y⁻¹) ({0}ᶜ) x‖ =
      (j.factorial : ℝ)*‖x⁻¹‖^(j+1) := by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h := iteratedDerivWithin_one_div j isOpen_compl_singleton
    (show x ∈ ({0}ᶜ : Set ℝ) from hx)
  simp only [one_div] at h
  rw [h,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Real.norm_natCast,norm_zpow]
  have he : (-1-(j : ℤ)) = -((j+1 : ℕ) : ℤ) := by omega
  rw [he,zpow_neg,zpow_natCast,← inv_pow,← norm_inv]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem WeightedBound.inv_real {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C K : ℝ} {m : ℕ} {f : E → ℝ}
    (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hf : ContDiffOn ℝ ∞ f U) (hne : ∀ x ∈ U, f x ≠ 0)
    (hInv : ∀ x ∈ U, ‖(f x)⁻¹‖ ≤ K) (hb : WeightedBound U s m C f) :
    WeightedBound U s m ((m.factorial : ℝ)^2*K^(m+1)*C^m) (fun x => (f x)⁻¹) := by
  have hV : UniqueDiffOn ℝ ({0}ᶜ : Set ℝ) := isOpen_compl_singleton.uniqueDiffOn
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) ({0}ᶜ) :=
    contDiffOn_id.inv (fun x hx => hx)
  have hD : 0 ≤ (m.factorial : ℝ)*K^(m+1) := by positivity
  have hd : ∀ j ≤ m, ∀ x ∈ U,
      ‖iteratedFDerivWithin ℝ j (fun y : ℝ => y⁻¹) ({0}ᶜ) (f x)‖ ≤
        (m.factorial : ℝ)*K^(m+1) := by
    intro j hj x hx
    rw [norm_iteratedFDerivWithin_inv j (hne x hx)]
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hj
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hInv x hx) _).trans
        (pow_le_pow_right₀ hK (by omega))
    · positivity
    · positivity
  have hh := hb.comp hU hV hs hC hD hf hg (fun x hx => hne x hx) hd
  convert hh using 1 <;> first | rfl | ring
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set Polynomial
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
lemma norm_iteratedFDerivWithin_inverse_half (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖iteratedFDerivWithin ℝ j (fun y : ℝ => y^(-1/2 : ℝ)) (Ioi 0) x‖ =
      ‖(descPochhammer ℝ j).eval (-1/2)‖*x^(-1/2-(j : ℝ)) := by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioi hx,Real.iter_deriv_rpow_const]
  simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _)]
lemma inverse_half_power_bound {x K : ℝ} (hx : 0 < x) (hK : 1 ≤ K)
    (hi : x⁻¹ ≤ K) {j m : ℕ} (hj : j ≤ m) :
    x^(-1/2-(j : ℝ)) ≤ K^(m+1) := by
  have he : x^(-1/2-(j : ℝ)) = (x⁻¹)^((j : ℝ)+1/2) := by
    rw [← Real.rpow_neg_one x,← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [he]
  have hj0 : 0 ≤ (j : ℝ)+1/2 := by positivity
  calc
    (x⁻¹)^((j : ℝ)+1/2) ≤ K^((j : ℝ)+1/2) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hi hj0
    _ ≤ K^((m+1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
      push_cast
      linarith)
    _ = K^(m+1) := Real.rpow_natCast _ _
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem weighted_inverse_sqrt (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U : Set E}, UniqueDiffOn ℝ U →
      ∀ {s C K : ℝ} {f : E → ℝ}, 0 < s → 1 ≤ C → 1 ≤ K →
      ContDiffOn ℝ ∞ f U → (∀ x ∈ U, 0 < f x) →
      (∀ x ∈ U, (f x)⁻¹ ≤ K) → WeightedBound U s m C f →
      WeightedBound U s m ((m.factorial : ℝ)*D*K^(m+1)*C^m)
        (fun x => (Real.sqrt (f x))⁻¹) := by
  let D : ℝ := 1+∑ j ∈ Finset.range (m+1), ‖(descPochhammer ℝ j).eval (-1/2)‖
  have hD : 1 ≤ D := by
    have hh : 0 ≤ ∑ j ∈ Finset.range (m+1), ‖(descPochhammer ℝ j).eval (-1/2)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    dsimp only [D]
    linarith
  have hDj {j : ℕ} (hj : j ≤ m) : ‖(descPochhammer ℝ j).eval (-1/2)‖ ≤ D := by
    have hh := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (m+1)) =>
      norm_nonneg ((descPochhammer ℝ i).eval (-1/2))) (Finset.mem_range.mpr (by omega : j < m+1))
    dsimp only [D]
    linarith
  refine ⟨D,hD,?_⟩
  intro U hU s C K f hs hC hK hf hpos hi hb
  have hg : ContDiffOn ℝ ∞ (fun y : ℝ => y^(-1/2 : ℝ)) (Ioi 0) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hd : ∀ j ≤ m, ∀ x ∈ U,
      ‖iteratedFDerivWithin ℝ j (fun y : ℝ => y^(-1/2 : ℝ)) (Ioi 0) (f x)‖ ≤ D*K^(m+1) := by
    intro j hj x hx
    rw [norm_iteratedFDerivWithin_inverse_half j (hpos x hx)]
    exact mul_le_mul (hDj hj) (inverse_half_power_bound (hpos x hx) hK (hi x hx) hj)
      (Real.rpow_nonneg (hpos x hx).le _) (zero_le_one.trans hD)
  have hbound := hb.comp hU isOpen_Ioi.uniqueDiffOn hs hC (by positivity : 0 ≤ D*K^(m+1))
    hf hg hpos hd
  have hbound' : WeightedBound U s m ((m.factorial : ℝ)*D*K^(m+1)*C^m)
      ((fun y : ℝ => y^(-1/2 : ℝ)) ∘ f) := by
    convert hbound using 1
    ring
  apply hbound'.congr
  intro x hx
  simp only [Function.comp_apply,Real.sqrt_eq_rpow]
  rw [show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg (hpos x hx).le]
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma contDiffOn_dot_real {ι : Type*} [Fintype ι] {U : Set E} {f g : E → ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => dotProduct (f x) (g x)) U :=
  ContDiffOn.sum (fun i _ => (contDiffOn_pi.mp hf i).mul (contDiffOn_pi.mp hg i))
lemma WeightedBound.smul_real_pi {ι : Type*} [Fintype ι] {U : Set E}
    (hU : UniqueDiffOn ℝ U) {s C D : ℝ} {m : ℕ} {f : E → ℝ} {g : E → ι → ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hbf : WeightedBound U s m C f) (hbg : WeightedBound U s m D g) :
    WeightedBound U s m (2^m*C*D) (fun x => f x • g x) := by
  apply WeightedBound.pi hU hs (by positivity)
  · intro i
    exact hf.mul (contDiffOn_pi.mp hg i)
  · intro i
    exact hbf.mul_real hU hs.le hC hD hf (contDiffOn_pi.mp hg i)
      (hbg.component hU hs.le hD hg i)
end ClosedSurfaceR4.WeightedEstimates
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def dotBudget (m : ℕ) (C : ℝ) : ℝ := 4*(2^m*C*C)
public def quadraticBudget (m : ℕ) (C : ℝ) : ℝ := 1+2*(2^m*dotBudget m C*dotBudget m C)
public def inverseGramBudget (m : ℕ) (C K : ℝ) : ℝ :=
  (m.factorial : ℝ)^2*K^(m+1)*(quadraticBudget m C)^m
public def liftBudget (m : ℕ) (C K : ℝ) : ℝ := 2^m*quadraticBudget m C*inverseGramBudget m C K
public def normalBudget (m : ℕ) (C K : ℝ) : ℝ := C+2*(2^m*liftBudget m C K*C)
lemma dotBudget_nonneg (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ dotBudget m C := by
  unfold dotBudget
  positivity
lemma quadraticBudget_ge_one (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : 1 ≤ quadraticBudget m C := by
  have hd := dotBudget_nonneg m hC
  unfold quadraticBudget
  have hh : 0 ≤ 2*(2^m*dotBudget m C*dotBudget m C) := by positivity
  linarith
lemma inverseGramBudget_nonneg (m : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 ≤ inverseGramBudget m C K := by
  have hd := (quadraticBudget_ge_one m hC).trans' zero_le_one
  unfold inverseGramBudget
  positivity
lemma liftBudget_nonneg (m : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 ≤ liftBudget m C K := by
  have hq := (quadraticBudget_ge_one m hC).trans' zero_le_one
  have hi := inverseGramBudget_nonneg m hC hK
  unfold liftBudget
  positivity
lemma weighted_quadratic_pair {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    {X Y Z W : E → RVec 4}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hW : ContDiffOn ℝ ∞ W U)
    (bX : WeightedBound U s m C X) (bY : WeightedBound U s m C Y)
    (bZ : WeightedBound U s m C Z) (bW : WeightedBound U s m C W) :
    WeightedBound U s m (quadraticBudget m C)
      (fun x => (X x ⬝ᵥ Y x)*(Z x ⬝ᵥ W x)-(X x ⬝ᵥ Z x)*(Y x ⬝ᵥ W x)) := by
  have hd := dotBudget_nonneg m hC
  have bd (A B : E → RVec 4) (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
      (bA : WeightedBound U s m C A) (bB : WeightedBound U s m C B) :
      WeightedBound U s m (dotBudget m C) (fun x => A x ⬝ᵥ B x) :=
    bA.dot_real hU hs hC hC hA hB bB
  have hleft := (bd X Y hX hY bX bY).mul_real hU hs hd hd
    (contDiffOn_dot_real hX hY) (contDiffOn_dot_real hZ hW) (bd Z W hZ hW bZ bW)
  have hright := (bd X Z hX hZ bX bZ).mul_real hU hs hd hd
    (contDiffOn_dot_real hX hZ) (contDiffOn_dot_real hY hW) (bd Y W hY hW bY bW)
  exact (hleft.sub hU hs
    ((contDiffOn_dot_real hX hY).mul (contDiffOn_dot_real hZ hW))
    ((contDiffOn_dot_real hX hZ).mul (contDiffOn_dot_real hY hW)) hright).mono_const (by
      unfold quadraticBudget
      linarith)
theorem weighted_realNormalPart {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C K : ℝ} {m : ℕ} (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {X Y W : E → RVec 4}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hW : ContDiffOn ℝ ∞ W U)
    (bX : WeightedBound U s m C X) (bY : WeightedBound U s m C Y)
    (bW : WeightedBound U s m C W)
    (hne : ∀ x ∈ U, NormalFrame.gramDet (X x) (Y x) ≠ 0)
    (hInv : ∀ x ∈ U, ‖(NormalFrame.gramDet (X x) (Y x))⁻¹‖ ≤ K) :
    WeightedBound U s m (normalBudget m C K) (fun x => realNormalPart (X x) (Y x) (W x)) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hquad := quadraticBudget_ge_one m hC0
  have hq0 := zero_le_one.trans hquad
  have hG : ContDiffOn ℝ ∞ (fun x => NormalFrame.gramDet (X x) (Y x)) U :=
    ((contDiffOn_dot_real hX hX).mul (contDiffOn_dot_real hY hY)).sub
      ((contDiffOn_dot_real hX hY).pow 2)
  have bG : WeightedBound U s m (quadraticBudget m C)
      (fun x => NormalFrame.gramDet (X x) (Y x)) := by
    convert weighted_quadratic_pair hU hs.le hC0 hX hX hY hY bX bX bY bY using 1
    funext x
    unfold NormalFrame.gramDet
    ring
  have bInv : WeightedBound U s m (inverseGramBudget m C K)
      (fun x => (NormalFrame.gramDet (X x) (Y x))⁻¹) :=
    bG.inv_real hU hs hquad hK hG hne hInv
  have hGI := hG.inv hne
  have bnX := weighted_quadratic_pair hU hs.le hC0 hY hY hX hW bY bY bX bW
  have bnY := weighted_quadratic_pair hU hs.le hC0 hX hX hY hW bX bX bY bW
  have hnX := ((contDiffOn_dot_real hY hY).mul (contDiffOn_dot_real hX hW)).sub
    ((contDiffOn_dot_real hY hX).mul (contDiffOn_dot_real hY hW))
  have hnY := ((contDiffOn_dot_real hX hX).mul (contDiffOn_dot_real hY hW)).sub
    ((contDiffOn_dot_real hX hY).mul (contDiffOn_dot_real hX hW))
  have bi := inverseGramBudget_nonneg m hC0 hK0
  have blX := bnX.mul_real hU hs.le hq0 bi hnX hGI bInv
  have blY := bnY.mul_real hU hs.le hq0 bi hnY hGI bInv
  have hlX := hnX.mul hGI
  have hlY := hnY.mul hGI
  have hbl := liftBudget_nonneg m hC0 hK0
  have btX := blX.smul_real_pi hU hs hbl hC0 hlX hX bX
  have btY := blY.smul_real_pi hU hs hbl hC0 hlY hY bY
  have hout := (bW.sub hU hs.le hW (hlX.smul hX) btX).sub hU hs.le
    (hW.sub (hlX.smul hX)) (hlY.smul hY) btY
  have hout' := hout.mono_const (show C+2^m*liftBudget m C K*C+2^m*liftBudget m C K*C ≤
      normalBudget m C K from by unfold normalBudget; ring_nf; rfl)
  apply hout'.congr
  intro x hx
  change realNormalPart (X x) (Y x) (W x) =
    W x-(((Y x ⬝ᵥ Y x)*(X x ⬝ᵥ W x)-(Y x ⬝ᵥ X x)*(Y x ⬝ᵥ W x))*
      (NormalFrame.gramDet (X x) (Y x))⁻¹) • X x-
      (((X x ⬝ᵥ X x)*(Y x ⬝ᵥ W x)-(X x ⬝ᵥ Y x)*(X x ⬝ᵥ W x))*
        (NormalFrame.gramDet (X x) (Y x))⁻¹) • Y x
  simp only [realNormalPart,div_eq_mul_inv,dotProduct_comm]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.RealModes
open WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def crossBudget (m : ℕ) (C : ℝ) := 2*(2^m*C*C)
public def minorTermBudget (m : ℕ) (C : ℝ) := 2^m*C*crossBudget m C
public def perpBudget (m : ℕ) (C : ℝ) := 3*minorTermBudget m C
lemma perpBudget_nonneg (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ perpBudget m C := by
  unfold perpBudget minorTermBudget crossBudget
  positivity
lemma weighted_minor3 {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} (hs : 0 < s) (hC : 0 ≤ C)
    {X Y B : E → RVec 4}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hB : ContDiffOn ℝ ∞ B U)
    (bX : WeightedBound U s m C X) (bY : WeightedBound U s m C Y)
    (bB : WeightedBound U s m C B) (i j k : Fin 4) :
    WeightedBound U s m (perpBudget m C) (fun x => NormalFrame.minor3 (X x) (Y x) (B x) i j k) := by
  have hy (a : Fin 4) := contDiffOn_pi.mp hY a
  have hb (a : Fin 4) := contDiffOn_pi.mp hB a
  have hx (a : Fin 4) := contDiffOn_pi.mp hX a
  have hcross (a b : Fin 4) := ((hy a).mul (hb b)).sub ((hy b).mul (hb a))
  have bcross (a b : Fin 4) : WeightedBound U s m (crossBudget m C)
      (fun x => Y x a*B x b-Y x b*B x a) := by
    have h₁ := (bY.component hU hs.le hC hY a).mul_real hU hs.le hC hC (hy a) (hb b)
      (bB.component hU hs.le hC hB b)
    have h₂ := (bY.component hU hs.le hC hY b).mul_real hU hs.le hC hC (hy b) (hb a)
      (bB.component hU hs.le hC hB a)
    exact ((h₁.sub hU hs.le ((hy a).mul (hb b)) ((hy b).mul (hb a)) h₂).congr (fun _ _ => rfl)).mono_const (by unfold crossBudget; linarith)
  have hcb : 0 ≤ crossBudget m C := by unfold crossBudget; positivity
  have hterm (a b c : Fin 4) := (hx a).mul (hcross b c)
  have bterm (a b c : Fin 4) : WeightedBound U s m (minorTermBudget m C)
      (fun x => X x a*(Y x b*B x c-Y x c*B x b)) :=
    (bX.component hU hs.le hC hX a).mul_real hU hs.le hC hcb (hx a) (hcross b c) (bcross b c)
  have ht := ((bterm i j k).sub hU hs.le (hterm i j k) (hterm j i k) (bterm j i k)).add
    hU hs.le ((hterm i j k).sub (hterm j i k)) (hterm k i j) (bterm k i j)
  convert ht using 1 <;> first | rfl | (unfold perpBudget; ring)
lemma contDiffOn_perpProduct {U : Set E} {X Y B : E → RVec 4}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun x => NormalFrame.perpProduct (X x) (Y x) (B x)) U := by
  have hm (i j k : Fin 4) : ContDiffOn ℝ ∞
      (fun x => NormalFrame.minor3 (X x) (Y x) (B x) i j k) U := by
    unfold NormalFrame.minor3
    fun_prop
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (hm 1 2 3).neg
  · exact hm 0 2 3
  · exact (hm 0 1 3).neg
  · exact hm 0 1 2
lemma weighted_perpProduct {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C : ℝ} {m : ℕ} (hs : 0 < s) (hC : 0 ≤ C)
    {X Y B : E → RVec 4}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hB : ContDiffOn ℝ ∞ B U)
    (bX : WeightedBound U s m C X) (bY : WeightedBound U s m C Y)
    (bB : WeightedBound U s m C B) :
    WeightedBound U s m (perpBudget m C) (fun x => NormalFrame.perpProduct (X x) (Y x) (B x)) := by
  have hminor (i j k : Fin 4) : ContDiffOn ℝ ∞
      (fun x => NormalFrame.minor3 (X x) (Y x) (B x) i j k) U := by
    unfold NormalFrame.minor3
    fun_prop
  apply WeightedBound.pi hU hs (perpBudget_nonneg m hC)
  · intro i
    fin_cases i
    · exact (hminor 1 2 3).neg
    · exact hminor 0 2 3
    · exact (hminor 0 1 3).neg
    · exact hminor 0 1 2
  · intro i
    fin_cases i
    · exact (weighted_minor3 hU hs hC hX hY hB bX bY bB 1 2 3).neg hU (hminor 1 2 3)
    · exact weighted_minor3 hU hs hC hX hY hB bX bY bB 0 2 3
    · exact (weighted_minor3 hU hs hC hX hY hB bX bY bB 0 1 3).neg hU (hminor 0 1 3)
    · exact weighted_minor3 hU hs hC hX hY hB bX bY bB 0 1 2
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem weighted_unitPerp (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U : Set E}, UniqueDiffOn ℝ U →
    ∀ {s C K : ℝ} {X Y B : E → RVec 4}, 0 < s → 0 ≤ C → 1 ≤ K →
      ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U → ContDiffOn ℝ ∞ B U →
      WeightedBound U s m C X → WeightedBound U s m C Y → WeightedBound U s m C B →
      (∀ x ∈ U, 0 < NormalFrame.perpProduct (X x) (Y x) (B x) ⬝ᵥ
        NormalFrame.perpProduct (X x) (Y x) (B x)) →
      (∀ x ∈ U, (NormalFrame.perpProduct (X x) (Y x) (B x) ⬝ᵥ
        NormalFrame.perpProduct (X x) (Y x) (B x))⁻¹ ≤ K) →
      WeightedBound U s m
        (2^m*((m.factorial : ℝ)*D*K^(m+1)*(1+dotBudget m (perpBudget m C))^m)*perpBudget m C)
        (fun x => NormalFrame.unitPerp (X x) (Y x) (B x)) := by
  obtain ⟨D,hD,hroot⟩ := weighted_inverse_sqrt (E := E) m
  refine ⟨D,hD,?_⟩
  intro U hU s C K X Y B hs hC hK hX hY hB bX bY bB hpos hi
  let P : E → RVec 4 := fun x => NormalFrame.perpProduct (X x) (Y x) (B x)
  have hP : ContDiffOn ℝ ∞ P U := contDiffOn_perpProduct hX hY hB
  have bP : WeightedBound U s m (perpBudget m C) P :=
    weighted_perpProduct hU hs hC hX hY hB bX bY bB
  have hPn := perpBudget_nonneg m hC
  have hS := contDiffOn_dot_real hP hP
  have bS : WeightedBound U s m (1+dotBudget m (perpBudget m C)) (fun x => P x ⬝ᵥ P x) :=
    (bP.dot_real hU hs.le hPn hPn hP hP bP).mono_const (by
      change dotBudget m (perpBudget m C) ≤ 1+dotBudget m (perpBudget m C)
      linarith)
  have hS1 : 1 ≤ 1+dotBudget m (perpBudget m C) := by
    have hh := dotBudget_nonneg m hPn
    linarith
  have br := hroot hU hs hS1 hK hS hpos hi bS
  have hrootSmooth := (hS.sqrt (fun x hx => (hpos x hx).ne')).inv
    (fun x hx => (Real.sqrt_pos.mpr (hpos x hx)).ne')
  exact br.smul_real_pi hU hs (by positivity) hPn hrootSmooth hP bP
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
public def freeNormalInputBudget (m : ℕ) (C K : ℝ) : ℝ := 1+C+normalBudget m C K
public def freeNormalBudget (m : ℕ) (D C K : ℝ) : ℝ :=
  let A := freeNormalInputBudget m C K
  2^m*((m.factorial : ℝ)*D*(K^2)^(m+1)*(1+dotBudget m (perpBudget m A))^m)*perpBudget m A
lemma normalBudget_nonneg (m : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 ≤ normalBudget m C K := by
  have hh := liftBudget_nonneg m hC hK
  unfold normalBudget
  positivity
theorem polynomial_freeNormal_bound (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U : Set Base} {F : RField 4}, ContDiff ℝ ∞ F →
      RealModeDomain F U → ∀ {s C K : ℝ}, 0 < s → 1 ≤ C → 1 ≤ K →
      WeightedBound U s m C (realTwoJet F) →
      (∀ x ∈ U, ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ K) →
      (∀ x ∈ U, (realSecond F x ⬝ᵥ realSecond F x)⁻¹ ≤ K) →
      WeightedBound U s m (freeNormalBudget m D C K) (freeNormal F) := by
  obtain ⟨D,hD,hunit⟩ := weighted_unitPerp (E := Base) m
  refine ⟨D,hD,?_⟩
  intro U F hF hU s C K hs hC hK hb hG hN
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have hj : ContDiffOn ℝ ∞ (realTwoJet F) U := (contDiff_realTwoJet hF).contDiffOn
  have hX : ContDiffOn ℝ ∞ (coordDeriv dx F) U := (contDiff_real_coordDeriv hF dx).contDiffOn
  have hY : ContDiffOn ℝ ∞ (coordDeriv dy F) U := (contDiff_real_coordDeriv hF dy).contDiffOn
  have hW : ContDiffOn ℝ ∞ (coordDeriv dy (coordDeriv dy F)) U :=
    (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF dy) dy).contDiffOn
  have bX : WeightedBound U s m C (coordDeriv dx F) := hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 0
  have bY : WeightedBound U s m C (coordDeriv dy F) := hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 1
  have bW : WeightedBound U s m C (coordDeriv dy (coordDeriv dy F)) :=
    hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 4
  have bN : WeightedBound U s m (normalBudget m C K) (realSecond F) :=
    weighted_realNormalPart hU.isOpen.uniqueDiffOn hs hC hK hX hY hW bX bY bW hU.determinant hG
  have hNs := contDiffOn_realSecond hF hU
  let A := freeNormalInputBudget m C K
  have hnn := normalBudget_nonneg m hC0 hK0
  have hA : 0 ≤ A := by dsimp [A,freeNormalInputBudget]; linarith
  have hCA : C ≤ A := by dsimp [A,freeNormalInputBudget]; linarith
  have hNA : normalBudget m C K ≤ A := by dsimp [A,freeNormalInputBudget]; linarith
  have hK2 : 1 ≤ K^2 := by nlinarith
  apply hunit hU.isOpen.uniqueDiffOn hs hA hK2 hX hY hNs
    (bX.mono_const hCA) (bY.mono_const hCA) (bN.mono_const hNA)
  · intro x hx
    exact NormalFrame.perp_sq_pos (hU.determinant x hx) (hU.good x hx)
      (realNormalPart_perp _ _ _ (hU.determinant x hx)).1
      (realNormalPart_perp _ _ _ (hU.determinant x hx)).2
  · intro x hx
    have hn := realNormalPart_perp (coordDeriv dx F x) (coordDeriv dy F x)
      (coordDeriv dy (coordDeriv dy F) x) (hU.determinant x hx)
    change coordDeriv dx F x ⬝ᵥ realSecond F x = 0 ∧
      coordDeriv dy F x ⬝ᵥ realSecond F x = 0 at hn
    have hgpos := NormalFrame.gramDet_pos (hU.determinant x hx)
    have he : NormalFrame.perpProduct (coordDeriv dx F x) (coordDeriv dy F x) (realSecond F x) ⬝ᵥ
        NormalFrame.perpProduct (coordDeriv dx F x) (coordDeriv dy F x) (realSecond F x) =
        NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x)*
          (realSecond F x ⬝ᵥ realSecond F x) := by
      rw [NormalFrame.perp_sq,hn.1,hn.2]
      ring
    rw [he,mul_inv_rev]
    have hgb : (NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹ ≤ K :=
      (le_abs_self _).trans (hG x hx)
    simpa only [pow_two] using mul_le_mul (hN x hx) hgb
      (inv_nonneg.mpr hgpos.le) hK0
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def realConnectionX (X Y W : RVec 4) : ℝ :=
  ((Y ⬝ᵥ Y)*(X ⬝ᵥ W)-(X ⬝ᵥ Y)*(Y ⬝ᵥ W))/NormalFrame.gramDet X Y
public def realConnectionY (X Y W : RVec 4) : ℝ :=
  ((X ⬝ᵥ X)*(Y ⬝ᵥ W)-(X ⬝ᵥ Y)*(X ⬝ᵥ W))/NormalFrame.gramDet X Y
lemma weighted_inverse_gramDet {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C K : ℝ} {m : ℕ} (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {X Y : E → RVec 4} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (bX : WeightedBound U s m C X) (bY : WeightedBound U s m C Y)
    (hne : ∀ x ∈ U, NormalFrame.gramDet (X x) (Y x) ≠ 0)
    (hInv : ∀ x ∈ U, ‖(NormalFrame.gramDet (X x) (Y x))⁻¹‖ ≤ K) :
    WeightedBound U s m (inverseGramBudget m C K)
      (fun x => (NormalFrame.gramDet (X x) (Y x))⁻¹) := by
  have hG : ContDiffOn ℝ ∞ (fun x => NormalFrame.gramDet (X x) (Y x)) U :=
    ((contDiffOn_dot_real hX hX).mul (contDiffOn_dot_real hY hY)).sub
      ((contDiffOn_dot_real hX hY).pow 2)
  have bG : WeightedBound U s m (quadraticBudget m C)
      (fun x => NormalFrame.gramDet (X x) (Y x)) := by
    convert weighted_quadratic_pair hU hs.le (zero_le_one.trans hC) hX hX hY hY bX bX bY bY using 1
    funext x
    unfold NormalFrame.gramDet
    ring
  exact bG.inv_real hU hs (quadraticBudget_ge_one m (zero_le_one.trans hC)) hK hG hne hInv
theorem weighted_realConnections {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C K : ℝ} {m : ℕ} (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {X Y W : E → RVec 4}
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hW : ContDiffOn ℝ ∞ W U)
    (bX : WeightedBound U s m C X) (bY : WeightedBound U s m C Y)
    (bW : WeightedBound U s m C W)
    (hne : ∀ x ∈ U, NormalFrame.gramDet (X x) (Y x) ≠ 0)
    (hInv : ∀ x ∈ U, ‖(NormalFrame.gramDet (X x) (Y x))⁻¹‖ ≤ K) :
    WeightedBound U s m (liftBudget m C K) (fun x => realConnectionX (X x) (Y x) (W x)) ∧
    WeightedBound U s m (liftBudget m C K) (fun x => realConnectionY (X x) (Y x) (W x)) := by
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have hq := zero_le_one.trans (quadraticBudget_ge_one m hC0)
  have hi := inverseGramBudget_nonneg m hC0 hK0
  have hG : ContDiffOn ℝ ∞ (fun x => NormalFrame.gramDet (X x) (Y x)) U :=
    ((contDiffOn_dot_real hX hX).mul (contDiffOn_dot_real hY hY)).sub
      ((contDiffOn_dot_real hX hY).pow 2)
  have hGI := hG.inv hne
  have bInv := weighted_inverse_gramDet hU hs hC hK hX hY bX bY hne hInv
  have hnX := ((contDiffOn_dot_real hY hY).mul (contDiffOn_dot_real hX hW)).sub
    ((contDiffOn_dot_real hY hX).mul (contDiffOn_dot_real hY hW))
  have hnY := ((contDiffOn_dot_real hX hX).mul (contDiffOn_dot_real hY hW)).sub
    ((contDiffOn_dot_real hX hY).mul (contDiffOn_dot_real hX hW))
  have bnx := weighted_quadratic_pair hU hs.le hC0 hY hY hX hW bY bY bX bW
  have bny := weighted_quadratic_pair hU hs.le hC0 hX hX hY hW bX bX bY bW
  constructor
  · apply (bnx.mul_real hU hs.le hq hi hnX hGI bInv).congr
    intro x hx
    change realConnectionX (X x) (Y x) (W x) = _
    simp only [realConnectionX,div_eq_mul_inv,dotProduct_comm]
    rfl
  · apply (bny.mul_real hU hs.le hq hi hnY hGI bInv).congr
    intro x hx
    change realConnectionY (X x) (Y x) (W x) = _
    rfl
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes
public def realTangentDualX (X Y : RVec 4) : RVec 4 :=
  ((Y ⬝ᵥ Y)/NormalFrame.gramDet X Y) • X+(-(X ⬝ᵥ Y)/NormalFrame.gramDet X Y) • Y
public def realTangentDualY (X Y : RVec 4) : RVec 4 :=
  (-(X ⬝ᵥ Y)/NormalFrame.gramDet X Y) • X+((X ⬝ᵥ X)/NormalFrame.gramDet X Y) • Y
public def realJetNormal (J : RealTwoJet) (i : Fin 5) := realNormalPart (J 0) (J 1) (J i)
public def realScalarCoefficients (J : RealTwoJet) : Fin 8 → ℝ :=
  ![realConnectionX (J 0) (J 1) (J 2),realConnectionY (J 0) (J 1) (J 2),
    realConnectionX (J 0) (J 1) (J 3),realConnectionY (J 0) (J 1) (J 3),
    realConnectionX (J 0) (J 1) (J 4),realConnectionY (J 0) (J 1) (J 4),
    (realJetNormal J 2 ⬝ᵥ realJetNormal J 4)/(realJetNormal J 4 ⬝ᵥ realJetNormal J 4),
    (realJetNormal J 3 ⬝ᵥ realJetNormal J 4)/(realJetNormal J 4 ⬝ᵥ realJetNormal J 4)]
public def realVectorCoefficients (J : RealTwoJet) : Fin 5 → RVec 4 :=
  ![realJetNormal J 2,realJetNormal J 3,realTangentDualX (J 0) (J 1),
    realTangentDualY (J 0) (J 1),
    (realJetNormal J 4 ⬝ᵥ realJetNormal J 4)⁻¹ • realJetNormal J 4]
lemma scalarCoefficients_complexify (J : RealTwoJet) (i : Fin 8) :
    LowJet.scalarCoefficients (complexifyJetCLM J) i = (realScalarCoefficients J i : ℂ) := by
  change LowJet.scalarCoefficients (fun k => complexify (J k)) i = _
  fin_cases i <;>
    simp [LowJet.scalarCoefficients,realScalarCoefficients,realConnectionX,
      realConnectionY,liftX,liftY,complexify_dot,complexify_gram,
      ← complexify_normalPart,realJetNormal]
lemma vectorCoefficients_complexify (J : RealTwoJet) (i : Fin 5) (a : Fin 4) :
    LowJet.vectorCoefficients (complexifyJetCLM J) i a = (realVectorCoefficients J i a : ℂ) := by
  change LowJet.vectorCoefficients (fun k => complexify (J k)) i a = _
  fin_cases i <;>
    simp [LowJet.vectorCoefficients,realVectorCoefficients,
      realTangentDualX,realTangentDualY,tangentLift,liftX,liftY,complexify_dot,complexify_gram,
      ← complexify_normalPart,realJetNormal]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def tangentDualBudget (m : ℕ) (C K : ℝ) :=
  2*(2^m*(2^m*dotBudget m C*inverseGramBudget m C K)*C)
public def normalDualBudget (m : ℕ) (C K : ℝ) :=
  2^m*((m.factorial : ℝ)^2*K^(m+1)*(1+dotBudget m C)^m)*C
lemma weighted_realTangentDuals {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C K : ℝ} {m : ℕ} (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {X Y : E → RVec 4} (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (bX : WeightedBound U s m C X) (bY : WeightedBound U s m C Y)
    (hne : ∀ x ∈ U, NormalFrame.gramDet (X x) (Y x) ≠ 0)
    (hInv : ∀ x ∈ U, ‖(NormalFrame.gramDet (X x) (Y x))⁻¹‖ ≤ K) :
    WeightedBound U s m (tangentDualBudget m C K) (fun x => realTangentDualX (X x) (Y x)) ∧
    WeightedBound U s m (tangentDualBudget m C K) (fun x => realTangentDualY (X x) (Y x)) := by
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have hdb := dotBudget_nonneg m hC0
  have hib := inverseGramBudget_nonneg m hC0 hK0
  have hG : ContDiffOn ℝ ∞ (fun x => NormalFrame.gramDet (X x) (Y x)) U :=
    ((contDiffOn_dot_real hX hX).mul (contDiffOn_dot_real hY hY)).sub
      ((contDiffOn_dot_real hX hY).pow 2)
  have hGI := hG.inv hne
  have bi := weighted_inverse_gramDet hU hs hC hK hX hY bX bY hne hInv
  have bxx : WeightedBound U s m (dotBudget m C) (fun x => X x ⬝ᵥ X x) :=
    bX.dot_real hU hs.le hC0 hC0 hX hX bX
  have bxy : WeightedBound U s m (dotBudget m C) (fun x => X x ⬝ᵥ Y x) :=
    bX.dot_real hU hs.le hC0 hC0 hX hY bY
  have byy : WeightedBound U s m (dotBudget m C) (fun x => Y x ⬝ᵥ Y x) :=
    bY.dot_real hU hs.le hC0 hC0 hY hY bY
  have hxx := (contDiffOn_dot_real hX hX).mul hGI
  have hxy := (contDiffOn_dot_real hX hY).mul hGI
  have hyy := (contDiffOn_dot_real hY hY).mul hGI
  have cxx := bxx.mul_real hU hs.le hdb hib (contDiffOn_dot_real hX hX) hGI bi
  have cxy := bxy.mul_real hU hs.le hdb hib (contDiffOn_dot_real hX hY) hGI bi
  have cyy := byy.mul_real hU hs.le hdb hib (contDiffOn_dot_real hY hY) hGI bi
  have hc : 0 ≤ 2^m*dotBudget m C*inverseGramBudget m C K := by positivity
  have vxx := cxx.smul_real_pi hU hs hc hC0 hxx hY bY
  have vyx := cyy.smul_real_pi hU hs hc hC0 hyy hX bX
  have vxy := cxy.smul_real_pi hU hs hc hC0 hxy hX bX
  have vyy := cxy.smul_real_pi hU hs hc hC0 hxy hY bY
  constructor
  · have hh := vyx.sub hU hs.le (hyy.smul hX) (hxy.smul hY) vyy
    have hh' : WeightedBound U s m (tangentDualBudget m C K)
        (fun x => ((Y x ⬝ᵥ Y x)*(NormalFrame.gramDet (X x) (Y x))⁻¹) • X x-
          ((X x ⬝ᵥ Y x)*(NormalFrame.gramDet (X x) (Y x))⁻¹) • Y x) := by
      exact (hh.congr (fun _ _ => rfl)).mono_const (by unfold tangentDualBudget; linarith)
    apply hh'.congr
    intro x hx
    simp [realTangentDualX,div_eq_mul_inv,sub_eq_add_neg]
  · have hh := vxx.sub hU hs.le (hxx.smul hY) (hxy.smul hX) vxy
    have hh' : WeightedBound U s m (tangentDualBudget m C K)
        (fun x => ((X x ⬝ᵥ X x)*(NormalFrame.gramDet (X x) (Y x))⁻¹) • Y x-
          ((X x ⬝ᵥ Y x)*(NormalFrame.gramDet (X x) (Y x))⁻¹) • X x) := by
      exact (hh.congr (fun _ _ => rfl)).mono_const (by unfold tangentDualBudget; linarith)
    apply hh'.congr
    intro x hx
    simp [realTangentDualY,div_eq_mul_inv,sub_eq_add_neg,add_comm]
lemma weighted_vector_over_norm_sq {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s C K : ℝ} {m : ℕ} (hs : 0 < s) (hC : 0 ≤ C) (hK : 1 ≤ K)
    {V : E → RVec 4} (hV : ContDiffOn ℝ ∞ V U) (bV : WeightedBound U s m C V)
    (hpos : ∀ x ∈ U, 0 < V x ⬝ᵥ V x) (hi : ∀ x ∈ U, (V x ⬝ᵥ V x)⁻¹ ≤ K) :
    WeightedBound U s m (normalDualBudget m C K) (fun x => (V x ⬝ᵥ V x)⁻¹ • V x) := by
  have hdot := contDiffOn_dot_real hV hV
  have hd := dotBudget_nonneg m hC
  have bdot : WeightedBound U s m (1+dotBudget m C) (fun x => V x ⬝ᵥ V x) :=
    (bV.dot_real hU hs.le hC hC hV hV bV).mono_const (by change dotBudget m C ≤ _; linarith)
  have hinv : ∀ x ∈ U, ‖(V x ⬝ᵥ V x)⁻¹‖ ≤ K := by
    intro x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos x hx).le)] using hi x hx
  have bi := bdot.inv_real hU hs (by linarith : 1 ≤ 1+dotBudget m C) hK hdot
    (fun x hx => (hpos x hx).ne') hinv
  exact bi.smul_real_pi hU hs (by positivity) hC (hdot.inv (fun x hx => (hpos x hx).ne')) hV bV
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def normalRatioBudget (m : ℕ) (C K : ℝ) :=
  2^m*dotBudget m C*((m.factorial : ℝ)^2*K^(m+1)*(1+dotBudget m C)^m)
public def reconstructionBudget (m : ℕ) (C K : ℝ) :=
  1+liftBudget m C K+normalBudget m C K+tangentDualBudget m C K+
    normalDualBudget m (normalBudget m C K) K+normalRatioBudget m (normalBudget m C K) K
lemma reconstructionBudget_bounds (m : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    1 ≤ reconstructionBudget m C K ∧
    liftBudget m C K ≤ reconstructionBudget m C K ∧
    normalBudget m C K ≤ reconstructionBudget m C K ∧
    tangentDualBudget m C K ≤ reconstructionBudget m C K ∧
    normalDualBudget m (normalBudget m C K) K ≤ reconstructionBudget m C K ∧
    normalRatioBudget m (normalBudget m C K) K ≤ reconstructionBudget m C K := by
  have hl := liftBudget_nonneg m hC hK
  have hn : 0 ≤ normalBudget m C K := by unfold normalBudget; positivity
  have hi := inverseGramBudget_nonneg m hC hK
  have hd := dotBudget_nonneg m hC
  have hdn := dotBudget_nonneg m hn
  have ht : 0 ≤ tangentDualBudget m C K := by unfold tangentDualBudget; positivity
  have hnd : 0 ≤ normalDualBudget m (normalBudget m C K) K := by unfold normalDualBudget; positivity
  have hnr : 0 ≤ normalRatioBudget m (normalBudget m C K) K := by unfold normalRatioBudget; positivity
  unfold reconstructionBudget
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem weighted_realJet_coefficients {U : Set E} (hU : UniqueDiffOn ℝ U)
    {J : E → RealTwoJet} (hJ : ContDiff ℝ ∞ J) {s C K : ℝ} {m : ℕ}
    (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K) (bJ : WeightedBound U s m C J)
    (hD : ∀ x ∈ U, NormalFrame.gramDet (J x 0) (J x 1) ≠ 0)
    (hN : ∀ x ∈ U, realJetNormal (J x) 4 ≠ 0)
    (hGD : ∀ x ∈ U, ‖(NormalFrame.gramDet (J x 0) (J x 1))⁻¹‖ ≤ K)
    (hGN : ∀ x ∈ U, ‖(realJetNormal (J x) 4 ⬝ᵥ realJetNormal (J x) 4)⁻¹‖ ≤ K) :
    (∀ i, WeightedBound U s m (reconstructionBudget m C K) (fun x => realScalarCoefficients (J x) i)) ∧
    (∀ i, WeightedBound U s m (reconstructionBudget m C K) (fun x => realVectorCoefficients (J x) i)) := by
  have hC0 := zero_le_one.trans hC
  have hK0 := zero_le_one.trans hK
  have hJs (i : Fin 5) : ContDiff ℝ ∞ (fun x => J x i) := contDiff_pi.mp hJ i
  have bj (i : Fin 5) := bJ.component hU hs.le hC0 hJ.contDiffOn i
  have bc (i : Fin 5) := weighted_realConnections hU hs hC hK
    (hJs 0).contDiffOn (hJs 1).contDiffOn (hJs i).contDiffOn (bj 0) (bj 1) (bj i) hD hGD
  have bN (i : Fin 5) : WeightedBound U s m (normalBudget m C K) (fun x => realJetNormal (J x) i) :=
    weighted_realNormalPart hU hs hC hK (hJs 0).contDiffOn (hJs 1).contDiffOn
      (hJs i).contDiffOn (bj 0) (bj 1) (bj i) hD hGD
  have hNs (i : Fin 5) : ContDiffOn ℝ ∞ (fun x => realJetNormal (J x) i) U := by
    intro x hx
    exact (contDiffAt_realNormalPart (hJs 0).contDiffAt (hJs 1).contDiffAt
      (hJs i).contDiffAt (hD x hx)).contDiffWithinAt
  have hn0 : 0 ≤ normalBudget m C K := by
    have hh := liftBudget_nonneg m hC0 hK0
    unfold normalBudget
    positivity
  have hd0 := dotBudget_nonneg m hn0
  have hpos : ∀ x ∈ U, 0 < realJetNormal (J x) 4 ⬝ᵥ realJetNormal (J x) 4 := by
    intro x hx
    have hh : 0 ≤ realJetNormal (J x) 4 ⬝ᵥ realJetNormal (J x) 4 :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    exact hh.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr (hN x hx))
  have hplain : ∀ x ∈ U, (realJetNormal (J x) 4 ⬝ᵥ realJetNormal (J x) 4)⁻¹ ≤ K :=
    fun x hx => (le_abs_self _).trans (hGN x hx)
  have hsq := contDiffOn_dot_real (hNs 4) (hNs 4)
  have bsq : WeightedBound U s m (1+dotBudget m (normalBudget m C K))
      (fun x => realJetNormal (J x) 4 ⬝ᵥ realJetNormal (J x) 4) :=
    ((bN 4).dot_real hU hs.le hn0 hn0 (hNs 4) (hNs 4) (bN 4)).mono_const (by
      change dotBudget m (normalBudget m C K) ≤ _
      linarith)
  have binv := bsq.inv_real hU hs (by linarith : 1 ≤ 1+dotBudget m (normalBudget m C K))
    hK hsq (fun x hx => (hpos x hx).ne') hGN
  have hsqi := hsq.inv (fun x hx => (hpos x hx).ne')
  have hbi : 0 ≤ (m.factorial : ℝ)^2*K^(m+1)*(1+dotBudget m (normalBudget m C K))^m := by positivity
  have bratio (i : Fin 5) : WeightedBound U s m (normalRatioBudget m (normalBudget m C K) K)
      (fun x => (realJetNormal (J x) i ⬝ᵥ realJetNormal (J x) 4)/
        (realJetNormal (J x) 4 ⬝ᵥ realJetNormal (J x) 4)) := by
    have hh := ((bN i).dot_real hU hs.le hn0 hn0 (hNs i) (hNs 4) (bN 4)).mul_real
      hU hs.le hd0 hbi (contDiffOn_dot_real (hNs i) (hNs 4)) hsqi binv
    exact hh.congr (fun x hx => div_eq_mul_inv _ _)
  have bduals := weighted_realTangentDuals hU hs hC hK (hJs 0).contDiffOn (hJs 1).contDiffOn
    (bj 0) (bj 1) hD hGD
  have bnormal := weighted_vector_over_norm_sq hU hs hn0 hK (hNs 4) (bN 4) hpos hplain
  obtain ⟨_,hbl,hbn,hbt,hbnd,hbnr⟩ := reconstructionBudget_bounds m hC0 hK0
  constructor
  · intro i
    fin_cases i
    · exact (bc 2).1.mono_const hbl
    · exact (bc 2).2.mono_const hbl
    · exact (bc 3).1.mono_const hbl
    · exact (bc 3).2.mono_const hbl
    · exact (bc 4).1.mono_const hbl
    · exact (bc 4).2.mono_const hbl
    · exact (bratio 2).mono_const hbnr
    · exact (bratio 3).mono_const hbnr
  · intro i
    fin_cases i
    · exact (bN 2).mono_const hbn
    · exact (bN 3).mono_const hbn
    · exact bduals.1.mono_const hbt
    · exact bduals.2.mono_const hbt
    · exact bnormal.mono_const hbnd
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
namespace ClosedSurfaceR4.RealModes
public def HasPolynomialBound (f : ℝ → ℝ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → 0 ≤ f x ∧ f x ≤ C*x^d
lemma polynomialBound_const {c : ℝ} (hc : 0 ≤ c) : HasPolynomialBound (fun _ => c) := by
  exact ⟨0,max 1 c,le_max_left _ _,fun x _ => ⟨hc,by
    simp only [pow_zero,mul_one]
    exact le_max_right (1 : ℝ) c⟩⟩
lemma polynomialBound_id : HasPolynomialBound (fun x => x) := by
  exact ⟨1,1,le_rfl,fun x hx => ⟨zero_le_one.trans hx,by simp⟩⟩
lemma HasPolynomialBound.add {f g : ℝ → ℝ} (hf : HasPolynomialBound f)
    (hg : HasPolynomialBound g) : HasPolynomialBound (fun x => f x+g x) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,C+D,by linarith,?_⟩
  intro x hx
  have hf' := hf x hx
  have hg' := hg x hx
  refine ⟨add_nonneg hf'.1 hg'.1,?_⟩
  calc
    f x+g x ≤ C*x^d+D*x^e := add_le_add hf'.2 hg'.2
    _ ≤ C*x^(d+e)+D*x^(d+e) := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_right d e)) (zero_le_one.trans hC))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_left e d)) (zero_le_one.trans hD))
    _ = (C+D)*x^(d+e) := by ring
lemma HasPolynomialBound.mul {f g : ℝ → ℝ} (hf : HasPolynomialBound f)
    (hg : HasPolynomialBound g) : HasPolynomialBound (fun x => f x*g x) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,C*D,by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)],?_⟩
  intro x hx
  have hf' := hf x hx
  have hg' := hg x hx
  refine ⟨mul_nonneg hf'.1 hg'.1,?_⟩
  calc
    f x*g x ≤ (C*x^d)*(D*x^e) := mul_le_mul hf'.2 hg'.2 hg'.1
      (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hx) _))
    _ = (C*D)*x^(d+e) := by rw [pow_add]; ring
lemma HasPolynomialBound.pow {f : ℝ → ℝ} (hf : HasPolynomialBound f) (n : ℕ) :
    HasPolynomialBound (fun x => (f x)^n) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  refine ⟨d*n,C^n,one_le_pow₀ hC,?_⟩
  intro x hx
  have hh := hf x hx
  refine ⟨pow_nonneg hh.1 _,?_⟩
  calc
    (f x)^n ≤ (C*x^d)^n := pow_le_pow_left₀ hh.1 hh.2 _
    _ = C^n*x^(d*n) := by rw [mul_pow,pow_mul]
lemma normalBudget_polynomial (m : ℕ) : HasPolynomialBound (fun x => normalBudget m x x) := by
  unfold normalBudget liftBudget inverseGramBudget quadraticBudget dotBudget
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
lemma freeNormalBudget_polynomial (m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    HasPolynomialBound (fun x => freeNormalBudget m D x x) := by
  unfold freeNormalBudget freeNormalInputBudget perpBudget minorTermBudget crossBudget
    normalBudget liftBudget inverseGramBudget quadraticBudget dotBudget
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
lemma reconstructionBudget_polynomial (m : ℕ) :
    HasPolynomialBound (fun x => reconstructionBudget m x x) := by
  unfold reconstructionBudget normalRatioBudget normalDualBudget tangentDualBudget
    normalBudget liftBudget inverseGramBudget quadraticBudget dotBudget
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
namespace ClosedSurfaceR4.RealModes
lemma HasPolynomialBound.of_le {f g : ℝ → ℝ} (hg : HasPolynomialBound g)
    (h0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hle : ∀ x, 1 ≤ x → f x ≤ g x) :
    HasPolynomialBound f := by
  obtain ⟨d,C,hC,hg⟩ := hg
  exact ⟨d,C,hC,fun x hx => ⟨h0 x hx,(hle x hx).trans (hg x hx).2⟩⟩
lemma HasPolynomialBound.max {f g : ℝ → ℝ} (hf : HasPolynomialBound f)
    (hg : HasPolynomialBound g) : HasPolynomialBound (fun x => max (f x) (g x)) := by
  have hfn : ∀ x, 1 ≤ x → 0 ≤ f x := by
    obtain ⟨_,_,_,h⟩ := hf
    exact fun x hx => (h x hx).1
  have hgn : ∀ x, 1 ≤ x → 0 ≤ g x := by
    obtain ⟨_,_,_,h⟩ := hg
    exact fun x hx => (h x hx).1
  exact (hf.add hg).of_le (fun x hx => (hfn x hx).trans (le_max_left _ _))
    (fun x hx => max_le (le_add_of_nonneg_right (hgn x hx)) (le_add_of_nonneg_left (hfn x hx)))
lemma HasPolynomialBound.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, HasPolynomialBound (f i)) :
    HasPolynomialBound (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialBound_const (show (0:ℝ) ≤ 0 by rfl)
  | @insert i s hi ih =>
    have h := (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi] using h
lemma HasPolynomialBound.comp {f g : ℝ → ℝ} (hf : HasPolynomialBound f)
    (hg : HasPolynomialBound g) (hge : ∀ x, 1 ≤ x → 1 ≤ g x) :
    HasPolynomialBound (fun x => f (g x)) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨e*d,C*D^d,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD),?_⟩
  intro x hx
  refine ⟨(hf (g x) (hge x hx)).1,?_⟩
  calc
    f (g x) ≤ C*(g x)^d := (hf (g x) (hge x hx)).2
    _ ≤ C*(D*x^e)^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hg x hx).1 (hg x hx).2 _) (zero_le_one.trans hC)
    _ = (C*D^d)*x^(e*d) := by rw [mul_pow,pow_mul]; ring
theorem HasPolynomialBound.at_inverse_scale {f : ℝ → ℝ} (hf : HasPolynomialBound f)
    (p : ℕ) : ∃ d : ℕ, ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 1 ≤ C ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 → 0 ≤ f (D/z^p) ∧ f (D/z^p) ≤ C/z^d := by
  obtain ⟨d,A,hA,hf⟩ := hf
  refine ⟨p*d,fun D hD => ⟨A*D^d,one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD),?_⟩⟩
  intro z hz hz1
  have hzD : 1 ≤ D/z^p := by
    apply (le_div_iff₀ (pow_pos hz p)).mpr
    simpa only [one_mul] using (pow_le_one₀ hz.le hz1).trans hD
  refine ⟨(hf _ hzD).1,?_⟩
  calc
    f (D/z^p) ≤ A*(D/z^p)^d := (hf _ hzD).2
    _ = (A*D^d)/z^(p*d) := by rw [div_pow,pow_mul]; ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
public def powerThreshold (n : ℕ) (c b : ℝ) : ℝ := (min 1 (b/(c+1)))^n
theorem powerThreshold_spec {n : ℕ} (hn : 0 < n) {c b p : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (hp : (n : ℝ)⁻¹ ≤ p) :
    0 < powerThreshold n c b ∧ powerThreshold n c b ≤ 1 ∧
    ∀ t : ℝ, 0 < t → t < powerThreshold n c b → c*t^p < b := by
  let q := min 1 (b/(c+1))
  have hq : 0 < q := lt_min zero_lt_one (div_pos hb (by linarith))
  have hq1 : q ≤ 1 := min_le_left _ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨pow_pos hq n, pow_le_one₀ hq.le hq1,?_⟩
  intro t ht hsmall
  have ht1 : t ≤ 1 := hsmall.le.trans (pow_le_one₀ hq.le hq1)
  have hroot : t^((n : ℝ)⁻¹) < q := by
    have h := Real.rpow_lt_rpow ht.le hsmall (inv_pos.mpr hn')
    change t^((n : ℝ)⁻¹) < (q^n)^((n : ℝ)⁻¹) at h
    rwa [← Real.rpow_natCast, Real.rpow_rpow_inv hq.le hn'.ne'] at h
  have htp : t^p < q :=
    (Real.rpow_le_rpow_of_exponent_ge ht ht1 hp).trans_lt hroot
  have hqb : (c+1)*q ≤ b := by
    have h := (le_div_iff₀ (show 0 < c+1 by linarith)).mp
      (show q ≤ b/(c+1) from min_le_right _ _)
    nlinarith
  calc
    c*t^p ≤ (c+1)*t^p := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
    _ < (c+1)*q := mul_lt_mul_of_pos_left htp (by linarith)
    _ ≤ b := hqb
lemma powerThreshold_inverse_le {n : ℕ} {c b C B : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (hC : c ≤ C) (hB : b⁻¹ ≤ B) :
    (powerThreshold n c b)⁻¹ ≤ (1+(C+1)*B)^n := by
  have hC0 : 0 ≤ C := hc.trans hC
  have hB0 : 0 ≤ B := (inv_pos.mpr hb).le.trans hB
  have hq : 0 < min 1 (b/(c+1)) := lt_min zero_lt_one (div_pos hb (by linarith))
  have hi : (min 1 (b/(c+1)))⁻¹ ≤ 1+(C+1)*B := by
    have hh : (c+1)/b ≤ (C+1)*B := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (by linarith) hB (inv_nonneg.mpr hb.le) (by linarith)
    by_cases hle : b/(c+1) ≤ 1
    · rw [min_eq_right hle, inv_div]
      linarith
    · rw [min_eq_left (le_of_not_ge hle), inv_one]
      nlinarith
  rw [powerThreshold, ← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hi n
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
public def correctionBudgetThreshold (A B a N L : ℝ) : ℝ :=
  min (powerThreshold 5 |N*(1+B)| (B-A))
    (powerThreshold 5 |L*(1+2*B)| (a/8))
theorem correctionBudgetThreshold_spec {A B a N L : ℝ} (hAB : A < B) (ha : 0 < a) :
    0 < correctionBudgetThreshold A B a N L ∧
    correctionBudgetThreshold A B a N L ≤ 1 ∧
    ∀ t : ℝ, 0 < t → t < correctionBudgetThreshold A B a N L →
      A+N*t^(1/5 : ℝ)*(1+B) ≤ B ∧ L*(1+2*B)*t^(1/5 : ℝ) ≤ a/8 := by
  have h₁ := powerThreshold_spec (n := 5) (by decide) (abs_nonneg (N*(1+B)))
    (sub_pos.mpr hAB) (show ((5 : ℕ) : ℝ)⁻¹ ≤ (1/5 : ℝ) by norm_num)
  have h₂ := powerThreshold_spec (n := 5) (by decide) (abs_nonneg (L*(1+2*B)))
    (show 0 < a/8 by positivity) (show ((5 : ℕ) : ℝ)⁻¹ ≤ (1/5 : ℝ) by norm_num)
  refine ⟨lt_min h₁.1 h₂.1, (min_le_left _ _).trans h₁.2.1,?_⟩
  intro t ht hsmall
  have h₁t := (h₁.2.2 t ht (hsmall.trans_le (min_le_left _ _))).le
  have h₂t := (h₂.2.2 t ht (hsmall.trans_le (min_le_right _ _))).le
  have hpow : 0 ≤ t^(1/5 : ℝ) := Real.rpow_nonneg ht.le _
  have hn := mul_le_mul_of_nonneg_right (le_abs_self (N*(1+B))) hpow
  have hl := mul_le_mul_of_nonneg_right (le_abs_self (L*(1+2*B))) hpow
  constructor
  · nlinarith
  · exact hl.trans h₂t
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle
open JetPolynomial (Base)
local instance coupledModelNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance coupledModelSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance coupledModelComplete : CompleteSpace TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def InputBound (t : ℝ) (m : ℕ) (C : ℝ) (G : M → Space)
    (H : ∀ p : M, CovariantTwoTensor p) : Prop :=
  A.ShiftedBound 2 m t C G ∧ A.TensorWeightedBound t m C H
theorem coupled_smoothing_tail (r m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : M → Space) (H : ∀ p : M, CovariantTwoTensor p)
      (s t τ B C : ℝ),
      0 < τ → τ ≤ s → s ≤ t → t ≤ 1 → 0 ≤ B → 0 ≤ C →
      ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (H p)) →
      A.InputBound t r B G H → A.InputBound t m C G H →
      A.InputBound τ m
        (D * tailConstant r * (B * (s / t) ^ r + C * (τ / t) ^ r))
        (G - A.smooth r s G) (fun p => H p - A.tensorSmooth r s H p) := by
  obtain ⟨DG, hDG, hG⟩ := A.smoothing_shifted_tail (V := Space) r 2 m
  obtain ⟨DH, hDH, hH⟩ := A.tensor_smoothing_tail r m
  refine ⟨DG + DH, add_nonneg hDG hDH, ?_⟩
  intro G H s t τ B C hτ hτs hst ht1 hB hC hGs hHs hbr hcm
  have hs : 0 < s := hτ.trans_le hτs
  have ht : 0 < t := hs.trans_le hst
  have hsize : 0 ≤ B * (s / t) ^ r + C * (τ / t) ^ r := by positivity
  have hg := hG G s t τ B C hτ hτs hst ht1 hB hC hGs hbr.1 hcm.1
  have hh := hH H s t τ B C hτ hτs hst ht1 hB hC hHs hbr.2 hcm.2
  constructor
  · intro i j hj x
    exact (hg i j hj x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDH) (tailConstant_nonneg r)) hsize)
  · intro i
    exact (hh i).mono_const (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDG) (tailConstant_nonneg r)) hsize)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
local instance inputSizeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputSizeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputSizeDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputSizeDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputSizeSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputSizeSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma inputBound_mono_const {t C D : ℝ} {m : ℕ} {G : M → Space}
    {H : ∀ p : M, CovariantTwoTensor p} (hb : A.InputBound t m C G H)
    (hCD : C ≤ D) : A.InputBound t m D G H := by
  constructor
  · intro i j hj x
    exact (hb.1 i j hj x).trans hCD
  · intro i
    exact (hb.2 i).mono_const hCD
omit [CompactSpace M] in
lemma inputBound_mono_order {t C : ℝ} {m r : ℕ} {G : M → Space}
    {H : ∀ p : M, CovariantTwoTensor p} (hb : A.InputBound t m C G H)
    (hr : r ≤ m) : A.InputBound t r C G H := by
  constructor
  · intro i j hj x
    exact hb.1 i j (hj.trans (Nat.add_le_add_left hr 2)) x
  · intro i
    exact (hb.2 i).mono_order hr
public def inputSize (t : ℝ) (m : ℕ) (G : M → Space)
    (H : ∀ p : M, CovariantTwoTensor p) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ A.InputBound t m C G H}
omit [CompactSpace M] in
lemma inputSize_nonneg {t : ℝ} {m : ℕ} {G : M → Space}
    {H : ∀ p : M, CovariantTwoTensor p}
    (hex : ∃ C : ℝ, 0 ≤ C ∧ A.InputBound t m C G H) :
    0 ≤ A.inputSize t m G H := by
  apply le_csInf hex
  intro C hC
  exact hC.1
omit [CompactSpace M] in
lemma inputSize_le {t C : ℝ} {m : ℕ} {G : M → Space}
    {H : ∀ p : M, CovariantTwoTensor p}
    (hC : 0 ≤ C) (hb : A.InputBound t m C G H) :
    A.inputSize t m G H ≤ C := by
  exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨hC,hb⟩
omit [CompactSpace M] in
lemma inputSize_bound {t : ℝ} {m : ℕ} {G : M → Space}
    {H : ∀ p : M, CovariantTwoTensor p}
    (hex : ∃ C : ℝ, 0 ≤ C ∧ A.InputBound t m C G H) :
    A.InputBound t m (A.inputSize t m G H) G H := by
  constructor
  · intro i j hj x
    exact le_csInf hex (fun C hC => hC.2.1 i j hj x)
  · intro i j hj x hx
    exact le_csInf hex (fun C hC => hC.2.2 i j hj x hx)
omit [CompactSpace M] in
lemma inputSize_le_iff {t C : ℝ} {m : ℕ} {G : M → Space}
    {H : ∀ p : M, CovariantTwoTensor p}
    (hex : ∃ D : ℝ, 0 ≤ D ∧ A.InputBound t m D G H) (hC : 0 ≤ C) :
    A.inputSize t m G H ≤ C ↔ A.InputBound t m C G H := by
  exact ⟨fun h => A.inputBound_mono_const (A.inputSize_bound hex) h,
    A.inputSize_le hC⟩
omit [CompactSpace M] in
lemma inputSize_mono_order {t : ℝ} {m r : ℕ} {G : M → Space}
    {H : ∀ p : M, CovariantTwoTensor p}
    (hex : ∃ C : ℝ, 0 ≤ C ∧ A.InputBound t m C G H) (hr : r ≤ m) :
    A.inputSize t r G H ≤ A.inputSize t m G H :=
  A.inputSize_le (A.inputSize_nonneg hex)
    (A.inputBound_mono_order (A.inputSize_bound hex) hr)
theorem exists_input_bound {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ)
    {G : M → Space} {H : ∀ p : M, CovariantTwoTensor p}
    (hG : ContMDiff planeModel spaceModel ∞ G)
    (hH : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (H p))) :
    ∃ C : ℝ, 0 ≤ C ∧ A.InputBound t m C G H := by
  obtain ⟨CG,hCG,hGb⟩ := A.exists_shifted_bound 2 m hG
  obtain ⟨CH,hCH,hHb⟩ := A.exists_bundle_bound A.tensorTriv A.tensorTriv_domain m hH
  refine ⟨CG+CH,add_nonneg hCG hCH,?_,?_⟩
  · intro i j hj x
    have hh := hGb i j hj x
    simp only [one_pow,one_mul] at hh
    calc
      _ ≤ 1*‖iteratedFDeriv ℝ j (localize (i : M) (A.weight i) G) x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht1) (norm_nonneg _)
      _ ≤ CG+CH := by simpa only [one_mul] using hh.trans (le_add_of_nonneg_right hCH)
  · intro i
    exact ((hHb i).shrink_scale ht ht1).mono_const (le_add_of_nonneg_left hCG)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem shifted_zero_bound_of_near {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      ∀ b : ℝ, A.WeightedBound 1 2 b (G-F) →
      ∀ t : ℝ, A.ShiftedBound 2 0 t (P+b) G := by
  obtain ⟨P,hP,hbase⟩ := A.exists_shifted_bound 2 0 hF
  have hbase' : A.WeightedBound 1 2 P F := by
    intro i j hj x _
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hbase i j (by omega) x
  refine ⟨P,hP,?_⟩
  intro G hG b hnear t
  have hsum := A.weightedBound_add (hG.sub hF) hF zero_le_one hnear hbase'
  change A.WeightedBound 1 2 (b+P) ((G-F)+F) at hsum
  have he : (G-F)+F = G := by abel
  rw [he] at hsum
  intro i j hj x
  have hj2 : j ≤ 2 := by omega
  have hh := hsum i j hj2 x (mem_univ x)
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,
    Nat.sub_eq_zero_of_le hj2,pow_zero,add_comm] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
theorem exact_input_recurrence_bound {t P P₀ Pm B C L B₀ : ℝ} {k : ℕ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 10 ≤ k)
    (hPm : 0 ≤ Pm) (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀) :
    P+P₀+t^(6/5 : ℝ)*Pm+(t^(6/5 : ℝ)/t)*C+
      (B*(t^(k : ℝ)*t^(6/5 : ℝ)))/(t^(6/5 : ℝ))^2+
      L*(1+B₀+C)*t^(1/5 : ℝ) ≤
    P+P₀+(Pm+B+L*(1+B₀)+1+L)*t^(1/5 : ℝ)*(1+C) := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hτ : t^(6/5 : ℝ) ≤ t^(1/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hratio : t^(6/5 : ℝ)/t = t^(1/5 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_sub ht]
    norm_num
  have hquotient : (t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^2 =
      t^((k : ℝ)-(6/5 : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,scale_quotient_product ht]
    congr 1
    ring
  have hquotient_le : (t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^2 ≤ t^(1/5 : ℝ) := by
    rw [hquotient]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hterm : (B*(t^(k : ℝ)*t^(6/5 : ℝ)))/(t^(6/5 : ℝ))^2 ≤ B*t^(1/5 : ℝ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hquotient_le hB
  calc
    _ ≤ P+P₀+t^(1/5 : ℝ)*Pm+t^(1/5 : ℝ)*C+B*t^(1/5 : ℝ)+
        L*(1+B₀+C)*t^(1/5 : ℝ) := by
      rw [hratio]
      gcongr
    _ = P+P₀+(Pm+C+B+L*(1+B₀+C))*t^(1/5 : ℝ) := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [mul_assoc _ _ (1+C),mul_comm (t^(1/5 : ℝ)) (1+C),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      nlinarith [mul_nonneg hPm hC,mul_nonneg hB hC,
        mul_nonneg (mul_nonneg hL hB₀) hC]
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
theorem exact_scale_positive {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 < t^((6/5 : ℝ)*((k : ℝ)+1)) ∧ 0 < t^(k : ℝ) ∧
      0 < t^(6/5 : ℝ) ∧ 0 < t^(11/10 : ℝ) :=
  ⟨Real.rpow_pos_of_pos ht _,Real.rpow_pos_of_pos ht _,
    Real.rpow_pos_of_pos ht _,Real.rpow_pos_of_pos ht _⟩
theorem exact_scale_order {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {k : ℕ} (hk : 10 ≤ k) :
    t^((6/5 : ℝ)*((k : ℝ)+1)) ≤ t^(k : ℝ) ∧
      t^(k : ℝ) ≤ t^(6/5 : ℝ) ∧ t^(6/5 : ℝ) ≤ t^(11/10 : ℝ) ∧
      t^(11/10 : ℝ) ≤ t := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith),
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith),
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num),?_⟩
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (show (1 : ℝ) ≤ 11/10 by norm_num)
theorem next_amplitude_scale {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t^((6/5 : ℝ)*((k : ℝ)+1)) = (t^(6/5 : ℝ))^(k+1) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
  simp only [Nat.cast_add,Nat.cast_one]
theorem amplitude_scale_nat (t : ℝ) (k : ℕ) : t^(k : ℝ) = t^k :=
  Real.rpow_natCast t k
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates PhaseMean
lemma weighted_realLinearizedTensor_of_derivatives {n : ℕ} {U : Set Base}
    (hU : IsOpen U) {X Y : RField n} {s C D : ℝ} {m : ℕ}
    (hs : 0 < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hbX : ∀ v : Base, ‖v‖ ≤ 1 → WeightedBound U s m C (coordDeriv v X))
    (hbY : ∀ v : Base, ‖v‖ ≤ 1 → WeightedBound U s m D (coordDeriv v Y)) :
    WeightedBound U s m (2*(n:ℝ)*(2^m*C*D)) (realLinearizedTensor X Y) := by
  have hdot (v w : Base) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :=
    (hbX v hv).dot_real hU.uniqueDiffOn hs.le hC hD
      (contDiffOn_coordDeriv_vector hU hX v) (contDiffOn_coordDeriv_vector hU hY w) (hbY w hw)
  apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
  · exact contDiffOn_pi.mp (contDiffOn_realLinearizedTensor hU hX hY)
  · intro i
    have hh := (hdot _ _ (norm_firstDirection i) (norm_secondDirection i)).add hU.uniqueDiffOn hs.le
      (contDiffOn_realDot (contDiffOn_coordDeriv_vector hU hX _) (contDiffOn_coordDeriv_vector hU hY _))
      (contDiffOn_realDot (contDiffOn_coordDeriv_vector hU hX _) (contDiffOn_coordDeriv_vector hU hY _))
      (hdot _ _ (norm_secondDirection i) (norm_firstDirection i))
    simp only [Fintype.card_fin] at hh
    have he : (n:ℝ)*(2^m*C*D)+(n:ℝ)*(2^m*C*D) = 2*(n:ℝ)*(2^m*C*D) := by ring
    rw [he] at hh
    simpa only [realLinearizedTensor_apply,realLinearized] using hh
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance shiftedLinearBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance shiftedLinearBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance shiftedLinearBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance shiftedLinearBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance shiftedLinearBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance shiftedLinearBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem global_shifted_linear_metric_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (τ a b : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ a → 0 ≤ b →
      ∀ (U V : M → Space), ContMDiff planeModel spaceModel ∞ U →
      ContMDiff planeModel spaceModel ∞ V →
      A.ShiftedBound 1 m τ a U → A.WeightedBound τ (m+1) b V →
      A.TensorWeightedBound τ m (D*(a*b/τ)) (linearMetricTensor U V) := by
  classical
  choose E hE he using fun i : A.centers => A.vectorPlaneRead_prefix_bounds (V := Space) i 1 m
  choose E' hE' he' using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i (m+1)
  choose Q hQ hq using fun i : A.centers => A.planeWeight_square_bound i m
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖
  let C := fun i : A.centers => L*E i
  let C' := fun i : A.centers => L*E' i
  let B := fun i : A.centers => 8*2^m*C i*C' i
  let K := fun i : A.centers => 2^m*Q i*B i
  have hC (i) : 0 ≤ C i := mul_nonneg (norm_nonneg _) (hE i)
  have hC' (i) : 0 ≤ C' i := mul_nonneg (norm_nonneg _) (hE' i)
  have hB (i) : 0 ≤ B i := by
    have hc := hC i
    have hc' := hC' i
    dsimp [B]
    positivity
  have hK (i) : 0 ≤ K i := by
    have hbi := hB i
    have hqi := hQ i
    dsimp [K]
    positivity
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hK i)
  refine ⟨D*∑ i, K i,mul_nonneg hD hsum,?_⟩
  intro τ a b hτ hτ1 ha hb U V hU hV hbU hbV
  have hread (X : M → Space) (hX : ContMDiff planeModel spaceModel ∞ X)
      (c : ℝ) (hc : 0 ≤ c) (hx : A.WeightedBound τ (m+1) c X) (i : A.centers) :
      WeightedEstimates.WeightedBound univ τ (m+1) (C' i*c) (spaceCoordinates ∘ A.vectorPlaneRead i X) := by
    have hh := (he' i X τ c hτ hτ1 hc hX hx).linear uniqueDiffOn_univ hτ.le
      (A.vectorPlaneRead_smooth i hX).contDiffOn spaceCoordinates.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C',L]
    all_goals ring
  have hreadU (i : A.centers) (v : SmallModes.Base) (hv : ‖v‖ ≤ 1) :
      WeightedEstimates.WeightedBound univ τ m (C i*a)
        (SmallModes.coordDeriv v (spaceCoordinates ∘ A.vectorPlaneRead i U)) := by
    apply prefix_directional_bound
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hU)) hτ (mul_nonneg (hC i) ha)
      (v := v) (hv := hv)
    intro j hj
    have hh := (he i U τ a hτ hτ1 ha hU hbU j (by omega)).linear
      uniqueDiffOn_univ (by norm_num : (0:ℝ) ≤ 1)
      (A.vectorPlaneRead_smooth i hU).contDiffOn spaceCoordinates.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T := fun i => RealModes.realLinearizedTensor
    (spaceCoordinates ∘ A.vectorPlaneRead i U) (spaceCoordinates ∘ A.vectorPlaneRead i V)
  have hT (i) : ContDiff ℝ ∞ (T i) := contDiffOn_univ.mp
    (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hU)).contDiffOn
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hV)).contDiffOn)
  have hbT (i) : WeightedEstimates.WeightedBound univ τ m (B i*(a*b/τ)) (T i) := by
    have hc' := hC' i
    have hreadV (v : SmallModes.Base) (hv : ‖v‖ ≤ 1) :
        WeightedEstimates.WeightedBound univ τ m (C' i*b/τ)
          (SmallModes.coordDeriv v (spaceCoordinates ∘ A.vectorPlaneRead i V)) := by
      exact ((hread V hV b hb hbV i).directional isOpen_univ hτ
        (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hV)).contDiffOn v).mono_const
        (mul_le_of_le_one_left (by positivity) hv)
    have hh := RealModes.weighted_realLinearizedTensor_of_derivatives isOpen_univ hτ
      (mul_nonneg (hC i) ha) (by positivity : 0 ≤ C' i*b/τ)
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hU)).contDiffOn
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hV)).contDiffOn
      (hreadU i) hreadV
    have heq : 2*((4:ℕ):ℝ)*(2^m*(C i*a)*(C' i*b/τ)) = B i*(a*b/τ) := by
      dsimp [B]
      field_simp
      ring
    rw [heq] at hh
    exact hh
  have hprod (i) : WeightedEstimates.WeightedBound univ τ m
      ((∑ j, K j)*(a*b/τ)) (fun x => (A.planeWeight i x)^2 • T i x) := by
    have hh := (hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB i) (by positivity))
      ((A.planeWeight_smooth i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(a*b/τ)) = K i*(a*b/τ) := by dsimp [K]; ring
      _ ≤ (∑ j, K j)*(a*b/τ) := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) (by positivity)
  have hout := hd (fun i x => (A.planeWeight i x)^2 • T i x) τ
    ((∑ i, K i)*(a*b/τ)) hτ hτ1 (by positivity)
    (fun i => ((A.planeWeight_smooth i).pow 2).smul (hT i)) hprod
  have heq : A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • T i x) = linearMetricTensor U V :=
    A.linearMetric_from_chart_reads hU hV
  rw [heq] at hout
  convert hout using 1
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance smoothStepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance smoothStepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem smoothed_normalized_metric_step_bound (r m : ℕ) :
    ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧
    ∀ (target : ∀ p : M, CovariantTwoTensor p),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (target p)) →
    ∀ (F U : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ContMDiff planeModel spaceModel ∞ U →
    ∀ (δ δ' τ s t B C K R : ℝ), δ ≠ 0 → δ' ≠ 0 →
      0 < τ → τ ≤ s → s ≤ t → t ≤ 1 → 0 ≤ B → 0 ≤ C → 0 ≤ K →
      A.InputBound t r B F (normalizedTensorDefect target δ F) →
      A.InputBound t m C F (normalizedTensorDefect target δ F) →
      A.WeightedBound τ (m+1) K U →
      A.TensorWeightedBound τ m R
        (realizedTensorError target
          (A.tensorSmooth r s (normalizedTensorDefect target δ F)) δ δ' (A.smooth r s F) U) →
      A.TensorWeightedBound τ m
        ((δ'^2)⁻¹ *
          ((δ^2 + E*K/τ) * (D*tailConstant r*(B*(s/t)^r+C*(τ/t)^r)) + R))
        (normalizedTensorDefect target δ' (F+U)-target) := by
  obtain ⟨D,hD,hd⟩ := A.coupled_smoothing_tail r m
  obtain ⟨E,hE,he⟩ := A.global_shifted_linear_metric_bound m
  refine ⟨D,E,hD,hE,?_⟩
  intro target ht F U hF hU δ δ' τ s t B C K R hδ hδ' hτ hτs hst ht1 hB hC hK hb hc hu hr
  have hs : 0 < s := hτ.trans_le hτs
  have htpos : 0 < t := hs.trans_le hst
  have hτ1 : τ ≤ 1 := hτs.trans (hst.trans ht1)
  have hH := A.normalizedTensorDefect_smooth ht δ hF
  have hG := A.smooth_smooth r hs hF
  have hHs := A.tensorSmooth_smooth r hs hH
  let T := D*tailConstant r*(B*(s/t)^r+C*(τ/t)^r)
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (mul_nonneg hD (tailConstant_nonneg r)) (by positivity)
  have htail := hd F (normalizedTensorDefect target δ F) s t τ B C
    hτ hτs hst ht1 hB hC hF hH hb hc
  have hcross := he τ T K hτ hτ1 hT hK (F-A.smooth r s F) U
    (hF.sub hG) hU (A.shiftedBound_lower_prefix htail.1 hτ.le hτ1 (by omega) (by omega)) hu
  have hout := A.global_normalized_metric_step_bound ht hHs hδ hδ' hτ.le m
    hF hG hU htail.2 hr hcross
  convert hout using 1
  dsimp [T]
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem ShiftedBound.shrink_with_prefix {q m : ℕ} {t τ A C : ℝ} {f : Base → V}
    (hb : ShiftedBound q 0 t A f) (hc : ShiftedBound q m t C f)
    (ht : 0 < t) (hτ : 0 ≤ τ) (hτt : τ ≤ t) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ShiftedBound q m τ (A + (τ / t) * C) f := by
  intro j hj x
  by_cases hjq : j ≤ q
  · have h := hb j (by omega) x
    simp only [Nat.sub_eq_zero_of_le hjq, pow_zero, one_mul] at h ⊢
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hτ ht.le) hC))
  · have hp : (τ / t) ^ (j - q) ≤ τ / t := by
      simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hτ ht.le)
        ((div_le_one ht).mpr hτt) (show 1 ≤ j - q by omega)
    calc
      _ ≤ τ ^ (j - q) * (C / t ^ (j - q)) :=
        mul_le_mul_of_nonneg_left (hc.deriv_le ht hj x) (pow_nonneg hτ _)
      _ = (τ / t) ^ (j - q) * C := by rw [div_pow]; ring
      _ ≤ (τ / t) * C := mul_le_mul_of_nonneg_right hp hC
      _ ≤ _ := le_add_of_nonneg_left hA
theorem ShiftedBound.add {q m : ℕ} {s A B : ℝ} {f g : Base → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hs : 0 ≤ s)
    (hb : ShiftedBound q m s A f) (hc : ShiftedBound q m s B g) :
    ShiftedBound q m s (A + B) (f + g) := by
  intro j hj x
  rw [iteratedFDeriv_add_apply (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  calc
    _ ≤ s ^ (j - q) * (‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hs _)
    _ = s ^ (j - q) * ‖iteratedFDeriv ℝ j f x‖ +
        s ^ (j - q) * ‖iteratedFDeriv ℝ j g x‖ := by ring
    _ ≤ _ := add_le_add (hb j hj x) (hc j hj x)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
theorem shifted_shrink_with_prefix {q m : ℕ} {t τ P C : ℝ} {f : M → V}
    (hb : A.ShiftedBound q 0 t P f) (hc : A.ShiftedBound q m t C f)
    (ht : 0 < t) (hτ : 0 ≤ τ) (hτt : τ ≤ t) (hP : 0 ≤ P) (hC : 0 ≤ C) :
    A.ShiftedBound q m τ (P + (τ / t) * C) f :=
  fun i => (hb i).shrink_with_prefix (hc i) ht hτ hτt hP hC
theorem shifted_map_recurrence {q m : ℕ} {t τ P C D : ℝ} {f u : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ, V) ∞ f)
    (hu : ContMDiff planeModel 𝓘(ℝ, V) ∞ u)
    (hb : A.ShiftedBound q 0 t P f) (hc : A.ShiftedBound q m t C f)
    (hd : A.ShiftedBound q m τ D u)
    (ht : 0 < t) (hτ : 0 ≤ τ) (hτt : τ ≤ t) (hP : 0 ≤ P) (hC : 0 ≤ C) :
    A.ShiftedBound q m τ (P + (τ / t) * C + D) (f + u) := by
  have hsh := A.shifted_shrink_with_prefix hb hc ht hτ hτt hP hC
  intro i
  rw [localize_add]
  exact (hsh i).add
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hf)
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hu) hτ (hd i)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates JetPolynomial
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma shiftedBound_of_weighted {f : Base → V} {s C : ℝ} {q m : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hb : WeightedEstimates.WeightedBound univ s (q+m) C f) :
    ShiftedBound q m s (C/s^q) f := by
  intro j hj x
  have hh := hb.deriv_le hs hj (mem_univ x)
  rw [iteratedFDerivWithin_univ] at hh
  by_cases hq : q ≤ j
  · have he : s^j = s^(j-q)*s^q := by rw [← pow_add,Nat.sub_add_cancel hq]
    calc
      _ ≤ s^(j-q)*(C/s^j) := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _ = _ := by rw [he]; field_simp
  · have hjq : j ≤ q := by omega
    simp only [Nat.sub_eq_zero_of_le hjq,pow_zero,one_mul]
    exact hh.trans (div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 hjq))
lemma weighted_shrink_with_norm {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → W} {s P C : ℝ} {m : ℕ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hp : WeightedEstimates.WeightedBound univ 1 0 P f)
    (hc : WeightedEstimates.WeightedBound univ 1 m C f) :
    WeightedEstimates.WeightedBound univ s m (P+s*C) f := by
  intro j hj x hx
  by_cases hz : j = 0
  · subst j
    have h := hp 0 le_rfl x hx
    simp only [pow_zero,one_mul] at h ⊢
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hs hC))
  · have h := hc j hj x hx
    simp only [one_pow,one_mul] at h
    calc
      _ ≤ s^j*C := mul_le_mul_of_nonneg_left h (pow_nonneg hs _)
      _ ≤ s*C := mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using pow_le_pow_of_le_one hs hs1 (show 1 ≤ j by omega)) hC
      _ ≤ P+s*C := le_add_of_nonneg_left (by
        exact le_trans (norm_nonneg (f x)) (hp.norm_le (mem_univ x)))
local instance inputRecurrenceFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputRecurrenceFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma weighted_to_shifted {F : M → V} {s C : ℝ} {q m : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hb : A.WeightedBound s (q+m) C F) : A.ShiftedBound q m s (C/s^q) F :=
  fun i => shiftedBound_of_weighted hs hs1 hC (hb i)
omit [CompactSpace M] in
lemma tensor_shrink_with_norm {T : ∀ p : M, CovariantTwoTensor p} {s P C : ℝ} {m : ℕ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hp : A.TensorWeightedBound 1 0 P T) (hc : A.TensorWeightedBound 1 m C T) :
    A.TensorWeightedBound s m (P+s*C) T :=
  fun i => weighted_shrink_with_norm hs hs1 hC (hp i) (hc i)
theorem next_input_bound {target : ∀ p : M, CovariantTwoTensor p}
    (htarget : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (target p)))
    {F U : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hU : ContMDiff planeModel spaceModel ∞ U)
    {t τ P P₀ Pm C K B δ' : ℝ} {m : ℕ}
    (ht : 0 < t) (hτ : 0 < τ) (hτt : τ ≤ t) (hτ1 : τ ≤ 1)
    (hP : 0 ≤ P) (hP₀ : 0 ≤ P₀) (hPm : 0 ≤ Pm)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hp : A.ShiftedBound 2 0 t P F) (hc : A.ShiftedBound 2 m t C F)
    (hu : A.WeightedBound τ (2+m) K U)
    (ht₀ : A.TensorWeightedBound 1 0 P₀ target)
    (htm : A.TensorWeightedBound 1 m Pm target)
    (hb : A.TensorWeightedBound τ m B (normalizedTensorDefect target δ' (F+U)-target)) :
    A.InputBound τ m (P+P₀+τ*Pm+(τ/t)*C+K/τ^2+B)
      (F+U) (normalizedTensorDefect target δ' (F+U)) := by
  have hmap := A.shifted_map_recurrence hF hU hp hc
    (A.weighted_to_shifted hτ hτ1 hK hu) ht hτ.le hτt hP hC
  have htargetBound := A.tensor_shrink_with_norm hτ.le hτ1 hPm ht₀ htm
  have hdiff := (A.normalizedTensorDefect_smooth htarget δ' (hF.add hU)).sub_section htarget
  have htensor := A.tensorWeightedBound_add htarget hdiff hτ.le htargetBound hb
  have he : target+(normalizedTensorDefect target δ' (F+U)-target) =
      normalizedTensorDefect target δ' (F+U) := by abel
  rw [he] at htensor
  constructor
  · intro i j hj x
    exact (hmap i j hj x).trans (by
      have hq : 0 ≤ τ*Pm := mul_nonneg hτ.le hPm
      linarith)
  · intro i
    exact (htensor i).mono_const (by
      have hq : 0 ≤ (τ/t)*C := mul_nonneg (div_nonneg hτ.le ht.le) hC
      have hk : 0 ≤ K/τ^2 := div_nonneg hK (sq_nonneg τ)
      linarith)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance exactInputFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance exactInputFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem exact_scale_input_recurrence {g : SmoothMetric M} {G U : M → Space}
    (hG : ContMDiff planeModel spaceModel ∞ G) (hU : ContMDiff planeModel spaceModel ∞ U)
    {t P P₀ Pm B C L B₀ δ' : ℝ} {k m : ℕ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 10 ≤ k)
    (hP : 0 ≤ P) (hP₀ : 0 ≤ P₀) (hPm : 0 ≤ Pm)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀)
    (hp : A.ShiftedBound 2 0 t P G)
    (hc : A.ShiftedBound 2 m t C G)
    (hu : A.WeightedBound (t^(6/5 : ℝ)) (2+m) (B*(t^(k : ℝ)*t^(6/5 : ℝ))) U)
    (ht₀ : A.TensorWeightedBound 1 0 P₀ g.inner)
    (htm : A.TensorWeightedBound 1 m Pm g.inner)
    (he : A.TensorWeightedBound (t^(6/5 : ℝ)) m (L*(1+B₀+C)*t^(1/5 : ℝ))
      (normalizedTensorDefect g.inner δ' (G+U)-g.inner)) :
    A.InputBound (t^(6/5 : ℝ)) m
      (P+P₀+(Pm+B+L*(1+B₀)+1+L)*t^(1/5 : ℝ)*(1+C))
      (G+U) (normalizedTensorDefect g.inner δ' (G+U)) := by
  have hτ : 0 < t^(6/5 : ℝ) := Real.rpow_pos_of_pos ht _
  obtain ⟨_,_,hτs,hst⟩ := ExactCorrection.exact_scale_order ht ht1 hk
  have hτt := hτs.trans hst
  have hh := A.next_input_bound g.contMDiff hG hU ht hτ hτt (hτt.trans ht1)
    hP hP₀ hPm hC (mul_nonneg hB (mul_nonneg (Real.rpow_nonneg ht.le _) hτ.le))
    (mul_nonneg (mul_nonneg hL (by linarith)) (Real.rpow_nonneg ht.le _))
    hp hc hu ht₀ htm he
  have hsize := ExactCorrection.exact_input_recurrence_bound ht ht1 hk hPm hB hC hL hB₀
    (P := P) (P₀ := P₀)
  constructor
  · intro i j hj x
    exact (hh.1 i j hj x).trans hsize
  · intro i
    exact (hh.2 i).mono_const hsize
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
theorem normalized_error_envelope {t k B C P Q R : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 10 ≤ k)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    P * (B * t ^ ((18 * k + 8) / 5) + C * t ^ ((38 * k + 28) / 5)) +
      Q * (t ^ ((13 * k + 8) / 5) + t ^ ((3 * k - 18) / 5)) +
      R * (B * t ^ ((13 * k + 8) / 5) + C * t ^ ((33 * k + 28) / 5)) ≤
      (P + 2 * Q + R) * (1 + B + C) * t ^ (1 / 5 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := error_exponents_ge_common hk
  have b1 := Real.rpow_le_rpow_of_exponent_ge ht ht1 h1
  have b2 := Real.rpow_le_rpow_of_exponent_ge ht ht1 h2
  have b3 := Real.rpow_le_rpow_of_exponent_ge ht ht1 h3
  have b4 := Real.rpow_le_rpow_of_exponent_ge ht ht1 h4
  have b6 := Real.rpow_le_rpow_of_exponent_ge ht ht1 h6
  calc
    _ ≤ P * (B * t ^ (1 / 5 : ℝ) + C * t ^ (1 / 5 : ℝ)) +
        Q * (t ^ (1 / 5 : ℝ) + t ^ (1 / 5 : ℝ)) +
        R * (B * t ^ (1 / 5 : ℝ) + C * t ^ (1 / 5 : ℝ)) := by gcongr
    _ = (P * (B + C) + 2 * Q + R * (B + C)) * t ^ (1 / 5 : ℝ) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      nlinarith [mul_nonneg hQ hB, mul_nonneg hQ hC]
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
theorem normalized_step_envelope {t k B C D E U T : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 10 ≤ k)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hT : 0 ≤ T) :
    ((t ^ ((6/5 : ℝ)*(k+1))) ^ (2 : ℕ))⁻¹ *
      (((t^k)^(2 : ℕ) + E*U*t^k) * D *
        (B*(t^(11/10 : ℝ)/t)^(40*(k+1)) + C*(t^(6/5 : ℝ)/t)^(40*(k+1))) +
        T*(t^k*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(40*(k+1)) + (t^k)^(3 : ℕ)/t^(6/5 : ℝ))) ≤
      (D+E*U*D+2*T)*(1+B+C)*t^(1/5 : ℝ) := by
  have he : ((t ^ ((6/5 : ℝ)*(k+1))) ^ (2 : ℕ))⁻¹ *
      (((t^k)^(2 : ℕ) + E*U*t^k) * D *
        (B*(t^(11/10 : ℝ)/t)^(40*(k+1)) + C*(t^(6/5 : ℝ)/t)^(40*(k+1))) +
        T*(t^k*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(40*(k+1)) + (t^k)^(3 : ℕ)/t^(6/5 : ℝ))) =
      D * (B * (((t^k)^(2 : ℕ)*(t^(11/10 : ℝ)/t)^(40*(k+1))) /
          (t^((6/5 : ℝ)*(k+1)))^(2 : ℕ)) +
        C * (((t^k)^(2 : ℕ)*(t^(6/5 : ℝ)/t)^(40*(k+1))) /
          (t^((6/5 : ℝ)*(k+1)))^(2 : ℕ))) +
      T * ((t^k*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(40*(k+1))) /
          (t^((6/5 : ℝ)*(k+1)))^(2 : ℕ) +
        ((t^k)^(3 : ℕ)/t^(6/5 : ℝ)) /(t^((6/5 : ℝ)*(k+1)))^(2 : ℕ)) +
      (E*U*D) * (B * ((t^k*(t^(11/10 : ℝ)/t)^(40*(k+1))) /
          (t^((6/5 : ℝ)*(k+1)))^(2 : ℕ)) +
        C * ((t^k*(t^(6/5 : ℝ)/t)^(40*(k+1))) /
          (t^((6/5 : ℝ)*(k+1)))^(2 : ℕ))) := by ring
  rw [he,(normalized_defect_tail_scales ht k).1,(normalized_defect_tail_scales ht k).2,
    normalized_mode_scale ht k,normalized_cubic_scale ht k,
    (normalized_cross_tail_scales ht k).1,(normalized_cross_tail_scales ht k).2]
  calc
    _ ≤ (D+2*T+E*U*D)*(1+B+C)*t^(1/5 : ℝ) :=
      normalized_error_envelope ht ht1 hk hB hC hD hT (mul_nonneg (mul_nonneg hE hU) hD)
    _ = _ := by ring
theorem normalized_step_envelope_nat {t B C D E U T : ℝ} {k : ℕ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 10 ≤ k)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hT : 0 ≤ T) :
    ((t ^ ((6/5 : ℝ)*((k : ℝ)+1))) ^ (2 : ℕ))⁻¹ *
      (((t^(k : ℝ))^(2 : ℕ) + E*U*t^(k : ℝ)) * D *
        (B*(t^(11/10 : ℝ)/t)^(40*(k+1)) + C*(t^(6/5 : ℝ)/t)^(40*(k+1))) +
        T*(t^(k : ℝ)*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(40*(k+1)) +
          (t^(k : ℝ))^(3 : ℕ)/t^(6/5 : ℝ))) ≤
      (D+E*U*D+2*T)*(1+B+C)*t^(1/5 : ℝ) := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have h := normalized_step_envelope ht ht1 hk' hB hC hD hE hU hT
  simpa only [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
theorem normalized_step_envelope_nat_succ {t B C D E U T : ℝ} {k : ℕ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 10 ≤ k)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hT : 0 ≤ T) :
    ((t ^ ((6/5 : ℝ)*((k : ℝ)+1))) ^ (2 : ℕ))⁻¹ *
      (((t^(k : ℝ))^(2 : ℕ) + E*U*t^(k : ℝ)) * D *
        (B*(t^(11/10 : ℝ)/t)^(40*(k+1)) + C*(t^(6/5 : ℝ)/t)^(40*(k+1))) +
        T*(t^(k : ℝ)*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(40*(k+1)+1) +
          (t^(k : ℝ))^(3 : ℕ)/t^(6/5 : ℝ))) ≤
      (D+E*U*D+2*T)*(1+B+C)*t^(1/5 : ℝ) := by
  have hs : 0 < t^(11/10 : ℝ) := Real.rpow_pos_of_pos ht _
  have hratio : 0 ≤ t^(6/5 : ℝ)/t^(11/10 : ℝ) :=
    div_nonneg (Real.rpow_nonneg ht.le _) hs.le
  have hratio1 : t^(6/5 : ℝ)/t^(11/10 : ℝ) ≤ 1 := by
    apply (div_le_one hs).mpr
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hp := pow_le_pow_of_le_one hratio hratio1 (Nat.le_succ (40*(k+1)))
  calc
    _ ≤ ((t ^ ((6/5 : ℝ)*((k : ℝ)+1))) ^ (2 : ℕ))⁻¹ *
        (((t^(k : ℝ))^(2 : ℕ) + E*U*t^(k : ℝ)) * D *
          (B*(t^(11/10 : ℝ)/t)^(40*(k+1)) + C*(t^(6/5 : ℝ)/t)^(40*(k+1))) +
          T*(t^(k : ℝ)*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(40*(k+1)) +
            (t^(k : ℝ))^(3 : ℕ)/t^(6/5 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hT
      exact add_le_add (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg ht.le _)) le_rfl
    _ ≤ _ := normalized_step_envelope_nat ht ht1 hk hB hC hD hE hU hT
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
open RealModes
theorem powerThreshold_inverse_polynomial (n : ℕ) (c b C B : ℝ → ℝ)
    (hC : HasPolynomialBound C) (hB : HasPolynomialBound B)
    (hc : ∀ x, 1 ≤ x → 0 ≤ c x) (hb : ∀ x, 1 ≤ x → 0 < b x)
    (hcC : ∀ x, 1 ≤ x → c x ≤ C x)
    (hbB : ∀ x, 1 ≤ x → (b x)⁻¹ ≤ B x) :
    HasPolynomialBound (fun x => (powerThreshold n (c x) (b x))⁻¹) := by
  apply HasPolynomialBound.of_le
    (((polynomialBound_const zero_le_one).add
      ((hC.add (polynomialBound_const zero_le_one)).mul hB)).pow n)
  · intro x hx
    apply inv_nonneg.mpr
    unfold powerThreshold
    exact pow_nonneg (le_min zero_le_one (div_nonneg (hb x hx).le (by linarith [hc x hx]))) _
  · intro x hx
    exact powerThreshold_inverse_le (hc x hx) (hb x hx) (hcC x hx) (hbB x hx)
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.ExactCorrection
public def fixedOrderNumericalBudget (k : ℕ) (D B K : ℝ) (C : ℕ → ℝ) : ℝ :=
  2+D*B+K+∑ m ∈ Finset.range (k/2+1), |C m|
public def fixedOrderThreshold (k : ℕ) (ρ a η D B K : ℝ) (C : ℕ → ℝ) : ℝ :=
  powerThreshold 10 (fixedOrderNumericalBudget k D B K C) (min η (min (ρ/4) (a/8)))
theorem fixedOrderThreshold_spec (k : ℕ) (hk : 10 ≤ k)
    (ρ a η D B K : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hη : 0 < η)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hK : 0 ≤ K) (C : ℕ → ℝ) :
    0 < fixedOrderThreshold k ρ a η D B K C ∧
    fixedOrderThreshold k ρ a η D B K C ≤ 1 ∧
    ∀ t : ℝ, 0 < t → t < fixedOrderThreshold k ρ a η D B K C →
    ∀ j : ℕ, k ≤ j → j ≤ k+1 →
      t^(6/5 : ℝ)/t^(11/10 : ℝ) ≤ η ∧
      D*B*(t^(11/10 : ℝ)/t)^(40*(k+1)) ≤ min (ρ/4) (a/8) ∧
      (t^((6/5 : ℝ)*(j : ℝ))/t^(k : ℝ))^(2 : ℕ)*K ≤ a/8 ∧
      (∀ m ≤ k/2, C m*(t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^m ≤ ρ*t) ∧
      t^((6/5 : ℝ)*(j : ℝ)) ≤ t^(k : ℝ) ∧
      t^((6/5 : ℝ)*((k : ℝ)+1)) ≤ t^((6/5 : ℝ)*(j : ℝ)) := by
  let M := 1+∑ m ∈ Finset.range (k/2+1), |C m|
  let S := fixedOrderNumericalBudget k D B K C
  let b := min η (min (ρ/4) (a/8))
  have hsum : 0 ≤ ∑ m ∈ Finset.range (k/2+1), |C m| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hDB := mul_nonneg hD hB
  have hS : 0 ≤ S := by dsimp [S, fixedOrderNumericalBudget]; linarith
  have hS1 : 1 ≤ S := by dsimp [S, fixedOrderNumericalBudget]; linarith
  have hSDB : D*B ≤ S := by dsimp [S, fixedOrderNumericalBudget]; linarith
  have hSK : K ≤ S := by dsimp [S, fixedOrderNumericalBudget]; linarith
  have hSM : M ≤ S := by dsimp [S, fixedOrderNumericalBudget, M]; linarith
  have hb : 0 < b := lt_min hη (lt_min (by positivity) (by positivity))
  have hε := powerThreshold_spec (n := 10) (by decide) hS hb
    (show ((10 : ℕ) : ℝ)⁻¹ ≤ (1/10 : ℝ) by norm_num)
  refine ⟨hε.1,hε.2.1,?_⟩
  intro t ht htε j hkj hjk
  have ht1 : t ≤ 1 := htε.le.trans hε.2.1
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have hjk' : (j : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hjk
  have hbound (c p : ℝ) (hc : c ≤ S) (hp : (1/10 : ℝ) ≤ p) : c*t^p ≤ b := by
    have hh := (powerThreshold_spec (n := 10) (by decide) hS hb
      (show ((10 : ℕ) : ℝ)⁻¹ ≤ p by norm_num; exact hp)).2.2 t ht htε
    exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)).trans hh.le
  have hr : t^(6/5 : ℝ)/t^(11/10 : ℝ) = t^(1/10 : ℝ) := by
    rw [← Real.rpow_sub ht]
    norm_num
  have hs : t^(11/10 : ℝ)/t = t^(1/10 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_sub ht]
    norm_num
  have hpow : (t^(11/10 : ℝ)/t)^(40*(k+1)) = t^(4*((k : ℝ)+1)) := by
    rw [hs,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have hδ : (t^((6/5 : ℝ)*(j : ℝ))/t^(k : ℝ))^(2 : ℕ) =
      t^((12/5 : ℝ)*(j : ℝ)-2*(k : ℝ)) := by
    rw [← Real.rpow_sub ht,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hr]
    have hh := hbound 1 (1/10) hS1 le_rfl
    simpa only [one_mul] using hh.trans (min_le_left _ _)
  · rw [hpow]
    exact (hbound (D*B) _ hSDB (by linarith)).trans (min_le_right _ _)
  · rw [hδ,mul_comm]
    exact (hbound K _ hSK (by linarith)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  · intro m hm
    have hCM : C m ≤ M := by
      have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (k/2+1)) => abs_nonneg (C j))
        (Finset.mem_range.mpr (by omega : m < k/2+1))
      have hc := le_abs_self (C m)
      dsimp [M]
      linarith
    let e : ℝ := (k : ℝ)+(1/5 : ℝ)-(6/5 : ℝ)*(m : ℝ)
    have hmk : 2*m ≤ k := by omega
    have hmk' : (2 : ℝ)*(m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    have he : (1/10 : ℝ) ≤ e := by dsimp [e]; linarith
    have heρ : C m*t^e ≤ ρ := (hbound (C m) e (hCM.trans hSM) he).trans (by
      have hbρ : b ≤ ρ/4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith)
    have hratio : (t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^m = t^e*t := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,scale_quotient_product ht]
      conv_rhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
      congr 1
      dsimp [e]
      ring
    calc
      _ = C m*((t^(k : ℝ)*t^(6/5 : ℝ))/(t^(6/5 : ℝ))^m) := by ring
      _ = (C m*t^e)*t := by rw [hratio]; ring
      _ ≤ ρ*t := mul_le_mul_of_nonneg_right heρ ht.le
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
local instance inputClosenessFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputClosenessFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputClosenessDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputClosenessDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputClosenessSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputClosenessSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem smoothed_input_closeness (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (G : M → Space) (H : ∀ x : M, CovariantTwoTensor x) (B t s : ℝ),
        0 ≤ B → 0 < s → s ≤ t → t ≤ 1 →
        ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (H x)) →
        A.InputBound t r B G H →
        A.WeightedBound 1 2 (D*B*(s/t)^r) (G - A.smooth r s G) ∧
        ∀ x, ‖A.tensorEncode H x - A.tensorEncode (A.tensorSmooth r s H) x‖ ≤ D*B*(s/t)^r := by
  obtain ⟨D,hD,htail⟩ := A.coupled_smoothing_tail r 0
  refine ⟨2*D*tailConstant r,mul_nonneg (mul_nonneg (by norm_num) hD) (tailConstant_nonneg r),?_⟩
  intro G H B t s hB hs hst ht1 hG hH hinput
  have ht : 0 < t := hs.trans_le hst
  have hzero : A.InputBound t 0 B G H := by
    constructor
    · intro i j hj x
      exact hinput.1 i j (by omega) x
    · exact fun i => (hinput.2 i).mono_order (Nat.zero_le r)
  have hb := htail G H s t s B B hs le_rfl hst ht1 hB hB hG hH hinput hzero
  have he : D * tailConstant r * (B * (s/t)^r + B * (s/t)^r) =
      (2*D*tailConstant r)*B*(s/t)^r := by ring
  rw [he] at hb
  have hC : 0 ≤ (2*D*tailConstant r)*B*(s/t)^r :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hD) (tailConstant_nonneg r)) hB)
      (pow_nonneg (div_nonneg hs.le ht.le) r)
  constructor
  · intro i j hj x _hx
    have hh := hb.1 i j (by omega) x
    simpa only [Nat.sub_eq_zero_of_le hj,pow_zero,one_pow,one_mul,
      iteratedFDerivWithin_univ] using hh
  · have hdiff := hH.sub_section (A.tensorSmooth_smooth r hs hH)
    have henc := A.tensorEncode_bound hdiff hs hC hb.2
    intro x
    have hh := henc.norm_le (mem_univ x)
    simpa only [A.tensorEncode_sub,Pi.sub_apply] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
local instance admissibilityFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance admissibilityFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance admissibilityDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance admissibilityDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance admissibilitySectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance admissibilitySectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem smoothed_input_admissibility (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (g : SmoothMetric M) (F G : M → Space) (H : ∀ x : M, CovariantTwoTensor x)
        (ρ a b B t s α K : ℝ),
        0 < ρ → 0 < a → 0 ≤ B → 0 < s → s ≤ t → t ≤ 1 →
        ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (H x)) →
        A.InputBound t r B G H → A.WeightedBound 1 2 b (G-F) → b ≤ ρ/4 →
        (∀ x, ‖A.tensorEncode H x - A.tensorEncode g.inner x‖ ≤ a/8) →
        D*B*(s/t)^r ≤ min (ρ/4) (a/8) →
        0 ≤ α → (∀ x, ‖A.tensorEncode g.inner x‖ ≤ K) → α*K ≤ a/8 →
        A.WeightedBound 1 2 (ρ/2) (A.smooth r s G-F) ∧
        ∀ x, ‖A.tensorEncode (A.tensorSmooth r s H - α • g.inner) x -
          A.tensorEncode g.inner x‖ ≤ a/2 := by
  obtain ⟨D,hD,htail⟩ := A.smoothed_input_closeness r
  refine ⟨D,hD,?_⟩
  intro g F G H ρ a b B t s α K _hρ ha hB hs hst ht1 hF hG hH hinput
    hnear hb hHnear hsmall hα hK hαK
  obtain ⟨hmap,htensor⟩ := htail G H B t s hB hs hst ht1 hG hH hinput
  have hsmooth := A.smooth_smooth r hs hG
  have hmapneg : A.WeightedBound 1 2 (D*B*(s/t)^r) (A.smooth r s G-G) := by
    have he : A.smooth r s G-G = (-1 : ℝ) • (G-A.smooth r s G) := by
      funext p
      simp only [Pi.sub_apply,Pi.smul_apply,neg_one_smul]
      abel
    rw [he]
    intro i
    rw [localize_smul]
    rw [neg_one_smul]
    have hnegative := (hmap i).neg uniqueDiffOn_univ
      (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i)
        (hG.sub hsmooth)).contDiffOn
    exact hnegative.congr (fun _ _ => rfl)
  have hsum := A.weightedBound_add (hsmooth.sub hG) (hG.sub hF)
    (show (0 : ℝ) ≤ 1 by norm_num) hmapneg hnear
  change A.WeightedBound 1 2 (D*B*(s/t)^r+b)
    ((A.smooth r s G-G)+(G-F)) at hsum
  have he : (A.smooth r s G-G) + (G-F) = A.smooth r s G-F := by abel
  rw [he] at hsum
  refine ⟨fun i => (hsum i).mono_const (by
    have hsmall' := hsmall.trans (min_le_left _ _)
    linarith),?_⟩
  intro x
  have htail' : ‖A.tensorEncode (A.tensorSmooth r s H) x - A.tensorEncode H x‖ ≤ a/8 := by
    rw [norm_sub_rev]
    exact (htensor x).trans (hsmall.trans (min_le_right _ _))
  have hscalar : ‖α • A.tensorEncode g.inner x‖ ≤ a/8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left (hK x) hα).trans hαK
  rw [A.tensorEncode_sub,A.tensorEncode_smul]
  change ‖(A.tensorEncode (A.tensorSmooth r s H) x - α • A.tensorEncode g.inner x) -
    A.tensorEncode g.inner x‖ ≤ _
  calc
    _ = ‖(A.tensorEncode (A.tensorSmooth r s H) x - A.tensorEncode H x) +
        (A.tensorEncode H x - A.tensorEncode g.inner x) - α • A.tensorEncode g.inner x‖ := by
      congr 1
      abel
    _ ≤ (‖A.tensorEncode (A.tensorSmooth r s H) x - A.tensorEncode H x‖ +
        ‖A.tensorEncode H x - A.tensorEncode g.inner x‖) + ‖α • A.tensorEncode g.inner x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (a/8+a/8)+a/8 := add_le_add (add_le_add htail' (hHnear x)) hscalar
    _ ≤ a/2 := by linarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle MeasureTheory
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
local instance smoothingProfileFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance smoothingProfileFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance smoothingProfileDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance smoothingProfileDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance smoothingProfileSectionNormed (p : M) :
    NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance smoothingProfileSectionSpace (p : M) :
    NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_smoothing_input_profiles (r : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ P C : ℕ → ℝ, (∀ m, 0 ≤ P m) ∧ (∀ m, 1 ≤ C m) ∧
      ∀ (G : M → Space) (H : ∀ x : M, CovariantTwoTensor x) (t s : ℝ),
        0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
        ContMDiff planeModel spaceModel ∞ G →
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (H x)) →
        A.InputBound t r B G H →
        (∀ m, A.ShiftedBound 2 m s (P m) (A.smooth r s G)) ∧
        (∀ m, A.TensorWeightedBound s m (C m) (A.tensorSmooth r s H)) := by
  classical
  choose DG hDG hg using fun m => A.smoothing_shifted_gain (V := Space) r 2 m
  choose DH hDH hh using fun m => A.tensor_smoothing_bounds r m
  let P : ℕ → ℝ := fun m =>
    DG m * ((1 + (1 + ∫ y, ‖kernel 0 y‖) ^ r) + weightedGainConstant r m) * B
  let C : ℕ → ℝ := fun m => 1 + DH m * weightedGainConstant r m * B
  have hker : 0 ≤ ∫ y, ‖kernel 0 y‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hP (m : ℕ) : 0 ≤ P m := by
    have := hDG m
    have := weightedGainConstant_nonneg r m
    dsimp [P]
    positivity
  have hC (m : ℕ) : 1 ≤ C m := by
    have ht := mul_nonneg (mul_nonneg (hDH m) (weightedGainConstant_nonneg r m)) hB
    dsimp [C]
    linarith
  refine ⟨P,C,hP,hC,?_⟩
  intro G H t s _ht _ht1 hs hs1 hG hH hinput
  have hprefix : A.ShiftedBound 2 0 1 B G := by
    intro i j hj x
    have hj2 : j ≤ 2 := by omega
    have hjr : j ≤ 2 + r := by omega
    have hb := hinput.1 i j hjr x
    simpa only [Nat.sub_eq_zero_of_le hj2,pow_zero,one_mul] using hb
  refine ⟨fun m => hg m G s B hs hs1 hB hG hprefix,?_⟩
  intro m i
  have hzero : A.TensorWeightedBound t 0 B H :=
    fun k => (hinput.2 k).mono_order (Nat.zero_le r)
  exact ((hh m).2 H s t B hs hs1 hB hH hzero i).mono_const (by
    change DH m * weightedGainConstant r m * B ≤ 1 + DH m * weightedGainConstant r m * B
    linarith)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped Topology
namespace ClosedSurfaceR4.PhaseMean
open SmallModes (Base)
theorem compact_coefficient_margins {K Ω : Set Base} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {reference : Base → Tensor}
    (href : ContinuousOn reference Ω) (Q : Tensor →L[ℝ] ℝ)
    (hpos : ∀ x ∈ K, 0 < Q (reference x)) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ Ω ∧
      ∃ r ρ R : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < R ∧
        ∀ x ∈ closure U, ρ + ‖Q‖*r ≤ Q (reference x) ∧
          Q (reference x) ≤ R - ‖Q‖*r := by
  have hf : ContinuousOn (fun x => Q (reference x)) Ω := Q.continuous.comp_continuousOn href
  obtain ⟨a,ha,hab⟩ := hK.exists_forall_le' (hf.mono hKΩ) hpos
  let O := Ω ∩ (fun x => Q (reference x)) ⁻¹' Ioi (a/2)
  have hO : IsOpen O := hf.isOpen_inter_preimage hΩ isOpen_Ioi
  have hKO : K ⊆ O := by
    intro x hx
    exact ⟨hKΩ hx,lt_of_lt_of_le (by linarith) (hab x hx)⟩
  obtain ⟨U,hU,hKU,hUc,hUO⟩ := CollarVelocity.compact_open_thickening hK hO hKO
  have hUΩ : closure U ⊆ Ω := fun x hx => (hUO hx).1
  obtain ⟨C,hC⟩ := hUc.exists_bound_of_continuousOn (hf.mono hUΩ)
  let r := (a/8)/(‖Q‖+1)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have heq : (‖Q‖+1)*r = a/8 := by
    dsimp [r]
    field_simp
  have hnr : ‖Q‖*r ≤ a/8 := by nlinarith [norm_nonneg Q]
  refine ⟨U,hU,hKU,hUc,hUΩ,r,a/8,|C|+‖Q‖*r+1,hr,by linarith,by positivity,?_⟩
  intro x hx
  have hl : a/2 < Q (reference x) := (hUO hx).2
  have hu : Q (reference x) ≤ |C| :=
    (le_abs_self _).trans ((hC x hx).trans (le_abs_self C))
  constructor <;> linarith
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes PhaseMean
theorem compact_good_phase_neighborhood {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (K : Compacts Base) (hImm : ∀ x ∈ (K : Set Base), Function.Injective (fderiv ℝ F x))
    (ξ : Base) (hgood : ∀ x ∈ (K : Set Base), Good (realSecondTensor F x) ξ) :
    ∃ Ω : Set Base, IsOpen Ω ∧ (K : Set Base) ⊆ Ω ∧
      ∀ x ∈ Ω, Function.Injective (fderiv ℝ F x) ∧ Good (realSecondTensor F x) ξ := by
  let Ω : Set Base := {x | NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0 ∧
    Good (realSecondTensor F x) ξ}
  have hΩ : IsOpen Ω := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hd := (continuous_gramDet_field hF).continuousAt.eventually_ne hx.1
    have hg := good_eventually (contDiffAt_realSecondTensor hF x hx.1).continuousAt
      continuousAt_const hx.2
    exact hd.and hg
  refine ⟨Ω,hΩ,?_,?_⟩
  · intro x hx
    exact ⟨gramDet_ne_zero_of_injective _ (hImm x hx),hgood x hx⟩
  · intro x hx
    exact ⟨injective_of_gramDet_ne_zero _ hx.1,hx.2⟩
theorem compact_phase_mean_domains {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (K : Compacts Base) (hImm : ∀ x ∈ (K : Set Base), Function.Injective (fderiv ℝ F x))
    (ξ : Fin 3 → Base)
    (hgood : ∀ j x, x ∈ (K : Set Base) → Good (realSecondTensor F x) (ξ j))
    (Q : Fin 3 → PhaseMean.Tensor →L[ℝ] ℝ) (H : Base → PhaseMean.Tensor) (hH : Continuous H)
    (hpos : ∀ j x, x ∈ (K : Set Base) → 0 < Q j (H x)) :
    ∃ r ρ R : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < R ∧
      ∃ U K₁ Ω : Fin 3 → Set Base,
        (∀ j, IsOpen (U j)) ∧ (∀ j, IsCompact (K₁ j)) ∧ (∀ j, IsOpen (Ω j)) ∧
        (∀ j, (K : Set Base) ⊆ U j) ∧ (∀ j, U j ⊆ K₁ j) ∧ (∀ j, K₁ j ⊆ Ω j) ∧
        (∀ j x, x ∈ Ω j → Function.Injective (fderiv ℝ F x) ∧
          Good (realSecondTensor F x) (ξ j)) ∧
        (∀ j x, x ∈ K₁ j → ρ + ‖Q j‖*r ≤ Q j (H x) ∧
          Q j (H x) ≤ R - ‖Q j‖*r) := by
  classical
  choose Ω hΩ hKΩ hgeom using fun j =>
    compact_good_phase_neighborhood hF K hImm (ξ j) (hgood j)
  choose U hU hKU hUc hUΩ a b c ha hb hc hmargin using fun j =>
    compact_coefficient_margins K.isCompact (hΩ j) (hKΩ j) hH.continuousOn (Q j) (hpos j)
  let r := min (a 0) (min (a 1) (a 2))
  let ρ := min (b 0) (min (b 1) (b 2))
  let R := ∑ j : Fin 3, c j
  have hr : 0 < r := lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hρ : 0 < ρ := lt_min (hb 0) (lt_min (hb 1) (hb 2))
  have hra (j : Fin 3) : r ≤ a j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hρb (j : Fin 3) : ρ ≤ b j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hcR (j : Fin 3) : c j ≤ R :=
    Finset.single_le_sum (fun k _ => (hc k).le) (Finset.mem_univ j)
  have hR : 0 < R := (hc 0).trans_le (hcR 0)
  refine ⟨r,ρ,R,hr,hρ,hR,U,(fun j => closure (U j)),Ω,
    hU,hUc,hΩ,hKU,(fun _ => subset_closure),hUΩ,hgeom,?_⟩
  intro j x hx
  have hm := hmargin j x hx
  have hn : ‖Q j‖*r ≤ ‖Q j‖*a j :=
    mul_le_mul_of_nonneg_left (hra j) (norm_nonneg _)
  have hl := hρb j
  have hu := hcR j
  constructor <;> linarith
theorem compact_phase_original_domain (K : Compacts Base) :
    ∃ (U₀ : Set JetPolynomial.Base) (K₀ : Compacts JetPolynomial.Base),
      IsOpen U₀ ∧ U₀ ⊆ K₀ ∧
      (JetPolynomial.Perturbation.jetSupport K : Set JetPolynomial.Base) ⊆ U₀ := by
  obtain ⟨U,hU,hKU,hUc,_⟩ := CollarVelocity.compact_open_thickening
    (JetPolynomial.Perturbation.jetSupport K).isCompact isOpen_univ (subset_univ _)
  exact ⟨U,⟨closure U,hUc⟩,hU,subset_closure,hKU⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public structure PhaseMeanDomains (F : M → Space) (Q : A.centers → PhaseBasis)
    (reference : A.centers → SmallModes.Base → Tensor) where
  r : ℝ
  ρ : ℝ
  R : ℝ
  r_pos : 0 < r
  ρ_pos : 0 < ρ
  R_pos : 0 < R
  Ω : A.centers → Fin 3 → Set SmallModes.Base
  U : A.centers → Fin 3 → Set SmallModes.Base
  K : A.centers → Fin 3 → Set SmallModes.Base
  openΩ : ∀ i j, IsOpen (Ω i j)
  openU : ∀ i j, IsOpen (U i j)
  compactK : ∀ i j, IsCompact (K i j)
  UK : ∀ i j, U i j ⊆ K i j
  KΩ : ∀ i j, K i j ⊆ Ω i j
  support : ∀ i j, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ U i j
  immersion : ∀ i j x, x ∈ Ω i j →
    Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x)
  good : ∀ i j x, x ∈ Ω i j →
    Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j)
  U₀ : A.centers → Set JetPolynomial.Base
  K₀ : A.centers → Compacts JetPolynomial.Base
  openU₀ : ∀ i, IsOpen (U₀ i)
  U₀K₀ : ∀ i, U₀ i ⊆ K₀ i
  supportU₀ : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U₀ i
  margin : ∀ i j x, x ∈ U i j →
    ρ + ‖(Q i).Q j‖*r ≤ (Q i).Q j (reference i x) ∧
      (Q i).Q j (reference i x) ≤ R - ‖(Q i).Q j‖*r
theorem exists_phaseMeanDomains (F : M → Space)
    (hF : ContMDiff planeModel spaceModel ∞ F) (Q : A.centers → PhaseBasis)
    (hImm : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (reference : A.centers → SmallModes.Base → Tensor)
    (href : ∀ i, Continuous (reference i))
    (hpos : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      0 < (Q i).Q j (reference i x)) : Nonempty (A.PhaseMeanDomains F Q reference) := by
  classical
  choose r ρ R hr hρ hR U K Ω hU hK hΩ hs hUK hKΩ hg hm using fun i : A.centers =>
    compact_phase_mean_domains
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF))
      (modeSupport (A.chartWeightCompact i)) (hImm i) (Q i).ξ (hgood i)
      (Q i).Q (reference i) (href i) (hpos i)
  obtain ⟨r₀,hr₀,_,hrr⟩ := finite_positive_threshold r hr
  obtain ⟨ρ₀,hρ₀,_,hρρ⟩ := finite_positive_threshold ρ hρ
  let R₀ : ℝ := 1 + ∑ i : A.centers, R i
  have hR₀ : 0 < R₀ := by
    have hsum : 0 ≤ ∑ i : A.centers, R i := Finset.sum_nonneg (fun i _ => (hR i).le)
    exact add_pos_of_pos_of_nonneg zero_lt_one hsum
  have hRR (i : A.centers) : R i ≤ R₀ := by
    have hh := Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ i)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  choose U₀ hU₀ hKU₀ hUc₀ _ using fun i : A.centers =>
    CollarVelocity.compact_open_thickening (A.chartWeightCompact i).isCompact
      isOpen_univ (subset_univ _)
  refine ⟨{
    r := r₀, ρ := ρ₀, R := R₀, r_pos := hr₀, ρ_pos := hρ₀, R_pos := hR₀
    Ω := Ω, U := U, K := K, openΩ := hΩ, openU := hU, compactK := hK
    UK := hUK, KΩ := hKΩ, support := hs
    immersion := fun i j x hx => (hg i j x hx).1
    good := fun i j x hx => (hg i j x hx).2
    U₀ := U₀, K₀ := fun i => ⟨closure (U₀ i),hUc₀ i⟩
    openU₀ := hU₀, U₀K₀ := fun _ => subset_closure, supportU₀ := hKU₀
    margin := ?_
  }⟩
  intro i j x hx
  have hh := hm i j x (hUK i j hx)
  have hn := mul_le_mul_of_nonneg_left (hrr i) (norm_nonneg ((Q i).Q j))
  have hl := hρρ i
  have hu := hRR i
  constructor <;> linarith
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance compactGeometrySmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance compactGeometrySmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance compactGeometrySmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance compactGeometrySmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance compactGeometrySmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance compactGeometrySmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_geometry_small_increment
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hImm : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (hpos : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      0 < (Q i).Q j (A.tensorPlaneRead i reference x))
    (hgoodQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x))
    (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m)
    (hPF : ∀ m, A.ShiftedBound 2 m 1 (P m) F) (q : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ : ℝ, 0 < τ → τ ≤ s → τ/s ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  obtain ⟨d⟩ := A.exists_phaseMeanDomains F hF Q hImm hgood
    (fun i => A.tensorPlaneRead i reference)
    (fun i => (A.tensorPlaneRead_smooth i href).continuous) hpos
  apply A.uniform_nearby_atlas_small_increment F hF Q w hw d.Ω d.U d.K
    d.openΩ d.openU d.compactK d.UK d.KΩ d.immersion d.good d.support
    d.U₀ d.openU₀ d.K₀ d.U₀K₀ d.supportU₀ d.r_pos d.ρ_pos reference href d.margin
    ?_ hgoodQ P hP hPF q
  intro k l x hx
  apply hImm k x
  exact Set.image_mono (A.quadraticOverlapCompact_subset
    (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
    (fun a => isClosed_tsupport (A.weight a.1)) k l) hx
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance metricSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem small_increment (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F)
    (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m)
    (hPF : ∀ m, d.A.ShiftedBound 2 m 1 (P m) F) (q : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → d.A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, d.A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖d.A.tensorEncode H x - d.A.tensorEncode g.inner x‖ ≤ r/2) →
      (∀ m, d.A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ : ℝ, 0 < τ → τ ≤ s → τ/s ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, d.A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  exact d.A.compact_geometry_small_increment F hF d.Q d.w
    (fun i j => (d.weight_pos i j).ne') d.immersion d.pure_good g.inner
    g.contMDiff d.metric_positive d.quadratic_good P hP hPF q
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance smoothedMetricIncrementFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance smoothedMetricIncrementFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance smoothedMetricIncrementDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance smoothedMetricIncrementDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance smoothedMetricIncrementSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance smoothedMetricIncrementSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem smoothed_increment (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (r q : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ a ρ η : ℝ, 0 < a ∧ 0 < ρ ∧ 0 < η ∧ η ≤ 1 ∧
    ∃ B T : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
    ∀ (G : M → Space) (H : ∀ p : M, CovariantTwoTensor p),
      ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (H p)) →
      (∀ p v w, H p v w = H p w v) →
    ∀ t s : ℝ, 0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
      d.A.InputBound t r B₀ G H →
    ∀ b : ℝ, 0 ≤ b → b < ρ → d.A.WeightedBound 1 2 b (d.A.smooth r s G-F) →
    ∀ δ δ' τ : ℝ, 0 < δ → 0 ≤ δ' → δ' ≤ δ →
      0 < τ → τ ≤ s → τ/s ≤ η → δ ≤ τ →
      (∀ x, ‖d.A.tensorEncode (d.A.tensorSmooth r s H - (δ'/δ)^2 • g.inner) x -
        d.A.tensorEncode g.inner x‖ ≤ a/2) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) U) ∧
        (∀ m, d.A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (realizedTensorError g.inner (d.A.tensorSmooth r s H) δ δ' (d.A.smooth r s G) U)) := by
  classical
  obtain ⟨PG,CH,hPG,hCH,hprofiles⟩ := d.A.uniform_smoothing_input_profiles r B₀ hB₀
  choose PF hPF hbase using fun m => d.A.exists_shifted_bound 2 m hF
  choose CG hCG hgBound using fun m => d.A.exists_bundle_bound
    d.A.tensorTriv d.A.tensorTriv_domain m g.contMDiff
  let P := fun m => PG m + PF m
  have hP (m : ℕ) : 0 ≤ P m := add_nonneg (hPG m) (hPF m)
  have hPF' (m : ℕ) : d.A.ShiftedBound 2 m 1 (P m) F := by
    intro i j hj x
    exact (hbase m i j hj x).trans (le_add_of_nonneg_left (hPG m))
  let C := fun m => CH m + CG m
  have hC (m : ℕ) : 1 ≤ C m := (hCH m).trans (le_add_of_nonneg_right (hCG m))
  obtain ⟨a,ha,hstep⟩ := d.small_increment hF P hP hPF' q
  obtain ⟨ρ,η,B,T,hρ,hη,hη1,hB,hT,hbuild⟩ := hstep C hC
  refine ⟨a,ρ,η,ha,hρ,hη,hη1,B,T,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hs1 hinput b hb hbρ hnear δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hTensorNear
  obtain ⟨hPG',hCH'⟩ := hprofiles G H t s ht ht1 hs hs1 hG hH hinput
  let α := (δ'/δ)^2
  have hα : 0 ≤ α := sq_nonneg _
  have hα1 : α ≤ 1 := by
    have hdiv : 0 ≤ δ'/δ := div_nonneg hδ' hδ.le
    have hdiv1 : δ'/δ ≤ 1 := (div_le_one hδ).mpr hδ'δ
    dsimp [α]
    nlinarith
  have hHs := d.A.tensorSmooth_smooth r hs hH
  have htarget : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p ((d.A.tensorSmooth r s H - α • g.inner) p)) :=
    hHs.sub_section g.contMDiff.const_smul_section
  have htargetBound (m : ℕ) : d.A.TensorWeightedBound s m (C m)
      (d.A.tensorSmooth r s H - α • g.inner) := by
    have hgb : d.A.TensorWeightedBound s m (CG m) g.inner :=
      fun i => (hgBound m i).shrink_scale hs.le hs1
    have hαg := d.A.tensorWeightedBound_const_smul g.contMDiff hgb α
    have hαg' : d.A.TensorWeightedBound s m (CG m) (α • g.inner) := by
      intro i
      apply (hαg i).mono_const
      rw [abs_of_nonneg hα]
      exact mul_le_of_le_one_left (hCG m) hα1
    exact d.A.tensorWeightedBound_sub hHs g.contMDiff.const_smul_section hs.le (hCH' m) hαg'
  have hmapBound (m : ℕ) : d.A.ShiftedBound 2 m s (P m) (d.A.smooth r s G) := by
    intro i j hj x
    exact (hPG' m i j hj x).trans (le_add_of_nonneg_right (hPF m))
  have htargetSym : ∀ p v w,
      (d.A.tensorSmooth r s H - α • g.inner) p v w =
      (d.A.tensorSmooth r s H - α • g.inner) p w v := by
    intro p v w
    simp only [Pi.sub_apply,Pi.smul_apply,sub_apply,
      smul_apply,smul_eq_mul]
    rw [d.A.tensorSmooth_symmetric r hs hH hsym p v w,g.symm p v w]
  obtain ⟨U,hU,hUB,hUT⟩ := hbuild (d.A.smooth r s G) (d.A.smooth_smooth r hs hG)
    b hb hbρ hnear ⟨s,hs.le⟩ hs hs1 hmapBound
    (d.A.tensorSmooth r s H - α • g.inner) htarget htargetSym hTensorNear htargetBound
    τ δ hτ hτs hτη hδ hδτ
  refine ⟨U,hU,hUB,?_⟩
  have hαδ : δ^2*α = δ'^2 := by dsimp [α]; field_simp [hδ.ne']
  have he : δ^2 • (d.A.tensorSmooth r s H - α • g.inner) =
      δ^2 • d.A.tensorSmooth r s H - δ'^2 • g.inner := by
    rw [smul_sub,smul_smul,hαδ]
  intro m
  convert hUT m using 1 <;> first | rfl | simp only [realizedTensorError,he]
theorem smoothed_increment_of_input (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (r q : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ a ρ η D K : ℝ, 0 < a ∧ 0 < ρ ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ K ∧
    ∃ B T : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
    ∀ (G : M → Space) (H : ∀ p : M, CovariantTwoTensor p),
      ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (H p)) →
      (∀ p v w, H p v w = H p w v) →
    ∀ t s : ℝ, 0 < t → t ≤ 1 → 0 < s → s ≤ t →
      d.A.InputBound t r B₀ G H →
      d.A.WeightedBound 1 2 (ρ/4) (G-F) →
      (∀ x, ‖d.A.tensorEncode H x - d.A.tensorEncode g.inner x‖ ≤ a/8) →
      D*B₀*(s/t)^r ≤ min (ρ/4) (a/8) →
    ∀ δ δ' τ : ℝ, 0 < δ → 0 ≤ δ' → δ' ≤ δ →
      0 < τ → τ ≤ s → τ/s ≤ η → δ ≤ τ → (δ'/δ)^2*K ≤ a/8 →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) U) ∧
        (∀ m, d.A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (realizedTensorError g.inner (d.A.tensorSmooth r s H) δ δ' (d.A.smooth r s G) U)) := by
  obtain ⟨a,ρ,η,ha,hρ,hη,hη1,B,T,hB,hT,hstep⟩ := d.smoothed_increment hF r q hB₀
  obtain ⟨D,hD,hadmissible⟩ := d.A.smoothed_input_admissibility r
  obtain ⟨K,hK,hKb⟩ := d.A.exists_bundle_bound d.A.tensorTriv d.A.tensorTriv_domain 0 g.contMDiff
  have hgBound (x : JetPolynomial.Base) : ‖d.A.tensorEncode g.inner x‖ ≤ K :=
    (d.A.tensorEncode_bound g.contMDiff zero_lt_one hK hKb).norm_le (mem_univ x)
  refine ⟨a,ρ,η,D,K,ha,hρ,hη,hη1,hD,hK,B,T,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hst hinput hnear hHnear htail δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hratio
  have had := hadmissible g F G H ρ a (ρ/4) B₀ t s ((δ'/δ)^2) K
    hρ ha hB₀ hs hst ht1 hF hG hH hinput hnear le_rfl hHnear htail
    (sq_nonneg _) hgBound hratio
  exact hstep G H hG hH hsym t s ht ht1 hs (hst.trans ht1) hinput
    (ρ/2) (by positivity) (by linarith) had.1
    δ δ' τ hδ hδ' hδ'δ hτ hτs hτη hδτ had.2
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance actualSmoothedStepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance actualSmoothedStepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance actualSmoothedStepDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance actualSmoothedStepDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance actualSmoothedStepSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance actualSmoothedStepSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
public def normalizedStepBound (r q : ℕ) (B₀ D E V W C δ δ' τ s t : ℝ) : ℝ :=
  (δ'^2)⁻¹ * ((δ^2 + E*(V*(δ*τ))/τ) *
    (D*tailConstant r*(B₀*(s/t)^r+C*(τ/t)^r)) +
      W*(δ*(τ/s)^(q+1)+δ^3/τ))
theorem actual_smoothed_step (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (r q : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ a ρ η D K : ℝ, 0 < a ∧ 0 < ρ ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ K ∧
    ∃ B T Dm Em : ℕ → ℝ,
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧ (∀ m, 0 ≤ Dm m) ∧ (∀ m, 0 ≤ Em m) ∧
    ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
    ∀ δ δ' t s τ : ℝ, 0 < δ → 0 < δ' → δ' ≤ δ →
      0 < t → t ≤ 1 → 0 < s → s ≤ t → 0 < τ → τ ≤ s → τ/s ≤ η → δ ≤ τ →
      d.A.InputBound t r B₀ G (normalizedTensorDefect g.inner δ G) →
      d.A.WeightedBound 1 2 (ρ/4) (G-F) →
      (∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner δ G) x -
        d.A.tensorEncode g.inner x‖ ≤ a/8) →
      D*B₀*(s/t)^r ≤ min (ρ/4) (a/8) → (δ'/δ)^2*K ≤ a/8 →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) U) ∧
        ∀ m C, 0 ≤ C → d.A.InputBound t m C G (normalizedTensorDefect g.inner δ G) →
          d.A.TensorWeightedBound τ m
            (normalizedStepBound r q B₀ (Dm m) (Em m) (B (m+1)) (T m) C δ δ' τ s t)
            (normalizedTensorDefect g.inner δ' (G+U)-g.inner) := by
  classical
  obtain ⟨a,ρ,η,D,K,ha,hρ,hη,hη1,hD,hK,B,T,hB,hT,hbuild⟩ :=
    d.smoothed_increment_of_input hF r q hB₀
  choose Dm Em hDm hEm hmetric using fun m => d.A.smoothed_normalized_metric_step_bound r m
  refine ⟨a,ρ,η,D,K,ha,hρ,hη,hη1,hD,hK,B,T,Dm,Em,hB,hT,hDm,hEm,?_⟩
  intro G hG δ δ' t s τ hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hτη hδτ
    hinput hnear hHnear htail hratio
  let H := normalizedTensorDefect g.inner δ G
  have hH := d.A.normalizedTensorDefect_smooth g.contMDiff δ hG
  have hsym : ∀ p v w, H p v w = H p w v := by
    intro p v w
    change (δ^2)⁻¹ * (g.inner p v w - inducedTensor G p v w) =
      (δ^2)⁻¹ * (g.inner p w v - inducedTensor G p w v)
    rw [g.symm p v w,inducedTensor_symmetric G p v w]
  obtain ⟨U,hU,hUB,hUE⟩ := hbuild G H hG hH hsym t s ht ht1 hs hst hinput
    hnear hHnear htail δ δ' τ hδ hδ'.le hδ'δ hτ hτs hτη hδτ hratio
  refine ⟨U,hU,hUB,?_⟩
  intro m C hC hCm
  exact hmetric m g.inner g.contMDiff G U hG hU δ δ' τ s t B₀ C
    (B (m+1)*(δ*τ)) (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
    hδ.ne' hδ'.ne' hτ hτs hst ht1 hB₀ hC
    (mul_nonneg (hB _) (mul_nonneg hδ.le hτ.le)) hinput hCm (hUB (m+1)) (hUE m)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean PhaseGeometry WeightedEstimates FiniteMean
open JetPolynomial (Base)
open JetPolynomial.Perturbation
local instance fixedBallMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance fixedBallMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance fixedBallMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance fixedBallMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance fixedBallMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance fixedBallMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem profiled_atlas_adjusted_mean_fixed_ball
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i))
    {r₁ ρ R : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0) (q : ℕ) :
    let L := Finset.univ.sup (fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1))
    let loss := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
    let r := A.tensorTrialRadius r₁
    let D₀ := A.tensorReadBallConstant
    0 < r ∧ 1 ≤ D₀ ∧ D₀*r ≤ r₁ ∧
      ∃ β κ : ℕ → ℝ → ℝ,
      ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) → ∀ steps : ℕ,
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ (ε τ : ℝ), 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 → τ/s + ε/τ^loss ≤ η₀ →
      ∀ d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (D₀*r) ρ R (A.tensorPlaneRead i reference),
        (∀ i, (d i).Fits (p i)) →
        (∀ i j, coordinatePhase ((d i).phase j) = phaseLinear (w i j • (Q i).ξ j)) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).cutoff (((d i).solver j).e x) = A.planeWeight i x / w i j) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).form (((d i).solver j).e x) = (Q i).Q j) →
        (∀ i j, tsupport (A.planeWeight i) ⊆ ((d i).solver j).e.source) →
      ∀ δ : ℝ, 0 < δ → ∀ j ≤ steps, ∃ u : ∀ x : M, CovariantTwoTensor x,
        ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
          (fun x => TotalSpace.mk' TensorFiber x (u x)) ∧
        (∀ x v v', u x v v' = u x v' v) ∧
        InTrialBall univ (A.tensorEncode reference) r (A.tensorEncode u) ∧
        (∀ i, InTrialBall univ (A.tensorPlaneRead i reference) (D₀*r) (A.tensorPlaneRead i u)) ∧
        (∀ m, A.TensorWeightedBound s m (sizeBound L C β j m) u) ∧
        (∀ m, A.TensorWeightedBound s m
          (δ^2 * (differenceBound L C β κ j m * (τ/s + ε/τ^loss)^(j+1)))
          (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H)) := by
  let D₀ := A.tensorReadBallConstant
  let r := A.tensorTrialRadius r₁
  have hD₀ : 1 ≤ D₀ := A.one_le_tensorReadBallConstant
  have hr : 0 < r := A.tensorTrialRadius_pos hr₁
  have hDr : D₀*r = r₁/2 := A.tensorReadBallConstant_mul_trialRadius r₁
  have hall := A.uniform_atlas_mean_majorants_fixed_ball (R := R) p hρ reference href q
  obtain ⟨hball,β,κ,hm⟩ := hall r hr.le
  refine ⟨hr,hD₀,?_,β,κ,?_⟩
  · rw [hDr]
    linarith
  · intro C hC steps
    obtain ⟨η₀,hη₀,hη₁,htall⟩ := A.tensor_finite_mean_substitution_uniform
      (by linarith : r/2 < r) hC steps (B := β) (K := κ)
    refine ⟨η₀,hη₀,hη₁,?_⟩
    intro s hs hs1 H hH hsym hH0 hHC ε τ hτ hτs hε hε1 hsmall d hfit hphase hcut hform hsup δ hδ j hj
    have hη : 0 < τ/s + ε/τ^(Finset.univ.sup (fun i : A.centers => tensorLoss (P i))) :=
      add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
    obtain ⟨hu,hb,hsize,herror⟩ := htall s hs reference H hH hH0 hHC _ hη hsmall _
      (hm d hfit hτ hs hτs hs1 hε hε1 (hsmall.trans hη₁) δ hδ) j hj
    have hsymu := A.tensorMeanTrial_symmetric H (A.atlasMean (fun i => (d i).mean hρ δ q)) hsym
      (fun u _ => A.atlasMean_symmetric _ u) j
    have hlocal (i : A.centers) := hball _ (A.tensorEncode_smooth hu) hb i
    simp only [A.tensorDecode_encode] at hlocal
    refine ⟨_,hu,hsymu,hb,hlocal,hsize,?_⟩
    intro m
    exact A.charted_family_atlas_quadratic_residual d hρ Q w hw hphase hcut hform hsup
      _ H hu hH hsymu hlocal hδ.ne' hτ.ne' q (herror m)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance uniformRadiusAtlasFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformRadiusAtlasFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformRadiusAtlasDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformRadiusAtlasDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformRadiusAtlasSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformRadiusAtlasSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_radius_atlas_increment
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (Ω U K : A.centers → Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ i j, IsOpen (Ω i j)) (hU : ∀ i j, IsOpen (U i j))
    (hK : ∀ i j, IsCompact (K i j))
    (hUK : ∀ i j, U i j ⊆ K i j) (hKΩ : ∀ i j, K i j ⊆ Ω i j)
    (hImm : ∀ i j x, x ∈ Ω i j → Function.Injective
      (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ Ω i j →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (hsupport : ∀ i j, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ U i j)
    (U₀ : A.centers → Set JetPolynomial.Base) (hU₀ : ∀ i, IsOpen (U₀ i))
    (K₀ : A.centers → TopologicalSpace.Compacts JetPolynomial.Base)
    (hU₀K : ∀ i, U₀ i ⊆ K₀ i)
    (hSU₀ : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U₀ i)
    {r₁ ρ R : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (hmargin : ∀ i j x, x ∈ U i j →
      ρ + ‖(Q i).Q j‖*r₁ ≤ (Q i).Q j (A.tensorPlaneRead i reference x) ∧
      (Q i).Q j (A.tensorPlaneRead i reference x) ≤ R - ‖(Q i).Q j‖*r₁)
    (hImmQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgoodQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x))
    : ∃ r ρ₀ : ℝ, 0 < r ∧ 0 < ρ₀ ∧
      ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) → ∀ q : ℕ,
      ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (η₀ : ℝ) (B T : ℕ → ℝ), 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ : ℝ, 0 < τ → τ ≤ s → τ/s ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  classical
  obtain ⟨ρd,hρd,halldata⟩ := A.uniform_atlas_phase_mean_data_all_profiles F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀
    (fun i => A.tensorPlaneRead i reference) hmargin
  obtain ⟨ρs,hρs,hallsmall⟩ := A.input_atlas_small_increment_fixed_phase F hF
    (A.linearAtlasPhase Q w) (A.linearAtlasPhase_smooth Q w) hImmQ hgoodQ
  let r := A.tensorTrialRadius r₁
  let D₀ := A.tensorReadBallConstant
  have hr : 0 < r := A.tensorTrialRadius_pos hr₁
  have hDr : D₀*r ≤ r₁ := A.tensorTrialRadius_margin hr₁.le
  refine ⟨r,min ρd ρs,hr,lt_min hρd hρs,?_⟩
  intro P hP q C hC
  obtain ⟨p,hdata⟩ := halldata P hP
  obtain ⟨_,_,_,β,κ,hmean⟩ := A.profiled_atlas_adjusted_mean_fixed_ball
    p hr₁ hρ reference href Q w hw q
  let L := Finset.univ.sup (fun _ : A.centers =>
    tensorOrder emptyMetricPolynomial+1+(q+1)*(tensorOrder emptyMetricPolynomial+1))
  let Cu := fun m => max 1 (sizeBound L C β q m)
  let E := fun m => max 1 (differenceBound L C β κ q m)
  have hCu (m : ℕ) : 0 ≤ Cu m := zero_le_one.trans (le_max_left _ _)
  have hE (m : ℕ) : 0 ≤ E m := zero_le_one.trans (le_max_left _ _)
  obtain ⟨B,T,hB,hT,hsmall⟩ := hallsmall p hρ (fun _ => D₀*r)
    (fun i => A.tensorPlaneRead i reference) P hP Cu E hCu hE q
  obtain ⟨η₀,hη₀,hη₁,hmeanUniform⟩ := hmean C hC q
  refine ⟨η₀,B,T,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbρ hclose s hs hs1 hp H hH hsym hnear hbC τ δ hτ hτs hη hδ hδτ
  obtain ⟨d,hfit,hmap,hphase,hsupport',hlinear,hcut,hform,hsup⟩ :=
    hdata G hG b hb (hbρ.trans_le (min_le_left _ _)) hclose s hs hs1 hp τ (D₀*r) hDr
  have hphaseGlobal (a : A.centers × Fin 3) :
      A.freeGlobalPhase d a.1 a.2 = A.linearAtlasPhase Q w a := by
    unfold freeGlobalPhase linearAtlasPhase
    rw [hphase a.1]
  have hK' (i j) : (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    rw [hsupport' i]
  obtain ⟨u,hu,_,_,hball,hsize,herror⟩ := hmeanUniform s hs hs1 H hH hsym hnear hbC
    0 τ hτ hτs (le_refl 0) (by norm_num)
    (by simpa only [zero_div,add_zero] using hη) d hfit hlinear hcut hform hsup δ hδ q le_rfl
  have hbu (m) : A.TensorWeightedBound s m (Cu m) u :=
    fun i => (hsize m i).mono_const (le_max_right _ _)
  have hmu (m) : A.TensorWeightedBound τ m (E m*δ^2*(τ/s)^(q+1))
      (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H) := by
    intro i
    have hh := (herror m i).shrink_scale hτ.le hτs
    simp only [zero_div,add_zero] at hh
    apply hh.mono_const
    calc
      δ^2*(differenceBound L C β κ q m*(τ/s)^(q+1)) ≤
          δ^2*(E m*(τ/s)^(q+1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg (div_nonneg hτ.le hs.le) _)) (sq_nonneg δ)
      _ = _ := by ring
  exact hsmall G hG b hb (hbρ.trans_le (min_le_right _ _)) hclose d hfit hphaseGlobal
    hmap hτ hs hτs hs1 hp hK' δ hδ.le hδτ u H hu hH hball hbu hmu
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance compactRadiusSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance compactRadiusSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance compactRadiusSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance compactRadiusSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance compactRadiusSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance compactRadiusSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_radius_small_increment
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hImm : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (hpos : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      0 < (Q i).Q j (A.tensorPlaneRead i reference x))
    (hgoodQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x))
    : ∃ r ρ₀ : ℝ, 0 < r ∧ 0 < ρ₀ ∧
      ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) → ∀ q : ℕ,
      ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (η₀ : ℝ) (B T : ℕ → ℝ), 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ : ℝ, 0 < τ → τ ≤ s → τ/s ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  obtain ⟨d⟩ := A.exists_phaseMeanDomains F hF Q hImm hgood
    (fun i => A.tensorPlaneRead i reference)
    (fun i => (A.tensorPlaneRead_smooth i href).continuous) hpos
  apply A.uniform_radius_atlas_increment F hF Q w hw d.Ω d.U d.K
    d.openΩ d.openU d.compactK d.UK d.KΩ d.immersion d.good d.support
    d.U₀ d.openU₀ d.K₀ d.U₀K₀ d.supportU₀ d.r_pos d.ρ_pos reference href d.margin
    ?_ hgoodQ
  intro k l x hx
  apply hImm k x
  exact Set.image_mono (A.quadraticOverlapCompact_subset
    (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
    (fun a => isClosed_tsupport (A.weight a.1)) k l) hx
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance metricRadiusSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricRadiusSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricRadiusSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricRadiusSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricRadiusSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricRadiusSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem uniform_radius_small_increment (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ r ρ₀ : ℝ, 0 < r ∧ 0 < ρ₀ ∧
      ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) → ∀ q : ℕ,
      ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (η₀ : ℝ) (B T : ℕ → ℝ), 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → d.A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, d.A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖d.A.tensorEncode H x - d.A.tensorEncode g.inner x‖ ≤ r/2) →
      (∀ m, d.A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ : ℝ, 0 < τ → τ ≤ s → τ/s ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, d.A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (inducedTensor (G+X) - inducedTensor G - δ^2 • H)) := by
  exact d.A.compact_radius_small_increment F hF d.Q d.w
    (fun i j => (d.weight_pos i j).ne') d.immersion d.pure_good g.inner
    g.contMDiff d.metric_positive d.quadratic_good
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance uniformRadiusSmoothedFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformRadiusSmoothedFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformRadiusSmoothedDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformRadiusSmoothedDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformRadiusSmoothedSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformRadiusSmoothedSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem uniform_radius_smoothed_increment (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ a ρ : ℝ, 0 < a ∧ 0 < ρ ∧
    ∀ (r q : ℕ) (B₀ : ℝ), 0 ≤ B₀ →
    ∃ (η : ℝ) (B T : ℕ → ℝ), 0 < η ∧ η ≤ 1 ∧
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
    ∀ (G : M → Space) (H : ∀ p : M, CovariantTwoTensor p),
      ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (H p)) →
      (∀ p v w, H p v w = H p w v) →
    ∀ t s : ℝ, 0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
      d.A.InputBound t r B₀ G H →
    ∀ b : ℝ, 0 ≤ b → b < ρ → d.A.WeightedBound 1 2 b (d.A.smooth r s G-F) →
    ∀ δ δ' τ : ℝ, 0 < δ → 0 ≤ δ' → δ' ≤ δ →
      0 < τ → τ ≤ s → τ/s ≤ η → δ ≤ τ →
      (∀ x, ‖d.A.tensorEncode (d.A.tensorSmooth r s H - (δ'/δ)^2 • g.inner) x -
        d.A.tensorEncode g.inner x‖ ≤ a/2) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) U) ∧
        (∀ m, d.A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (realizedTensorError g.inner (d.A.tensorSmooth r s H) δ δ' (d.A.smooth r s G) U)) := by
  classical
  obtain ⟨a,ρ,ha,hρ,hsmall⟩ := d.uniform_radius_small_increment hF
  refine ⟨a,ρ,ha,hρ,?_⟩
  intro r q B₀ hB₀
  obtain ⟨PG,CH,hPG,hCH,hprofiles⟩ := d.A.uniform_smoothing_input_profiles r B₀ hB₀
  choose CG hCG hgBound using fun m => d.A.exists_bundle_bound
    d.A.tensorTriv d.A.tensorTriv_domain m g.contMDiff
  let C := fun m => CH m + CG m
  have hC (m : ℕ) : 1 ≤ C m := (hCH m).trans (le_add_of_nonneg_right (hCG m))
  obtain ⟨η,B,T,hη,hη1,hB,hT,hbuild⟩ := hsmall PG hPG q C hC
  refine ⟨η,B,T,hη,hη1,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hs1 hinput b hb hbρ hnear δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hTensorNear
  obtain ⟨hPG',hCH'⟩ := hprofiles G H t s ht ht1 hs hs1 hG hH hinput
  let α := (δ'/δ)^2
  have hα : 0 ≤ α := sq_nonneg _
  have hα1 : α ≤ 1 := by
    have hdiv : 0 ≤ δ'/δ := div_nonneg hδ' hδ.le
    have hdiv1 : δ'/δ ≤ 1 := (div_le_one hδ).mpr hδ'δ
    dsimp [α]
    nlinarith
  have hHs := d.A.tensorSmooth_smooth r hs hH
  have htarget : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p ((d.A.tensorSmooth r s H - α • g.inner) p)) :=
    hHs.sub_section g.contMDiff.const_smul_section
  have htargetBound (m : ℕ) : d.A.TensorWeightedBound s m (C m)
      (d.A.tensorSmooth r s H - α • g.inner) := by
    have hgb : d.A.TensorWeightedBound s m (CG m) g.inner :=
      fun i => (hgBound m i).shrink_scale hs.le hs1
    have hαg := d.A.tensorWeightedBound_const_smul g.contMDiff hgb α
    have hαg' : d.A.TensorWeightedBound s m (CG m) (α • g.inner) := by
      intro i
      apply (hαg i).mono_const
      rw [abs_of_nonneg hα]
      exact mul_le_of_le_one_left (hCG m) hα1
    exact d.A.tensorWeightedBound_sub hHs g.contMDiff.const_smul_section hs.le (hCH' m) hαg'
  have htargetSym : ∀ p v w,
      (d.A.tensorSmooth r s H - α • g.inner) p v w =
      (d.A.tensorSmooth r s H - α • g.inner) p w v := by
    intro p v w
    simp only [Pi.sub_apply,Pi.smul_apply,sub_apply,
      smul_apply,smul_eq_mul]
    rw [d.A.tensorSmooth_symmetric r hs hH hsym p v w,g.symm p v w]
  obtain ⟨U,hU,hUB,hUT⟩ := hbuild (d.A.smooth r s G) (d.A.smooth_smooth r hs hG)
    b hb hbρ hnear ⟨s,hs.le⟩ hs hs1 hPG'
    (d.A.tensorSmooth r s H - α • g.inner) htarget htargetSym hTensorNear htargetBound
    τ δ hτ hτs hτη hδ hδτ
  refine ⟨U,hU,hUB,?_⟩
  have hαδ : δ^2*α = δ'^2 := by dsimp [α]; field_simp [hδ.ne']
  have he : δ^2 • (d.A.tensorSmooth r s H - α • g.inner) =
      δ^2 • d.A.tensorSmooth r s H - δ'^2 • g.inner := by
    rw [smul_sub,smul_smul,hαδ]
  intro m
  convert hUT m using 1 <;> first | rfl | simp only [realizedTensorError,he]
theorem uniform_radius_smoothed_increment_of_input (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ a ρ K : ℝ, 0 < a ∧ 0 < ρ ∧ 0 ≤ K ∧
    ∀ r : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ (q : ℕ) (B₀ : ℝ), 0 ≤ B₀ →
    ∃ (η : ℝ) (B T : ℕ → ℝ), 0 < η ∧ η ≤ 1 ∧
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
    ∀ (G : M → Space) (H : ∀ p : M, CovariantTwoTensor p),
      ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (H p)) →
      (∀ p v w, H p v w = H p w v) →
    ∀ t s : ℝ, 0 < t → t ≤ 1 → 0 < s → s ≤ t →
      d.A.InputBound t r B₀ G H →
      d.A.WeightedBound 1 2 (ρ/4) (G-F) →
      (∀ x, ‖d.A.tensorEncode H x - d.A.tensorEncode g.inner x‖ ≤ a/8) →
      D*B₀*(s/t)^r ≤ min (ρ/4) (a/8) →
    ∀ δ δ' τ : ℝ, 0 < δ → 0 ≤ δ' → δ' ≤ δ →
      0 < τ → τ ≤ s → τ/s ≤ η → δ ≤ τ → (δ'/δ)^2*K ≤ a/8 →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) U) ∧
        (∀ m, d.A.TensorWeightedBound τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (realizedTensorError g.inner (d.A.tensorSmooth r s H) δ δ' (d.A.smooth r s G) U)) := by
  obtain ⟨a,ρ,ha,hρ,hsmoothed⟩ := d.uniform_radius_smoothed_increment hF
  obtain ⟨K,hK,hKb⟩ := d.A.exists_bundle_bound d.A.tensorTriv d.A.tensorTriv_domain 0 g.contMDiff
  have hgBound (x : JetPolynomial.Base) : ‖d.A.tensorEncode g.inner x‖ ≤ K :=
    (d.A.tensorEncode_bound g.contMDiff zero_lt_one hK hKb).norm_le (mem_univ x)
  refine ⟨a,ρ,K,ha,hρ,hK,?_⟩
  intro r
  obtain ⟨D,hD,hadmissible⟩ := d.A.smoothed_input_admissibility r
  refine ⟨D,hD,?_⟩
  intro q B₀ hB₀
  obtain ⟨η,B,T,hη,hη1,hB,hT,hstep⟩ := hsmoothed r q B₀ hB₀
  refine ⟨η,B,T,hη,hη1,hB,hT,?_⟩
  intro G H hG hH hsym t s ht ht1 hs hst hinput hnear hHnear htail δ δ' τ
    hδ hδ' hδ'δ hτ hτs hτη hδτ hratio
  have had := hadmissible g F G H ρ a (ρ/4) B₀ t s ((δ'/δ)^2) K
    hρ ha hB₀ hs hst ht1 hF hG hH hinput hnear le_rfl hHnear htail
    (sq_nonneg _) hgBound hratio
  exact hstep G H hG hH hsym t s ht ht1 hs (hst.trans ht1) hinput
    (ρ/2) (by positivity) (by linarith) had.1
    δ δ' τ hδ hδ' hδ'δ hτ hτs hτη hδτ had.2
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance uniformRadiusActualFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformRadiusActualFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformRadiusActualDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformRadiusActualDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformRadiusActualSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformRadiusActualSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem uniform_radius_actual_step (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ a ρ K : ℝ, 0 < a ∧ 0 < ρ ∧ 0 ≤ K ∧
    ∀ r : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ (q : ℕ) (B₀ : ℝ), 0 ≤ B₀ →
    ∃ (η : ℝ) (B T Dm Em : ℕ → ℝ), 0 < η ∧ η ≤ 1 ∧
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧ (∀ m, 0 ≤ Dm m) ∧ (∀ m, 0 ≤ Em m) ∧
    ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
    ∀ δ δ' t s τ : ℝ, 0 < δ → 0 < δ' → δ' ≤ δ →
      0 < t → t ≤ 1 → 0 < s → s ≤ t → 0 < τ → τ ≤ s → τ/s ≤ η → δ ≤ τ →
      d.A.InputBound t r B₀ G (normalizedTensorDefect g.inner δ G) →
      d.A.WeightedBound 1 2 (ρ/4) (G-F) →
      (∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner δ G) x -
        d.A.tensorEncode g.inner x‖ ≤ a/8) →
      D*B₀*(s/t)^r ≤ min (ρ/4) (a/8) → (δ'/δ)^2*K ≤ a/8 →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) U) ∧
        ∀ m C, 0 ≤ C → d.A.InputBound t m C G (normalizedTensorDefect g.inner δ G) →
          d.A.TensorWeightedBound τ m
            (normalizedStepBound r q B₀ (Dm m) (Em m) (B (m+1)) (T m) C δ δ' τ s t)
            (normalizedTensorDefect g.inner δ' (G+U)-g.inner) := by
  classical
  obtain ⟨a,ρ,K,ha,hρ,hK,hall⟩ := d.uniform_radius_smoothed_increment_of_input hF
  refine ⟨a,ρ,K,ha,hρ,hK,?_⟩
  intro r
  obtain ⟨D,hD,hr⟩ := hall r
  refine ⟨D,hD,?_⟩
  intro q B₀ hB₀
  obtain ⟨η,B,T,hη,hη1,hB,hT,hbuild⟩ := hr q B₀ hB₀
  choose Dm Em hDm hEm hmetric using fun m => d.A.smoothed_normalized_metric_step_bound r m
  refine ⟨η,B,T,Dm,Em,hη,hη1,hB,hT,hDm,hEm,?_⟩
  intro G hG δ δ' t s τ hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hτη hδτ
    hinput hnear hHnear htail hratio
  let H := normalizedTensorDefect g.inner δ G
  have hH := d.A.normalizedTensorDefect_smooth g.contMDiff δ hG
  have hsym : ∀ p v w, H p v w = H p w v := by
    intro p v w
    change (δ^2)⁻¹ * (g.inner p v w - inducedTensor G p v w) =
      (δ^2)⁻¹ * (g.inner p w v - inducedTensor G p w v)
    rw [g.symm p v w,inducedTensor_symmetric G p v w]
  obtain ⟨U,hU,hUB,hUE⟩ := hbuild G H hG hH hsym t s ht ht1 hs hst hinput
    hnear hHnear htail δ δ' τ hδ hδ'.le hδ'δ hτ hτs hτη hδτ hratio
  refine ⟨U,hU,hUB,?_⟩
  intro m C hC hCm
  exact hmetric m g.inner g.contMDiff G U hG hU δ δ' τ s t B₀ C
    (B (m+1)*(δ*τ)) (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
    hδ.ne' hδ'.ne' hτ hτs hst ht1 hB₀ hC
    (mul_nonneg (hB _) (mul_nonneg hδ.le hτ.le)) hinput hCm (hUB (m+1)) (hUE m)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance uniformRadiusFixedOrderFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformRadiusFixedOrderFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformRadiusFixedOrderDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformRadiusFixedOrderDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformRadiusFixedOrderSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformRadiusFixedOrderSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem uniform_radius_fixed_order_step (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ a ρ : ℝ, 0 < a ∧ 0 < ρ ∧
    ∀ k : ℕ, 10 ≤ k → ∀ B₀ : ℝ, 0 ≤ B₀ →
    ∃ (ε : ℝ) (B L : ℕ → ℝ), 0 < ε ∧ ε ≤ 1 ∧
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ L m) ∧
    ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
    ∀ t : ℝ, 0 < t → t < ε → ∀ j : ℕ, k ≤ j → j ≤ k+1 →
      d.A.InputBound t (40*(k+1)) B₀ G
        (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
      d.A.WeightedBound 1 2 (ρ/4) (G-F) →
      (∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner (t^(k : ℝ)) G) x -
        d.A.tensorEncode g.inner x‖ ≤ a/8) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound (t^(6/5 : ℝ)) m
          (B m*(t^(k : ℝ)*t^(6/5 : ℝ))) U) ∧
        (∀ m ≤ k/2, d.A.WeightedBound 1 m (ρ*t) U) ∧
        ∀ m C, 0 ≤ C → d.A.InputBound t m C G
          (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
          d.A.TensorWeightedBound (t^(6/5 : ℝ)) m
            (L m*(1+B₀+C)*t^(1/5 : ℝ))
            (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U)-g.inner) := by
  classical
  obtain ⟨a,ρ,K,ha,hρ,hK,hall⟩ := d.uniform_radius_actual_step hF
  refine ⟨a,ρ,ha,hρ,?_⟩
  intro k hk B₀ hB₀
  let r := 40*(k+1)
  obtain ⟨D,hD,hr⟩ := hall r
  obtain ⟨η,B,T,Dm,Em,hη,_,hB,hT,hDm,hEm,hstep⟩ := hr r B₀ hB₀
  let ε := ExactCorrection.fixedOrderThreshold k ρ a η D B₀ K B
  obtain ⟨hε,hε1,hthreshold⟩ :=
    ExactCorrection.fixedOrderThreshold_spec k hk ρ a η D B₀ K hρ ha hη hD hB₀ hK B
  let L := fun m => Dm m*tailConstant r + Em m*B (m+1)*(Dm m*tailConstant r) + 2*T m
  have hL (m : ℕ) : 0 ≤ L m := by
    dsimp [L]
    exact add_nonneg (add_nonneg
      (mul_nonneg (hDm m) (tailConstant_nonneg r))
      (mul_nonneg (mul_nonneg (hEm m) (hB (m+1)))
        (mul_nonneg (hDm m) (tailConstant_nonneg r))))
      (mul_nonneg (by norm_num) (hT m))
  refine ⟨ε,B,L,hε,hε1,hB,hL,?_⟩
  intro G hG t ht htε j hkj hjk hinput hnear hmetric
  have ht1 : t ≤ 1 := htε.le.trans hε1
  obtain ⟨hτη,htail,hratio,hlow,hδ'δ,hmin⟩ := hthreshold t ht htε j hkj hjk
  obtain ⟨hminpos,hδ,hτ,hs⟩ := ExactCorrection.exact_scale_positive ht k
  have hδ' : 0 < t^((6/5 : ℝ)*(j : ℝ)) := Real.rpow_pos_of_pos ht _
  obtain ⟨_,hδτ,hτs,hst⟩ := ExactCorrection.exact_scale_order ht ht1 hk
  obtain ⟨U,hU,hUB,herror⟩ := hstep G hG (t^(k : ℝ))
    (t^((6/5 : ℝ)*(j : ℝ))) t (t^(11/10 : ℝ)) (t^(6/5 : ℝ))
    hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hτη hδτ hinput hnear hmetric htail hratio
  refine ⟨U,hU,hUB,?_,?_⟩
  · intro m hm i j hj x hx
    have hb := (hUB j i).deriv_le hτ (le_refl j) hx
    have hh := hb.trans (hlow j (hj.trans hm))
    simpa only [one_pow,one_mul] using hh
  · intro m C hC hCm i
    apply (herror m C hC hCm i).mono_const
    have he : normalizedStepBound r r B₀ (Dm m) (Em m) (B (m+1)) (T m) C
        (t^(k : ℝ)) (t^((6/5 : ℝ)*(j : ℝ)))
        (t^(6/5 : ℝ)) (t^(11/10 : ℝ)) t =
      ((t^((6/5 : ℝ)*(j : ℝ)))^2)⁻¹ *
        (((t^(k : ℝ))^2 + Em m*B (m+1)*t^(k : ℝ)) * (Dm m*tailConstant r) *
          (B₀*(t^(11/10 : ℝ)/t)^r+C*(t^(6/5 : ℝ)/t)^r) +
          T m*(t^(k : ℝ)*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(r+1)+
            (t^(k : ℝ))^3/t^(6/5 : ℝ))) := by
      unfold normalizedStepBound
      field_simp [hτ.ne']
    rw [he]
    have hden : ((t^((6/5 : ℝ)*(j : ℝ)))^2)⁻¹ ≤
        ((t^((6/5 : ℝ)*((k : ℝ)+1)))^2)⁻¹ := by
      apply (inv_le_inv₀ (sq_pos_of_pos hδ') (sq_pos_of_pos hminpos)).mpr
      nlinarith
    have hdm := hDm m
    have hem := hEm m
    have hbm := hB (m+1)
    have htm := hT m
    have htc := tailConstant_nonneg r
    have hnum : 0 ≤
        (((t^(k : ℝ))^2 + Em m*B (m+1)*t^(k : ℝ)) * (Dm m*tailConstant r) *
          (B₀*(t^(11/10 : ℝ)/t)^r+C*(t^(6/5 : ℝ)/t)^r) +
          T m*(t^(k : ℝ)*(t^(6/5 : ℝ)/t^(11/10 : ℝ))^(r+1)+
            (t^(k : ℝ))^3/t^(6/5 : ℝ))) := by positivity
    exact (mul_le_mul_of_nonneg_right hden hnum).trans
      (ExactCorrection.normalized_step_envelope_nat_succ ht ht1 hk hB₀ hC
        (mul_nonneg (hDm m) (tailConstant_nonneg r)) (hEm m) (hB (m+1)) (hT m))
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance uniformInputStepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformInputStepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformInputStepDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformInputStepDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformInputStepSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformInputStepSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem uniform_radius_input_step (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ a ρ A₀ : ℝ, 0 < a ∧ 0 < ρ ∧ 0 ≤ A₀ ∧
    ∀ k : ℕ, 10 ≤ k → ∀ B₀ : ℝ, 0 ≤ B₀ →
    ∃ (ε : ℝ) (B L N : ℕ → ℝ), 0 < ε ∧ ε ≤ 1 ∧
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ L m) ∧ (∀ m, 0 ≤ N m) ∧
    ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
    ∀ t : ℝ, 0 < t → t < ε → ∀ j : ℕ, k ≤ j → j ≤ k+1 →
      d.A.InputBound t (40*(k+1)) B₀ G
        (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
      d.A.WeightedBound 1 2 (ρ/4) (G-F) →
      (∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner (t^(k : ℝ)) G) x -
        d.A.tensorEncode g.inner x‖ ≤ a/8) →
      ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
        (∀ m, d.A.WeightedBound (t^(6/5 : ℝ)) m
          (B m*(t^(k : ℝ)*t^(6/5 : ℝ))) U) ∧
        (∀ m ≤ k/2, d.A.WeightedBound 1 m (ρ*t) U) ∧
        (∀ m C, 0 ≤ C → d.A.InputBound t m C G
          (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
          d.A.TensorWeightedBound (t^(6/5 : ℝ)) m
            (L m*(1+B₀+C)*t^(1/5 : ℝ))
            (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U)-g.inner)) ∧
        ∀ m C, 0 ≤ C → d.A.InputBound t m C G
          (normalizedTensorDefect g.inner (t^(k : ℝ)) G) →
          d.A.InputBound (t^(6/5 : ℝ)) m
            (A₀+N m*t^(1/5 : ℝ)*(1+C)) (G+U)
            (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U)) := by
  classical
  obtain ⟨a,ρ,ha,hρ,hall⟩ := d.uniform_radius_fixed_order_step hF
  obtain ⟨P,hP,hbaseline⟩ := d.A.shifted_zero_bound_of_near hF
  choose Pg hPg hgb using fun m => d.A.exists_bundle_bound
    d.A.tensorTriv d.A.tensorTriv_domain m g.contMDiff
  refine ⟨a,ρ,P+ρ/4+Pg 0,ha,hρ,add_nonneg (add_nonneg hP (by positivity)) (hPg 0),?_⟩
  intro k hk B₀ hB₀
  obtain ⟨ε,B,L,hε,hε1,hB,hL,hstep⟩ := hall k hk B₀ hB₀
  let N := fun m => Pg m+B (m+2)+L m*(1+B₀)+1+L m
  have hN (m : ℕ) : 0 ≤ N m := by
    dsimp [N]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hPg m) (hB (m+2)))
      (mul_nonneg (hL m) (by linarith))) zero_le_one) (hL m)
  refine ⟨ε,B,L,N,hε,hε1,hB,hL,hN,?_⟩
  intro G hG t ht htε j hkj hjk hinput hnear hmetric
  obtain ⟨U,hU,hUB,hsmall,herror⟩ := hstep G hG t ht htε j hkj hjk hinput hnear hmetric
  refine ⟨U,hU,hUB,hsmall,herror,?_⟩
  intro m C hC hCm
  have hb := hbaseline G hG (ρ/4) hnear t
  have hUB' : d.A.WeightedBound (t^(6/5 : ℝ)) (2+m)
      (B (m+2)*(t^(k : ℝ)*t^(6/5 : ℝ))) U := by
    simpa only [Nat.add_comm] using hUB (m+2)
  exact d.A.exact_scale_input_recurrence hG hU ht (htε.le.trans hε1) hk
    (by positivity) (hPg 0) (hPg m) (hB (m+2)) hC (hL m) hB₀
    hb hCm.1 hUB' (hgb 0) (hgb m) (herror m C hC hCm)
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
local instance preparedFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance preparedFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance preparedDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance preparedDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance preparedSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance preparedSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public def correctionOrder (k : ℕ) : ℕ := k+10
public def correctionInputOrder (k : ℕ) : ℕ := 40*(correctionOrder k+1)
variable {g : SmoothMetric M} {F : M → Space}
public structure PreparedCorrection (d : CorrectionGeometry g F) where
  a : ℝ
  ρ : ℝ
  baseline : ℝ
  budget : ℝ
  a_pos : 0 < a
  ρ_pos : 0 < ρ
  baseline_nonneg : 0 ≤ baseline
  budget_pos : 0 < budget
  baseline_lt : baseline < budget/4
  ε : ℕ → ℝ
  L : ℕ → ℝ
  N : ℕ → ℕ → ℝ
  ε_pos : ∀ k, 0 < ε k
  ε_le_one : ∀ k, ε k ≤ 1
  L_nonneg : ∀ k, 0 ≤ L k
  N_nonneg : ∀ k m, 0 ≤ N k m
  preserve : ∀ k t, 0 < t → t < ε k →
    baseline+N k (correctionInputOrder k)*t^(1/5 : ℝ)*(1+budget) ≤ budget ∧
    L k*(1+2*budget)*t^(1/5 : ℝ) ≤ a/8
  step : ∀ k (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
    ∀ t : ℝ, 0 < t → t < ε k → ∀ j : ℕ,
    correctionOrder k ≤ j → j ≤ correctionOrder k+1 →
    d.A.InputBound t (correctionInputOrder k) budget G
      (normalizedTensorDefect g.inner (t^(correctionOrder k : ℝ)) G) →
    d.A.WeightedBound 1 2 (ρ/4) (G-F) →
    (∀ x, ‖d.A.tensorEncode (normalizedTensorDefect g.inner
      (t^(correctionOrder k : ℝ)) G) x-d.A.tensorEncode g.inner x‖ ≤ a/8) →
    ∃ U : M → Space, ContMDiff planeModel spaceModel ∞ U ∧
      (∀ m ≤ correctionOrder k/2, d.A.WeightedBound 1 m (ρ*t) U) ∧
      d.A.TensorWeightedBound (t^(6/5 : ℝ)) 0
        (L k*(1+2*budget)*t^(1/5 : ℝ))
        (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U)-g.inner) ∧
      ∀ m C, 0 ≤ C → d.A.InputBound t m C G
        (normalizedTensorDefect g.inner (t^(correctionOrder k : ℝ)) G) →
        d.A.InputBound (t^(6/5 : ℝ)) m
          (baseline+N k m*t^(1/5 : ℝ)*(1+C)) (G+U)
          (normalizedTensorDefect g.inner (t^((6/5 : ℝ)*(j : ℝ))) (G+U))
namespace MetricGoodPhaseData
theorem preparedCorrection_large (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) (R : ℝ) :
    ∃ c : PreparedCorrection d.toCorrectionGeometry, R < c.budget/4 := by
  classical
  obtain ⟨a,ρ,A₀,ha,hρ,hA,hall⟩ := d.uniform_radius_input_step hF
  let B₀ : ℝ := 4*(A₀+max R 0+1)
  have hR0 := le_max_right R 0
  have hRR := le_max_left R 0
  have hB₀ : 0 < B₀ := by dsimp [B₀]; linarith
  have hAB : A₀ < B₀/4 := by dsimp [B₀]; linarith
  have hAB' : A₀ < B₀ := by linarith
  have hk (k : ℕ) : 10 ≤ correctionOrder k := by unfold correctionOrder; omega
  choose ε B L N hε hε1 hB hL hN hstep using fun k => hall (correctionOrder k) (hk k) B₀ hB₀.le
  let η := fun k => ExactCorrection.correctionBudgetThreshold A₀ B₀ a
    (N k (correctionInputOrder k)) (L k 0)
  have hbudget (k : ℕ) := ExactCorrection.correctionBudgetThreshold_spec
    (N := N k (correctionInputOrder k)) (L := L k 0) hAB' ha
  have hη (k : ℕ) : 0 < η k := (hbudget k).1
  have hpres (k : ℕ) := (hbudget k).2.2
  refine ⟨⟨a,ρ,A₀,B₀,ha,hρ,hA,hB₀,hAB,
    (fun k => min (ε k) (η k)),(fun k => L k 0),N,
    (fun k => lt_min (hε k) (hη k)),
    (fun k => (min_le_left _ _).trans (hε1 k)),
    (fun k => hL k 0),hN,
    (fun k t ht htε => hpres k t ht (htε.trans_le (min_le_right _ _))),?_⟩,?_⟩
  · intro k G hG t ht htε j hj hj' hin hnear hmetric
    obtain ⟨U,hU,_,hsmall,herror,hnext⟩ := hstep k G hG t ht
      (htε.trans_le (min_le_left _ _)) j hj hj' hin hnear hmetric
    refine ⟨U,hU,hsmall,?_,hnext⟩
    have hi0 := d.A.inputBound_mono_order hin (show 0 ≤ correctionInputOrder k from Nat.zero_le _)
    simpa only [MetricGoodPhaseData.toCorrectionGeometry, show 1+B₀+B₀ = 1+2*B₀ by ring] using herror 0 B₀ hB₀.le hi0
  · change R < B₀/4
    dsimp [B₀]
    linarith
theorem preparedCorrection_nonempty (d : MetricGoodPhaseData g F)
    (hF : ContMDiff planeModel spaceModel ∞ F) : Nonempty (PreparedCorrection d.toCorrectionGeometry) := by
  obtain ⟨c,_⟩ := d.preparedCorrection_large hF 0
  exact ⟨c⟩
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
local instance initialBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance initialBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance initialBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance initialBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance initialBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance initialBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma space_smul_contMDiff {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (a : ℝ) :
    ContMDiff planeModel spaceModel ∞ (a • F) :=
  (a • ContinuousLinearMap.id ℝ Space).contDiff.contMDiff.comp hF
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma weightedBound_const_smul {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {s C : ℝ} {m : ℕ}
    (hb : A.WeightedBound s m C F) (a : ℝ) :
    A.WeightedBound s m (|a| * C) (a • F) := by
  intro i
  rw [localize_smul]
  exact (hb i).const_smul uniqueDiffOn_univ
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn a
lemma shiftedBound_smul_of_abs_le_one {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {s C a : ℝ} {q m : ℕ}
    (_hs : 0 ≤ s) (hC : 0 ≤ C) (ha : |a| ≤ 1)
    (hb : A.ShiftedBound q m s C F) : A.ShiftedBound q m s C (a • F) := by
  intro i j hj x
  have hf := localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF
  change s^(j-q)*‖iteratedFDeriv ℝ j (localize (i : M) (A.weight i) (a • F)) x‖ ≤ C
  rw [localize_smul,iteratedFDeriv_const_smul_apply (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    norm_smul,Real.norm_eq_abs]
  calc
    _ = |a| * (s^(j-q)*‖iteratedFDeriv ℝ j (localize (i : M) (A.weight i) F) x‖) := by ring
    _ ≤ |a| * C := mul_le_mul_of_nonneg_left (hb i j hj x) (abs_nonneg a)
    _ ≤ C := by nlinarith
omit [CompactSpace M] in
lemma shifted_zero_to_weighted {F : M → Space} {P : ℝ} {q : ℕ}
    (hb : A.ShiftedBound q 0 1 P F) : A.WeightedBound 1 q P F := by
  intro i j hj x _
  have hh := hb i j (by omega) x
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hh
theorem contracted_initial_input_scaled
    {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    {g : SmoothMetric M} {δ s σ P Q C D e B : ℝ} {m : ℕ}
    (hδ : δ ≠ 0) (hδ1 : δ^2 ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hsσ : s ≤ σ)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hmap0 : A.ShiftedBound 2 0 σ P F) (hmap : A.ShiftedBound 2 m σ C F)
    (hmetric0 : A.TensorWeightedBound 1 0 Q g.inner)
    (hmetric : A.TensorWeightedBound 1 m D g.inner)
    (herror : A.TensorWeightedBound s m (δ^2*e) (inducedTensor F-g.inner))
    (hMB : P+(s/σ)*C ≤ B) (hHB : Q+s*D+e ≤ B) :
    A.InputBound s m B (Real.sqrt (1-δ^2) • F)
      (normalizedTensorDefect g.inner δ (Real.sqrt (1-δ^2) • F)) := by
  have hsqrt : |Real.sqrt (1-δ^2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hδ1),Real.sqrt_nonneg (1-δ^2),sq_nonneg δ]
  have hbF := A.shiftedBound_smul_of_abs_le_one hF hs
    (add_nonneg hP (mul_nonneg (div_nonneg hs hσ.le) hC)) hsqrt
    (A.shifted_shrink_with_prefix hmap0 hmap hσ hs hsσ hP hC)
  have hbH := A.normalized_initial_error_bound hF g.contMDiff hδ hδ1 he herror
  have hh := A.tensorWeightedBound_add g.contMDiff
    ((A.normalizedTensorDefect_smooth g.contMDiff δ (space_smul_contMDiff hF (Real.sqrt (1-δ^2)))).sub_section g.contMDiff)
    hs (A.tensor_shrink_with_norm hs hs1 hD hmetric0 hmetric) hbH
  have hid : g.inner+(normalizedTensorDefect g.inner δ (Real.sqrt (1-δ^2) • F)-g.inner) =
      normalizedTensorDefect g.inner δ (Real.sqrt (1-δ^2) • F) := by abel
  rw [hid] at hh
  exact ⟨fun i j hj x => (hbF i j hj x).trans hMB,fun i => (hh i).mono_const hHB⟩
theorem contracted_initial_input
    {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    {g : SmoothMetric M} {δ s P Q C D e B : ℝ} {m : ℕ}
    (hδ : δ ≠ 0) (hδ1 : δ^2 ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hmap0 : A.ShiftedBound 2 0 1 P F) (hmap : A.ShiftedBound 2 m 1 C F)
    (hmetric0 : A.TensorWeightedBound 1 0 Q g.inner)
    (hmetric : A.TensorWeightedBound 1 m D g.inner)
    (herror : A.TensorWeightedBound s m (δ^2*e) (inducedTensor F-g.inner))
    (hMB : P+s*C ≤ B) (hHB : Q+s*D+e ≤ B) :
    A.InputBound s m B (Real.sqrt (1-δ^2) • F)
      (normalizedTensorDefect g.inner δ (Real.sqrt (1-δ^2) • F)) := by
  exact A.contracted_initial_input_scaled hF hδ hδ1 hs hs1 zero_lt_one hs1
    hP hC hD he hmap0 hmap hmetric0 hmetric herror
    (by simpa only [div_one] using hMB) hHB
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance variationRepFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance variationRepFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance variationRepDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance variationRepDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance variationRepSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance variationRepSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensorChartRead_smul (i : A.centers) (c : ℝ) (u : ∀ p : M, CovariantTwoTensor p) :
    A.tensorChartRead i (c • u) = c • A.tensorChartRead i u := by
  funext x
  by_cases hx : x ∈ (chart (i : M)).target
  · simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
      indicator_of_mem hx,bundleComponent,Pi.smul_apply,map_smul]
    rw [smul_comm]
  · simp only [tensorChartRead,Function.comp_apply,bundleCutoff,localize,
      indicator_of_notMem hx,map_zero,Pi.smul_apply,smul_zero]
lemma polynomial_first_of_representation {n : A.centers → ℕ} {m : ℕ}
    {P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (i : A.centers) {Q : Fin 3 → Fin m → Expression}
    (hQ : ∀ k l, (Q k l).SmoothCoeffs univ)
    (x : Base)
    (hrep : ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F → ∀ ε : ℝ,
      coordinatePolynomialValue Q ε (A.jetChartMap i F) 0 (planeCoordinateIsometry x) =
        A.tensorChartRead i (A.atlasPolynomialValue P ε F) x)
    {F X : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hX : ContMDiff planeModel spaceModel ∞ X) (ε : ℝ) :
    coordinateRealLinearized Q ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
      A.tensorChartRead i (A.atlasPolynomialVariation P ε F X) x := by
  have hl := coordinatePolynomialValue_hasDerivAt hQ ε 0
    (A.jetChartMap_smooth i hF) (A.jetChartMap_smooth i hX) x
  have hr := A.tensorChartRead_hasDerivAt i x
    (A.atlasPolynomialValue_hasDerivAt hP ε hF hX ((chart (i : M)).symm x))
  have he : (fun s : ℝ => coordinatePolynomialValue Q ε
      (A.jetChartMap i F+s • A.jetChartMap i X) 0 (planeCoordinateIsometry x)) =
      (fun s : ℝ => A.tensorChartRead i (A.atlasPolynomialValue P ε (F+s • X)) x) := by
    funext s
    rw [← A.jetChartMap_affine]
    exact hrep (F+s • X) (hF.add (space_smul_contMDiff hX s)) ε
  rw [he] at hl
  exact hl.unique hr
lemma polynomial_quadratic_of_representation {n : A.centers → ℕ} {m : ℕ}
    {P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (i : A.centers) {Q : Fin 3 → Fin m → Expression}
    (hQ : ∀ k l, (Q k l).SmoothCoeffs univ)
    (x : Base)
    (hrep : ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F → ∀ ε : ℝ,
      coordinatePolynomialValue Q ε (A.jetChartMap i F) 0 (planeCoordinateIsometry x) =
        A.tensorChartRead i (A.atlasPolynomialValue P ε F) x)
    {F X : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hX : ContMDiff planeModel spaceModel ∞ X) (ε : ℝ) :
    coordinateQuadraticPolynomial Q ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
      A.tensorChartRead i (A.atlasPolynomialQuadratic P ε F X) x := by
  have hl := coordinateRealLinearized_hasDerivAt hQ ε 0
    (A.jetChartMap_smooth i hF) (A.jetChartMap_smooth i hX) x
  have hr := A.tensorChartRead_hasDerivAt
    (f := fun s => A.atlasPolynomialVariation P ε (F+s • X) X)
    (f' := (2 : ℝ) • A.atlasPolynomialQuadratic P ε F X) i x
    (A.atlasPolynomialVariation_hasDerivAt hP ε hF hX ((chart (i : M)).symm x))
  have he : (fun s : ℝ => coordinateRealLinearized Q ε
      (A.jetChartMap i F+s • A.jetChartMap i X)
      (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x)) =
      (fun s : ℝ => A.tensorChartRead i (A.atlasPolynomialVariation P ε (F+s • X) X) x) := by
    funext s
    rw [← A.jetChartMap_affine]
    exact A.polynomial_first_of_representation hP i hQ x hrep
      (hF.add (space_smul_contMDiff hX s)) hX ε
  rw [he] at hl
  have hh := hl.unique hr
  have hs := congrFun (A.tensorChartRead_smul i (2 : ℝ)
    (A.atlasPolynomialQuadratic P ε F X)) x
  rw [hs] at hh
  have hc := congrArg (fun t : Tensor => (1/2 : ℝ) • t) hh
  simpa only [Pi.smul_apply,smul_smul,show (1/2 : ℝ)*2 = 1 by norm_num,one_smul] using hc
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance localModelFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance localModelFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance localModelDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance localModelDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance localModelSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance localModelSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_representation_on_support {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) (i : A.centers) :
    ∃ Q : Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ k r, (Q k r).SmoothCoeffs univ) ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ∀ x ∈ (A.chartWeightCompact i : Set Base), ∀ ε : ℝ,
          coordinatePolynomialValue Q ε (A.jetChartMap i F) 0 (planeCoordinateIsometry x) =
            A.tensorChartRead i (A.atlasPolynomialValue P ε F) x := by
  obtain ⟨Q,hQ,hrep⟩ := A.atlas_polynomial_representation P hP i
  refine ⟨Q,hQ,?_⟩
  intro F hF x hx ε
  have hc := isClosed_eq
    ((coordinatePolynomialValue_smooth hQ (A.jetChartMap_smooth i hF) ε).continuous.comp
      planeCoordinateIsometry.continuous)
    (A.tensorChartRead_smooth i (A.atlasPolynomialValue_smooth hP hF ε)).continuous
  have hd : Function.support (A.chartWeight i) ⊆
      {x | coordinatePolynomialValue Q ε (A.jetChartMap i F) 0 (planeCoordinateIsometry x) =
        A.tensorChartRead i (A.atlasPolynomialValue P ε F) x} :=
    fun y hy => hrep F hF y hy ε
  exact closure_minimal hd hc (by rwa [← A.chartWeight_tsupport i] at hx)
theorem atlas_polynomial_local_model {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) (i : A.centers) :
    ∃ Q : Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ k r, (Q k r).SmoothCoeffs univ) ∧
      (∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ∀ x ∈ (A.chartWeightCompact i : Set Base), ∀ ε : ℝ,
          coordinatePolynomialValue Q ε (A.jetChartMap i F) 0 (planeCoordinateIsometry x) =
            A.tensorChartRead i (A.atlasPolynomialValue P ε F) x) ∧
      (∀ (F X : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ContMDiff planeModel spaceModel ∞ X →
        ∀ x ∈ (A.chartWeightCompact i : Set Base), ∀ ε : ℝ,
          coordinateRealLinearized Q ε (A.jetChartMap i F)
              (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
            A.tensorChartRead i (A.atlasPolynomialVariation P ε F X) x) ∧
      (∀ (F X : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ContMDiff planeModel spaceModel ∞ X →
        ∀ x ∈ (A.chartWeightCompact i : Set Base), ∀ ε : ℝ,
          coordinateQuadraticPolynomial Q ε (A.jetChartMap i F)
              (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
            A.tensorChartRead i (A.atlasPolynomialQuadratic P ε F X) x) := by
  obtain ⟨Q,hQ,hvalue⟩ := A.atlas_polynomial_representation_on_support P hP i
  refine ⟨Q,hQ,hvalue,?_,?_⟩
  · intro F X hF hX x hx ε
    exact A.polynomial_first_of_representation hP i hQ x
      (fun G hG ε => hvalue G hG x hx ε) hF hX ε
  · intro F X hF hX x hx ε
    exact A.polynomial_quadratic_of_representation hP i hQ x
      (fun G hG ε => hvalue G hG x hx ε) hF hX ε
public def PolynomialQuadraticRepresentation {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression) : Prop :=
  ∀ (F X : M → Space), ContMDiff planeModel spaceModel ∞ F →
    ContMDiff planeModel spaceModel ∞ X → ∀ i : A.centers,
      ∀ x ∈ (A.chartWeightCompact i : Set Base), ∀ ε : ℝ,
        coordinateQuadraticPolynomial (Q i) ε (A.jetChartMap i F)
            (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
          A.tensorChartRead i (A.atlasPolynomialQuadratic P ε F X) x
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance metricLocalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricLocalFiberAdd : AddCommGroup TensorFiber :=
  metricLocalFiberNormed.toAddCommGroup
local instance metricLocalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricLocalDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricLocalDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricLocalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricLocalSectionAdd (p : M) : AddCommGroup (CovariantTwoTensor p) :=
  (metricLocalSectionNormed p).toAddCommGroup
local instance metricLocalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma tensorChartRead_add (i : A.centers) (u v : ∀ p : M, CovariantTwoTensor p) :
    A.tensorChartRead i (u+v) = A.tensorChartRead i u+A.tensorChartRead i v := by
  have h := A.tensorChartRead_sum i ![u,v]
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using h
lemma metric_read_on_support (i : A.centers) {F : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) {x : Base}
    (hx : x ∈ (A.chartWeightCompact i : Set Base)) :
    RealModes.realMetricTensor (A.jetChartMap i F ∘ planeCoordinateIsometry.symm)
        (planeCoordinateIsometry x) = A.tensorChartRead i (inducedTensor F) x := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hread := A.tensorChartRead_on_weight i (inducedTensor F) hp
  rw [A.metric_component_on_weight i hF hp,fiberToThree_fromThree] at hread
  exact hread.symm
theorem atlas_metric_local_model {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) (i : A.centers) :
    ∃ Q : Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ k r, (Q k r).SmoothCoeffs univ) ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
        ∀ x ∈ (A.chartWeightCompact i : Set Base), ∀ ε : ℝ,
          coordinateMetricMap Q ε (A.jetChartMap i F) (planeCoordinateIsometry x) =
            A.tensorChartRead i (A.atlasPolynomialMetric P ε F) x := by
  obtain ⟨Q,hQ,hvalue⟩ := A.atlas_polynomial_representation_on_support P hP i
  refine ⟨Q,hQ,?_⟩
  intro F hF x hx ε
  simp only [coordinateMetricMap,Pi.add_apply,atlasPolynomialMetric,A.tensorChartRead_add,
    A.metric_read_on_support i hF hx,hvalue F hF x hx ε]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open SmallModes Set Metric
public abbrev TangentPair := RVec 4 × RVec 4
public def normalColumns (p : TangentPair) : Fin 4 → RVec 4 :=
  fun i => realNormalPart p.1 p.2 (Pi.single i 1)
lemma contDiff_gram_pair : ContDiff ℝ ∞ (fun p : TangentPair => NormalFrame.gramDet p.1 p.2) := by
  unfold NormalFrame.gramDet dotProduct
  fun_prop
lemma contDiffAt_normalColumns {p : TangentPair} (hp : NormalFrame.gramDet p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ normalColumns p := by
  apply contDiffAt_pi.mpr
  intro i
  unfold normalColumns realNormalPart
  have hd : ContDiffAt ℝ ∞ (fun p : TangentPair => NormalFrame.gramDet p.1 p.2) p :=
    contDiff_gram_pair.contDiffAt
  have hX : ContDiffAt ℝ ∞ (fun p : TangentPair => p.1) p := contDiff_fst.contDiffAt
  have hY : ContDiffAt ℝ ∞ (fun p : TangentPair => p.2) p := contDiff_snd.contDiffAt
  apply (contDiffAt_const.sub ?_).sub ?_
  · apply ContDiffAt.fun_smul _ hX
    apply ContDiffAt.fun_div _ hd hp
    unfold dotProduct
    fun_prop
  · apply ContDiffAt.fun_smul _ hY
    apply ContDiffAt.fun_div _ hd hp
    unfold dotProduct
    fun_prop
lemma realNormalPart_columns (p : TangentPair) (W : RVec 4) :
    realNormalPart p.1 p.2 W = ∑ i : Fin 4, W i • normalColumns p i := by
  have hlin := realNormalPart_linear p.1 p.2
  have he : W = ∑ i : Fin 4, W i • (Pi.single i 1 : RVec 4) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => arg 3; rw [he]
  change (hlin.mk' _) (∑ i : Fin 4, W i • Pi.single i 1) = _
  simp only [map_sum,map_smul,IsLinearMap.mk'_apply,normalColumns]
lemma norm_realNormalPart_columns (p : TangentPair) (W : RVec 4) :
    ‖realNormalPart p.1 p.2 W‖ ≤ 4 * ‖normalColumns p‖ * ‖W‖ := by
  rw [realNormalPart_columns]
  calc
    _ ≤ ∑ i : Fin 4, ‖W i • normalColumns p i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖normalColumns p‖ * ‖W‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul (norm_le_pi_norm W i) (norm_le_pi_norm (normalColumns p) i)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by simp; ring
lemma norm_realNormalPart_change (p q : TangentPair) (W : RVec 4) :
    ‖realNormalPart p.1 p.2 W - realNormalPart q.1 q.2 W‖ ≤
      4 * ‖normalColumns p - normalColumns q‖ * ‖W‖ := by
  rw [realNormalPart_columns,realNormalPart_columns,← Finset.sum_sub_distrib]
  calc
    _ = ‖∑ i : Fin 4, W i • (normalColumns p i-normalColumns q i)‖ := by simp [smul_sub]
    _ ≤ ∑ i : Fin 4, ‖W i • (normalColumns p i-normalColumns q i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖normalColumns p-normalColumns q‖ * ‖W‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul (norm_le_pi_norm W i)
        (norm_le_pi_norm (normalColumns p-normalColumns q) i)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by simp; ring
theorem compact_normal_projection_bounds (R c : ℝ) (hc : 0 < c) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ (p q : TangentPair),
      ‖p‖ ≤ R → c ≤ NormalFrame.gramDet p.1 p.2 →
      ‖q‖ ≤ R → c ≤ NormalFrame.gramDet q.1 q.2 → ∀ W Z : RVec 4,
      ‖realNormalPart p.1 p.2 W - realNormalPart q.1 q.2 Z‖ ≤
        L * ‖p-q‖ * ‖W‖ + D * ‖W-Z‖ := by
  let K : Set TangentPair := closedBall 0 R ∩ {p | c ≤ NormalFrame.gramDet p.1 p.2}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const contDiff_gram_pair.continuous)
  have hne (p : TangentPair) (hp : p ∈ K) : NormalFrame.gramDet p.1 p.2 ≠ 0 :=
    (hc.trans_le hp.2).ne'
  have hloc : LocallyLipschitzOn K normalColumns := by
    intro p hp
    obtain ⟨L,U,hU,hL⟩ := ((contDiffAt_normalColumns (hne p hp)).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L,U,Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds hU) (fun _ h => h),hL⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have hcont : ContinuousOn normalColumns K := fun p hp =>
    (contDiffAt_normalColumns (hne p hp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨4*(L:ℝ),4*max D 0,by positivity,by positivity,?_⟩
  intro p q hp hpD hq hqD W Z
  have hpK : p ∈ K := ⟨by simpa only [mem_closedBall,dist_zero_right] using hp,hpD⟩
  have hqK : q ∈ K := ⟨by simpa only [mem_closedBall,dist_zero_right] using hq,hqD⟩
  have hcols : ‖normalColumns p-normalColumns q‖ ≤ (L:ℝ)*‖p-q‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul p hpK q hqK
  have hdecomp : realNormalPart p.1 p.2 W-realNormalPart q.1 q.2 Z =
      (realNormalPart p.1 p.2 W-realNormalPart q.1 q.2 W) +
        realNormalPart q.1 q.2 (W-Z) := by
    rw [(realNormalPart_linear q.1 q.2).map_sub]
    abel
  rw [hdecomp]
  calc
    _ ≤ ‖realNormalPart p.1 p.2 W-realNormalPart q.1 q.2 W‖ +
        ‖realNormalPart q.1 q.2 (W-Z)‖ := norm_add_le _ _
    _ ≤ 4*‖normalColumns p-normalColumns q‖*‖W‖ + 4*‖normalColumns q‖*‖W-Z‖ :=
      add_le_add (norm_realNormalPart_change p q W) (norm_realNormalPart_columns q (W-Z))
    _ ≤ (4*(L:ℝ))*‖p-q‖*‖W‖ + (4*max D 0)*‖W-Z‖ := by
      have hcq := (hD q hqK).trans (le_max_left D 0)
      nlinarith [mul_le_mul_of_nonneg_right hcols (show 0 ≤ 4*‖W‖ by positivity),
        mul_le_mul_of_nonneg_right hcq (show 0 ≤ 4*‖W-Z‖ by positivity)]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open SmallModes Set Metric
theorem uniform_gram_neighborhood (R c : ℝ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ p q : TangentPair,
      ‖p‖ ≤ R → c ≤ NormalFrame.gramDet p.1 p.2 → ‖p-q‖ ≤ η →
      ‖q‖ ≤ R+1 ∧ c/2 ≤ NormalFrame.gramDet q.1 q.2 := by
  obtain ⟨L,hL⟩ := contDiff_gram_pair.contDiffOn.exists_lipschitzOnWith
    (show (∞ : ℕ∞ω) ≠ 0 by simp) (convex_closedBall (0 : TangentPair) (R+1))
    (isCompact_closedBall _ _)
  let η : ℝ := min 1 (c/(2*((L:ℝ)+1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hc (by positivity))
  refine ⟨η,hη,min_le_left _ _,fun p q hp hpD hpq => ?_⟩
  have hq : ‖q‖ ≤ R+1 := by
    calc ‖q‖ ≤ ‖p‖+‖q-p‖ := norm_le_insert' q p
         _ = ‖p‖+‖p-q‖ := by rw [norm_sub_rev q p]
         _ ≤ R+1 := add_le_add hp (hpq.trans (min_le_left _ _))
  have hpK : p ∈ closedBall 0 (R+1) := by
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hqK : q ∈ closedBall 0 (R+1) := by simpa only [mem_closedBall,dist_zero_right] using hq
  have hl : |NormalFrame.gramDet p.1 p.2-NormalFrame.gramDet q.1 q.2| ≤ (L:ℝ)*‖p-q‖ := by
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs] using hL.dist_le_mul p hpK q hqK
  have hηc : (L:ℝ)*η ≤ c/2 := by
    have hmin : η ≤ c/(2*((L:ℝ)+1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp hmin
    nlinarith [hη.le]
  refine ⟨hq,?_⟩
  have hdiff := (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hpq L.coe_nonneg))
  linarith
theorem uniform_normal_projection_stability (R c : ℝ) (hc : 0 < c) :
    ∃ η L D : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 ≤ D ∧
      ∀ p q : TangentPair, ‖p‖ ≤ R → c ≤ NormalFrame.gramDet p.1 p.2 →
        ‖p-q‖ ≤ η → ∀ W Z : RVec 4,
        ‖realNormalPart p.1 p.2 W-realNormalPart q.1 q.2 Z‖ ≤
          L*‖p-q‖*‖W‖+D*‖W-Z‖ := by
  obtain ⟨η,hη,hη1,hηb⟩ := uniform_gram_neighborhood R c hc
  obtain ⟨L,D,hL,hD,hb⟩ := compact_normal_projection_bounds (R+1) (c/2) (half_pos hc)
  refine ⟨η,L,D,hη,hη1,hL,hD,fun p q hp hpD hpq W Z => ?_⟩
  obtain ⟨hq,hqD⟩ := hηb p q hp hpD hpq
  exact hb p q (by linarith) (by linarith) hq hqD W Z
theorem normal_projection_z4_stability (R c : ℝ) (hc : 0 < c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (z : ℝ), 0 < z → z ≤ 1 → z^4 ≤ η →
      ∀ (p q : TangentPair) (W Z : RVec 4), ‖p‖ ≤ R →
        c ≤ NormalFrame.gramDet p.1 p.2 → ‖p-q‖ ≤ z^4 →
        ‖W‖ ≤ A/z^2 → ‖W-Z‖ ≤ z^4 →
        ‖realNormalPart p.1 p.2 W-realNormalPart q.1 q.2 Z‖ ≤ C*z^2 := by
  obtain ⟨η,L,D,hη,_,hL,hD,hb⟩ := uniform_normal_projection_stability R c hc
  refine ⟨η,L*A+D,hη,by positivity,fun z hz hz1 hzη p q W Z hp hpD hpq hW hWZ => ?_⟩
  have hh := hb p q hp hpD (hpq.trans hzη) W Z
  have hz42 : z^4 ≤ z^2 := pow_le_pow_of_le_one hz.le hz1 (by norm_num : 2 ≤ 4)
  calc
    _ ≤ L*‖p-q‖*‖W‖+D*‖W-Z‖ := hh
    _ ≤ L*z^4*(A/z^2)+D*z^4 := by gcongr
    _ ≤ L*z^4*(A/z^2)+D*z^2 := by gcongr
    _ = (L*A+D)*z^2 := by field_simp [hz.ne']
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry Set
public def firstJetPair (F : RField 4) (p : Base) : TangentPair :=
  (coordDeriv dx F p,coordDeriv dy F p)
public def secondJetTriple (F : RField 4) (p : Base) : Fin 3 → RVec 4 :=
  ![coordDeriv dx (coordDeriv dx F) p,
    coordDeriv dx (coordDeriv dy F) p,
    coordDeriv dy (coordDeriv dy F) p]
lemma realSecondTensor_eq_projection (F : RField 4) (p : Base) (i : Fin 3) :
    realSecondTensor F p i =
      realNormalPart (firstJetPair F p).1 (firstJetPair F p).2 (secondJetTriple F p i) := by
  fin_cases i <;> rfl
theorem secondTensor_z4_stability (R c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (z : ℝ), 0 < z → z ≤ 1 → z^4 ≤ η →
      ∀ (F G : RField 4) (p : Base), ‖firstJetPair F p‖ ≤ R →
      c ≤ NormalFrame.gramDet (firstJetPair F p).1 (firstJetPair F p).2 →
      ‖firstJetPair F p-firstJetPair G p‖ ≤ z^4 →
      ‖secondJetTriple F p‖ ≤ A/z^2 →
      ‖secondJetTriple F p-secondJetTriple G p‖ ≤ z^4 →
      ‖realSecondTensor F p-realSecondTensor G p‖ ≤ C*z^2 := by
  obtain ⟨η,C,hη,hC,hb⟩ := normal_projection_z4_stability R c hc A hA
  refine ⟨η,C,hη,hC,fun z hz hz1 hzη F G p hp hpD hpq hH hHG => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,realSecondTensor_eq_projection]
  exact hb z hz hz1 hzη _ _ _ _ hp hpD hpq
    ((norm_le_pi_norm _ i).trans hH) ((norm_le_pi_norm _ i).trans hHG)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped Topology BigOperators Matrix
namespace ClosedSurfaceR4.RealModes
open SmallModes
lemma norm_le_one_add_dot_self (X : RVec 4) : ‖X‖ ≤ 1+X ⬝ᵥ X := by
  have hsum : 0 ≤ X ⬝ᵥ X := Finset.sum_nonneg (fun j _ => mul_self_nonneg (X j))
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1+X ⬝ᵥ X)).mpr
  intro i
  have hi : X i*X i ≤ X ⬝ᵥ X :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (X j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|X i|-1/2),sq_abs (X i)]
lemma firstJetPair_norm_le_metric (F : RField 4) (p : Base) :
    ‖firstJetPair F p‖ ≤ 1+‖realMetricTensor F p‖ := by
  apply (max_le_iff).mpr
  constructor
  · have h := (le_abs_self (realMetricTensor F p 0)).trans
      (norm_le_pi_norm (realMetricTensor F p) (0 : Fin 3))
    exact (norm_le_one_add_dot_self _).trans (by
      change 1+realMetricTensor F p 0 ≤ _
      linarith)
  · have h := (le_abs_self (realMetricTensor F p 2)).trans
      (norm_le_pi_norm (realMetricTensor F p) (2 : Fin 3))
    exact (norm_le_one_add_dot_self _).trans (by
      change 1+realMetricTensor F p 2 ≤ _
      linarith)
lemma gramDet_firstJetPair (F : RField 4) (p : Base) :
    NormalFrame.gramDet (firstJetPair F p).1 (firstJetPair F p).2 =
      realMetricTensor F p 0*realMetricTensor F p 2-(realMetricTensor F p 1)^2 := rfl
theorem compact_metric_firstJet_margin {T : Set PhaseMean.Tensor} (hT : IsCompact T)
    (hpos : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2) :
    ∃ ε R c : ℝ, 0 < ε ∧ 0 < R ∧ 0 < c ∧
      ∀ (F : RField 4) (p : Base) (H : PhaseMean.Tensor), H ∈ T →
      ‖realMetricTensor F p-H‖ < ε →
      ‖firstJetPair F p‖ ≤ R ∧ c ≤ NormalFrame.gramDet
        (firstJetPair F p).1 (firstJetPair F p).2 := by
  let det : PhaseMean.Tensor → ℝ := fun H => H 0*H 2-(H 1)^2
  have hd : Continuous det := by unfold det; fun_prop
  by_cases hne : T.Nonempty
  · obtain ⟨H₀,hH₀,hmin⟩ := hT.exists_isMinOn hne hd.continuousOn
    let c := det H₀/2
    have hc : 0 < c := half_pos (hpos H₀ hH₀)
    have hs : T ⊆ {H | c < det H} := by
      intro H hH
      exact (half_lt_self (hpos H₀ hH₀)).trans_le (hmin hH)
    obtain ⟨ε,hε,hthick⟩ := hT.exists_thickening_subset_open
      (isOpen_lt continuous_const hd) hs
    obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn continuousOn_id
    let R := |B|+2
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨min ε 1,R,c,lt_min hε zero_lt_one,hR,hc,?_⟩
    intro F p H hH hclose
    have hclose1 : ‖realMetricTensor F p-H‖ ≤ 1 :=
      (hclose.trans_le (min_le_right _ _)).le
    have hmetric : ‖realMetricTensor F p‖ ≤ |B|+1 := by
      calc
        ‖realMetricTensor F p‖ = ‖(realMetricTensor F p-H)+H‖ := by congr 1; abel
        _ ≤ ‖realMetricTensor F p-H‖+‖H‖ := norm_add_le _ _
        _ ≤ 1+B := add_le_add hclose1 (hB H hH)
        _ ≤ |B|+1 := by linarith [le_abs_self B]
    refine ⟨(firstJetPair_norm_le_metric F p).trans (by dsimp [R]; linarith),?_⟩
    rw [gramDet_firstJetPair]
    exact (hthick (Metric.mem_thickening_iff.mpr
      ⟨H,hH,by simpa only [dist_eq_norm] using hclose.trans_le (min_le_left _ _)⟩)).le
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,?_⟩
    intro F p H hH _
    exact False.elim (hne ⟨H,hH⟩)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry JetPolynomial JetPolynomial.Perturbation
local instance metricJetsFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricJetsFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricJetsDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricJetsDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricJetsSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricJetsSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma modeSupport_subset_coordinateDomain (i : A.centers) :
    (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coordinateDomain (i : M) := by
  rintro x ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hs : p ∈ (coordinateChart (i : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support i hp
  rw [← coordinateChart_target]
  exact (coordinateChart (i : M)).map_source hs
lemma metricPlaneRead_on_support {V : M → Space}
    (hV : ContMDiff planeModel spaceModel ∞ V) (i : A.centers) {x : SmallModes.Base}
    (hx : x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i V) x =
      A.tensorPlaneRead i (inducedTensor V) x := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [← A.jetChartMap_plane]
  simpa only [tensorPlaneRead,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using
    A.metric_read_on_support i hV hy
theorem metric_firstJet_margin (g : SmoothMetric M) :
    ∃ ε R c : ℝ, 0 < ε ∧ 0 < R ∧ 0 < c ∧
      ∀ V : M → Space, ContMDiff planeModel spaceModel ∞ V →
      ∀ b : ℝ, 0 ≤ b → b < ε →
      A.TensorWeightedBound 1 0 b (inducedTensor V-g.inner) →
      ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      ‖firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i V) x‖ ≤ R ∧
        c ≤ NormalFrame.gramDet
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i V) x).1
          (firstJetPair (spaceCoordinates ∘ A.vectorPlaneRead i V) x).2 := by
  let T : Set PhaseMean.Tensor := ⋃ i : A.centers,
    A.tensorPlaneRead i g.inner '' (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)
  have hT : IsCompact T := isCompact_iUnion (fun i =>
    (modeSupport (A.chartWeightCompact i)).isCompact.image (A.tensorPlaneRead_smooth i g.contMDiff).continuous)
  have hpos : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2 := by
    intro H hH
    obtain ⟨i,hi⟩ := mem_iUnion.mp hH
    obtain ⟨x,hx,rfl⟩ := hi
    rw [A.tensorPlaneRead_metric g i hx]
    exact (coordinateMetric_positive g (i : M) (A.modeSupport_subset_coordinateDomain i hx)).2
  obtain ⟨ε,R,c,hε,hR,hc,hmargin⟩ := compact_metric_firstJet_margin hT hpos
  choose D hD hread using fun i : A.centers => A.tensorPlaneRead_bound i 0
  have heps (i : A.centers) : 0 < ε/(1+D i) := div_pos hε (by linarith [hD i])
  obtain ⟨ρ,hρ,_,hρall⟩ := finite_positive_threshold (fun i => ε/(1+D i)) heps
  refine ⟨ρ,R,c,hρ,hR,hc,?_⟩
  intro V hV b hb hbρ hclose i x hx
  apply hmargin (spaceCoordinates ∘ A.vectorPlaneRead i V) x (A.tensorPlaneRead i g.inner x)
    (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩)
  have hlocal := hread i (inducedTensor V-g.inner) 1 b zero_lt_one le_rfl hb
    ((A.inducedTensor_smooth hV).sub_section g.contMDiff) hclose
  have hh := hlocal.norm_le (mem_univ x)
  rw [A.tensorPlaneRead_sub] at hh
  rw [A.metricPlaneRead_on_support hV i hx]
  have hb' := (lt_div_iff₀ (by linarith [hD i] : 0 < 1+D i)).mp
    (hbρ.trans_le (hρall i))
  exact hh.trans_lt (by nlinarith)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.JetPolynomial
open RealModes
lemma metric_coordinate_pullback {F : Base → Space} {T : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hT : ContDiff ℝ ∞ T) (x : Base) :
    realMetricTensor ((F ∘ T) ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) =
      tensorCoordinatePullbackValue T x
        (realMetricTensor (F ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry (T x))) := by
  let τ : SmallModes.Base → SmallModes.Base :=
    planeCoordinateIsometry ∘ T ∘ planeCoordinateIsometry.symm
  have hτ : ContDiff ℝ ∞ τ := planeCoordinateIsometry.contDiff.comp
    (hT.comp planeCoordinateIsometry.symm.contDiff)
  have he : (F ∘ planeCoordinateIsometry.symm) ∘ τ =
      (F ∘ T) ∘ planeCoordinateIsometry.symm := by
    funext p
    simp [τ]
  rw [← he,realMetricTensor_comp
    ((hF.comp planeCoordinateIsometry.symm.contDiff).differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  have hd : fderiv ℝ τ (planeCoordinateIsometry x) = tensorCoordinateDerivative T x := by
    dsimp [τ]
    rw [fderiv_comp _ (planeCoordinateIsometry.differentiableAt)
      ((hT.comp planeCoordinateIsometry.symm.contDiff).differentiable (by simp) _),
      fderiv_comp _ (hT.differentiable (by simp) _) planeCoordinateIsometry.symm.differentiableAt]
    simp only [LinearIsometryEquiv.fderiv,LinearIsometryEquiv.symm_apply_apply]
    rfl
  simp only [PhaseMean.pullbackField,hd,τ,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply,tensorCoordinatePullbackValue]
lemma metric_coordinate_pullback_germ {F H : Base → Space} {T : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hT : ContDiff ℝ ∞ T) {x : Base}
    (hrel : H =ᶠ[𝓝 x] F ∘ T) :
    realMetricTensor (H ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) =
      tensorCoordinatePullbackValue T x
        (realMetricTensor (F ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry (T x))) := by
  have hh : H ∘ planeCoordinateIsometry.symm =ᶠ[𝓝 (planeCoordinateIsometry x)]
      (F ∘ T) ∘ planeCoordinateIsometry.symm :=
    hrel.comp_tendsto (by simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (planeCoordinateIsometry.symm.continuous.tendsto (planeCoordinateIsometry x)))
  rw [← metric_coordinate_pullback hF hT]
  ext i
  simp only [realMetricTensor_apply,realMetric,SmallModes.coordDeriv,hh.fderiv_eq]
namespace Perturbation
lemma coordinateMetricMap_coordinatePullback {n : ℕ} (P : Fin 3 → Fin n → Expression)
    {T S : Base → Base} (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, T ∘ S =ᶠ[𝓝 (T x)] id)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hrel : ∀ x ∈ U, H x = G (T x)) (z : ℝ) {x : Base} (hx : x ∈ U) :
    coordinateMetricMap (tensorPolynomialCoordinatePullback P T S) z H (planeCoordinateIsometry x) =
      tensorCoordinatePullbackValue T x (coordinateMetricMap P z G (planeCoordinateIsometry (T x))) := by
  have hh : H =ᶠ[𝓝 x] G ∘ T := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hrel y hy
  simp only [coordinateMetricMap,Pi.add_apply,map_add]
  rw [metric_coordinate_pullback_germ hG hT hh,
    tensorPolynomialCoordinatePullback_eval P hT hS hU hST hTS hG hH hrel z 0 hx]
lemma coordinate_remainder_pullback {n : ℕ} (P : Fin 3 → Fin n → Expression)
    {T S : Base → Base} (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    {U : Set Base} (hU : IsOpen U)
    (hST : ∀ x ∈ U, S (T x) = x)
    (hTS : ∀ x ∈ U, T ∘ S =ᶠ[𝓝 (T x)] id)
    {G H V W : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hV : ContDiff ℝ ∞ V)
    (hbase : ∀ x ∈ U, H x = G (T x)) (hvalue : ∀ x ∈ U, W x = V (T x))
    (B : Base → PhaseMean.Tensor) (z : ℝ) {x : Base} (hx : x ∈ U) :
    realMetricTensor (W ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry x) -
        coordinateMetricMap (tensorPolynomialCoordinatePullback P T S) z H (planeCoordinateIsometry x) -
        tensorCoordinatePullbackValue T x (B (T x)) =
      tensorCoordinatePullbackValue T x
        (realMetricTensor (V ∘ planeCoordinateIsometry.symm) (planeCoordinateIsometry (T x)) -
          coordinateMetricMap P z G (planeCoordinateIsometry (T x)) - B (T x)) := by
  have hv : W =ᶠ[𝓝 x] V ∘ T := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hvalue y hy
  rw [metric_coordinate_pullback_germ hV hT hv,
    coordinateMetricMap_coordinatePullback P hT hS hU hST hTS hG hH hbase z hx,map_sub,map_sub]
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators Topology
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
public def tensorCoordinateMatrixUnit (k l : Fin 3) : PhaseMean.Tensor →L[ℝ] PhaseMean.Tensor :=
  (ContinuousLinearMap.proj l).smulRight (Pi.single k 1)
lemma tensorCoordinatePullbackValue_sum (T : Base → Base) (x : Base) :
    tensorCoordinatePullbackValue T x =
      ∑ k : Fin 3, ∑ l : Fin 3,
        tensorCoordinateJacobian T k l x • tensorCoordinateMatrixUnit k l := by
  ext A k
  simp only [sum_apply,smul_apply,
    Finset.sum_apply,Pi.smul_apply,tensorCoordinateMatrixUnit,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    Pi.single_apply]
  simp only [mul_ite,mul_one,mul_zero]
  have hi (j : Fin 3) :
      (∑ l : Fin 3, if k = j then tensorCoordinateJacobian T j l x * A l else 0) =
        if k = j then ∑ l : Fin 3, tensorCoordinateJacobian T j l x * A l else 0 := by
    split_ifs <;> simp_all
  simp_rw [hi]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact (tensorCoordinateJacobian_sum T x A k).symm
lemma tensorCoordinatePullbackValue_smooth {T : Base → Base} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (tensorCoordinatePullbackValue T) := by
  have he : tensorCoordinatePullbackValue T = fun x =>
      ∑ k : Fin 3, ∑ l : Fin 3,
        tensorCoordinateJacobian T k l x • tensorCoordinateMatrixUnit k l :=
    funext (tensorCoordinatePullbackValue_sum T)
  rw [he]
  apply ContDiff.sum
  intro k _
  apply ContDiff.sum
  intro l _
  exact (tensorCoordinateJacobian_smooth hT k l).smul contDiff_const
theorem fixed_tensor_coordinate_bound {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    {V W : Set Base} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hW : IsOpen W) (hVW : MapsTo T V W) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Base → PhaseMean.Tensor) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiffOn ℝ ∞ f W →
      WeightedBound W s m C f →
      WeightedBound V s m (D*C) (fun x => tensorCoordinatePullbackValue T x (f (T x))) := by
  obtain ⟨B,hB,hTb⟩ := compact_local_weighted_bound hV isOpen_univ hVc
    subset_closure (subset_univ _) hT.contDiffOn m
  obtain ⟨J,hJ,hJb⟩ := compact_local_weighted_bound hV isOpen_univ hVc
    subset_closure (subset_univ _) (tensorCoordinatePullbackValue_smooth hT).contDiffOn m
  refine ⟨2^m*J*((m.factorial : ℝ)*B^m),by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hc := hb.comp_coordinates hV.uniqueDiffOn hW.uniqueDiffOn hs hs1 hB hC
    hT.contDiffOn hf hVW (fun j _ hj x hx => by
      simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl j hj x hx)
  have hh := (hJb s hs.le hs1).clm_apply hV.uniqueDiffOn hs.le (zero_le_one.trans hJ)
    (by positivity) (tensorCoordinatePullbackValue_smooth hT).contDiffOn
    (hf.comp hT.contDiffOn hVW) hc
  convert hh using 1 <;> first | rfl | ring
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SurfaceJetCoordinates JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def phaseMetricRead (i : A.centers) (T : JetPolynomial.Base → JetPolynomial.Base)
    (g : SmoothMetric M) (x : SmallModes.Base) : PhaseMean.Tensor :=
  tensorCoordinatePullbackValue T (baseEquiv.symm x)
    (A.tensorChartRead i g.inner (T (baseEquiv.symm x)))
lemma phaseMetricRead_smooth (i : A.centers) {T : JetPolynomial.Base → JetPolynomial.Base}
    (hT : ContDiff ℝ ∞ T) (g : SmoothMetric M) : ContDiff ℝ ∞ (A.phaseMetricRead i T g) :=
  ((tensorCoordinatePullbackValue_smooth hT).clm_apply
    ((A.tensorChartRead_smooth i g.contMDiff).comp hT)).comp baseEquiv.symm.contDiff
lemma phaseMetricRead_isometry (i : A.centers) {T : JetPolynomial.Base → JetPolynomial.Base}
    (hT : ContDiff ℝ ∞ T) {g : SmoothMetric M} {F : M → Space}
    (hF : IsSmoothIsometricImmersion M g F) {p : JetPolynomial.Base}
    (hp : A.chartWeight i (T p) ≠ 0) :
    realMetricTensor (A.phaseRealChartMap i T F) (baseEquiv p) =
      A.phaseMetricRead i T g (baseEquiv p) := by
  have hm : g.inner = inducedTensor F := by
    funext q
    ext v w
    exact (hF.2 q v w).symm
  change realMetricTensor ((A.jetChartMap i F ∘ T) ∘ planeCoordinateIsometry.symm)
    (planeCoordinateIsometry p) = _
  rw [metric_coordinate_pullback (A.jetChartMap_smooth i hF.1) hT p,
    A.metric_read_on_weight i hF.1 hp,← hm]
  simp only [phaseMetricRead,baseEquiv.symm_apply_apply]
lemma phaseMetricRead_isometry_germ (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : SmallModes.Base} (hp : A.chartWeight i (T (baseEquiv.symm p)) ≠ 0) :
    realMetricTensor (A.phaseRealChartMap i T F) =ᶠ[𝓝 p] A.phaseMetricRead i T g := by
  have hc : Continuous (fun x : SmallModes.Base => A.chartWeight i (T (baseEquiv.symm x))) :=
    (A.chartWeight_smooth i).continuous.comp (hT.continuous.comp baseEquiv.symm.continuous)
  filter_upwards [((isOpen_ne : IsOpen {r : ℝ | r ≠ 0}).preimage hc).mem_nhds hp] with x hx
  have hh := A.phaseMetricRead_isometry i hT hF (p := baseEquiv.symm x) hx
  rw [baseEquiv.apply_symm_apply] at hh
  exact hh
lemma phaseGauss_isometry (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : SmallModes.Base} (hp : A.chartWeight i (T (baseEquiv.symm p)) ≠ 0) :
    coordinateGauss (realMetric (A.phaseRealChartMap i T F) SmallModes.dx SmallModes.dx)
      (realMetric (A.phaseRealChartMap i T F) SmallModes.dx SmallModes.dy)
      (realMetric (A.phaseRealChartMap i T F) SmallModes.dy SmallModes.dy) p =
    coordinateGauss (fun x => A.phaseMetricRead i T g x 0)
      (fun x => A.phaseMetricRead i T g x 1) (fun x => A.phaseMetricRead i T g x 2) p := by
  have hg := A.phaseMetricRead_isometry_germ i hT hF hp
  apply coordinateGauss_germ
  · exact hg.mono (fun x hx => congrFun hx 0)
  · exact hg.mono (fun x hx => congrFun hx 1)
  · exact hg.mono (fun x hx => congrFun hx 2)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped Matrix
namespace ClosedSurfaceR4.PhaseMean
open SmallModes
lemma evaluate_pullback (L : Base →L[ℝ] Base) (H : Tensor) (v w : Base) :
    evaluate (pullback L H) v w = evaluate H (L v) (L w) := by
  have hL (u : Base) : L u = u.1 • L dx + u.2 • L dy := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [dx,dy]
  change evaluate H (L dx) (L dx) * v.1 * w.1 +
    evaluate H (L dx) (L dy) * (v.1*w.2+v.2*w.1) +
    evaluate H (L dy) (L dy) * v.2 * w.2 = evaluate H (L v) (L w)
  rw [hL v,hL w]
  simp only [evaluate,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
lemma positive_pullback (L : Base →L[ℝ] Base) (hL : Function.Injective L) {H : Tensor}
    (hH : 0 < H 0 ∧ 0 < H 0*H 2-(H 1)^2) :
    0 < pullback L H 0 ∧ 0 < pullback L H 0*pullback L H 2-(pullback L H 1)^2 := by
  apply (tensor_positive_iff _).mp
  intro v hv
  rw [evaluate_pullback]
  apply (tensor_positive_iff H).mpr hH
  intro hz
  exact hv (hL (by simpa using hz))
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SurfaceJetCoordinates JetPolynomial
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseMetricRead_positive (i : A.centers) (g : SmoothMetric M)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {p : JetPolynomial.Base} (hp : p ∈ e.target) (hactive : A.chartWeight i (e.symm p) ≠ 0) :
    0 < A.phaseMetricRead i e.symm g (baseEquiv p) 0 ∧
      0 < A.phaseMetricRead i e.symm g (baseEquiv p) 0 *
        A.phaseMetricRead i e.symm g (baseEquiv p) 2 -
          (A.phaseMetricRead i e.symm g (baseEquiv p) 1)^2 := by
  have hpt : e.symm p ∈ (A.chartWeightCompact i : Set JetPolynomial.Base) := by
    rw [← A.chartWeight_tsupport i]
    exact subset_tsupport (A.chartWeight i) hactive
  have hmode : planeCoordinateIsometry (e.symm p) ∈
      (JetPolynomial.Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
    ⟨e.symm p,hpt,rfl⟩
  have hm := A.tensorPlaneRead_metric g i hmode
  have hpositive := coordinateMetric_positive g (i : M) (A.modeSupport_subset_coordinateDomain i hmode)
  have hold : 0 < A.tensorChartRead i g.inner (e.symm p) 0 ∧
      0 < A.tensorChartRead i g.inner (e.symm p) 0 * A.tensorChartRead i g.inner (e.symm p) 2 -
        (A.tensorChartRead i g.inner (e.symm p) 1)^2 := by
    rw [← hm] at hpositive
    simpa only [tensorPlaneRead,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hpositive
  have hinv : e ∘ e.symm =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact e.right_inv hq
  have hcomp : (fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p) =
      ContinuousLinearMap.id ℝ JetPolynomial.Base := by
    rw [← fderiv_comp p (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
      hinv.fderiv_eq,fderiv_id]
  have hdi : Function.Injective (fderiv ℝ e.symm p) := by
    intro u v huv
    have hh := congrArg (fderiv ℝ e (e.symm p)) huv
    change ((fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p)) u =
      ((fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p)) v at hh
    simpa only [hcomp,ContinuousLinearMap.id_apply] using hh
  have hL : Function.Injective (tensorCoordinateDerivative e.symm p) :=
    planeCoordinateIsometry.injective.comp (hdi.comp planeCoordinateIsometry.symm.injective)
  have hh := PhaseMean.positive_pullback (tensorCoordinateDerivative e.symm p) hL hold
  simpa only [phaseMetricRead,baseEquiv.symm_apply_apply,tensorCoordinatePullbackValue] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SurfaceJetCoordinates NormalFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseMetricRead_isometry_det (i : A.centers)
    {T : JetPolynomial.Base → JetPolynomial.Base} (hT : ContDiff ℝ ∞ T)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : SmallModes.Base} (hp : A.chartWeight i (T (baseEquiv.symm p)) ≠ 0) :
    gramDet (SmallModes.coordDeriv SmallModes.dx (A.phaseRealChartMap i T F) p)
      (SmallModes.coordDeriv SmallModes.dy (A.phaseRealChartMap i T F) p) =
    A.phaseMetricRead i T g p 0 * A.phaseMetricRead i T g p 2 -
      (A.phaseMetricRead i T g p 1)^2 := by
  have hm := A.phaseMetricRead_isometry i hT hF (p := baseEquiv.symm p) hp
  rw [baseEquiv.apply_symm_apply] at hm
  have hh := congrArg (fun H : PhaseMean.Tensor => H 0*H 2-(H 1)^2) hm
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame
lemma coordinateGauss_eq_curvature_mul (F : RField 4) (p : Base)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p =
      coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p *
        gramDet (coordDeriv dx F p) (coordDeriv dy F p) := by
  change _ = (_ / gramDet (coordDeriv dx F p) (coordDeriv dy F p)) * _
  exact (div_mul_cancel₀ _ hD).symm
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.RealModes
open SmallModes NormalFrame
lemma realSecondForm_field_smoothAt {F : RField 4} {v w : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    {p : Base} (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => realSecondForm F (v q) (w q) q) p := by
  have hDF := hF.fderiv_right (m := ∞) (by simp)
  have hDDF := hDF.fderiv_right (m := ∞) (by simp)
  have heq : (fun q => realSecondForm F (v q) (w q) q) =
      fun q => realNormalPart (coordDeriv dx F q) (coordDeriv dy F q)
        (fderiv ℝ (fderiv ℝ F) q (v q) (w q)) := by
    funext q
    unfold realSecondForm
    rw [real_second_coordDeriv ((hDF.differentiable (by simp)) q)]
  rw [heq]
  exact contDiffAt_realNormalPart (contDiff_real_coordDeriv hF dx).contDiffAt
    (contDiff_real_coordDeriv hF dy).contDiffAt
    ((hDDF.clm_apply hv).clm_apply hw).contDiffAt hD
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes SmallModes NormalFrame SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phase_gram_ne_zero (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {p : SmallModes.Base} (hp : baseEquiv.symm p ∈ e.target)
    (ha : A.chartWeight i (e.symm (baseEquiv.symm p)) ≠ 0) :
    gramDet (coordDeriv dx (A.phaseRealChartMap i e.symm F) p)
      (coordDeriv dy (A.phaseRealChartMap i e.symm F) p) ≠ 0 := by
  rw [A.phaseMetricRead_isometry_det i hi hF ha]
  have hh := (A.phaseMetricRead_positive i g e he hi hp ha).2.ne'
  simpa only [baseEquiv.apply_symm_apply] using hh
lemma phase_curve_cutoff (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm)
    {K : Set SmallModes.Base} (hK : IsCompact K)
    (hKt : ∀ p ∈ K, baseEquiv.symm p ∈ e.target)
    (hKa : ∀ p ∈ K, A.chartWeight i (e.symm (baseEquiv.symm p)) ≠ 0) :
    ∃ β : SmallModes.Base → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      (∀ p ∈ K, β p = 1) ∧ ∀ p ∈ tsupport β,
        baseEquiv.symm p ∈ e.target ∧ A.chartWeight i (e.symm (baseEquiv.symm p)) ≠ 0 := by
  let U : Set SmallModes.Base := baseEquiv.symm ⁻¹' e.target ∩
    {p | A.chartWeight i (e.symm (baseEquiv.symm p)) ≠ 0}
  have hU : IsOpen U := (e.open_target.preimage baseEquiv.symm.continuous).inter
    (isOpen_ne.preimage ((A.chartWeight_smooth i).continuous.comp
      (hi.continuous.comp baseEquiv.symm.continuous)))
  obtain ⟨β,hβ,hβc,_,hβs,hβone⟩ := CollarVelocity.compact_cutoff hK hU
    (fun p hp => ⟨hKt p hp,hKa p hp⟩)
  exact ⟨β,hβ,hβc,hβone,fun p hp => hβs hp⟩
public def phaseCurveSecondField (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (β : SmallModes.Base → ℝ) (F : M → Space) (v w : SmallModes.Base → SmallModes.Base) : M → Space :=
  restore (i : M) (A.outer i) (fun x => spaceCoordinates.symm
    (β (baseEquiv (e x)) • realSecondForm (A.phaseRealChartMap i e.symm F)
      (v (baseEquiv (e x))) (w (baseEquiv (e x))) (baseEquiv (e x))))
lemma phaseCurveSecondField_smooth (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {β : SmallModes.Base → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hs : ∀ p ∈ tsupport β, baseEquiv.symm p ∈ e.target ∧
      A.chartWeight i (e.symm (baseEquiv.symm p)) ≠ 0)
    {v w : SmallModes.Base → SmallModes.Base} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContMDiff planeModel spaceModel ∞ (A.phaseCurveSecondField i e β F v w) := by
  have hB : ContDiff ℝ ∞ (fun p => β p •
      realSecondForm (A.phaseRealChartMap i e.symm F) (v p) (w p) p) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport β
    · exact hβ.contDiffAt.smul (realSecondForm_field_smoothAt
        (A.phaseRealChartMap_smooth i hi hF.1) hv hw (A.phase_gram_ne_zero i e he hi hF
          (hs p hp).1 (hs p hp).2))
    · apply (contDiffAt_const (c := (0 : Vec))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
      simp only [Pi.zero_apply] at hq
      simp only [hq,zero_smul]
  exact restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    (spaceCoordinates.symm.contDiff.comp (hB.comp (baseEquiv.contDiff.comp he)))
omit [CompactSpace M] in
lemma phaseCurveSecondField_eq (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (β : SmallModes.Base → ℝ) (F : M → Space) (v w : SmallModes.Base → SmallModes.Base)
    {p : M} (hp : p ∈ (chart (i : M)).source) (ho : A.outer i p = 1)
    (hβ : β (baseEquiv (e (chart (i : M) p))) = 1) :
    spaceCoordinates (A.phaseCurveSecondField i e β F v w p) =
      realSecondForm (A.phaseRealChartMap i e.symm F)
        (v (baseEquiv (e (chart (i : M) p)))) (w (baseEquiv (e (chart (i : M) p))))
        (baseEquiv (e (chart (i : M) p))) := by
  simp only [phaseCurveSecondField,restore,indicator_of_mem hp,ho,hβ,one_smul,
    spaceCoordinates.apply_symm_apply]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.VelocityFrame
open SmallModes RealModes NormalFrame
lemma dot_square_le_self_of_unit (W n : Vec) (hn : n ⬝ᵥ n = 1) :
    (W ⬝ᵥ n)^2 ≤ W ⬝ᵥ W := by
  have h : 0 ≤ (W-(W ⬝ᵥ n) • n) ⬝ᵥ (W-(W ⬝ᵥ n) • n) :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hn,dotProduct_comm n W] at h
  nlinarith
lemma secondForm_gauss_directions {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p v w : Base) :
    realSecondForm F v v p ⬝ᵥ realSecondForm F w w p -
      realSecondForm F v w p ⬝ᵥ realSecondForm F v w p =
    (v.1*w.2-v.2*w.1)^2 *
      (realSecondForm F dx dx p ⬝ᵥ realSecondForm F dy dy p -
        realSecondForm F dx dy p ⬝ᵥ realSecondForm F dx dy p) := by
  conv_lhs =>
    simp only [realSecondForm_bilinear hF v v,realSecondForm_bilinear hF w w,
      realSecondForm_bilinear hF v w]
  simp only [realSecondTensor,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (realSecondForm F dy dy p) (realSecondForm F dx dx p),
    dotProduct_comm (realSecondForm F dx dy p) (realSecondForm F dx dx p),
    dotProduct_comm (realSecondForm F dy dy p) (realSecondForm F dx dy p)]
  ring
lemma orderedCrossing_le_pure_pairing {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p v w : Base) (kappa : ℝ)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hA : realSecondForm F v v p ≠ 0)
    (hk : coordinateGauss (realMetric F dx dx) (realMetric F dx dy)
      (realMetric F dy dy) p = kappa*gramDet (coordDeriv dx F p) (coordDeriv dy F p)) :
    orderedCrossing F v w p kappa ≤
      realSecondForm F v v p ⬝ᵥ realSecondForm F w w p := by
  have hg := secondForm_gauss_directions hF p v w
  rw [gauss_metric_identity hF p hD,hk] at hg
  have hgram : gramDet (coordDeriv v F p) (coordDeriv w F p) =
      (v.1*w.2-v.2*w.1)^2*gramDet (coordDeriv dx F p) (coordDeriv dy F p) := by
    rw [coordDeriv_eq_basis F v,coordDeriv_eq_basis F w,gramDet_change_basis]
  have hp := dot_square_le_self_of_unit (realSecondForm F v w p)
    (normalize (realSecondForm F v v p)) (normalize_unit hA)
  unfold orderedCrossing
  rw [hgram]
  nlinarith
lemma orderedCrossing_pos_pure_pairing {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p v w : Base) (kappa : ℝ)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hA : realSecondForm F v v p ≠ 0)
    (hk : coordinateGauss (realMetric F dx dx) (realMetric F dx dy)
      (realMetric F dy dy) p = kappa*gramDet (coordDeriv dx F p) (coordDeriv dy F p))
    (hQ : 0 < orderedCrossing F v w p kappa) :
    0 < realSecondForm F w w p ⬝ᵥ normalize (realSecondForm F v v p) := by
  have hp := hQ.trans_le (orderedCrossing_le_pure_pairing hF p v w kappa hD hA hk)
  rw [normalize,dotProduct_smul,dotProduct_comm (realSecondForm F w w p)]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (dot_self_pos hA))) hp
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.VelocityFrame
open SmallModes RealModes NormalFrame PhaseGeometry
lemma orderedCrossing_intrinsic_eq {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p v w : Base) (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    orderedCrossing F v w p
        (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p) =
      (realSecondForm F v w p ⬝ᵥ normalize (realSecondForm F v v p))^2 +
        realSecondForm F v v p ⬝ᵥ realSecondForm F w w p -
          realSecondForm F v w p ⬝ᵥ realSecondForm F v w p := by
  have hgram : gramDet (coordDeriv v F p) (coordDeriv w F p) =
      (v.1*w.2-v.2*w.1)^2*gramDet (coordDeriv dx F p) (coordDeriv dy F p) := by
    rw [coordDeriv_eq_basis F v,coordDeriv_eq_basis F w,gramDet_change_basis]
  have hg := secondForm_gauss_directions hF p v w
  rw [gauss_metric_identity hF p hD,coordinateGauss_eq_curvature_mul F p hD] at hg
  unfold orderedCrossing
  rw [hgram]
  nlinarith only [hg]
lemma orderedCrossing_intrinsic_eq_on {F : RField 4} {U : Set Base}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {p : Base} (hp : p ∈ U) (v w : Base)
    (hD : gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0) :
    orderedCrossing F v w p
        (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p) =
      (realSecondForm F v w p ⬝ᵥ normalize (realSecondForm F v v p))^2 +
        realSecondForm F v v p ⬝ᵥ realSecondForm F w w p -
          realSecondForm F v w p ⬝ᵥ realSecondForm F v w p := by
  obtain ⟨G,hG,_,_,he⟩ := smooth_extension_near hU hF.contMDiffOn hp
  have hd : gramDet (coordDeriv dx G p) (coordDeriv dy G p) ≠ 0 := by
    simpa only [(coordDeriv_eventuallyEq he dx).eq_of_nhds,
      (coordDeriv_eventuallyEq he dy).eq_of_nhds] using hD
  have hh := orderedCrossing_intrinsic_eq hG.contDiff p v w hd
  unfold orderedCrossing at hh ⊢
  simpa only [(realSecondForm_eventuallyEq he v w).eq_of_nhds,
    (realSecondForm_eventuallyEq he v v).eq_of_nhds,
    (realSecondForm_eventuallyEq he w w).eq_of_nhds,
    (coordDeriv_eventuallyEq he v).eq_of_nhds,(coordDeriv_eventuallyEq he w).eq_of_nhds,
    inducedCurvature_congr_germ he] using hh
lemma orderedCrossing_intrinsic_comp {F : RField 4} {φ : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ) (p v w : Base)
    (hD : gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : coordDet (fderiv ℝ φ p) ≠ 0) :
    orderedCrossing (F ∘ φ) v w p
      (coordinateGaussianCurvature (realMetric (F ∘ φ) dx dx)
        (realMetric (F ∘ φ) dx dy) (realMetric (F ∘ φ) dy dy) p) =
    orderedCrossing F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p)
      (coordinateGaussianCurvature (realMetric F dx dx)
        (realMetric F dx dy) (realMetric F dy dy) (φ p)) := by
  have hd : gramDet (coordDeriv dx (F ∘ φ) p) (coordDeriv dy (F ∘ φ) p) ≠ 0 := by
    rw [gramDet_comp_smooth hF hφ]
    exact mul_ne_zero (pow_ne_zero 2 hdet) hD
  rw [orderedCrossing_intrinsic_eq (hF.comp hφ) p v w hd,
    orderedCrossing_intrinsic_eq hF (φ p) _ _ hD,
    realSecondForm_comp_smooth hF hφ v w p hD hdet,
    realSecondForm_comp_smooth hF hφ v v p hD hdet,
    realSecondForm_comp_smooth hF hφ w w p hD hdet]
lemma orderedCrossing_intrinsic_germ {F G : RField 4} {p : Base}
    (h : F =ᶠ[𝓝 p] G) (v w : Base) :
    orderedCrossing F v w p
        (coordinateGaussianCurvature (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p) =
      orderedCrossing G v w p
        (coordinateGaussianCurvature (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p) := by
  unfold orderedCrossing
  simp only [(realSecondForm_eventuallyEq h v w).eq_of_nhds,
    (realSecondForm_eventuallyEq h v v).eq_of_nhds,
    (coordDeriv_eventuallyEq h v).eq_of_nhds,(coordDeriv_eventuallyEq h w).eq_of_nhds,
    inducedCurvature_congr_germ h]
lemma orderedCrossing_intrinsic_comp_on {F : RField 4} {φ : Base → Base}
    {U V : Set Base} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U)
    {p : Base} (hp : p ∈ U) (hφp : φ p ∈ V) (v w : Base)
    (hD : gramDet (coordDeriv dx F (φ p)) (coordDeriv dy F (φ p)) ≠ 0)
    (hdet : coordDet (fderiv ℝ φ p) ≠ 0) :
    orderedCrossing (F ∘ φ) v w p
      (coordinateGaussianCurvature (realMetric (F ∘ φ) dx dx)
        (realMetric (F ∘ φ) dx dy) (realMetric (F ∘ φ) dy dy) p) =
    orderedCrossing F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p)
      (coordinateGaussianCurvature (realMetric F dx dx)
        (realMetric F dx dy) (realMetric F dy dy) (φ p)) := by
  obtain ⟨G,hG,_,_,heG⟩ := smooth_extension_near hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩ := smooth_extension_near hU hφ.contMDiffOn hp
  have ep := heΦ.eq_of_nhds
  have eD := heΦ.fderiv_eq (𝕜 := ℝ)
  have hc : ContinuousAt φ p := (hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp : G ∘ Φ =ᶠ[𝓝 p] F ∘ φ := by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG : gramDet (coordDeriv dx G (Φ p)) (coordDeriv dy G (Φ p)) ≠ 0 := by
    rw [ep,(coordDeriv_eventuallyEq heG dx).eq_of_nhds,
      (coordDeriv_eventuallyEq heG dy).eq_of_nhds]
    exact hD
  have hh := orderedCrossing_intrinsic_comp hG.contDiff hΦ.contDiff p v w hDG
    (by simpa only [eD] using hdet)
  rw [orderedCrossing_intrinsic_germ hecomp v w,eD,ep,
    orderedCrossing_intrinsic_germ heG _ _] at hh
  exact hh
end ClosedSurfaceR4.VelocityFrame
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SurfaceJetCoordinates RealModes SmallModes PhaseGeometry VelocityFrame
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
omit [CompactSpace M] in
lemma phaseRealChartMap_surface_germ (A : SmoothingAtlas M) (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseChart (i : M) e).target)
    (hw : A.weight i ((surfacePhaseChart (i : M) e).symm x) ≠ 0) :
    A.phaseRealChartMap i e.symm F =ᶠ[𝓝 x] surfacePhaseMap (i : M) e F := by
  have ho := (A.outer_eventually_one_of_weight_ne_zero i hw).comp_tendsto
    ((surfacePhaseChart (i : M) e).continuousAt_symm hx)
  filter_upwards [(surfacePhaseChart (i : M) e).open_target.mem_nhds hx,ho] with y hy hoy
  have hyt : e.symm (baseEquiv.symm y) ∈ (chart (i : M)).target := hy.2
  change spaceCoordinates (A.vectorChartRead i F (e.symm (baseEquiv.symm y))) =
    spaceCoordinates (F ((chart (i : M)).symm (e.symm (baseEquiv.symm y))))
  change A.outer i ((chart (i : M)).symm (e.symm (baseEquiv.symm y))) = 1 at hoy
  simp only [vectorChartRead,localize,indicator_of_mem hyt,hoy,one_pow,one_smul]
omit [CompactSpace M] in
lemma phaseRealChartMap_transition_germ (A B : SmoothingAtlas M)
    (i : A.centers) (j : B.centers)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base) (F : M → Space)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseTransition (i : M) e (j : M) f).source)
    (hwA : A.weight i ((surfacePhaseChart (i : M) e).symm x) ≠ 0)
    (hwB : B.weight j ((surfacePhaseChart (i : M) e).symm x) ≠ 0) :
    A.phaseRealChartMap i e.symm F =ᶠ[𝓝 x]
      B.phaseRealChartMap j f.symm F ∘ surfacePhaseTransition (i : M) e (j : M) f := by
  have hxA : x ∈ (surfacePhaseChart (i : M) e).target := hx.1
  have hxB : (surfacePhaseChart (i : M) e).symm x ∈ (surfacePhaseChart (j : M) f).source := hx.2
  let T := surfacePhaseTransition (i : M) e (j : M) f
  have hy : T x ∈ (surfacePhaseChart (j : M) f).target :=
    (surfacePhaseChart (j : M) f).map_source hxB
  have hwy : B.weight j ((surfacePhaseChart (j : M) f).symm (T x)) ≠ 0 := by
    change B.weight j ((surfacePhaseChart (j : M) f).symm
      ((surfacePhaseChart (j : M) f) ((surfacePhaseChart (i : M) e).symm x))) ≠ 0
    rwa [(surfacePhaseChart (j : M) f).left_inv hxB]
  exact (A.phaseRealChartMap_surface_germ i e F hxA hwA).trans
    ((surfacePhaseMap_transition_germ (i : M) (j : M) e f F hx).trans
      (((B.phaseRealChartMap_surface_germ j f F hy hwy).comp_tendsto
        (T.continuousAt hx)).symm))
lemma phase_secondForm_transition (A B : SmoothingAtlas M)
    (i : A.centers) (j : B.centers)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseTransition (i : M) e (j : M) f).source)
    (hwA : A.weight i ((surfacePhaseChart (i : M) e).symm x) ≠ 0)
    (hwB : B.weight j ((surfacePhaseChart (i : M) e).symm x) ≠ 0)
    (v w : SmallModes.Base) :
    let T := surfacePhaseTransition (i : M) e (j : M) f
    realSecondForm (A.phaseRealChartMap i e.symm F) v w x =
      realSecondForm (B.phaseRealChartMap j f.symm F)
        (fderiv ℝ T x v) (fderiv ℝ T x w) (T x) := by
  let T := surfacePhaseTransition (i : M) e (j : M) f
  have hg := A.phaseRealChartMap_transition_germ B i j e f F hx hwA hwB
  have hxB : (surfacePhaseChart (i : M) e).symm x ∈ (surfacePhaseChart (j : M) f).source := hx.2
  have hy : T x ∈ (surfacePhaseChart (j : M) f).target :=
    (surfacePhaseChart (j : M) f).map_source hxB
  have hwy : B.chartWeight j (f.symm (baseEquiv.symm (T x))) ≠ 0 := by
    have hyw : B.weight j ((surfacePhaseChart (j : M) f).symm (T x)) ≠ 0 := by
      change B.weight j ((surfacePhaseChart (j : M) f).symm
        ((surfacePhaseChart (j : M) f) ((surfacePhaseChart (i : M) e).symm x))) ≠ 0
      rwa [(surfacePhaseChart (j : M) f).left_inv hxB]
    have hyt : f.symm (baseEquiv.symm (T x)) ∈ (chart (j : M)).target := hy.2
    rw [chartWeight,indicator_of_mem hyt]
    simpa only [surfacePhaseChart_symm_apply] using hyw
  rw [(realSecondForm_eventuallyEq hg v w).eq_of_nhds]
  exact realSecondForm_comp_on T.open_source isOpen_univ
    (B.phaseRealChartMap_smooth j hfi hF.1).contDiffOn
    (surfacePhaseTransition_smooth (i : M) e hi (j : M) f hf) hx (mem_univ _) v w
    (B.phase_gram_ne_zero j f hf hfi hF hy.1 hwy)
    (surfacePhaseTransition_det_ne (i : M) e he hi (j : M) f hf hfi hx)
lemma phase_intrinsic_crossing_transition (A B : SmoothingAtlas M)
    (i : A.centers) (j : B.centers)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseTransition (i : M) e (j : M) f).source)
    (hwA : A.weight i ((surfacePhaseChart (i : M) e).symm x) ≠ 0)
    (hwB : B.weight j ((surfacePhaseChart (i : M) e).symm x) ≠ 0)
    (v w : SmallModes.Base) :
    let T := surfacePhaseTransition (i : M) e (j : M) f
    let H := A.phaseRealChartMap i e.symm F
    let G := B.phaseRealChartMap j f.symm F
    orderedCrossing H v w x
      (coordinateGaussianCurvature (realMetric H dx dx) (realMetric H dx dy) (realMetric H dy dy) x) =
    orderedCrossing G (fderiv ℝ T x v) (fderiv ℝ T x w) (T x)
      (coordinateGaussianCurvature (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) (T x)) := by
  let T := surfacePhaseTransition (i : M) e (j : M) f
  have hxA : x ∈ (surfacePhaseChart (i : M) e).target := hx.1
  have htA : e.symm (baseEquiv.symm x) ∈ (chart (i : M)).target := hxA.2
  have ha : A.chartWeight i (e.symm (baseEquiv.symm x)) ≠ 0 := by
    rw [chartWeight,indicator_of_mem htA]
    exact hwA
  have hxB : (surfacePhaseChart (i : M) e).symm x ∈ (surfacePhaseChart (j : M) f).source := hx.2
  have hy : T x ∈ (surfacePhaseChart (j : M) f).target :=
    (surfacePhaseChart (j : M) f).map_source hxB
  have htB : f.symm (baseEquiv.symm (T x)) ∈ (chart (j : M)).target := hy.2
  have hb : B.chartWeight j (f.symm (baseEquiv.symm (T x))) ≠ 0 := by
    rw [chartWeight,indicator_of_mem htB]
    change B.weight j ((surfacePhaseChart (j : M) f).symm
      ((surfacePhaseChart (j : M) f) ((surfacePhaseChart (i : M) e).symm x))) ≠ 0
    rwa [(surfacePhaseChart (j : M) f).left_inv hxB]
  dsimp only
  rw [orderedCrossing_intrinsic_eq (A.phaseRealChartMap_smooth i hi hF.1) x v w
      (A.phase_gram_ne_zero i e he hi hF hxA.1 ha),
    orderedCrossing_intrinsic_eq (B.phaseRealChartMap_smooth j hfi hF.1) (T x) _ _
      (B.phase_gram_ne_zero j f hf hfi hF hy.1 hb),
    A.phase_secondForm_transition B i j e f he hi hf hfi hF hx hwA hwB v w,
    A.phase_secondForm_transition B i j e f he hi hf hfi hF hx hwA hwB v v,
    A.phase_secondForm_transition B i j e f he hi hf hfi hF hx hwA hwB w w]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma fderiv_local_inverse_injective
    (e : OpenPartialHomeomorph Base Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Base} (hx : x ∈ e.source) : Function.Injective (fderiv ℝ e x) := by
  have hd := ((he x hx).contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hdi := ((hi (e x) (e.map_source hx)).contDiffAt
    (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have heq : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hc : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ Base := by
    rw [← fderiv_comp x hdi hd,heq.fderiv_eq,fderiv_id]
  intro v w h
  have hh := congrArg (fderiv ℝ e.symm (e x)) h
  change ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) v =
    ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) w at hh
  simpa only [hc,ContinuousLinearMap.id_apply] using hh
theorem compact_transverse_vector
    (e : OpenPartialHomeomorph Base Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {K : Set Base} (hK : IsCompact K) (hKe : K ⊆ e.target) :
    ∃ v : Base → Base, ContDiff ℝ ∞ v ∧
      ∀ x ∈ K, v x = fderiv ℝ e (e.symm x) dy ∧ v x ≠ 0 := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ e) e.source :=
    he.fderiv_of_isOpen e.open_source (by simp)
  have hvec : ContDiffOn ℝ ∞ (fun x => fderiv ℝ e (e.symm x) dy) e.target :=
    (hD.clm_apply contDiffOn_const).comp hi e.symm.mapsTo
  obtain ⟨U,_,hKU,_,v,hv,hveq⟩ := CollarVelocity.compact_smooth_extension hK e.open_target hKe hvec
  refine ⟨v,hv,?_⟩
  intro x hx
  have hh := hveq (hKU hx)
  refine ⟨hh,?_⟩
  rw [hh]
  have hinj := fderiv_local_inverse_injective e he hi (e.map_target (hKe hx))
  intro hz
  have hdy := hinj (hz.trans (map_zero (fderiv ℝ e (e.symm x))).symm)
  exact (show (dy : Base) ≠ 0 from by simp [dy]) hdy
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes SurfaceJetCoordinates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
lemma curveSecondField_transition (A B : SmoothingAtlas M)
    (i : A.centers) (j : B.centers)
    (e f : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    {g : SmoothMetric M} {F : M → Space} (hF : IsSmoothIsometricImmersion M g F)
    (β : SmallModes.Base → ℝ)
    {x : SmallModes.Base} (hx : x ∈ (surfacePhaseTransition (j : M) f (i : M) e).source)
    (hwB : B.weight j ((surfacePhaseChart (j : M) f).symm x) ≠ 0)
    (hwA : A.weight i ((surfacePhaseChart (j : M) f).symm x) ≠ 0)
    (hβ : β x = 1) :
    let T := surfacePhaseTransition (j : M) f (i : M) e
    spaceCoordinates (B.phaseCurveSecondField j f β F (fun _ => dy) (fun _ => dy)
      ((surfacePhaseChart (j : M) f).symm x)) =
      realSecondForm (A.phaseRealChartMap i e.symm F)
        (fderiv ℝ T x dy) (fderiv ℝ T x dy) (T x) := by
  have hxj : x ∈ (surfacePhaseChart (j : M) f).target := hx.1
  have hp := (surfacePhaseChart (j : M) f).map_target hxj
  have hread := B.phaseCurveSecondField_eq j f β F (fun _ => dy) (fun _ => dy)
    hp.1 (B.outer_one j _ (subset_tsupport (B.weight j) hwB)) (by
      change β ((surfacePhaseChart (j : M) f) ((surfacePhaseChart (j : M) f).symm x)) = 1
      rwa [(surfacePhaseChart (j : M) f).right_inv hxj])
  have hr : baseEquiv (f (chart (j : M) ((surfacePhaseChart (j : M) f).symm x))) = x :=
    (surfacePhaseChart (j : M) f).right_inv hxj
  simp only [hr] at hread
  rw [hread]
  exact B.phase_secondForm_transition A j i f e hf hfi he hi hF hx hwB hwA dy dy
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open Set PhaseGeometry SmallModes RealModes PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
public abbrev AtlasPhaseLabel := ι × Fin (Fintype.card PhaseGrid.Label)
public def atlasPhaseLabel (a : ι × (Index × Fin 3)) : Fin (Fintype.card (AtlasPhaseLabel (ι := ι))) :=
  Fintype.equivFin (AtlasPhaseLabel (ι := ι)) (a.1,phaseLabel a.2)
lemma atlas_phase_label_count : Fintype.card (AtlasPhaseLabel (ι := ι)) = Fintype.card ι * 108 := by
  simp [AtlasPhaseLabel,PhaseGrid.Label]
omit [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] in
theorem atlas_distinct_labels_on_intersection (p : ι → M) (ψ : ι → M → ℝ)
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (s : ι → Finset Index) {h : ℝ} (hh : 0 < h)
    {a b : ι × (Index × Fin 3)} (hab : a ≠ b) {q : M}
    (ha : q ∈ tsupport (refinedCutoff (p a.1) (ψ a.1) (s a.1) h a.2.1))
    (hb : q ∈ tsupport (refinedCutoff (p b.1) (ψ b.1) (s b.1) h b.2.1)) :
    atlasPhaseLabel a ≠ atlasPhaseLabel b := by
  intro he
  have hl := (Fintype.equivFin (AtlasPhaseLabel (ι := ι))).injective he
  have hi : a.1 = b.1 := congrArg (fun x : AtlasPhaseLabel (ι := ι) => x.1) hl
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  simp only at hi
  subst j
  have hab' : a ≠ b := fun he => hab (congrArg (fun x => (i,x)) he)
  have hca := normalizedCutoff_tsupport (s i) h a.1
    (refinedCutoff_tsupport_inner (p i) (hsource i) (s i) h a.1 ha)
  have hcb := normalizedCutoff_tsupport (s i) h b.1
    (refinedCutoff_tsupport_inner (p i) (hsource i) (s i) h b.1 hb)
  exact distinct_labels_on_intersection hh hab' hca hcb (congrArg (fun x : AtlasPhaseLabel (ι := ι) => x.2) hl)
end ClosedSurfaceR4
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] {ι : Type*} [Fintype ι]
theorem finite_atlas_transition_bounds (p : ι → M) (ψ : ι → M → ℝ)
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact : ∀ i, HasCompactSupport (ψ i)) :
    ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ i j : ι,
      ∀ x ∈ coordinateChart (p i) '' (tsupport (ψ i) ∩ tsupport (ψ j)),
        d ≤ |coordDet (fderiv ℝ (coordinateTransition (p j) (p i)) x)| ∧
        ‖fderiv ℝ (coordinateTransition (p j) (p i)) x‖ ≤ L := by
  classical
  have hs (i : ι) : tsupport (ψ i) ⊆ (coordinateChart (p i)).source := by
    rw [coordinateChart_source]
    exact hsource i
  have hb (a : ι × ι) : ∃ d L : ℝ, 0 < d ∧ 0 < L ∧
      ∀ x ∈ coordinateChart (p a.1) '' (tsupport (ψ a.1) ∩ tsupport (ψ a.2)),
        d ≤ |coordDet (fderiv ℝ (coordinateTransition (p a.2) (p a.1)) x)| ∧
        ‖fderiv ℝ (coordinateTransition (p a.2) (p a.1)) x‖ ≤ L := by
    have hK := (hcompact a.1).inter_right (isClosed_tsupport (ψ a.2))
    exact coordinateTransition_compact_bounds (p a.2) (p a.1)
      (coordinateChart_compact_image hK (p a.1) (fun x hx => hs a.1 hx.1))
      (coordinateChart_image_overlap (p a.2) (p a.1)
        (fun x hx => hs a.1 hx.1) (fun x hx => hs a.2 hx.2))
  choose d L hd hL hbound using hb
  obtain ⟨d₀,hd₀,_,hle⟩ := finite_positive_threshold d hd
  refine ⟨d₀,1+∑ a, L a,hd₀,?_,?_⟩
  · have hn : 0 ≤ ∑ a, L a := Finset.sum_nonneg (fun a _ => le_of_lt (hL a))
    linarith
  · intro i j x hx
    refine ⟨(hle (i,j)).trans ((hbound (i,j) x hx).1),?_⟩
    have hsL : L (i,j) ≤ ∑ a, L a :=
      Finset.single_le_sum (fun a _ => le_of_lt (hL a)) (Finset.mem_univ (i,j))
    exact ((hbound (i,j) x hx).2).trans (by linarith)
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Filter PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
public abbrev AtlasCellPhase := ι × (Index × Fin 3)
public def atlasSecondTensor (F : M → Space) (p a : M) : Fin 3 → RVec 4 :=
  realSecondTensor (coordinateMap F p) (coordinateChart p a)
public def atlasGram (F : M → Space) (p a : M) : ℝ :=
  NormalFrame.gramDet (coordDeriv dx (coordinateMap F p) (coordinateChart p a))
    (coordDeriv dy (coordinateMap F p) (coordinateChart p a))
public def atlasActive (p : ι → M) (ψ : ι → M → ℝ) (s : ι → Finset Index)
    (h : ℝ) (a : AtlasCellPhase (ι := ι)) (q : M) : Prop :=
  a.2.1 ∈ s a.1 ∧ q ∈ tsupport (refinedCutoff (p a.1) (ψ a.1) (s a.1) h a.2.1)
omit [T2Space M] [CompactSpace M] in
theorem atlas_phase_weight_constants_with_catalog (p : ι → M) (ψ : ι → M → ℝ)
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    {ε C : ℝ} (hε : 0 < ε) (σ : Type*) :
    ∃ stock : Finset ℝ, ∃ W κ : ℝ, 0 < W ∧ 0 < κ ∧
      ∀ h : ℝ, 0 < h → ∀ s : ι → Finset Index,
      ∀ ξ : AtlasCellPhase (ι := ι) → SmallModes.Base,
      (∀ a, ‖ξ a‖ ≤ C) →
      ∀ (G : σ → M → Space),
      (∀ t, ContMDiff planeModel spaceModel ∞ (G t)) →
      (∀ t a q, atlasActive p ψ s h a q →
        atlasGram (G t) (p a.1) q ≠ 0 ∧ atlasSecondTensor (G t) (p a.1) q ≠ 0 ∧
        ε*‖atlasSecondTensor (G t) (p a.1) q‖ ≤
          ‖secondQuadratic (atlasSecondTensor (G t) (p a.1) q) (-(ξ a).2,(ξ a).1)‖) →
      ∃ w : AtlasCellPhase (ι := ι) → ℝ, (∀ a, w a ∈ stock) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        ∀ (t : σ) (a b : AtlasCellPhase (ι := ι)) (j : ι) (q : M),
          a ≠ b → atlasActive p ψ s h a q → atlasActive p ψ s h b q → q ∈ tsupport (ψ j) →
          κ*‖atlasSecondTensor (G t) (p j) q‖ ≤
            ‖secondQuadratic (atlasSecondTensor (G t) (p j) q)
              (-(w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).2,
               (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).1)‖ ∧
          κ*‖atlasSecondTensor (G t) (p j) q‖ ≤
            ‖secondQuadratic (atlasSecondTensor (G t) (p j) q)
              (-(w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).2,
               (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).1)‖ ∧
          Good (atlasSecondTensor (G t) (p j) q)
            (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
             w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q) ∧
          Good (atlasSecondTensor (G t) (p j) q)
            (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
             w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q) := by
  obtain ⟨d,L,hd,hL,hbound⟩ := finite_atlas_transition_bounds p ψ hsource hcompact
  let e := d^2*ε/(4*L^2)
  have he : 0 < e := div_pos (mul_pos (sq_pos_of_pos hd) hε)
    (mul_pos (by norm_num) (sq_pos_of_pos hL))
  obtain ⟨stock,W,κ,hW,hκ,hweights⟩ := quantitative_labeled_phase_lengths_with_catalog
    (ι := AtlasCellPhase (ι := ι)) (X := σ × (ι × M)) (n := 4)
    (C := 2*L*C) (atlasPhaseLabel (ι := ι)) he
  refine ⟨stock,W,κ,hW,hκ,?_⟩
  intro h hh s ξ hξ G hG hlocal
  let B : σ × (ι × M) → Fin 3 → RVec 4 := fun x =>
    atlasSecondTensor (G x.1) (p x.2.1) x.2.2
  let Ξ : AtlasCellPhase (ι := ι) → σ × (ι × M) → SmallModes.Base := fun a x =>
    atlasPhaseCovector (p a.1) (p x.2.1) (ξ a) x.2.2
  let active : AtlasCellPhase (ι := ι) → σ × (ι × M) → Prop := fun a x =>
    atlasActive p ψ s h a x.2.2 ∧ x.2.2 ∈ tsupport (ψ x.2.1)
  have hlabels : ∀ a b x, a ≠ b → active a x → active b x →
      atlasPhaseLabel a ≠ atlasPhaseLabel b := by
    intro a b x hab ha hb
    exact atlas_distinct_labels_on_intersection p ψ hsource s hh hab ha.1.2 hb.1.2
  have hdata : ∀ a x, active a x → B x ≠ 0 ∧ ‖Ξ a x‖ ≤ 2*L*C ∧
      e*‖B x‖ ≤ ‖secondQuadratic (B x) (-(Ξ a x).2,(Ξ a x).1)‖ := by
    intro a x hx
    have hqa : x.2.2 ∈ tsupport (ψ a.1) :=
      refinedCutoff_tsupport_outer (p a.1) (ψ a.1) (s a.1) h a.2.1 hx.1.2
    have hap : x.2.2 ∈ (coordinateChart (p a.1)).source := by
      rw [coordinateChart_source]; exact hsource a.1 hqa
    have hjp : x.2.2 ∈ (coordinateChart (p x.2.1)).source := by
      rw [coordinateChart_source]; exact hsource x.2.1 hx.2
    have hc := hbound x.2.1 a.1 (coordinateChart (p x.2.1) x.2.2)
      ⟨x.2.2,⟨hx.2,hqa⟩,rfl⟩
    have hl := hlocal x.1 a x.2.2 hx.1
    have hm := actual_phase_margin_at (hG x.1) (p a.1) (p x.2.1)
      hjp hap (ξ a) hd hL hε hl.1 hc.1 hc.2 hl.2.1 hl.2.2
    refine ⟨hm.2.2.2,?_,hm.2.1⟩
    exact hm.1.trans (mul_le_mul_of_nonneg_left (hξ a) (by positivity))
  obtain ⟨w,hstock,hw,hcross⟩ := hweights B Ξ active hlabels hdata
  refine ⟨w,hstock,hw,?_⟩
  intro t a b j q hab ha hb hqj
  exact hcross a b (t,j,q) hab ⟨ha,hqj⟩ ⟨hb,hqj⟩
omit [T2Space M] [CompactSpace M] in
theorem atlas_phase_weight_constants (p : ι → M) (ψ : ι → M → ℝ)
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    {ε C : ℝ} (hε : 0 < ε) (σ : Type*) :
    ∃ W κ : ℝ, 0 < W ∧ 0 < κ ∧
      ∀ h : ℝ, 0 < h → ∀ s : ι → Finset Index,
      ∀ ξ : AtlasCellPhase (ι := ι) → SmallModes.Base,
      (∀ a, ‖ξ a‖ ≤ C) →
      ∀ (G : σ → M → Space),
      (∀ t, ContMDiff planeModel spaceModel ∞ (G t)) →
      (∀ t a q, atlasActive p ψ s h a q →
        atlasGram (G t) (p a.1) q ≠ 0 ∧ atlasSecondTensor (G t) (p a.1) q ≠ 0 ∧
        ε*‖atlasSecondTensor (G t) (p a.1) q‖ ≤
          ‖secondQuadratic (atlasSecondTensor (G t) (p a.1) q) (-(ξ a).2,(ξ a).1)‖) →
      ∃ w : AtlasCellPhase (ι := ι) → ℝ, (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        ∀ (t : σ) (a b : AtlasCellPhase (ι := ι)) (j : ι) (q : M),
          a ≠ b → atlasActive p ψ s h a q → atlasActive p ψ s h b q → q ∈ tsupport (ψ j) →
          κ*‖atlasSecondTensor (G t) (p j) q‖ ≤
            ‖secondQuadratic (atlasSecondTensor (G t) (p j) q)
              (-(w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).2,
               (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).1)‖ ∧
          κ*‖atlasSecondTensor (G t) (p j) q‖ ≤
            ‖secondQuadratic (atlasSecondTensor (G t) (p j) q)
              (-(w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).2,
               (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
                w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).1)‖ ∧
          Good (atlasSecondTensor (G t) (p j) q)
            (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
             w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q) ∧
          Good (atlasSecondTensor (G t) (p j) q)
            (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
             w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q) := by
  obtain ⟨stock,W,κ,hW,hκ,hselect⟩ := atlas_phase_weight_constants_with_catalog
    p ψ hsource hcompact hε σ
  refine ⟨W,κ,hW,hκ,?_⟩
  intro h hh s ξ hξ G hG hlocal
  obtain ⟨w,_,hw,hm⟩ := hselect h hh s ξ hξ G hG hlocal
  exact ⟨w,hw,hm⟩
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma secondQuadratic_sub_form {n : ℕ} (B C : Fin 3 → RVec n) (v : Base) :
    secondQuadratic (B-C) v = secondQuadratic B v-secondQuadratic C v := by
  simp only [secondQuadratic,Pi.sub_apply,smul_sub]
  abel
lemma norm_secondQuadratic_le {n : ℕ} (B : Fin 3 → RVec n) (v : Base) :
    ‖secondQuadratic B v‖ ≤ 4*‖B‖*‖v‖^2 := by
  have h1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hq1 : |v.1^2| ≤ ‖v‖^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hq2 : |v.2^2| ≤ ‖v‖^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hm : |2*v.1*v.2| ≤ 2*‖v‖^2 := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg v)]
  unfold secondQuadratic
  calc
    _ ≤ (‖v.1^2 • B 0‖+‖(2*v.1*v.2) • B 1‖)+‖v.2^2 • B 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖v‖^2*‖B‖+(2*‖v‖^2)*‖B‖)+‖v‖^2*‖B‖ := by
      simp only [norm_smul,Real.norm_eq_abs]
      gcongr
      · exact norm_le_pi_norm B 0
      · exact norm_le_pi_norm B 1
      · exact norm_le_pi_norm B 2
    _ = _ := by ring
lemma norm_rotated_covector (ξ : Base) : ‖(-ξ.2,ξ.1)‖ = ‖ξ‖ := by
  simp only [Prod.norm_def,norm_neg]
  exact max_comm _ _
theorem second_form_direction_persists {n : ℕ} (B C : Fin 3 → RVec n) (ξ : Base)
    {κ : ℝ} (hκ : 0 < κ) (hB : κ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖)
    (hBC : 4*‖B-C‖*‖ξ‖^2 ≤ κ/2) :
    κ/2 ≤ ‖secondQuadratic C (-ξ.2,ξ.1)‖ ∧ Good C ξ := by
  have he : ‖secondQuadratic B (-ξ.2,ξ.1)-secondQuadratic C (-ξ.2,ξ.1)‖ ≤ κ/2 := by
    rw [← secondQuadratic_sub_form]
    exact (norm_secondQuadratic_le _ _).trans (by simpa only [norm_rotated_covector] using hBC)
  have hb' : κ/2 ≤ ‖secondQuadratic C (-ξ.2,ξ.1)‖ := by
    have hh := norm_sub_norm_le (secondQuadratic B (-ξ.2,ξ.1)) (secondQuadratic C (-ξ.2,ξ.1))
    linarith
  have hn := norm_pos_iff.mp ((half_pos hκ).trans_le hb')
  refine ⟨hb',?_,hn⟩
  intro hz
  apply hn
  simp [hz,secondQuadratic]
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.WeightedEstimates
open Set
lemma WeightedBound.convex_variation {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) {s A : ℝ} {f : E → G} (hs : 0 < s)
    (hf : ContDiffOn ℝ ∞ f U) (hb : WeightedBound U s 1 A f)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f x-f y‖ ≤ (A/s)*‖x-y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderivWithin_le
    (hf.differentiableOn (by simp)) _ hconv hy hx
  intro p hp
  have hh := hb.deriv_le hs (show 1 ≤ 1 by rfl) hp
  simpa only [norm_iteratedFDerivWithin_one (𝕜 := ℝ) f (hU.uniqueDiffOn p hp),pow_one] using hh
end ClosedSurfaceR4.WeightedEstimates
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates Set
lemma weighted_coordinate_second_jet {F : RField 4} {U : Set Base} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {z A : ℝ} (hz : 0 < z)
    (hb : WeightedBound U z 3 A F) {v w : Base} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    WeightedBound U z 1 (A/z^2) (coordDeriv v (coordDeriv w F)) := by
  have h1 : WeightedBound U z 2 (A/z) (coordDeriv w F) := by
    have hh := hb.directional hU hz hF w
    simp only [hw,one_mul] at hh
    exact hh.congr (fun p hp => rfl)
  have h2 := h1.directional hU hz (contDiffOn_coordDeriv_vector hU hF w) v
  simp only [hv,one_mul,div_div,← pow_two] at h2
  exact h2.congr (fun p hp => rfl)
lemma coordinate_jets_variation {F : RField 4} {U : Set Base} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hF : ContDiffOn ℝ ∞ F U) {z A : ℝ} (hz : 0 < z)
    (hA : 0 ≤ A) (hb : WeightedBound U z 3 A F) {x y : Base} (hx : x ∈ U) (hy : y ∈ U) :
    ‖firstJetPair F x-firstJetPair F y‖ ≤ (A/z^2)*‖x-y‖ ∧
    ‖secondJetTriple F x‖ ≤ A/z^2 ∧
    ‖secondJetTriple F x-secondJetTriple F y‖ ≤ (A/z^3)*‖x-y‖ := by
  have hdx : ‖dx‖ = 1 := by simp [dx,Prod.norm_def]
  have hdy : ‖dy‖ = 1 := by simp [dy,Prod.norm_def]
  have h1 (v : Base) (hv : ‖v‖ = 1) :
      ‖coordDeriv v F x-coordDeriv v F y‖ ≤ (A/z^2)*‖x-y‖ := by
    have hh : WeightedBound U z 1 (A/z) (coordDeriv v F) := by
      have hh := (hb.mono_order (by omega : 2 ≤ 3)).directional hU hz hF v
      simp only [hv,one_mul] at hh
      exact hh.congr (fun p hp => rfl)
    simpa only [div_div,pow_two] using hh.convex_variation hU hconv hz
      (contDiffOn_coordDeriv_vector hU hF v) hx hy
  have h2 (v w : Base) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ‖coordDeriv v (coordDeriv w F) x‖ ≤ A/z^2 ∧
      ‖coordDeriv v (coordDeriv w F) x-coordDeriv v (coordDeriv w F) y‖ ≤ (A/z^3)*‖x-y‖ := by
    have hh := weighted_coordinate_second_jet hU hF hz hb hv hw
    refine ⟨hh.norm_le hx,?_⟩
    have hvw := hh.convex_variation hU hconv hz
      (contDiffOn_coordDeriv_vector hU (contDiffOn_coordDeriv_vector hU hF w) v) hx hy
    simpa only [div_div,← pow_succ] using hvw
  refine ⟨?_,?_,?_⟩
  · change max ‖coordDeriv dx F x-coordDeriv dx F y‖ ‖coordDeriv dy F x-coordDeriv dy F y‖ ≤ _
    exact max_le (h1 dx hdx) (h1 dy hdy)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact (h2 dx dx hdx hdx).1
    · exact (h2 dx dy hdx hdy).1
    · exact (h2 dy dy hdy hdy).1
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact (h2 dx dx hdx hdx).2
    · exact (h2 dx dy hdx hdy).2
    · exact (h2 dy dy hdy hdy).2
theorem second_form_cell_variation (R c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℝ), 0 < z → z ≤ 1 →
      ∀ (F : RField 4) (U : Set Base), IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ F U →
      WeightedBound U z 3 A F →
      (∀ p ∈ U, ‖firstJetPair F p‖ ≤ R ∧ c ≤ NormalFrame.gramDet (firstJetPair F p).1 (firstJetPair F p).2) →
      ∀ x ∈ U, ∀ y ∈ U, ‖realSecondTensor F x-realSecondTensor F y‖ ≤ (C/z^4)*‖x-y‖ := by
  obtain ⟨L,D,hL,hD,hb⟩ := compact_normal_projection_bounds R c hc
  refine ⟨L*A^2+D*A,by positivity,fun z hz hz1 F U hU hconv hF hFbound hmetric x hx y hy => ?_⟩
  obtain ⟨h1,h2,h3⟩ := coordinate_jets_variation hU hconv hF hz hA hFbound hx hy
  have hp4 : z^4 ≤ z^3 := pow_le_pow_of_le_one hz.le hz1 (by omega : 3 ≤ 4)
  have h43 : A/z^3 ≤ A/z^4 := div_le_div_of_nonneg_left hA (pow_pos hz 4) hp4
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,realSecondTensor_eq_projection]
  have hh := hb (firstJetPair F x) (firstJetPair F y)
    (hmetric x hx).1 (hmetric x hx).2 (hmetric y hy).1 (hmetric y hy).2
    (secondJetTriple F x i) (secondJetTriple F y i)
  calc
    _ ≤ L*‖firstJetPair F x-firstJetPair F y‖*‖secondJetTriple F x i‖+
        D*‖secondJetTriple F x i-secondJetTriple F y i‖ := hh
    _ ≤ L*((A/z^2)*‖x-y‖)*(A/z^2)+D*((A/z^3)*‖x-y‖) := by
      gcongr
      · exact (norm_le_pi_norm _ i).trans h2
      · exact (norm_le_pi_norm _ i).trans h3
    _ ≤ L*((A/z^2)*‖x-y‖)*(A/z^2)+D*((A/z^4)*‖x-y‖) := by gcongr
    _ = _ := by field_simp [hz.ne']
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes PhaseMean Set
lemma finite_phase_basis_bounds (s : Finset PhaseBasis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P ∈ s, ∀ i, ‖P.ξ i‖ ≤ C ∧ ‖P.Q i‖ ≤ C := by
  classical
  let d (P : PhaseBasis) := ∑ i : Fin 3, (‖P.ξ i‖+‖P.Q i‖)
  have hd (P : PhaseBasis) : 0 ≤ d P := Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨1+∑ P ∈ s, d P,by linarith [Finset.sum_nonneg (fun P (_ : P ∈ s) => hd P)],?_⟩
  intro P hP i
  have hi : ‖P.ξ i‖+‖P.Q i‖ ≤ d P :=
    Finset.single_le_sum (f := fun j => ‖P.ξ j‖+‖P.Q j‖) (fun j (_ : j ∈ Finset.univ) => by positivity) (Finset.mem_univ i)
  have hp : d P ≤ ∑ P ∈ s, d P := Finset.single_le_sum (fun P (_ : P ∈ s) => hd P) hP
  constructor <;> linarith [norm_nonneg (P.ξ i),norm_nonneg (P.Q i)]
theorem finite_phase_stock_neighborhoods {n : ℕ} {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2) :
    ∃ (s : Finset PhaseBasis) (ε C δ : ℝ), 0 < ε ∧ 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ P ∈ s, ∀ i, ‖P.ξ i‖ ≤ C ∧ ‖P.Q i‖ ≤ C) ∧
      ∀ (B : Fin 3 → RVec n) (H : PhaseMean.Tensor), B ≠ 0 → H ∈ T →
      ∃ P ∈ s, ∀ (B' : Fin 3 → RVec n) (H' : PhaseMean.Tensor),
        ‖B'-B‖ ≤ δ*‖B‖ → ‖H'-H‖ ≤ δ →
        ∀ i, ε/2 ≤ P.Q i H' ∧
          (ε/4)*‖B'‖ ≤ ‖secondQuadratic B' (-(P.ξ i).2,(P.ξ i).1)‖ ∧ Good B' (P.ξ i) := by
  obtain ⟨s,ε,hε,hs⟩ := normalized_positive_phase_bases (n := n) hT hT0 hTd
  obtain ⟨C,hC,hbounds⟩ := finite_phase_basis_bounds s
  let δ := min 1 (min (ε/(8*C ^ 2+2)) (ε/(2*(C+1))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ*(8*C ^ 2+2) ≤ ε := by
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδQ : δ*(2*(C+1)) ≤ ε := by
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨s,ε,C,δ,hε,hC,hδ,hδ1,hbounds,fun B H hB hH => ?_⟩
  obtain ⟨P,hP,hpm⟩ := hs B H hB hH
  refine ⟨P,hP,fun B' H' hb hh i => ?_⟩
  have hn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hQ : |P.Q i H'-P.Q i H| ≤ C*δ := by
    rw [← map_sub]
    exact ((P.Q i).le_opNorm _).trans (mul_le_mul (hbounds P hP i).2 hh (norm_nonneg _) (by linarith))
  have hq : ε/2 ≤ P.Q i H' := by
    have hlow := neg_abs_le (P.Q i H'-P.Q i H)
    have hbase := (hpm i).1
    have hcd : C*δ ≤ ε/2 := by nlinarith [hδ.le]
    linarith
  have hbc : 4*‖B-B'‖*‖P.ξ i‖^2 ≤ (ε*‖B‖)/2 := by
    rw [norm_sub_rev B B']
    calc
      _ ≤ 4*(δ*‖B‖)*C ^ 2 := by gcongr; exact (hbounds P hP i).1
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hδε hn.le]
  obtain ⟨hl,hgood⟩ := second_form_direction_persists B B' (P.ξ i)
    (mul_pos hε hn) (hpm i).2.le hbc
  have hBn : ‖B'‖ ≤ 2*‖B‖ := by
    have hh := norm_le_insert' B' B
    have hsmall : ‖B'-B‖ ≤ ‖B‖ := hb.trans (mul_le_of_le_one_left hn.le hδ1)
    linarith
  refine ⟨hq,?_,hgood⟩
  have hh := mul_le_mul_of_nonneg_left hBn (by positivity : 0 ≤ ε/4)
  linarith
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates Set
theorem actual_polynomial_cell_phases {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2)
    (R c A b K Q : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ (stock : Finset PhaseBasis) (ε C δ z₀ : ℝ),
      0 < ε ∧ 1 ≤ C ∧ 0 < δ ∧ 0 < z₀ ∧ z₀ ≤ 1 ∧
      (∀ P ∈ stock, ∀ i, ‖P.ξ i‖ ≤ C ∧ ‖P.Q i‖ ≤ C) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ →
      ∀ (F : RField 4) (U : Set Base), IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ F U →
        WeightedBound U z 3 A F →
        (∀ p ∈ U, ‖firstJetPair F p‖ ≤ R ∧
          c ≤ NormalFrame.gramDet (firstJetPair F p).1 (firstJetPair F p).2) →
      ∀ (H : Base → PhaseMean.Tensor) (x : Base), x ∈ U → H x ∈ T → b ≤ ‖realSecondTensor F x‖ →
        (∀ y ∈ U, ‖H y-H x‖ ≤ K*‖y-x‖) →
      ∃ P ∈ stock, ∀ (y : Base) (G : RField 4) (H' : PhaseMean.Tensor),
        y ∈ U → ‖y-x‖ ≤ Q*z^6 →
        ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
        ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 → ‖H'-H y‖ ≤ δ →
        c/2 ≤ NormalFrame.gramDet (firstJetPair G y).1 (firstJetPair G y).2 ∧
        b/2 ≤ ‖realSecondTensor G y‖ ∧ ∀ i, ε/2 ≤ P.Q i H' ∧
          (ε/4)*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          ε*b/8 ≤ ‖secondQuadratic (realSecondTensor G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          Good (realSecondTensor G y) (P.ξ i) := by
  obtain ⟨stock,ε,C,d,hε,hC,hd,hd1,hbounds,hstock⟩ :=
    finite_phase_stock_neighborhoods (n := 4) hT hT0 hTd
  obtain ⟨L,hL,hvariation⟩ := second_form_cell_variation R c A hc hA
  obtain ⟨η,D,hη,hD,hperturb⟩ := secondTensor_z4_stability R c A hc hA
  obtain ⟨ηg,hηg,_,hgram⟩ := uniform_gram_neighborhood R c hc
  let E := D+L*Q
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let z₀ := min 1 (min η (min ηg (min (d*b/(2*(E+1))) (d/(2*(K*Q+1))))))
  have hz₀ : 0 < z₀ := by dsimp [z₀]; positivity
  have hz₀1 : z₀ ≤ 1 := min_le_left _ _
  refine ⟨stock,ε,C,d/2,z₀,hε,hC,half_pos hd,hz₀,hz₀1,hbounds,?_⟩
  intro z hz hz0 F U hU hconv hF hFbound hmetric H x hx hHx hBx hH
  have hz1 := hz0.trans hz₀1
  have hzη : z ≤ η := hz0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzηg : z ≤ ηg := hz0.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hze : z ≤ d*b/(2*(E+1)) := hz0.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hzh : z ≤ d/(2*(K*Q+1)) := hz0.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hz41 : z^4 ≤ z := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hz.le hz1 (by omega : 1 ≤ 4))
  have hz61 : z^6 ≤ z := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hz.le hz1 (by omega : 1 ≤ 6))
  have hz21 : z^2 ≤ z := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hz.le hz1 (by omega : 1 ≤ 2))
  have hEz : E*z^2 ≤ d*b/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(E+1))).mp hze
    nlinarith [mul_le_mul_of_nonneg_left hz21 hE]
  have hHz : K*Q*z^6 ≤ d/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(K*Q+1))).mp hzh
    nlinarith [mul_le_mul_of_nonneg_left hz61 (mul_nonneg hK hQ)]
  have hBn : realSecondTensor F x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hb.trans_le hBx))
  obtain ⟨P,hP,hPb⟩ := hstock (realSecondTensor F x) (H x) hBn hHx
  refine ⟨P,hP,?_⟩
  intro y G H' hy hxy hFG1 hFG2 hH'
  have hnormjet := (coordinate_jets_variation hU hconv hF hz hA hFbound hy hy).2.1
  have hdiff : ‖realSecondTensor G y-realSecondTensor F x‖ ≤ E*z^2 := by
    have hp := hperturb z hz hz1 (hz41.trans hzη) F G y
      (hmetric y hy).1 (hmetric y hy).2 hFG1 hnormjet hFG2
    have hv := hvariation z hz hz1 F U hU hconv hF hFbound hmetric y hy x hx
    calc
      _ ≤ ‖realSecondTensor G y-realSecondTensor F y‖+
          ‖realSecondTensor F y-realSecondTensor F x‖ := by
            simpa only [dist_eq_norm] using dist_triangle (realSecondTensor G y) (realSecondTensor F y) (realSecondTensor F x)
      _ = ‖realSecondTensor F y-realSecondTensor G y‖+
          ‖realSecondTensor F y-realSecondTensor F x‖ := by rw [norm_sub_rev (realSecondTensor G y)]
      _ ≤ D*z^2+(L/z^4)*‖y-x‖ := add_le_add hp hv
      _ ≤ D*z^2+(L/z^4)*(Q*z^6) := by gcongr
      _ = E*z^2 := by dsimp [E]; field_simp [hz.ne']
  have hsmall : ‖realSecondTensor G y-realSecondTensor F x‖ ≤ d*‖realSecondTensor F x‖ := by
    apply hdiff.trans (hEz.trans _)
    nlinarith [mul_le_mul_of_nonneg_left hBx hd.le]
  have hnearH : ‖H'-H x‖ ≤ d := by
    calc
      _ ≤ ‖H'-H y‖+‖H y-H x‖ := by
        simpa only [dist_eq_norm] using dist_triangle H' (H y) (H x)
      _ ≤ d/2+K*‖y-x‖ := add_le_add hH' (hH y hy)
      _ ≤ d/2+K*(Q*z^6) := by gcongr
      _ ≤ d := by nlinarith [hHz]
  have hhalf : b/2 ≤ ‖realSecondTensor G y‖ := by
    have hn := norm_le_insert' (realSecondTensor F x) (realSecondTensor G y)
    rw [norm_sub_rev (realSecondTensor F x)] at hn
    have he : d*b/2 ≤ b/2 := by nlinarith
    linarith [hdiff.trans (hEz.trans he)]
  refine ⟨(hgram _ _ (hmetric y hy).1 (hmetric y hy).2
    (hFG1.trans (hz41.trans hzηg))).2,hhalf,?_⟩
  intro i
  obtain ⟨hq,hl,hgood⟩ := hPb _ H' hsmall hnearH i
  refine ⟨hq,hl,?_,hgood⟩
  have hh := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ ε/4)
  linarith
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates Set
public def PhaseBasis.weighted (P : PhaseBasis) (w : Fin 3 → ℝ) (hw : ∀ i, w i ≠ 0) : PhaseBasis where
  ξ i := w i • P.ξ i
  Q i := (w i)^(-2 : ℤ) • P.Q i
  decomposition H := by
    calc
      _ = ∑ i : Fin 3, P.Q i H • covectorSquare (P.ξ i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [smul_apply,smul_smul,covectorSquare_smul,
          smul_eq_mul,zpow_neg,zpow_ofNat]
        congr 1
        field_simp [hw i]
      _ = H := P.decomposition H
  nonzero i := smul_ne_zero (hw i) (P.nonzero i)
lemma cutoff_distance_to_center {h : ℝ} (hh : 0 < h) (a : PhaseGrid.Index) {p : Base}
    (hp : p ∈ tsupport (PhaseGrid.cutoff h a)) : ‖p-h • PhaseGrid.center a‖ ≤ 3*h := by
  obtain ⟨hp1,hp2⟩ := PhaseGrid.cutoff_tsupport_subset hh a hp
  change max |p.1-h*a.1| |p.2-h*a.2| ≤ 3*h
  exact max_le hp1.le hp2.le
theorem actual_polynomial_grid_phases_with_catalog {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2)
    (R c A b K : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ stock : Finset PhaseBasis, ∃ ε C δ z₀ W κ : ℝ,
      0 < ε ∧ 1 ≤ C ∧ 0 < δ ∧ 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < W ∧ 0 < κ ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ →
      ∀ (F : RField 4) (U : Set Base), IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ F U →
        WeightedBound U z 3 A F →
        (∀ p ∈ U, ‖firstJetPair F p‖ ≤ R ∧
          c ≤ NormalFrame.gramDet (firstJetPair F p).1 (firstJetPair F p).2 ∧ b ≤ ‖realSecondTensor F p‖) →
      ∀ (H : Base → PhaseMean.Tensor), (∀ p ∈ U, H p ∈ T) →
        (∀ x ∈ U, ∀ y ∈ U, ‖H y-H x‖ ≤ K*‖y-x‖) →
      ∀ s : Finset PhaseGrid.Index,
        (∀ a ∈ s, z^6 • PhaseGrid.center a ∈ U ∧ tsupport (PhaseGrid.cutoff (z^6) a) ⊆ U) →
      ∃ (P : {a // a ∈ s} → PhaseBasis) (w : {a // a ∈ s} × Fin 3 → ℝ),
        (∀ a, P a ∈ stock) ∧
        (∀ a i, ‖(P a).ξ i‖ ≤ C ∧ ‖(P a).Q i‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ a y G H', y ∈ tsupport (PhaseGrid.cutoff (z^6) a.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 → ‖H'-H y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair G y).1 (firstJetPair G y).2 ∧
          b/2 ≤ ‖realSecondTensor G y‖ ∧ ∀ i, ε/2 ≤ (P a).Q i H' ∧
            (ε/4)*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y) (-((P a).ξ i).2,((P a).ξ i).1)‖ ∧
            Good (realSecondTensor G y) ((P a).ξ i)) ∧
        (∀ a d y G, a ≠ d → y ∈ tsupport (PhaseGrid.cutoff (z^6) a.1.val) →
          y ∈ tsupport (PhaseGrid.cutoff (z^6) d.1.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 →
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).1)‖ ∧
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).1)‖ ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2) ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2)) := by
  classical
  obtain ⟨stock,ε,C,δ,z₀,hε,hC,hδ,hz₀,hz₀1,hstock,hcell⟩ :=
    actual_polynomial_cell_phases hT hT0 hTd R c A b K 3 hc hA hb hK (by norm_num)
  obtain ⟨d,k,hd,hk,hm⟩ := universal_relative_length_margin (n := 4) (C := C) (by positivity : 0 < ε/4)
  let aa : ℝ := 1+1/d
  let WW : ℝ := aa^(Fintype.card PhaseGrid.Label)
  have haa : 1 ≤ aa := by dsimp [aa]; linarith [one_div_pos.mpr hd]
  have haa0 : 0 < aa := zero_lt_one.trans_le haa
  have had : 1 < d*aa := by dsimp [aa]; rw [mul_add,mul_one,mul_one_div_cancel hd.ne']; linarith
  refine ⟨stock,ε,C,δ,z₀,WW,k,hε,hC,hδ,hz₀,hz₀1,pow_pos haa0 _,hk,?_⟩
  intro z hz hzsmall F U hU hconv hF hFbound hmetric H hHrange hHLip s hsub
  let I := {a // a ∈ s}
  have hselection (a : I) := hcell z hz hzsmall F U hU hconv hF hFbound
    (fun p hp => ⟨(hmetric p hp).1,(hmetric p hp).2.1⟩) H (z^6 • PhaseGrid.center a.val)
    (hsub a.val a.property).1 (hHrange _ (hsub a.val a.property).1)
    (hmetric _ (hsub a.val a.property).1).2.2 (hHLip _ (hsub a.val a.property).1)
  choose P hPs hP using hselection
  let w (a : I × Fin 3) : ℝ := aa^(PhaseGrid.phaseLabel (a.1.val,a.2)).val
  have hw (a : I × Fin 3) : 1 ≤ w a ∧ w a ≤ WW :=
    ⟨one_le_pow₀ haa,pow_le_pow_right₀ haa (PhaseGrid.phaseLabel (a.1.val,a.2)).isLt.le⟩
  have hpoint (a : I) (y : Base) (G : RField 4) (H' : PhaseMean.Tensor)
      (hy : y ∈ tsupport (PhaseGrid.cutoff (z^6) a.val))
      (h1 : ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4)
      (h2 : ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4) (hh : ‖H'-H y‖ ≤ δ) :=
    hP a y G H' ((hsub a.val a.property).2 hy)
      (cutoff_distance_to_center (pow_pos hz _) a.val hy) h1 h2 hh
  refine ⟨P,w,hPs,fun a i => hstock (P a) (hPs a) i,hw,?_,?_⟩
  · intro a y G H' hy h1 h2 hh
    obtain ⟨hg,hB,hi⟩ := hpoint a y G H' hy h1 h2 hh
    exact ⟨hg,hB,fun i => ⟨(hi i).1,(hi i).2.1,(hi i).2.2.2⟩⟩
  · intro a e y G hae hay hey h1 h2
    have haB := hpoint a.1 y G (H y) hay h1 h2 (by simpa using hδ.le)
    have heB := hpoint e.1 y G (H y) hey h1 h2 (by simpa using hδ.le)
    have hBn : realSecondTensor G y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((half_pos hb).trans_le haB.2.1))
    have ordered (a e : I × Fin 3)
        (ha : y ∈ tsupport (PhaseGrid.cutoff (z^6) a.1.val))
        (he : y ∈ tsupport (PhaseGrid.cutoff (z^6) e.1.val))
        (hlt : (PhaseGrid.phaseLabel (a.1.val,a.2)).val < (PhaseGrid.phaseLabel (e.1.val,e.2)).val) :
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).1)‖ ∧
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).1)‖ := by
      have hmargin := ((hpoint e.1 y G (H y) he h1 h2 (by simpa using hδ.le)).2.2 e.2).2.1
      exact power_weight_length_pairs _ _ _ haa had
        (fun t ht => hm _ _ _ hBn (hstock (P e.1) (hPs e.1) e.2).1
          (hstock (P a.1) (hPs a.1) a.2).1 hmargin t ht.le) hlt
    have hne : (a.1.val,a.2) ≠ (e.1.val,e.2) := by
      intro heq
      have hfirst : a.1.val = e.1.val := congrArg (fun p : PhaseGrid.Index × Fin 3 => p.1) heq
      have hsecond : a.2 = e.2 := congrArg (fun p : PhaseGrid.Index × Fin 3 => p.2) heq
      exact hae (Prod.ext (Subtype.ext hfirst) hsecond)
    have hlab := PhaseGrid.distinct_labels_on_intersection (pow_pos hz _) hne hay hey
    have hnv : (PhaseGrid.phaseLabel (a.1.val,a.2)).val ≠ (PhaseGrid.phaseLabel (e.1.val,e.2)).val :=
      fun heq => hlab (Fin.ext heq)
    have hlen :
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2+w e • (P e.1).ξ e.2).1)‖ ∧
        k*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
          (-(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).2,(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2).1)‖ := by
      rcases lt_or_gt_of_ne hnv with hlt | hgt
      · exact ordered a e hay hey hlt
      · obtain ⟨hp,hm⟩ := ordered e a hey hay hgt
        refine ⟨by simpa only [add_comm] using hp,?_⟩
        have heq : w e • (P e.1).ξ e.2-w a • (P a.1).ξ a.2 = -(w a • (P a.1).ξ a.2-w e • (P e.1).ξ e.2) := by abel
        simpa only [heq,norm_secondQuadratic_rotated_neg] using hm
    have hpos : 0 < k*‖realSecondTensor G y‖ := mul_pos hk (norm_pos_iff.mpr hBn)
    exact ⟨hlen.1,hlen.2,good_of_direction_length_pos _ _ (hpos.trans_le hlen.1),
      good_of_direction_length_pos _ _ (hpos.trans_le hlen.2)⟩
theorem actual_polynomial_grid_phases {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2)
    (R c A b K : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ ε C δ z₀ W κ : ℝ,
      0 < ε ∧ 1 ≤ C ∧ 0 < δ ∧ 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < W ∧ 0 < κ ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ →
      ∀ (F : RField 4) (U : Set Base), IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ F U →
        WeightedBound U z 3 A F →
        (∀ p ∈ U, ‖firstJetPair F p‖ ≤ R ∧
          c ≤ NormalFrame.gramDet (firstJetPair F p).1 (firstJetPair F p).2 ∧ b ≤ ‖realSecondTensor F p‖) →
      ∀ (H : Base → PhaseMean.Tensor), (∀ p ∈ U, H p ∈ T) →
        (∀ x ∈ U, ∀ y ∈ U, ‖H y-H x‖ ≤ K*‖y-x‖) →
      ∀ s : Finset PhaseGrid.Index,
        (∀ a ∈ s, z^6 • PhaseGrid.center a ∈ U ∧ tsupport (PhaseGrid.cutoff (z^6) a) ⊆ U) →
      ∃ (P : {a // a ∈ s} → PhaseBasis) (w : {a // a ∈ s} × Fin 3 → ℝ),
        (∀ a i, ‖(P a).ξ i‖ ≤ C ∧ ‖(P a).Q i‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ a y G H', y ∈ tsupport (PhaseGrid.cutoff (z^6) a.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 → ‖H'-H y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair G y).1 (firstJetPair G y).2 ∧
          b/2 ≤ ‖realSecondTensor G y‖ ∧ ∀ i, ε/2 ≤ (P a).Q i H' ∧
            (ε/4)*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y) (-((P a).ξ i).2,((P a).ξ i).1)‖ ∧
            Good (realSecondTensor G y) ((P a).ξ i)) ∧
        (∀ a d y G, a ≠ d → y ∈ tsupport (PhaseGrid.cutoff (z^6) a.1.val) →
          y ∈ tsupport (PhaseGrid.cutoff (z^6) d.1.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 →
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).1)‖ ∧
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).1)‖ ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2) ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2)) := by
  obtain ⟨stock,ε,C,δ,z₀,W,κ,hε,hC,hδ,hz₀,hz₀1,hW,hκ,h⟩ :=
    actual_polynomial_grid_phases_with_catalog hT hT0 hTd R c A b K hc hA hb hK
  refine ⟨ε,C,δ,z₀,W,κ,hε,hC,hδ,hz₀,hz₀1,hW,hκ,?_⟩
  intro z hz hzsmall F U hU hconv hF hFb hmetric H hH hHLip s hsub
  obtain ⟨P,w,_,hPB,hw,hpoint,hpair⟩ :=
    h z hz hzsmall F U hU hconv hF hFb hmetric H hH hHLip s hsub
  exact ⟨P,w,hPB,hw,hpoint,hpair⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set PhaseGrid WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
public def CoordinateJetBall (p : ι → M) (r : ι → ℝ) (z : ℝ) (F G : M → Space) : Prop :=
  ContMDiff planeModel spaceModel ∞ G ∧ ∀ i y,
    y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
    ‖firstJetPair (coordinateMap F (p i)) y-firstJetPair (coordinateMap G (p i)) y‖ ≤ z^4 ∧
    ‖secondJetTriple (coordinateMap F (p i)) y-secondJetTriple (coordinateMap G (p i)) y‖ ≤ z^4
public def AtlasPairMargins (p : ι → M) (ψ : ι → M → ℝ) (s : ι → Finset Index)
    (h κ : ℝ) (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base) (w : AtlasCellPhase (ι := ι) → ℝ)
    (G : M → Space) : Prop :=
  ∀ a b j q, a ≠ b → atlasActive p ψ s h a q → atlasActive p ψ s h b q →
    q ∈ tsupport (ψ j) →
    κ*‖atlasSecondTensor G (p j) q‖ ≤ ‖secondQuadratic (atlasSecondTensor G (p j) q)
      (-(w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
         w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).2,
        (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q +
         w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).1)‖ ∧
    κ*‖atlasSecondTensor G (p j) q‖ ≤ ‖secondQuadratic (atlasSecondTensor G (p j) q)
      (-(w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
         w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).2,
        (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q -
         w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q).1)‖ ∧
    Good (atlasSecondTensor G (p j) q)
      (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q + w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q) ∧
    Good (atlasSecondTensor G (p j) q)
      (w a • atlasPhaseCovector (p a.1) (p j) (ξ a) q - w b • atlasPhaseCovector (p b.1) (p j) (ξ b) q)
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem fixed_atlas_polynomial_good_phases_with_catalog (g : SmoothMetric M)
    (p : ι → M) (r : ι → ℝ) (ψ : ι → M → ℝ)
    (hball : ∀ i, Metric.closedBall (coordinateCenter (p i)) (r i) ⊆ coordinateDomain (p i))
    (hψ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i))
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK : ∀ i, IsCompact (chartSupport (p i) (ψ i)))
    (hKU : ∀ i, chartSupport (p i) (ψ i) ⊆ Metric.ball (coordinateCenter (p i)) (r i))
    (hsquare : ∀ q, ∑ i, (ψ i q)^2 = 1)
    (R c A b : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ phaseStock : Finset PhaseBasis, ∃ weightStock : Finset ℝ,
    ∃ z₀ D C ε δ W κ : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ 1 ≤ C ∧
      0 < ε ∧ 0 < δ ∧ 0 < W ∧ 0 < κ ∧
      ∃ J : ℕ → ℝ, (∀ j, 1 ≤ J j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedBound (Metric.ball (coordinateCenter (p i)) (r i)) z 3 A (coordinateMap F (p i))) →
      (∀ i y, y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
        ‖firstJetPair (coordinateMap F (p i)) y‖ ≤ R ∧
        c ≤ NormalFrame.gramDet (firstJetPair (coordinateMap F (p i)) y).1
          (firstJetPair (coordinateMap F (p i)) y).2 ∧ b ≤ ‖realSecondTensor (coordinateMap F (p i)) y‖) →
      ∃ (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
        (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base) (w : AtlasCellPhase (ι := ι) → ℝ),
        (∀ i a, P i a ∈ phaseStock) ∧ (∀ a, w a ∈ weightStock) ∧
        (∑ i, ((s i).card : ℝ)) ≤ D/z^12 ∧
        (∀ i, chartSupport (p i) (ψ i) ⊆ coverRegion (s i) (z^6)) ∧
        (∀ i a j y, y ∈ coverRegion (s i) (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff (s i) (z^6) a) y‖ ≤ J j/z^(6*j)) ∧
        (∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) (z^6) a)) ∧
        (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 = 1) ∧
        (∀ i (a : {a // a ∈ s i}) j, ξ (i,a.val,j) = (P i a).ξ j ∧
          ‖(P i a).ξ j‖ ≤ C ∧ ‖(P i a).Q j‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ G, CoordinateJetBall p r z F G → ∀ i (a : {a // a ∈ s i}) y H',
          y ∈ tsupport (cutoff (z^6) a.val) → ‖H'-coordinateMetric g (p i) y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair (coordinateMap G (p i)) y).1
            (firstJetPair (coordinateMap G (p i)) y).2 ∧
          b/2 ≤ ‖realSecondTensor (coordinateMap G (p i)) y‖ ∧ ∀ j,
            ε/2 ≤ (P i a).Q j H' ∧
            (ε/4)*‖realSecondTensor (coordinateMap G (p i)) y‖ ≤
              ‖secondQuadratic (realSecondTensor (coordinateMap G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (realSecondTensor (coordinateMap G (p i)) y) ((P i a).ξ j)) ∧
        (∀ G, CoordinateJetBall p r z F G → AtlasPairMargins p ψ s (z^6) κ ξ w G) := by
  classical
  obtain ⟨T,L,hT,hT0,hTd,hL,hTrange,hLip⟩ := finite_atlas_metric_bounds g p r hball
  obtain ⟨phaseStock,ε,C,δ,z₁,W₁,κ₁,hε,hC,hδ,hz₁,hz₁1,hW₁,hκ₁,hphase⟩ :=
    actual_polynomial_grid_phases_with_catalog hT hT0 hTd R c A b L hc hA hb hL
  obtain ⟨weightStock,W,κ,hW,hκ,hweight⟩ := atlas_phase_weight_constants_with_catalog p ψ hsource hcompact
    (C := C) (div_pos hε (by norm_num : (0:ℝ) < 4)) (M → Space)
  have hpart (i : ι) := compact_polynomial_square_partition (hK i) Metric.isOpen_ball (hKU i)
  choose zi Di Ji hzi hzi1 hDi hJi hgrid using hpart
  obtain ⟨z₂,hz₂,hz₂1,hz₂i⟩ := finite_positive_threshold zi hzi
  let D : ℝ := 1 + ∑ i, Di i
  have hD : 0 < D := by
    have hh : 0 ≤ ∑ i, Di i := Finset.sum_nonneg (fun i _ => (hDi i).le)
    dsimp [D]; linarith
  let J : ℕ → ℝ := fun j => 1 + ∑ i, Ji i j
  have hJ (j : ℕ) : 1 ≤ J j := by
    have hh : 0 ≤ ∑ i, Ji i j := Finset.sum_nonneg (fun i _ => (by linarith [hJi i j]))
    dsimp [J]; linarith
  refine ⟨phaseStock,weightStock,min z₁ z₂,D,C,ε,δ,W,κ,lt_min hz₁ hz₂,(min_le_left _ _).trans hz₁1,
    hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  have hgr (i : ι) := hgrid i z hz ((hzsmall.trans (min_le_right _ _)).trans (hz₂i i))
  choose s hcard hopen hinner houter hsub hsmooth hderiv hsquares hsupp using hgr
  have hchoose (i : ι) := hphase z hz (hzsmall.trans (min_le_left _ _))
    (coordinateMap F (p i)) (Metric.ball (coordinateCenter (p i)) (r i)) Metric.isOpen_ball
    (convex_ball _ _) ((coordinateMap_smoothOn hF (p i)).mono
      (Metric.ball_subset_closedBall.trans (hball i))) (hFb i) (hFm i)
    (coordinateMetric g (p i)) (hTrange i) (hLip i) (s i) (hsub i)
  choose P wlocal hPstock hPB hwlocal hpoint hpairlocal using hchoose
  let ξ : AtlasCellPhase (ι := ι) → SmallModes.Base := fun a =>
    if ha : a.2.1 ∈ s a.1 then (P a.1 ⟨a.2.1,ha⟩).ξ a.2.2 else dx
  have hξ (a : AtlasCellPhase (ι := ι)) : ‖ξ a‖ ≤ C := by
    dsimp [ξ]
    split_ifs with ha
    · exact (hPB a.1 ⟨a.2.1,ha⟩ a.2.2).1
    · simpa [dx,Prod.norm_def] using hC
  have hfball : CoordinateJetBall p r z F F := by
    refine ⟨hF,fun i y hy => ?_⟩
    simp only [sub_self,norm_zero]
    exact ⟨by positivity,by positivity⟩
  let family : (M → Space) → M → Space := fun G => if CoordinateJetBall p r z F G then G else F
  have hfamily (G : M → Space) : CoordinateJetBall p r z F (family G) := by
    dsimp [family]
    split_ifs with h
    · exact h
    · exact hfball
  have hmarg (G : M → Space) (a : AtlasCellPhase (ι := ι)) (q : M)
      (ha : atlasActive p ψ s (z^6) a q) :
      atlasGram (family G) (p a.1) q ≠ 0 ∧ atlasSecondTensor (family G) (p a.1) q ≠ 0 ∧
      (ε/4)*‖atlasSecondTensor (family G) (p a.1) q‖ ≤
        ‖secondQuadratic (atlasSecondTensor (family G) (p a.1) q) (-(ξ a).2,(ξ a).1)‖ := by
    have hcoord : coordinateChart (p a.1) q ∈ tsupport (cutoff (z^6) a.2.1) :=
      normalizedCutoff_tsupport (s a.1) (z^6) a.2.1
        (refinedCutoff_tsupport_inner (p a.1) (hsource a.1) (s a.1) (z^6) a.2.1 ha.2)
    have hd := (hfamily G).2 a.1 _ ((hsub a.1 a.2.1 ha.1).2 hcoord)
    have hp := hpoint a.1 ⟨a.2.1,ha.1⟩ (coordinateChart (p a.1) q)
      (coordinateMap (family G) (p a.1)) (coordinateMetric g (p a.1) (coordinateChart (p a.1) q))
      hcoord hd.1 hd.2 (by simpa using hδ.le)
    refine ⟨ne_of_gt ((half_pos hc).trans_le hp.1),?_,?_⟩
    · exact norm_pos_iff.mp ((half_pos hb).trans_le hp.2.1)
    · simpa only [atlasSecondTensor,ξ,dif_pos ha.1] using (hp.2.2 a.2.2).2.1
  obtain ⟨w,hwStock,hw,hpairs⟩ := hweight (z^6) (pow_pos hz _) s ξ hξ family (fun G => (hfamily G).1) hmarg
  obtain ⟨hsm,hcomp,hsp,hsq⟩ := global_grid_square_partition p ψ hψ hsource hcompact hsquare s
    (z^6) (pow_pos hz _) hinner
  refine ⟨s,P,ξ,w,hPstock,hwStock,?_,hinner,?_,hsm,hsq,?_,hw,?_,?_⟩
  · calc
      (∑ i, ((s i).card : ℝ)) ≤ ∑ i, Di i/z^12 := Finset.sum_le_sum (fun i _ => hcard i)
      _ = (∑ i, Di i)/z^12 := (Finset.sum_div _ _ _).symm
      _ ≤ D/z^12 := div_le_div_of_nonneg_right (by dsimp [D]; linarith) (pow_pos hz _).le
  · intro i a j y hy
    apply (hderiv i a j y hy).trans
    apply div_le_div_of_nonneg_right _ (pow_pos hz _).le
    have hh := Finset.single_le_sum (s := Finset.univ)
      (fun k _ => (show (0:ℝ) ≤ Ji k j from (by linarith [hJi k j]))) (Finset.mem_univ i)
    dsimp [J]; linarith
  · intro i a j
    exact ⟨by simp only [ξ,dif_pos a.property],hPB i a j⟩
  · intro G hG i a y H' hy hH'
    have hd := hG.2 i y ((hsub i a.val a.property).2 hy)
    exact hpoint i a y (coordinateMap G (p i)) H' hy hd.1 hd.2 hH'
  · intro G hG
    have he : family G = G := if_pos hG
    intro a b j q hab ha hb hq
    simpa only [he] using hpairs G a b j q hab ha hb hq
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem fixed_atlas_polynomial_good_phases (g : SmoothMetric M)
    (p : ι → M) (r : ι → ℝ) (ψ : ι → M → ℝ)
    (hball : ∀ i, Metric.closedBall (coordinateCenter (p i)) (r i) ⊆ coordinateDomain (p i))
    (hψ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i))
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK : ∀ i, IsCompact (chartSupport (p i) (ψ i)))
    (hKU : ∀ i, chartSupport (p i) (ψ i) ⊆ Metric.ball (coordinateCenter (p i)) (r i))
    (hsquare : ∀ q, ∑ i, (ψ i q)^2 = 1)
    (R c A b : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ z₀ D C ε δ W κ : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ 1 ≤ C ∧
      0 < ε ∧ 0 < δ ∧ 0 < W ∧ 0 < κ ∧
      ∃ J : ℕ → ℝ, (∀ j, 1 ≤ J j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedBound (Metric.ball (coordinateCenter (p i)) (r i)) z 3 A (coordinateMap F (p i))) →
      (∀ i y, y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
        ‖firstJetPair (coordinateMap F (p i)) y‖ ≤ R ∧
        c ≤ NormalFrame.gramDet (firstJetPair (coordinateMap F (p i)) y).1
          (firstJetPair (coordinateMap F (p i)) y).2 ∧ b ≤ ‖realSecondTensor (coordinateMap F (p i)) y‖) →
      ∃ (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
        (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base) (w : AtlasCellPhase (ι := ι) → ℝ),
        (∑ i, ((s i).card : ℝ)) ≤ D/z^12 ∧
        (∀ i, chartSupport (p i) (ψ i) ⊆ coverRegion (s i) (z^6)) ∧
        (∀ i a j y, y ∈ coverRegion (s i) (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff (s i) (z^6) a) y‖ ≤ J j/z^(6*j)) ∧
        (∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) (z^6) a)) ∧
        (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 = 1) ∧
        (∀ i (a : {a // a ∈ s i}) j, ξ (i,a.val,j) = (P i a).ξ j ∧
          ‖(P i a).ξ j‖ ≤ C ∧ ‖(P i a).Q j‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ G, CoordinateJetBall p r z F G → ∀ i (a : {a // a ∈ s i}) y H',
          y ∈ tsupport (cutoff (z^6) a.val) → ‖H'-coordinateMetric g (p i) y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair (coordinateMap G (p i)) y).1
            (firstJetPair (coordinateMap G (p i)) y).2 ∧
          b/2 ≤ ‖realSecondTensor (coordinateMap G (p i)) y‖ ∧ ∀ j,
            ε/2 ≤ (P i a).Q j H' ∧
            (ε/4)*‖realSecondTensor (coordinateMap G (p i)) y‖ ≤
              ‖secondQuadratic (realSecondTensor (coordinateMap G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (realSecondTensor (coordinateMap G (p i)) y) ((P i a).ξ j)) ∧
        (∀ G, CoordinateJetBall p r z F G → AtlasPairMargins p ψ s (z^6) κ ξ w G) := by
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩ :=
    fixed_atlas_polynomial_good_phases_with_catalog g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,_,_,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair⟩ :=
    hselect z hz hzsmall F hF hFb hFm
  exact ⟨s,P,ξ,w,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair⟩
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def metricPhaseAmplitude (g : SmoothMetric M) (p : M)
    (Q : PhaseMean.Tensor →L[ℝ] ℝ) (χ : M → ℝ) (w : ℝ) : M → ℝ :=
  fun q => χ q * (Real.sqrt (Q (coordinateMetric g p (coordinateChart p q))) / w)
lemma metricPhaseAmplitude_tsupport (g : SmoothMetric M) (p : M)
    (Q : PhaseMean.Tensor →L[ℝ] ℝ) (χ : M → ℝ) (w : ℝ) :
    tsupport (metricPhaseAmplitude g p Q χ w) ⊆ tsupport χ := tsupport_mul_subset_left
theorem metricPhaseAmplitude_smooth (g : SmoothMetric M) (p : M)
    (Q : PhaseMean.Tensor →L[ℝ] ℝ) (χ : M → ℝ) (w : ℝ)
    (hχ : ContMDiff planeModel 𝓘(ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (coordinateChart p).source)
    (hpos : ∀ q ∈ tsupport χ, 0 < Q (coordinateMetric g p (coordinateChart p q))) :
    ContMDiff planeModel 𝓘(ℝ) ∞ (metricPhaseAmplitude g p Q χ w) := by
  apply contMDiff_of_tsupport
  intro q hq
  have hqχ := metricPhaseAmplitude_tsupport g p Q χ w hq
  have hqs := hsource hqχ
  have hqx : coordinateChart p q ∈ coordinateDomain p := by
    rw [← coordinateChart_target]
    exact (coordinateChart p).map_source hqs
  have hc := ((coordinateChart_smoothOn p) q hqs).contMDiffAt
    ((coordinateChart p).open_source.mem_nhds hqs)
  have hm := ((coordinateMetric_smoothOn g p) _ hqx).contDiffAt
    ((coordinateDomain_open p).mem_nhds hqx)
  have hQ := Q.contDiff.contMDiff.contMDiffAt.comp q (hm.contMDiffAt.comp q hc)
  have hs := (Real.contDiffAt_sqrt (ne_of_gt (hpos q hqχ))).contMDiffAt.comp q hQ
  exact (hχ q).mul (hs.div_const w)
lemma metricPhaseAmplitude_hasCompactSupport (g : SmoothMetric M) (p : M)
    (Q : PhaseMean.Tensor →L[ℝ] ℝ) (χ : M → ℝ) (w : ℝ)
    (hχ : HasCompactSupport χ) : HasCompactSupport (metricPhaseAmplitude g p Q χ w) :=
  hχ.of_isClosed_subset (isClosed_tsupport _) (metricPhaseAmplitude_tsupport g p Q χ w)
theorem metricPhaseAmplitude_decomposition (g : SmoothMetric M) (p : M)
    (P : PhaseBasis) (χ : M → ℝ) (w : Fin 3 → ℝ)
    (hw : ∀ j, w j ≠ 0)
    (hpos : ∀ q ∈ tsupport χ, ∀ j, 0 ≤ P.Q j (coordinateMetric g p (coordinateChart p q)))
    (q : M) :
    ∑ j, (metricPhaseAmplitude g p (P.Q j) χ (w j) q)^2 • covectorSquare (w j • P.ξ j) =
      (χ q)^2 • coordinateMetric g p (coordinateChart p q) := by
  by_cases hχ : χ q = 0
  · simp [metricPhaseAmplitude,hχ]
  have hq : q ∈ tsupport χ := subset_tsupport χ hχ
  calc
    _ = ∑ j, ((χ q)^2*(P.Q j (coordinateMetric g p (coordinateChart p q)))) • covectorSquare (P.ξ j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [covectorSquare_smul,smul_smul]
      congr 1
      dsimp [metricPhaseAmplitude]
      rw [mul_pow,div_pow,Real.sq_sqrt (hpos q hq j)]
      field_simp [hw j]
    _ = (χ q)^2 • (∑ j, (P.Q j (coordinateMetric g p (coordinateChart p q))) • covectorSquare (P.ξ j)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul]
    _ = _ := by rw [P.decomposition]
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
public def scalarDifferential (f : M → ℝ) (q : M) : TangentSpace planeModel q →L[ℝ] ℝ :=
  mfderiv planeModel 𝓘(ℝ) f q
public def tensorEvaluate (v w : SmallModes.Base) : PhaseMean.Tensor →ₗ[ℝ] ℝ where
  toFun H := PhaseMean.evaluate H v w
  map_add' H K := by simp [PhaseMean.evaluate]; ring
  map_smul' c H := by simp [PhaseMean.evaluate,smul_eq_mul]; ring
lemma tensorEvaluate_apply (H : PhaseMean.Tensor) (v w : SmallModes.Base) :
    tensorEvaluate v w H = PhaseMean.evaluate H v w := rfl
theorem metricPhaseAmplitude_tangent_decomposition (g : SmoothMetric M) (p : M)
    (P : PhaseBasis) (χ : M → ℝ) (w : Fin 3 → ℝ)
    (hsource : tsupport χ ⊆ (coordinateChart p).source)
    (hw : ∀ j, w j ≠ 0)
    (hpos : ∀ q ∈ tsupport χ, ∀ j, 0 ≤ P.Q j (coordinateMetric g p (coordinateChart p q)))
    (q : M) (v u : TangentSpace planeModel q) :
    ∑ j, (metricPhaseAmplitude g p (P.Q j) χ (w j) q)^2 *
      (scalarDifferential (atlasPhase p (w j • P.ξ j)) q v : ℝ) *
      (scalarDifferential (atlasPhase p (w j • P.ξ j)) q u : ℝ) =
      (χ q)^2 * g.inner q v u := by
  by_cases hqs : q ∈ (coordinateChart p).source
  · let D : TangentSpace planeModel q →L[ℝ] SmallModes.Base :=
      mfderiv planeModel 𝓘(ℝ,SmallModes.Base) (coordinateChart p) q
    have he := congrArg (tensorEvaluate (D v) (D u))
      (metricPhaseAmplitude_decomposition g p P χ w hw hpos q)
    simp only [map_sum,map_smul,smul_eq_mul,tensorEvaluate_apply,covectorSquare_evaluate] at he
    have hmetric : PhaseMean.evaluate (coordinateMetric g p (coordinateChart p q))
        (D v) (D u) = g.inner q v u := coordinateMetric_pullback_chart g p hqs v u
    rw [hmetric] at he
    have hphase (ξ : SmallModes.Base) (z : TangentSpace planeModel q) :
        scalarDifferential (atlasPhase p ξ) q z = phaseLinear ξ (D z) :=
      congrArg (fun L : TangentSpace planeModel q →L[ℝ] ℝ => L z)
        (mfderiv_atlasPhase p ξ hqs)
    simp only [hphase, mul_assoc]
    exact he
  · have hχq : χ q = 0 := by
      by_contra H
      exact hqs (hsource (subset_tsupport χ H))
    simp [metricPhaseAmplitude,hχq]
theorem global_metric_phase_decomposition {ι : Type*} [Fintype ι]
    (g : SmoothMetric M) (p : ι → M) (P : ι → PhaseBasis)
    (χ : ι → M → ℝ) (w : ι → Fin 3 → ℝ)
    (hχ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (χ i))
    (hcompact : ∀ i, HasCompactSupport (χ i))
    (hsource : ∀ i, tsupport (χ i) ⊆ (coordinateChart (p i)).source)
    (hsquare : ∀ q, ∑ i, (χ i q)^2 = 1)
    (hw : ∀ i j, w i j ≠ 0)
    (hpos : ∀ i q, q ∈ tsupport (χ i) → ∀ j,
      0 < (P i).Q j (coordinateMetric g (p i) (coordinateChart (p i) q))) :
    (∀ i j, ContMDiff planeModel 𝓘(ℝ) ∞ (metricPhaseAmplitude g (p i) ((P i).Q j) (χ i) (w i j))) ∧
    (∀ i j, HasCompactSupport (metricPhaseAmplitude g (p i) ((P i).Q j) (χ i) (w i j))) ∧
    ∀ (q : M) (v u : TangentSpace planeModel q),
      ∑ i, ∑ j, (metricPhaseAmplitude g (p i) ((P i).Q j) (χ i) (w i j) q)^2 *
        (scalarDifferential (atlasPhase (p i) (w i j • (P i).ξ j)) q v : ℝ) *
        (scalarDifferential (atlasPhase (p i) (w i j • (P i).ξ j)) q u : ℝ) = g.inner q v u := by
  refine ⟨fun i j => metricPhaseAmplitude_smooth g (p i) ((P i).Q j) (χ i) (w i j)
    (hχ i) (hsource i) (fun q hq => hpos i q hq j),
    fun i j => metricPhaseAmplitude_hasCompactSupport g (p i) ((P i).Q j) (χ i) (w i j) (hcompact i),?_⟩
  intro q v u
  calc
    _ = ∑ i, (χ i q)^2 * g.inner q v u := by
      apply Finset.sum_congr rfl
      intro i _
      exact metricPhaseAmplitude_tangent_decomposition g (p i) (P i) (χ i) (w i)
        (hsource i) (hw i) (fun q hq j => (hpos i q hq j).le) q v u
    _ = (∑ i, (χ i q)^2) * g.inner q v u := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [hsquare,one_mul]
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [CompactSpace M] {ι : Type*}
omit [T2Space M] [CompactSpace M] in
theorem atlas_pair_margins_actual
    (p : ι → M) (ψ : ι → M → ℝ) (s : ι → Finset Index)
    (h κ : ℝ) (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base)
    (w : AtlasCellPhase (ι := ι) → ℝ) (G : M → Space)
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hm : AtlasPairMargins p ψ s h κ ξ w G)
    (a b : AtlasCellPhase (ι := ι)) (j : ι) (q : M)
    (hab : a ≠ b) (ha : atlasActive p ψ s h a q)
    (hb : atlasActive p ψ s h b q) (hq : q ∈ tsupport (ψ j)) :
    let u := phaseDerivative
      (((w a • atlasPhase (p a.1) (ξ a)) + (w b • atlasPhase (p b.1) (ξ b))) ∘
        (coordinateChart (p j)).symm) (coordinateChart (p j) q)
    let v := phaseDerivative
      (((w a • atlasPhase (p a.1) (ξ a)) - (w b • atlasPhase (p b.1) (ξ b))) ∘
        (coordinateChart (p j)).symm) (coordinateChart (p j) q)
    κ*‖atlasSecondTensor G (p j) q‖ ≤
      ‖secondQuadratic (atlasSecondTensor G (p j) q) (-u.2,u.1)‖ ∧
    κ*‖atlasSecondTensor G (p j) q‖ ≤
      ‖secondQuadratic (atlasSecondTensor G (p j) q) (-v.2,v.1)‖ ∧
    Good (atlasSecondTensor G (p j) q) u ∧ Good (atlasSecondTensor G (p j) q) v := by
  have hqa : q ∈ (coordinateChart (p a.1)).source := by
    rw [coordinateChart_source]
    exact hsource a.1 (refinedCutoff_tsupport_outer (p a.1) (ψ a.1) (s a.1) h a.2.1 ha.2)
  have hqb : q ∈ (coordinateChart (p b.1)).source := by
    rw [coordinateChart_source]
    exact hsource b.1 (refinedCutoff_tsupport_outer (p b.1) (ψ b.1) (s b.1) h b.2.1 hb.2)
  have hqj : q ∈ (coordinateChart (p j)).source := by
    rw [coordinateChart_source]
    exact hsource j hq
  dsimp only
  rw [atlasPhaseCovector_add _ _ _ _ _ _ _ hqj hqa hqb,
    atlasPhaseCovector_sub _ _ _ _ _ _ _ hqj hqa hqb]
  exact hm a b j q hab ha hb hq
end ClosedSurfaceR4
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set PhaseGrid WeightedEstimates Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
public def selectedAmplitude (g : SmoothMetric M) (p : ι → M) (ψ : ι → M → ℝ)
    (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
    (z : ℝ) (w : AtlasCellPhase (ι := ι) → ℝ)
    (k : Σ i, {a // a ∈ s i}) (j : Fin 3) : M → ℝ :=
  metricPhaseAmplitude g (p k.1) ((P k.1 k.2).Q j)
    (refinedCutoff (p k.1) (ψ k.1) (s k.1) (z^6) k.2.val) (w (k.1,k.2.val,j))
public def AtlasMetricDecomposition (g : SmoothMetric M) (p : ι → M) (ψ : ι → M → ℝ)
    (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
    (z : ℝ) (w : AtlasCellPhase (ι := ι) → ℝ) : Prop :=
  (∀ k j, ContMDiff planeModel 𝓘(ℝ) ∞ (selectedAmplitude g p ψ s P z w k j)) ∧
  (∀ k j, HasCompactSupport (selectedAmplitude g p ψ s P z w k j)) ∧
  ∀ (q : M) (v u : TangentSpace planeModel q),
    ∑ (k : Σ i, {a // a ∈ s i}), ∑ j,
      (selectedAmplitude g p ψ s P z w k j q)^2 *
        scalarDifferential (atlasPhase (p k.1) (w (k.1,k.2.val,j) • (P k.1 k.2).ξ j)) q v *
        scalarDifferential (atlasPhase (p k.1) (w (k.1,k.2.val,j) • (P k.1 k.2).ξ j)) q u =
      g.inner q v u
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma assemble_selected_metric (g : SmoothMetric M) (p : ι → M) (ψ : ι → M → ℝ)
    (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
    (z : ℝ) (w : AtlasCellPhase (ι := ι) → ℝ)
    (hsm : ∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) (z^6) a))
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hsquare : ∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 = 1)
    (hw : ∀ a, 1 ≤ w a)
    (hpos : ∀ i (a : {a // a ∈ s i}) q,
      q ∈ tsupport (refinedCutoff (p i) (ψ i) (s i) (z^6) a.val) → ∀ j,
      0 < (P i a).Q j (coordinateMetric g (p i) (coordinateChart (p i) q))) :
    AtlasMetricDecomposition g p ψ s P z w := by
  classical
  apply global_metric_phase_decomposition g
    (fun k : Σ i, {a // a ∈ s i} => p k.1) (fun k => P k.1 k.2)
    (fun k => refinedCutoff (p k.1) (ψ k.1) (s k.1) (z^6) k.2.val)
    (fun k j => w (k.1,k.2.val,j))
  · exact fun k => hsm k.1 k.2.val
  · exact fun k => refinedCutoff_hasCompactSupport _ _ _ _ _ (hcompact k.1)
  · intro k q hq
    rw [coordinateChart_source]
    exact hsource k.1 (refinedCutoff_tsupport_outer _ _ _ _ _ hq)
  · intro q
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_coe_sort (s i) (fun a => (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2)
      _ = 1 := hsquare q
  · intro k j
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hw _))
  · exact fun k q hq j => hpos k.1 k.2 q hq j
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem fixed_atlas_polynomial_metric_decomposition_with_catalog (g : SmoothMetric M)
    (p : ι → M) (r : ι → ℝ) (ψ : ι → M → ℝ)
    (hball : ∀ i, Metric.closedBall (coordinateCenter (p i)) (r i) ⊆ coordinateDomain (p i))
    (hψ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i))
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK : ∀ i, IsCompact (chartSupport (p i) (ψ i)))
    (hKU : ∀ i, chartSupport (p i) (ψ i) ⊆ Metric.ball (coordinateCenter (p i)) (r i))
    (hsquare : ∀ q, ∑ i, (ψ i q)^2 = 1)
    (R c A b : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ phaseStock : Finset PhaseBasis, ∃ weightStock : Finset ℝ,
    ∃ z₀ D C ε δ W κ : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ 1 ≤ C ∧
      0 < ε ∧ 0 < δ ∧ 0 < W ∧ 0 < κ ∧
      ∃ J : ℕ → ℝ, (∀ j, 1 ≤ J j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedBound (Metric.ball (coordinateCenter (p i)) (r i)) z 3 A (coordinateMap F (p i))) →
      (∀ i y, y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
        ‖firstJetPair (coordinateMap F (p i)) y‖ ≤ R ∧
        c ≤ NormalFrame.gramDet (firstJetPair (coordinateMap F (p i)) y).1
          (firstJetPair (coordinateMap F (p i)) y).2 ∧ b ≤ ‖realSecondTensor (coordinateMap F (p i)) y‖) →
      ∃ (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
        (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base) (w : AtlasCellPhase (ι := ι) → ℝ),
        (∀ i a, P i a ∈ phaseStock) ∧ (∀ a, w a ∈ weightStock) ∧
        (∑ i, ((s i).card : ℝ)) ≤ D/z^12 ∧
        (∀ i, chartSupport (p i) (ψ i) ⊆ coverRegion (s i) (z^6)) ∧
        (∀ i a j y, y ∈ coverRegion (s i) (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff (s i) (z^6) a) y‖ ≤ J j/z^(6*j)) ∧
        (∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) (z^6) a)) ∧
        (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 = 1) ∧
        (∀ i (a : {a // a ∈ s i}) j, ξ (i,a.val,j) = (P i a).ξ j ∧
          ‖(P i a).ξ j‖ ≤ C ∧ ‖(P i a).Q j‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ G, CoordinateJetBall p r z F G → ∀ i (a : {a // a ∈ s i}) y H',
          y ∈ tsupport (cutoff (z^6) a.val) → ‖H'-coordinateMetric g (p i) y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair (coordinateMap G (p i)) y).1
            (firstJetPair (coordinateMap G (p i)) y).2 ∧
          b/2 ≤ ‖realSecondTensor (coordinateMap G (p i)) y‖ ∧ ∀ j,
            ε/2 ≤ (P i a).Q j H' ∧
            (ε/4)*‖realSecondTensor (coordinateMap G (p i)) y‖ ≤
              ‖secondQuadratic (realSecondTensor (coordinateMap G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (realSecondTensor (coordinateMap G (p i)) y) ((P i a).ξ j)) ∧
        (∀ G, CoordinateJetBall p r z F G → AtlasPairMargins p ψ s (z^6) κ ξ w G) ∧
        AtlasMetricDecomposition g p ψ s P z w := by
  classical
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩ :=
    fixed_atlas_polynomial_good_phases_with_catalog g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair⟩ :=
    hselect z hz hzsmall F hF hFb hFm
  refine ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,?_⟩
  apply assemble_selected_metric g p ψ s P z w hsm hcompact hsource hsq (fun a => (hw a).1)
  intro i a q hq j
  have hfball : CoordinateJetBall p r z F F := by
    refine ⟨hF,fun i y hy => ?_⟩
    simp only [sub_self,norm_zero]
    exact ⟨by positivity,by positivity⟩
  have hcoord : coordinateChart (p i) q ∈ tsupport (cutoff (z^6) a.val) :=
    normalizedCutoff_tsupport (s i) (z^6) a.val
      (refinedCutoff_tsupport_inner (p i) (hsource i) (s i) (z^6) a.val hq)
  have hp := hpoint F hfball i a (coordinateChart (p i) q)
    (coordinateMetric g (p i) (coordinateChart (p i) q)) hcoord (by simpa using hδ.le)
  exact (half_pos hε).trans_le (hp.2.2 j).1
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem fixed_atlas_polynomial_metric_decomposition (g : SmoothMetric M)
    (p : ι → M) (r : ι → ℝ) (ψ : ι → M → ℝ)
    (hball : ∀ i, Metric.closedBall (coordinateCenter (p i)) (r i) ⊆ coordinateDomain (p i))
    (hψ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i))
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK : ∀ i, IsCompact (chartSupport (p i) (ψ i)))
    (hKU : ∀ i, chartSupport (p i) (ψ i) ⊆ Metric.ball (coordinateCenter (p i)) (r i))
    (hsquare : ∀ q, ∑ i, (ψ i q)^2 = 1)
    (R c A b : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ z₀ D C ε δ W κ : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ 1 ≤ C ∧
      0 < ε ∧ 0 < δ ∧ 0 < W ∧ 0 < κ ∧
      ∃ J : ℕ → ℝ, (∀ j, 1 ≤ J j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedBound (Metric.ball (coordinateCenter (p i)) (r i)) z 3 A (coordinateMap F (p i))) →
      (∀ i y, y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
        ‖firstJetPair (coordinateMap F (p i)) y‖ ≤ R ∧
        c ≤ NormalFrame.gramDet (firstJetPair (coordinateMap F (p i)) y).1
          (firstJetPair (coordinateMap F (p i)) y).2 ∧ b ≤ ‖realSecondTensor (coordinateMap F (p i)) y‖) →
      ∃ (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
        (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base) (w : AtlasCellPhase (ι := ι) → ℝ),
        (∑ i, ((s i).card : ℝ)) ≤ D/z^12 ∧
        (∀ i, chartSupport (p i) (ψ i) ⊆ coverRegion (s i) (z^6)) ∧
        (∀ i a j y, y ∈ coverRegion (s i) (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff (s i) (z^6) a) y‖ ≤ J j/z^(6*j)) ∧
        (∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) (z^6) a)) ∧
        (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 = 1) ∧
        (∀ i (a : {a // a ∈ s i}) j, ξ (i,a.val,j) = (P i a).ξ j ∧
          ‖(P i a).ξ j‖ ≤ C ∧ ‖(P i a).Q j‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ G, CoordinateJetBall p r z F G → ∀ i (a : {a // a ∈ s i}) y H',
          y ∈ tsupport (cutoff (z^6) a.val) → ‖H'-coordinateMetric g (p i) y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair (coordinateMap G (p i)) y).1
            (firstJetPair (coordinateMap G (p i)) y).2 ∧
          b/2 ≤ ‖realSecondTensor (coordinateMap G (p i)) y‖ ∧ ∀ j,
            ε/2 ≤ (P i a).Q j H' ∧
            (ε/4)*‖realSecondTensor (coordinateMap G (p i)) y‖ ≤
              ‖secondQuadratic (realSecondTensor (coordinateMap G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (realSecondTensor (coordinateMap G (p i)) y) ((P i a).ξ j)) ∧
        (∀ G, CoordinateJetBall p r z F G → AtlasPairMargins p ψ s (z^6) κ ξ w G) ∧
        AtlasMetricDecomposition g p ψ s P z w := by
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩ :=
    fixed_atlas_polynomial_metric_decomposition_with_catalog g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,_,_,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec⟩ :=
    hselect z hz hzsmall F hF hFb hFm
  exact ⟨s,P,ξ,w,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec⟩
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma relative_margin_covector_sq {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base)
    {ε : ℝ} (hB : B ≠ 0)
    (hmargin : ε*‖B‖ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖) :
    ε ≤ 4*‖ξ‖^2 := by
  have hlen := norm_secondQuadratic_le B (-ξ.2,ξ.1)
  rw [norm_rotated_covector] at hlen
  have hh : ε*‖B‖ ≤ (4*‖ξ‖^2)*‖B‖ := hmargin.trans (by nlinarith [hlen])
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hB)).mp hh
lemma covector_norm_sq_le (ξ : Base) : ‖ξ‖^2 ≤ ξ.1^2 + ξ.2^2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |ξ.1| |ξ.2| with h | h
  · rw [max_eq_right h, sq_abs]
    linarith [sq_nonneg ξ.1]
  · rw [max_eq_left h, sq_abs]
    linarith [sq_nonneg ξ.2]
theorem reciprocal_second_length_bound {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (hB : b ≤ ‖B‖)
    (hmargin : ε*‖B‖ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖) :
    ‖secondQuadratic B (-ξ.2,ξ.1)‖⁻¹ ≤ (ε*b)⁻¹ := by
  have hp := (mul_pos hε hb).trans_le ((mul_le_mul_of_nonneg_left hB hε.le).trans hmargin)
  simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hε hb)
    ((mul_le_mul_of_nonneg_left hB hε.le).trans hmargin)
theorem phase_inverse_norm_bound {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base)
    {ε C : ℝ} (hε : 0 < ε) (hB : B ≠ 0) (hC : ‖ξ‖ ≤ C)
    (hmargin : ε*‖B‖ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖) :
    ∃ hξ : ξ ≠ 0, ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ 8*C/ε := by
  have hsq := relative_margin_covector_sq B ξ hB hmargin
  have hn : ξ ≠ 0 := by
    intro h
    simp only [h,norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at hsq
    linarith
  refine ⟨hn,?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg ξ).trans hC
  have hd : ε/4 ≤ ξ.1^2+ξ.2^2 := by
    have hh := covector_norm_sq_le ξ
    linarith
  have hd0 := covector_length_sq_pos hn
  have h1 : |ξ.1| ≤ C := by
    exact (show |ξ.1| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_fst_le ξ).trans hC
  have h2 : |ξ.2| ≤ C := by
    exact (show |ξ.2| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_snd_le ξ).trans hC
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(phaseEquiv ξ hn).symm v‖ ≤ (8*C/ε)*‖v‖
  rw [phaseEquiv_symm_apply,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hv1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hnum1 : |ξ.1*v.1-ξ.2*v.2| ≤ 2*C*‖v‖ := by
    calc
      _ ≤ |ξ.1*v.1|+|ξ.2*v.2| := abs_sub _ _
      _ ≤ C*‖v‖+C*‖v‖ := by rw [abs_mul,abs_mul]; gcongr
      _ = _ := by ring
  have hnum2 : |ξ.2*v.1+ξ.1*v.2| ≤ 2*C*‖v‖ := by
    calc
      _ ≤ |ξ.2*v.1|+|ξ.1*v.2| := abs_add_le _ _
      _ ≤ C*‖v‖+C*‖v‖ := by rw [abs_mul,abs_mul]; gcongr
      _ = _ := by ring
  have hbnd : 2*C*‖v‖/(ξ.1^2+ξ.2^2) ≤ (8*C/ε)*‖v‖ := by
    calc
      _ ≤ 2*C*‖v‖/(ε/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = _ := by field_simp; ring
  constructor
  · rw [abs_div,abs_of_pos hd0]
    exact (div_le_div_of_nonneg_right hnum1 hd0.le).trans hbnd
  · rw [abs_div,abs_of_pos hd0]
    exact (div_le_div_of_nonneg_right hnum2 hd0.le).trans hbnd
theorem weighted_selected_denominators {n : ℕ} (B : Fin 3 → RVec n) (ξ : Base)
    {ε b C W w : ℝ} (hε : 0 < ε) (hb : 0 < b) (hC : 0 ≤ C)
    (hB : b/2 ≤ ‖B‖) (hξ : ‖ξ‖ ≤ C) (hw : 1 ≤ w) (hwW : w ≤ W)
    (hm : (ε/4)*‖B‖ ≤ ‖secondQuadratic B (-ξ.2,ξ.1)‖) :
    ‖secondQuadratic B (-(w • ξ).2,(w • ξ).1)‖⁻¹ ≤ 8/(ε*b) ∧
    ∃ hn : w • ξ ≠ 0,
      ‖(phaseEquiv (w • ξ) hn).symm.toContinuousLinearMap‖ ≤ 32*W*C/ε := by
  have hw0 : 0 ≤ w := by linarith
  have hw2 : 1 ≤ w^2 := by nlinarith
  have hm' : (ε/4)*‖B‖ ≤ ‖secondQuadratic B (-(w • ξ).2,(w • ξ).1)‖ := by
    rw [norm_secondQuadratic_rotated_smul]
    exact hm.trans (by nlinarith [norm_nonneg (secondQuadratic B (-ξ.2,ξ.1))])
  have hB0 : B ≠ 0 := norm_pos_iff.mp ((half_pos hb).trans_le hB)
  have hξ' : ‖w • ξ‖ ≤ W*C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_left hξ hw0).trans (mul_le_mul_of_nonneg_right hwW hC)
  constructor
  · convert reciprocal_second_length_bound B (w • ξ)
      (div_pos hε (by norm_num : (0:ℝ)<4)) (half_pos hb) hB hm' using 1
    field_simp
    ring
  · obtain ⟨hn,hbound⟩ := phase_inverse_norm_bound B (w • ξ)
      (div_pos hε (by norm_num : (0:ℝ)<4)) hB0 hξ' hm'
    refine ⟨hn,hbound.trans_eq ?_⟩
    field_simp
    ring
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry Set PhaseGrid WeightedEstimates Bundle Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
public def AtlasPhaseDenominatorBounds (p : ι → M) (r : ι → ℝ) (ψ : ι → M → ℝ)
    (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
    (z : ℝ) (F : M → Space) (w : AtlasCellPhase (ι := ι) → ℝ)
    (ε b C W : ℝ) : Prop :=
  ∀ G, CoordinateJetBall p r z F G → ∀ i (a : {a // a ∈ s i}) j q,
    q ∈ tsupport (refinedCutoff (p i) (ψ i) (s i) (z^6) a.val) →
    ‖secondQuadratic (atlasSecondTensor G (p i) q)
      (-(w (i,a.val,j) • (P i a).ξ j).2,(w (i,a.val,j) • (P i a).ξ j).1)‖⁻¹ ≤ 8/(ε*b) ∧
    ∃ hn : w (i,a.val,j) • (P i a).ξ j ≠ 0,
      ‖(phaseEquiv (w (i,a.val,j) • (P i a).ξ j) hn).symm.toContinuousLinearMap‖ ≤ 32*W*C/ε
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem fixed_atlas_phase_data_with_denominator_bounds_with_catalog (g : SmoothMetric M)
    (p : ι → M) (r : ι → ℝ) (ψ : ι → M → ℝ)
    (hball : ∀ i, Metric.closedBall (coordinateCenter (p i)) (r i) ⊆ coordinateDomain (p i))
    (hψ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i))
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK : ∀ i, IsCompact (chartSupport (p i) (ψ i)))
    (hKU : ∀ i, chartSupport (p i) (ψ i) ⊆ Metric.ball (coordinateCenter (p i)) (r i))
    (hsquare : ∀ q, ∑ i, (ψ i q)^2 = 1)
    (R c A b : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ phaseStock : Finset PhaseBasis, ∃ weightStock : Finset ℝ,
    ∃ z₀ D C ε δ W κ : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ 1 ≤ C ∧
      0 < ε ∧ 0 < δ ∧ 0 < W ∧ 0 < κ ∧
      ∃ J : ℕ → ℝ, (∀ j, 1 ≤ J j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedBound (Metric.ball (coordinateCenter (p i)) (r i)) z 3 A (coordinateMap F (p i))) →
      (∀ i y, y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
        ‖firstJetPair (coordinateMap F (p i)) y‖ ≤ R ∧
        c ≤ NormalFrame.gramDet (firstJetPair (coordinateMap F (p i)) y).1
          (firstJetPair (coordinateMap F (p i)) y).2 ∧ b ≤ ‖realSecondTensor (coordinateMap F (p i)) y‖) →
      ∃ (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
        (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base) (w : AtlasCellPhase (ι := ι) → ℝ),
        (∀ i a, P i a ∈ phaseStock) ∧ (∀ a, w a ∈ weightStock) ∧
        (∑ i, ((s i).card : ℝ)) ≤ D/z^12 ∧
        (∀ i, chartSupport (p i) (ψ i) ⊆ coverRegion (s i) (z^6)) ∧
        (∀ i a j y, y ∈ coverRegion (s i) (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff (s i) (z^6) a) y‖ ≤ J j/z^(6*j)) ∧
        (∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) (z^6) a)) ∧
        (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 = 1) ∧
        (∀ i (a : {a // a ∈ s i}) j, ξ (i,a.val,j) = (P i a).ξ j ∧
          ‖(P i a).ξ j‖ ≤ C ∧ ‖(P i a).Q j‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ G, CoordinateJetBall p r z F G → ∀ i (a : {a // a ∈ s i}) y H',
          y ∈ tsupport (cutoff (z^6) a.val) → ‖H'-coordinateMetric g (p i) y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair (coordinateMap G (p i)) y).1
            (firstJetPair (coordinateMap G (p i)) y).2 ∧
          b/2 ≤ ‖realSecondTensor (coordinateMap G (p i)) y‖ ∧ ∀ j,
            ε/2 ≤ (P i a).Q j H' ∧
            (ε/4)*‖realSecondTensor (coordinateMap G (p i)) y‖ ≤
              ‖secondQuadratic (realSecondTensor (coordinateMap G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (realSecondTensor (coordinateMap G (p i)) y) ((P i a).ξ j)) ∧
        (∀ G, CoordinateJetBall p r z F G → AtlasPairMargins p ψ s (z^6) κ ξ w G) ∧
        AtlasMetricDecomposition g p ψ s P z w ∧
        AtlasPhaseDenominatorBounds p r ψ s P z F w ε b C W := by
  classical
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩ :=
    fixed_atlas_polynomial_metric_decomposition_with_catalog g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec⟩ :=
    hselect z hz hzsmall F hF hFb hFm
  refine ⟨s,P,ξ,w,hPstock,hwStock,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec,?_⟩
  intro G hG i a j q hq
  have hcoord : coordinateChart (p i) q ∈ tsupport (cutoff (z^6) a.val) :=
    normalizedCutoff_tsupport (s i) (z^6) a.val
      (refinedCutoff_tsupport_inner (p i) (hsource i) (s i) (z^6) a.val hq)
  have hp := hpoint G hG i a (coordinateChart (p i) q)
    (coordinateMetric g (p i) (coordinateChart (p i) q)) hcoord (by simpa using hδ.le)
  exact weighted_selected_denominators (atlasSecondTensor G (p i) q) ((P i a).ξ j)
    hε hb (zero_le_one.trans hC) hp.2.1 (hPB i a j).2.1
    (hw (i,a.val,j)).1 (hw (i,a.val,j)).2 (hp.2.2 j).2.1
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem fixed_atlas_phase_data_with_denominator_bounds (g : SmoothMetric M)
    (p : ι → M) (r : ι → ℝ) (ψ : ι → M → ℝ)
    (hball : ∀ i, Metric.closedBall (coordinateCenter (p i)) (r i) ⊆ coordinateDomain (p i))
    (hψ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (ψ i))
    (hcompact : ∀ i, HasCompactSupport (ψ i))
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hK : ∀ i, IsCompact (chartSupport (p i) (ψ i)))
    (hKU : ∀ i, chartSupport (p i) (ψ i) ⊆ Metric.ball (coordinateCenter (p i)) (r i))
    (hsquare : ∀ q, ∑ i, (ψ i q)^2 = 1)
    (R c A b : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ z₀ D C ε δ W κ : ℝ, 0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ 1 ≤ C ∧
      0 < ε ∧ 0 < δ ∧ 0 < W ∧ 0 < κ ∧
      ∃ J : ℕ → ℝ, (∀ j, 1 ≤ J j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ F : M → Space,
      ContMDiff planeModel spaceModel ∞ F →
      (∀ i, WeightedBound (Metric.ball (coordinateCenter (p i)) (r i)) z 3 A (coordinateMap F (p i))) →
      (∀ i y, y ∈ Metric.ball (coordinateCenter (p i)) (r i) →
        ‖firstJetPair (coordinateMap F (p i)) y‖ ≤ R ∧
        c ≤ NormalFrame.gramDet (firstJetPair (coordinateMap F (p i)) y).1
          (firstJetPair (coordinateMap F (p i)) y).2 ∧ b ≤ ‖realSecondTensor (coordinateMap F (p i)) y‖) →
      ∃ (s : ι → Finset Index) (P : ∀ i, {a // a ∈ s i} → PhaseBasis)
        (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base) (w : AtlasCellPhase (ι := ι) → ℝ),
        (∑ i, ((s i).card : ℝ)) ≤ D/z^12 ∧
        (∀ i, chartSupport (p i) (ψ i) ⊆ coverRegion (s i) (z^6)) ∧
        (∀ i a j y, y ∈ coverRegion (s i) (z^6) →
          ‖iteratedFDeriv ℝ j (normalizedCutoff (s i) (z^6) a) y‖ ≤ J j/z^(6*j)) ∧
        (∀ i a, ContMDiff planeModel 𝓘(ℝ) ∞ (refinedCutoff (p i) (ψ i) (s i) (z^6) a)) ∧
        (∀ q, ∑ i, ∑ a ∈ s i, (refinedCutoff (p i) (ψ i) (s i) (z^6) a q)^2 = 1) ∧
        (∀ i (a : {a // a ∈ s i}) j, ξ (i,a.val,j) = (P i a).ξ j ∧
          ‖(P i a).ξ j‖ ≤ C ∧ ‖(P i a).Q j‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ G, CoordinateJetBall p r z F G → ∀ i (a : {a // a ∈ s i}) y H',
          y ∈ tsupport (cutoff (z^6) a.val) → ‖H'-coordinateMetric g (p i) y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair (coordinateMap G (p i)) y).1
            (firstJetPair (coordinateMap G (p i)) y).2 ∧
          b/2 ≤ ‖realSecondTensor (coordinateMap G (p i)) y‖ ∧ ∀ j,
            ε/2 ≤ (P i a).Q j H' ∧
            (ε/4)*‖realSecondTensor (coordinateMap G (p i)) y‖ ≤
              ‖secondQuadratic (realSecondTensor (coordinateMap G (p i)) y) (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
            Good (realSecondTensor (coordinateMap G (p i)) y) ((P i a).ξ j)) ∧
        (∀ G, CoordinateJetBall p r z F G → AtlasPairMargins p ψ s (z^6) κ ξ w G) ∧
        AtlasMetricDecomposition g p ψ s P z w ∧
        AtlasPhaseDenominatorBounds p r ψ s P z F w ε b C W := by
  obtain ⟨phaseStock,weightStock,z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,hselect⟩ :=
    fixed_atlas_phase_data_with_denominator_bounds_with_catalog g p r ψ hball hψ hcompact hsource hK hKU hsquare R c A b hc hA hb
  refine ⟨z₀,D,C,ε,δ,W,κ,hz₀,hz₀1,hD,hC,hε,hδ,hW,hκ,J,hJ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  obtain ⟨s,P,ξ,w,_,_,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec,hden⟩ :=
    hselect z hz hzsmall F hF hFb hFm
  exact ⟨s,P,ξ,w,hcard,hcover,hder,hsm,hsq,hPB,hw,hpoint,hpair,hdec,hden⟩
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates Set
lemma phase_square_partition_decomposition {ι : Type*} [Fintype ι]
    (P : ι → PhaseBasis) (χ : ι → ℝ) (hχ : ∑ a, (χ a)^2 = 1)
    (H : PhaseMean.Tensor) :
    ∑ a, ∑ i : Fin 3, ((χ a)^2 * (P a).Q i H) • covectorSquare ((P a).ξ i) = H := by
  calc
    _ = ∑ a, (χ a)^2 • H := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = (χ a)^2 • ∑ i : Fin 3, (P a).Q i H • covectorSquare ((P a).ξ i) := by
          rw [Finset.smul_sum]
          simp only [mul_smul]
        _ = (χ a)^2 • H := by rw [(P a).decomposition H]
    _ = (∑ a, (χ a)^2) • H := Finset.sum_smul.symm
    _ = H := by rw [hχ,one_smul]
lemma weighted_phase_coefficient_lower (P : PhaseBasis) (w : Fin 3 → ℝ)
    {W ε : ℝ} (hε : 0 < ε) (hW : 0 < W)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ W) (H : PhaseMean.Tensor) (i : Fin 3)
    (hQ : ε/2 ≤ P.Q i H) :
    (ε/2)/W^2 ≤ (P.weighted w (fun j => ne_of_gt (zero_lt_one.trans_le (hw j).1))).Q i H := by
  have hwi : 0 < w i := zero_lt_one.trans_le (hw i).1
  have hwsq : (w i)^2 ≤ W^2 := pow_le_pow_left₀ hwi.le (hw i).2 2
  change (ε/2)/W^2 ≤ (w i)^(-2 : ℤ) * P.Q i H
  rw [zpow_neg,zpow_ofNat]
  calc
    (ε/2)/W^2 ≤ (ε/2)/(w i)^2 :=
      (div_le_div_iff₀ (sq_pos_of_pos hW) (sq_pos_of_pos hwi)).mpr
        (mul_le_mul_of_nonneg_left hwsq (half_pos hε).le)
    _ ≤ P.Q i H/(w i)^2 := div_le_div_of_nonneg_right hQ (sq_nonneg _)
    _ = ((w i)^2)⁻¹ * P.Q i H := by rw [div_eq_mul_inv,mul_comm]
theorem compact_coordinate_polynomial_phase_data {T : Set PhaseMean.Tensor}
    (hT : IsCompact T) (hT0 : ∀ H ∈ T, 0 < H 0)
    (hTd : ∀ H ∈ T, 0 < H 0*H 2-(H 1)^2)
    {K U : Set Base} (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hconv : Convex ℝ U) (R c A b L : ℝ)
    (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 < b) (hL : 0 ≤ L) :
    ∃ z₀ D C W ε δ κ : ℝ, ∃ J : ℕ → ℝ,
      0 < z₀ ∧ z₀ ≤ 1 ∧ 0 < D ∧ 1 ≤ C ∧ 0 < W ∧ 0 < ε ∧ 0 < δ ∧ 0 < κ ∧ (∀ j, 1 ≤ J j) ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ →
      ∀ F : RField 4, ContDiffOn ℝ ∞ F U → WeightedBound U z 3 A F →
        (∀ p ∈ U, ‖firstJetPair F p‖ ≤ R ∧
          c ≤ NormalFrame.gramDet (firstJetPair F p).1 (firstJetPair F p).2 ∧ b ≤ ‖realSecondTensor F p‖) →
      ∀ H : Base → PhaseMean.Tensor, (∀ p ∈ U, H p ∈ T) →
        (∀ x ∈ U, ∀ y ∈ U, ‖H y-H x‖ ≤ L*‖y-x‖) →
      ∃ (s : Finset PhaseGrid.Index) (P : {a // a ∈ s} → PhaseBasis)
        (w : {a // a ∈ s} × Fin 3 → ℝ),
        (s.card : ℝ) ≤ D/z^12 ∧ IsOpen (PhaseGrid.coverRegion s (z^6)) ∧
        K ⊆ PhaseGrid.coverRegion s (z^6) ∧ PhaseGrid.coverRegion s (z^6) ⊆ U ∧
        (∀ a i, ‖(P a).ξ i‖ ≤ C ∧ ‖(P a).Q i‖ ≤ C) ∧
        (∀ a, 1 ≤ w a ∧ w a ≤ W) ∧
        (∀ a, ContDiffOn ℝ ∞ (PhaseGrid.normalizedCutoff s (z^6) a) (PhaseGrid.coverRegion s (z^6))) ∧
        (∀ a j x, x ∈ PhaseGrid.coverRegion s (z^6) →
          ‖iteratedFDeriv ℝ j (PhaseGrid.normalizedCutoff s (z^6) a) x‖ ≤ J j / z^(6*j)) ∧
        (∀ x ∈ PhaseGrid.coverRegion s (z^6), ∑ a ∈ s, (PhaseGrid.normalizedCutoff s (z^6) a x)^2 = 1) ∧
        (∀ a ∈ s, tsupport (PhaseGrid.normalizedCutoff s (z^6) a) ⊆ U) ∧
        (∀ a y G H', y ∈ tsupport (PhaseGrid.normalizedCutoff s (z^6) a.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 → ‖H'-H y‖ ≤ δ →
          c/2 ≤ NormalFrame.gramDet (firstJetPair G y).1 (firstJetPair G y).2 ∧
          b/2 ≤ ‖realSecondTensor G y‖ ∧ ∀ i, ε/2 ≤ (P a).Q i H' ∧
            (ε/4)*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y) (-((P a).ξ i).2,((P a).ξ i).1)‖ ∧
            Good (realSecondTensor G y) ((P a).ξ i)) ∧
        (∀ a d y G, a ≠ d → y ∈ tsupport (PhaseGrid.normalizedCutoff s (z^6) a.1.val) →
          y ∈ tsupport (PhaseGrid.normalizedCutoff s (z^6) d.1.val) →
          ‖firstJetPair F y-firstJetPair G y‖ ≤ z^4 →
          ‖secondJetTriple F y-secondJetTriple G y‖ ≤ z^4 →
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2).1)‖ ∧
          κ*‖realSecondTensor G y‖ ≤ ‖secondQuadratic (realSecondTensor G y)
            (-(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).2,(w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2).1)‖ ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2+w d • (P d.1).ξ d.2) ∧
          Good (realSecondTensor G y) (w a • (P a.1).ξ a.2-w d • (P d.1).ξ d.2)) := by
  obtain ⟨ε,C,δ,z₁,W,κ,hε,hC,hδ,hz₁,hz₁1,hW,hκ,hphases⟩ :=
    actual_polynomial_grid_phases hT hT0 hTd R c A b L hc hA hb hL
  obtain ⟨z₂,D,J,hz₂,hz₂1,hD,hJ,hpart⟩ :=
    PhaseGrid.compact_polynomial_square_partition hKc hU hKU
  refine ⟨min z₁ z₂,D,C,W,ε,δ,κ,J,lt_min hz₁ hz₂,
    (min_le_left _ _).trans hz₁1,hD,hC,hW,hε,hδ,hκ,hJ,?_⟩
  intro z hz hzsmall F hF hFb hmetric H hH hHLip
  obtain ⟨s,hcard,hopen,hinner,houter,hsub,hsmooth,hderiv,hsquares,hsupp⟩ :=
    hpart z hz (hzsmall.trans (min_le_right _ _))
  obtain ⟨P,w,hPB,hw,hpoint,hpair⟩ := hphases z hz (hzsmall.trans (min_le_left _ _))
    F U hU hconv hF hFb hmetric H hH hHLip s hsub
  refine ⟨s,P,w,hcard,hopen,hinner,houter,hPB,hw,hsmooth,hderiv,hsquares,hsupp,?_,?_⟩
  · intro a y G H' hy h1 h2 hH'
    exact hpoint a y G H' (PhaseGrid.normalizedCutoff_tsupport s (z^6) a.val hy) h1 h2 hH'
  · intro a d y G had hay hdy h1 h2
    exact hpair a d y G had (PhaseGrid.normalizedCutoff_tsupport s (z^6) a.1.val hay)
      (PhaseGrid.normalizedCutoff_tsupport s (z^6) d.1.val hdy) h1 h2
end ClosedSurfaceR4.PhaseGeometry
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m10 : Prop := ∀ {t : ℝ}, 0 < t → ∀ (k : ℕ), t ^ ((6 / 5 : ℝ) * (↑k + 1)) = (t ^ (6 / 5 : ℝ)) ^ (k + 1)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m10
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
