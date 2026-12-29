import OMAReductions.R_wpc_weak_cosmic_censorship_R1_H3_R1
import Mathlib

-- Step wpc-weak-cosmic-censorship.R1.H3.R1.H2:
-- An incoming null generator from the outer domain cannot meet the outgoing
-- null boundary at two distinct times.
-- Proof via:
-- 1. Lorentzian linear algebra (convexity of future timelike cone, null inner product).
-- 2. Global smooth future timelike vector field via partition of unity, Zorn maximal
--    inextendible integral curves, and acausality of the Cauchy hypersurface.
-- 3. Case 1 (transverse intersection): corner rounding into the chronological future
--    and single-chart causal perturbation + sSup propagation to contradict frontier membership.
-- 4. Case 2 (collinear tangent): rescaled geodesic ODE uniqueness via Picard-Lindelof
--    backward to the initial Cauchy slice, contradicting acausality or disjoint boundaries.

namespace OMA.Proof_wpc_weak_cosmic_censorship_R1_H3_R1_H2

open OMA.S_wpc_weak_cosmic_censorship
open Set Filter MeasureTheory Topology Metric
open scoped Matrix BigOperators ContDiff

noncomputable section

section MinkowskiAlgebra

private lemma metricPair_eq_dotProduct_mulVec {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (v w : Fin n → ℝ) :
    metricPair g v w = dotProduct v (g *ᵥ w) := by
  unfold metricPair dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma metricPair_symm {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.IsSymm)
    (v w : Fin n → ℝ) : metricPair g v w = metricPair g w v := by
  unfold metricPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : g j i = g i j := congrFun (congrFun hg i) j
  rw [hji]
  ring

private lemma metricPair_add_left {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (v₁ v₂ w : Fin n → ℝ) :
    metricPair g (v₁ + v₂) w = metricPair g v₁ w + metricPair g v₂ w := by
  simp only [metricPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma metricPair_add_right {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (v w₁ w₂ : Fin n → ℝ) :
    metricPair g v (w₁ + w₂) = metricPair g v w₁ + metricPair g v w₂ := by
  simp only [metricPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma metricPair_smul_left {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (v w : Fin n → ℝ) :
    metricPair g (c • v) w = c * metricPair g v w := by
  simp only [metricPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma metricPair_smul_right {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (v w : Fin n → ℝ) :
    metricPair g v (c • w) = c * metricPair g v w := by
  simp only [metricPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma metricPair_zero_left {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    metricPair g 0 w = 0 := by
  simp [metricPair]

private lemma metricPair_conj {n : ℕ} (g J : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    metricPair (Jᵀ * g * J) v w = metricPair g (J *ᵥ v) (J *ᵥ w) := by
  rw [metricPair_eq_dotProduct_mulVec, metricPair_eq_dotProduct_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

private lemma ne_zero_of_metricPair_lt_zero {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ}
    {v w : Fin n → ℝ} (h : metricPair g v w < 0) : v ≠ 0 := by
  intro hv
  rw [hv, metricPair_zero_left] at h
  exact lt_irrefl 0 h

private def spatialDot (x y : E4) : ℝ :=
  x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private def spatialNormSq (x : E4) : ℝ :=
  x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private lemma spatialNormSq_nonneg (x : E4) : 0 ≤ spatialNormSq x := by
  unfold spatialNormSq
  positivity

private lemma spatialDot_sq_le (x y : E4) :
    (spatialDot x y) ^ 2 ≤ spatialNormSq x * spatialNormSq y := by
  have hlag : spatialNormSq x * spatialNormSq y - (spatialDot x y) ^ 2 =
      (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2 +
      (x 2 * y 3 - x 3 * y 2) ^ 2 := by
    unfold spatialNormSq spatialDot
    ring
  nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1),
    sq_nonneg (x 1 * y 3 - x 3 * y 1),
    sq_nonneg (x 2 * y 3 - x 3 * y 2)]

private lemma metricPair_minkowski (x y : E4) :
    metricPair minkowskiMatrix x y = -(x 0 * y 0) + spatialDot x y := by
  simp [metricPair, minkowskiMatrix, spatialDot, Fin.sum_univ_four]
  ring

private lemma metricPair_minkowski_self (x : E4) :
    metricPair minkowskiMatrix x x = -(x 0 ^ 2) + spatialNormSq x := by
  rw [metricPair_minkowski]
  unfold spatialDot spatialNormSq
  ring

private lemma lorentzian_det_ne_zero {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsLorentzianMatrix g) : g.det ≠ 0 := by
  obtain ⟨_, P, _, hP⟩ := hg
  have hdet := congrArg Matrix.det hP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hm : minkowskiMatrix.det = -1 := by
    simp [minkowskiMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
  rw [hm] at hdet
  intro h0
  rw [h0, mul_zero, zero_mul] at hdet
  norm_num at hdet

private lemma exists_pos_minkowski_frame {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsLorentzianMatrix g) {τ : E4} (hτ : metricPair g τ τ < 0) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
      IsUnit P.det ∧ Pᵀ * g * P = minkowskiMatrix ∧ 0 < (P⁻¹ *ᵥ τ) 0 := by
  obtain ⟨_, P, hPunit, hPeq⟩ := hg
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  have hτ_eq : metricPair g τ τ = metricPair minkowskiMatrix (P⁻¹ *ᵥ τ) (P⁻¹ *ᵥ τ) := by
    rw [← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  rw [hτ_eq, metricPair_minkowski_self] at hτ
  have hne : (P⁻¹ *ᵥ τ) 0 ≠ 0 := by
    intro h0
    have := spatialNormSq_nonneg (P⁻¹ *ᵥ τ)
    rw [h0] at hτ
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨-P, ?_, ?_, ?_⟩
    · rw [Matrix.det_neg, Fintype.card_fin]
      simpa using hPunit
    · simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hPeq]
    · have hinv : (-P)⁻¹ = -P⁻¹ := by
        have h1 : (-P) * (-P⁻¹) = 1 := by simp [hPQ]
        have h2 : (-P)⁻¹ * (-P) = 1 := Matrix.nonsing_inv_mul (-P) (by
          rw [Matrix.det_neg, Fintype.card_fin]; simpa using hPunit)
        calc (-P)⁻¹ = (-P)⁻¹ * ((-P) * (-P⁻¹)) := by rw [h1, Matrix.mul_one]
          _ = ((-P)⁻¹ * (-P)) * (-P⁻¹) := by rw [Matrix.mul_assoc]
          _ = -P⁻¹ := by rw [h2, Matrix.one_mul]
      rw [hinv, Matrix.neg_mulVec, Pi.neg_apply]
      linarith
  · exact ⟨P, hPunit, hPeq, hgt⟩

private lemma future_causal_coord0_pos {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hPunit : IsUnit P.det) (hPeq : Pᵀ * g * P = minkowskiMatrix)
    {τ v : E4} (hτ : metricPair g τ τ < 0) (hτ0 : 0 < (P⁻¹ *ᵥ τ) 0)
    (hvv : metricPair g v v ≤ 0) (hvτ : metricPair g v τ < 0) :
    0 < (P⁻¹ *ᵥ v) 0 := by
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  set x := P⁻¹ *ᵥ v
  set t := P⁻¹ *ᵥ τ
  have hxx : -(x 0 ^ 2) + spatialNormSq x ≤ 0 := by
    rw [← metricPair_minkowski_self, ← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ,
      Matrix.one_mulVec]
    exact hvv
  have htt : -(t 0 ^ 2) + spatialNormSq t < 0 := by
    rw [← metricPair_minkowski_self, ← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ,
      Matrix.one_mulVec]
    exact hτ
  have hxt : -(x 0 * t 0) + spatialDot x t < 0 := by
    rw [← metricPair_minkowski, ← hPeq, metricPair_conj]
    simp only [x, t, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    exact hvτ
  by_contra hle
  push Not at hle
  have hcs := spatialDot_sq_le x t
  have hsn_x := spatialNormSq_nonneg x
  have hsn_t := spatialNormSq_nonneg t
  rcases eq_or_lt_of_le hle with h0 | hneg
  · have hsn0 : spatialNormSq x = 0 := by rw [h0] at hxx; nlinarith
    rw [hsn0, zero_mul] at hcs
    have hd0 : spatialDot x t = 0 := by nlinarith [sq_nonneg (spatialDot x t)]
    rw [h0, hd0] at hxt
    linarith
  · have hprod : spatialNormSq x * spatialNormSq t < (x 0 * t 0) ^ 2 := by
      have h1 : spatialNormSq x ≤ x 0 ^ 2 := by linarith
      have h2 : spatialNormSq t < t 0 ^ 2 := by linarith
      have hx2 : 0 < x 0 ^ 2 := sq_pos_of_neg hneg
      have hmul1 : spatialNormSq x * spatialNormSq t ≤ x 0 ^ 2 * spatialNormSq t :=
        mul_le_mul_of_nonneg_right h1 hsn_t
      have hmul2 : x 0 ^ 2 * spatialNormSq t < x 0 ^ 2 * t 0 ^ 2 :=
        mul_lt_mul_of_pos_left h2 hx2
      nlinarith
    have hlt_sq : (spatialDot x t) ^ 2 < (x 0 * t 0) ^ 2 := lt_of_le_of_lt hcs hprod
    have hneg_prod : x 0 * t 0 < 0 := mul_neg_of_neg_of_pos hneg hτ0
    nlinarith

private lemma future_timelike_of_minkowski {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hPunit : IsUnit P.det) (hPeq : Pᵀ * g * P = minkowskiMatrix)
    {τ x : E4} (hτ : metricPair g τ τ < 0) (hτ0 : 0 < (P⁻¹ *ᵥ τ) 0)
    (hx0 : 0 < x 0) (hxs : spatialNormSq x < x 0 ^ 2) :
    metricPair g (P *ᵥ x) (P *ᵥ x) < 0 ∧ metricPair g (P *ᵥ x) τ < 0 := by
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  set t := P⁻¹ *ᵥ τ
  have htt : spatialNormSq t < t 0 ^ 2 := by
    have h1 : metricPair minkowskiMatrix t t < 0 := by
      rw [← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      exact hτ
    rw [metricPair_minkowski_self] at h1
    linarith
  constructor
  · rw [← metricPair_conj, hPeq, metricPair_minkowski_self]
    linarith
  · have hpair : metricPair g (P *ᵥ x) τ = -(x 0 * t 0) + spatialDot x t := by
      rw [← metricPair_minkowski, ← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ,
        Matrix.one_mulVec]
    rw [hpair]
    have hcs := spatialDot_sq_le x t
    have hsn_x := spatialNormSq_nonneg x
    have hsn_t := spatialNormSq_nonneg t
    have hprod : spatialNormSq x * spatialNormSq t < (x 0 * t 0) ^ 2 := by
      have h1 : spatialNormSq x * spatialNormSq t ≤ x 0 ^ 2 * spatialNormSq t :=
        mul_le_mul_of_nonneg_right hxs.le hsn_t
      have h2 : x 0 ^ 2 * spatialNormSq t < x 0 ^ 2 * t 0 ^ 2 :=
        mul_lt_mul_of_pos_left htt (sq_pos_of_pos hx0)
      nlinarith
    have hpos : 0 < x 0 * t 0 := mul_pos hx0 hτ0
    nlinarith

private lemma convex_futureTimelikeCone {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsLorentzianMatrix g) {τ : E4} (hτ : metricPair g τ τ < 0) :
    Convex ℝ {v : E4 | metricPair g v v < 0 ∧ metricPair g v τ < 0} := by
  obtain ⟨P, hPunit, hPeq, hτ0⟩ := exists_pos_minkowski_frame hg hτ
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  intro v hv w hw a b ha hb hab
  set x := P⁻¹ *ᵥ v
  set y := P⁻¹ *ᵥ w
  have hx0 : 0 < x 0 := future_causal_coord0_pos hPunit hPeq hτ hτ0 hv.1.le hv.2
  have hy0 : 0 < y 0 := future_causal_coord0_pos hPunit hPeq hτ hτ0 hw.1.le hw.2
  have hxs : spatialNormSq x < x 0 ^ 2 := by
    have : metricPair minkowskiMatrix x x < 0 := by
      rw [← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      exact hv.1
    rw [metricPair_minkowski_self] at this
    linarith
  have hys : spatialNormSq y < y 0 ^ 2 := by
    have : metricPair minkowskiMatrix y y < 0 := by
      rw [← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      exact hw.1
    rw [metricPair_minkowski_self] at this
    linarith
  set z : E4 := a • x + b • y
  have hz_eq : P *ᵥ z = a • v + b • w := by
    dsimp [z, x, y]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec, Matrix.one_mulVec]
  have hz0 : 0 < z 0 := by
    change 0 < a * x 0 + b * y 0
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hdot : spatialDot x y < x 0 * y 0 := by
    have hcs := spatialDot_sq_le x y
    have hsn_x := spatialNormSq_nonneg x
    have hsn_y := spatialNormSq_nonneg y
    have hprod : spatialNormSq x * spatialNormSq y < (x 0 * y 0) ^ 2 := by
      have h1 : spatialNormSq x * spatialNormSq y ≤ x 0 ^ 2 * spatialNormSq y :=
        mul_le_mul_of_nonneg_right hxs.le hsn_y
      have h2 : x 0 ^ 2 * spatialNormSq y < x 0 ^ 2 * y 0 ^ 2 :=
        mul_lt_mul_of_pos_left hys (sq_pos_of_pos hx0)
      nlinarith
    have hpos : 0 < x 0 * y 0 := mul_pos hx0 hy0
    nlinarith
  have hzs : spatialNormSq z < z 0 ^ 2 := by
    have h1 : spatialNormSq z =
        a ^ 2 * spatialNormSq x + 2 * a * b * spatialDot x y + b ^ 2 * spatialNormSq y := by
      dsimp [z, spatialNormSq, spatialDot]
      ring
    have h2 : z 0 ^ 2 = a ^ 2 * x 0 ^ 2 + 2 * a * b * (x 0 * y 0) + b ^ 2 * y 0 ^ 2 := by
      dsimp [z]; ring
    rw [h1, h2]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith [sq_pos_of_pos ha', mul_nonneg ha hb]
  rw [← hz_eq]
  exact future_timelike_of_minkowski hPunit hPeq hτ hτ0 hz0 hzs

private lemma future_null_pair_le_zero_or_collinear {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsLorentzianMatrix g) {τ v w : E4} (hτ : metricPair g τ τ < 0)
    (hvv : metricPair g v v = 0) (hvτ : metricPair g v τ < 0)
    (hww : metricPair g w w = 0) (hwτ : metricPair g w τ < 0) :
    metricPair g v w < 0 ∨ ∃ c : ℝ, 0 < c ∧ v = c • w := by
  obtain ⟨P, hPunit, hPeq, hτ0⟩ := exists_pos_minkowski_frame hg hτ
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  set x := P⁻¹ *ᵥ v
  set y := P⁻¹ *ᵥ w
  have hx0 : 0 < x 0 := future_causal_coord0_pos hPunit hPeq hτ hτ0 hvv.le hvτ
  have hy0 : 0 < y 0 := future_causal_coord0_pos hPunit hPeq hτ hτ0 hww.le hwτ
  have hxs : spatialNormSq x = x 0 ^ 2 := by
    have : metricPair minkowskiMatrix x x = 0 := by
      rw [← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      exact hvv
    rw [metricPair_minkowski_self] at this
    linarith
  have hys : spatialNormSq y = y 0 ^ 2 := by
    have : metricPair minkowskiMatrix y y = 0 := by
      rw [← hPeq, metricPair_conj, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      exact hww
    rw [metricPair_minkowski_self] at this
    linarith
  have hpair : metricPair g v w = -(x 0 * y 0) + spatialDot x y := by
    rw [← metricPair_minkowski, ← hPeq, metricPair_conj, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec, Matrix.one_mulVec]
  have hcs := spatialDot_sq_le x y
  rw [hxs, hys] at hcs
  have hle : spatialDot x y ≤ x 0 * y 0 := by nlinarith [mul_pos hx0 hy0]
  rcases lt_or_eq_of_le hle with hlt | heq
  · left; linarith
  · right
    let c : ℝ := x 0 / y 0
    have hc : 0 < c := div_pos hx0 hy0
    refine ⟨c, hc, ?_⟩
    have hdiff_sq : (x 1 - c * y 1) ^ 2 + (x 2 - c * y 2) ^ 2 + (x 3 - c * y 3) ^ 2 = 0 := by
      have hexp : (x 1 - c * y 1) ^ 2 + (x 2 - c * y 2) ^ 2 + (x 3 - c * y 3) ^ 2 =
          spatialNormSq x - 2 * c * spatialDot x y + c ^ 2 * spatialNormSq y := by
        unfold spatialNormSq spatialDot; ring
      rw [hexp, hxs, hys, heq]
      dsimp [c]
      field_simp [hy0.ne']
      ring
    have h1 : x 1 = c * y 1 := by
      have : (x 1 - c * y 1) ^ 2 = 0 := by
        linarith only [hdiff_sq, sq_nonneg (x 1 - c * y 1), sq_nonneg (x 2 - c * y 2), sq_nonneg (x 3 - c * y 3)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have h2 : x 2 = c * y 2 := by
      have : (x 2 - c * y 2) ^ 2 = 0 := by
        linarith only [hdiff_sq, sq_nonneg (x 1 - c * y 1), sq_nonneg (x 2 - c * y 2), sq_nonneg (x 3 - c * y 3)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have h3 : x 3 = c * y 3 := by
      have : (x 3 - c * y 3) ^ 2 = 0 := by
        linarith only [hdiff_sq, sq_nonneg (x 1 - c * y 1), sq_nonneg (x 2 - c * y 2), sq_nonneg (x 3 - c * y 3)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have h0 : x 0 = c * y 0 := by dsimp [c]; field_simp [hy0.ne']
    have hxy : x = c • y := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    calc v = P *ᵥ x := by dsimp [x]; rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      _ = P *ᵥ (c • y) := by rw [hxy]
      _ = c • (P *ᵥ y) := by rw [Matrix.mulVec_smul]
      _ = c • w := by dsimp [y]; rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]

end MinkowskiAlgebra

section SmoothChartsAndCalculus

private lemma smoothChart_contDiffOn_trans {S : SmoothLorentzianSpacetime}
    {e₁ e₂ : OpenPartialHomeomorph S.carrier E4}
    (he₁ : e₁ ∈ smoothCharts E4 S.carrier) (he₂ : e₂ ∈ smoothCharts E4 S.carrier) :
    ContDiffOn ℝ ⊤ (fun x => e₂ (e₁.symm x)) (e₁.symm.trans e₂).source := by
  have hcomp := IsManifold.compatible_of_mem_maximalAtlas he₁ he₂
  simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, OpenPartialHomeomorph.trans_source, Function.comp_def] using hcomp.1

private lemma smoothChart_contDiffAt_trans {S : SmoothLorentzianSpacetime}
    {e₁ e₂ : OpenPartialHomeomorph S.carrier E4}
    (he₁ : e₁ ∈ smoothCharts E4 S.carrier) (he₂ : e₂ ∈ smoothCharts E4 S.carrier)
    {p : S.carrier} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    ContDiffAt ℝ ⊤ (fun x => e₂ (e₁.symm x)) (e₁ p) := by
  have hmem : e₁ p ∈ (e₁.symm.trans e₂).source :=
    ⟨e₁.map_source hp₁, by simpa [OpenPartialHomeomorph.symm_symm, e₁.left_inv hp₁] using hp₂⟩
  exact (smoothChart_contDiffOn_trans he₁ he₂).contDiffAt
    ((e₁.symm.trans e₂).open_source.mem_nhds hmem)

private lemma jacobian_mulVec_eq_fderiv {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F x) (v : Fin n → ℝ) :
    jacobian F x *ᵥ v = fderiv ℝ F x v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  have hcoord : fderiv ℝ (fun y => F y i) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (fderiv ℝ F x) := by
    have h1 : HasFDerivAt (fun y => F y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (fderiv ℝ F x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
    exact h1.fderiv
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, jacobian, Matrix.of_apply, partialDeriv,
    Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hcoord,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma jacobian_comp_mulVec {S : SmoothLorentzianSpacetime}
    {e₁ e₂ e₃ : OpenPartialHomeomorph S.carrier E4}
    (he₁ : e₁ ∈ smoothCharts E4 S.carrier)
    (he₂ : e₂ ∈ smoothCharts E4 S.carrier)
    (he₃ : e₃ ∈ smoothCharts E4 S.carrier)
    {p : S.carrier} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) (hp₃ : p ∈ e₃.source)
    (v : E4) :
    jacobian (fun x => e₃ (e₁.symm x)) (e₁ p) *ᵥ v =
      jacobian (fun x => e₃ (e₂.symm x)) (e₂ p) *ᵥ
        (jacobian (fun x => e₂ (e₁.symm x)) (e₁ p) *ᵥ v) := by
  have hd12 : DifferentiableAt ℝ (fun x => e₂ (e₁.symm x)) (e₁ p) :=
    (smoothChart_contDiffAt_trans he₁ he₂ hp₁ hp₂).differentiableAt (by simp)
  have hd23 : DifferentiableAt ℝ (fun x => e₃ (e₂.symm x)) (e₂ p) :=
    (smoothChart_contDiffAt_trans he₂ he₃ hp₂ hp₃).differentiableAt (by simp)
  have hd13 : DifferentiableAt ℝ (fun x => e₃ (e₁.symm x)) (e₁ p) :=
    (smoothChart_contDiffAt_trans he₁ he₃ hp₁ hp₃).differentiableAt (by simp)
  rw [jacobian_mulVec_eq_fderiv hd13, jacobian_mulVec_eq_fderiv hd12,
    jacobian_mulVec_eq_fderiv hd23]
  have hev : (fun x => e₃ (e₁.symm x)) =ᶠ[nhds (e₁ p)]
      ((fun y => e₃ (e₂.symm y)) ∘ (fun x => e₂ (e₁.symm x))) := by
    have hmem : e₁ p ∈ (e₁.symm.trans e₂).source :=
      ⟨e₁.map_source hp₁, by simpa [OpenPartialHomeomorph.symm_symm, e₁.left_inv hp₁] using hp₂⟩
    filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hmem] with x hx
    simp only [Function.comp_apply]
    have hx2 : e₁.symm x ∈ e₂.source := by simpa [OpenPartialHomeomorph.symm_symm] using hx.2
    rw [e₂.left_inv hx2]
  have hfeq : fderiv ℝ (fun x => e₃ (e₁.symm x)) (e₁ p) =
      fderiv ℝ ((fun y => e₃ (e₂.symm y)) ∘ (fun x => e₂ (e₁.symm x))) (e₁ p) :=
    hev.fderiv_eq
  rw [hfeq, fderiv_comp (e₁ p) (by simpa [e₁.left_inv hp₁] using hd23) hd12]
  simp [e₁.left_inv hp₁]

private lemma deriv_chart_comp {S : SmoothLorentzianSpacetime}
    {e₁ e₂ : OpenPartialHomeomorph S.carrier E4}
    (he₁ : e₁ ∈ smoothCharts E4 S.carrier) (he₂ : e₂ ∈ smoothCharts E4 S.carrier)
    {γ : ℝ → S.carrier} {t : ℝ} {v : E4}
    (hγc : ContinuousAt γ t) (hp₁ : γ t ∈ e₁.source) (hp₂ : γ t ∈ e₂.source)
    (hd : HasDerivAt (fun s => e₁ (γ s)) v t) :
    HasDerivAt (fun s => e₂ (γ s))
      (jacobian (fun x => e₂ (e₁.symm x)) (e₁ (γ t)) *ᵥ v) t := by
  have hf : DifferentiableAt ℝ (fun x => e₂ (e₁.symm x)) (e₁ (γ t)) :=
    (smoothChart_contDiffAt_trans he₁ he₂ hp₁ hp₂).differentiableAt (by simp)
  rw [jacobian_mulVec_eq_fderiv hf]
  have hcomp : HasDerivAt ((fun x => e₂ (e₁.symm x)) ∘ (fun s => e₁ (γ s)))
      (fderiv ℝ (fun x => e₂ (e₁.symm x)) (e₁ (γ t)) v) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hd
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hγc.preimage_mem_nhds (e₁.open_source.mem_nhds hp₁)] with s hs
  simp only [Function.comp_apply]
  rw [e₁.left_inv hs]

private lemma metricPair_chart_compat {S : SmoothLorentzianSpacetime}
    {e₁ e₂ : OpenPartialHomeomorph S.carrier E4}
    (he₁ : e₁ ∈ smoothCharts E4 S.carrier) (he₂ : e₂ ∈ smoothCharts E4 S.carrier)
    {p : S.carrier} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) (v w : E4) :
    metricPair (S.metric e₂ (e₂ p))
      (jacobian (fun x => e₂ (e₁.symm x)) (e₁ p) *ᵥ v)
      (jacobian (fun x => e₂ (e₁.symm x)) (e₁ p) *ᵥ w) =
    metricPair (S.metric e₁ (e₁ p)) v w := by
  rw [← metricPair_conj, ← S.compat e₁ he₁ e₂ he₂ p ⟨hp₁, hp₂⟩]

private lemma metricPair_tau_chart_compat {S : SmoothLorentzianSpacetime}
    (τ : TimeOrientation S) {e₁ e₂ : OpenPartialHomeomorph S.carrier E4}
    (he₁ : e₁ ∈ smoothCharts E4 S.carrier) (he₂ : e₂ ∈ smoothCharts E4 S.carrier)
    {p : S.carrier} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) (v : E4) :
    metricPair (S.metric e₂ (e₂ p))
      (jacobian (fun x => e₂ (e₁.symm x)) (e₁ p) *ᵥ v) (τ.vec e₂ (e₂ p)) =
    metricPair (S.metric e₁ (e₁ p)) v (τ.vec e₁ (e₁ p)) := by
  rw [τ.compat e₁ he₁ e₂ he₂ p ⟨hp₁, hp₂⟩]
  exact metricPair_chart_compat he₁ he₂ hp₁ hp₂ v (τ.vec e₁ (e₁ p))

private lemma contDiffOn_partialDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x => partialDeriv f i x) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  exact hfd.clm_apply contDiffOn_const

private lemma contDiffOn_matrix_det {n : ℕ} {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  have hfun : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A x (σ i) i := by
    ext x
    rw [Matrix.det_apply']
  rw [hfun]
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → (Fin n → ℝ) → ℝ),
      (∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) → ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, f i x) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using contDiffOn_const
    | insert a s ha ih =>
      intro f hf
      have : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [this]
      exact (hf a (Finset.mem_insert_self a s)).mul (ih f fun i hi => hf i (Finset.mem_insert_of_mem hi))
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (hprod Finset.univ (fun i x => A x (σ i) i) fun i _ => hA (σ i) i)

private lemma contDiffOn_metric_inv (S : SmoothLorentzianSpacetime)
    {e : OpenPartialHomeomorph S.carrier E4} (he : e ∈ smoothCharts E4 S.carrier)
    (k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (S.metric e x)⁻¹ k l) e.target := by
  have hms : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => S.metric e x i j) e.target :=
    fun i j => (S.metric_smooth e he i j).of_le le_top
  have hdet : ContDiffOn ℝ ∞ (fun x => (S.metric e x).det) e.target :=
    contDiffOn_matrix_det hms
  have hdet_ne : ∀ x ∈ e.target, (S.metric e x).det ≠ 0 :=
    fun x hx => lorentzian_det_ne_zero (S.lorentzian e he x hx)
  have hadj : ContDiffOn ℝ ∞ (fun x => (S.metric e x).adjugate k l) e.target := by
    have hfun : (fun x => (S.metric e x).adjugate k l) =
        fun x => ((S.metric e x).updateRow l (Pi.single k (1 : ℝ))).det := by
      ext x
      exact Matrix.adjugate_apply (S.metric e x) k l
    rw [hfun]
    refine contDiffOn_matrix_det fun i j => ?_
    by_cases hil : i = l
    · subst hil
      have heq : (fun x : E4 => (S.metric e x).updateRow i (Pi.single k (1 : ℝ)) i j) =
          fun _ : E4 => (Pi.single k (1 : ℝ) : E4) j := by
        ext x; simp [Matrix.updateRow_apply]
      rw [heq]; exact contDiffOn_const
    · have heq : (fun x : E4 => (S.metric e x).updateRow l (Pi.single k (1 : ℝ)) i j) =
          fun x : E4 => S.metric e x i j := by
        ext x; simp [Matrix.updateRow_apply, hil]
      rw [heq]; exact hms i j
  have hinv_eq : EqOn (fun x => (S.metric e x)⁻¹ k l)
      (fun x => ((S.metric e x).det)⁻¹ * (S.metric e x).adjugate k l) e.target := by
    intro x hx
    dsimp only
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((hdet.inv hdet_ne).mul hadj).congr hinv_eq

private lemma contDiffOn_christoffel (S : SmoothLorentzianSpacetime)
    {e : OpenPartialHomeomorph S.carrier E4} (he : e ∈ smoothCharts E4 S.carrier)
    (k i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => christoffel (S.metric e) x k i j) e.target := by
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => ?_)
  refine (contDiffOn_metric_inv S he k l).mul ?_
  have h1 := contDiffOn_partialDeriv e.open_target ((S.metric_smooth e he j l).of_le le_top) i
  have h2 := contDiffOn_partialDeriv e.open_target ((S.metric_smooth e he i l).of_le le_top) j
  have h3 := contDiffOn_partialDeriv e.open_target ((S.metric_smooth e he i j).of_le le_top) l
  exact (h1.add h2).sub h3

private lemma hasDerivWithinAt_Iic_of_tendsto_deriv {f f' : ℝ → E4} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hlim : Tendsto f' (nhdsWithin b (Iio b)) (nhds (f' b))) :
    HasDerivWithinAt f (f' b) (Iic b) b := by
  rw [hasDerivWithinAt_pi]
  intro k
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim_k : Tendsto (fun t => f' t k) (nhdsWithin b (Iio b)) (nhds (f' b k)) :=
    (continuous_apply k).continuousAt.tendsto.comp hlim
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_k ⊢
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hlim_k ε hε
  refine ⟨min δ (b - a), lt_min hδpos (sub_pos.mpr hab), fun t ht hdist => ?_⟩
  have hlt : t < b := lt_of_le_of_ne ht.1 ht.2
  have ha_lt : a < t := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hdist
    linarith [min_le_right δ (b - a)]
  have hfc_k : ContinuousOn (fun s => f s k) (Icc t b) :=
    ((continuous_apply k).comp_continuousOn hfc).mono (Icc_subset_Icc_left ha_lt.le)
  have hfd_k : ∀ s ∈ Ioo t b, HasDerivAt (fun r => f r k) (f' s k) s := fun s hs =>
    (hasDerivAt_pi.mp (hfd s ⟨ha_lt.trans hs.1, hs.2⟩)) k
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => f s k) (fun s => f' s k)
    hlt hfc_k hfd_k
  have hsl_eq : slope (fun s => f s k) b t = f' ξ k := by
    rw [slope_def_field, hslope]
    have hne : t - b ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hne' : b - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hne, hne']
    ring
  rw [hsl_eq]
  refine hδ hξ.2 ?_
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hdist
  linarith [min_le_left δ (b - a), hξ.1]

private lemma hasDerivWithinAt_Ici_of_tendsto_deriv {f f' : ℝ → E4} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hlim : Tendsto f' (nhdsWithin a (Ioi a)) (nhds (f' a))) :
    HasDerivWithinAt f (f' a) (Ici a) a := by
  rw [hasDerivWithinAt_pi]
  intro k
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim_k : Tendsto (fun t => f' t k) (nhdsWithin a (Ioi a)) (nhds (f' a k)) :=
    (continuous_apply k).continuousAt.tendsto.comp hlim
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_k ⊢
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hlim_k ε hε
  refine ⟨min δ (b - a), lt_min hδpos (sub_pos.mpr hab), fun t ht hdist => ?_⟩
  have hgt : a < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
  have ht_lt : t < b := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hdist
    linarith [min_le_right δ (b - a)]
  have hfc_k : ContinuousOn (fun s => f s k) (Icc a t) :=
    ((continuous_apply k).comp_continuousOn hfc).mono (Icc_subset_Icc_right ht_lt.le)
  have hfd_k : ∀ s ∈ Ioo a t, HasDerivAt (fun r => f r k) (f' s k) s := fun s hs =>
    (hasDerivAt_pi.mp (hfd s ⟨hs.1, hs.2.trans ht_lt⟩)) k
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => f s k) (fun s => f' s k)
    hgt hfc_k hfd_k
  have hsl_eq : slope (fun s => f s k) a t = f' ξ k := by
    rw [slope_def_field, hslope]
  rw [hsl_eq]
  refine hδ hξ.1 ?_
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hdist
  linarith [min_le_left δ (b - a), hξ.2]

end SmoothChartsAndCalculus

section GlobalTimelikeFieldAndAcausality

private structure SmoothTimelikeField (S : SmoothLorentzianSpacetime) (τ : TimeOrientation S) where
  vec : OpenPartialHomeomorph S.carrier E4 → E4 → E4
  smooth : ∀ e ∈ smoothCharts E4 S.carrier, ContDiffOn ℝ ∞ (vec e) e.target
  timelike : ∀ e ∈ smoothCharts E4 S.carrier, ∀ x ∈ e.target,
    metricPair (S.metric e x) (vec e x) (vec e x) < 0 ∧
    metricPair (S.metric e x) (vec e x) (τ.vec e x) < 0
  compat : ∀ e₁ ∈ smoothCharts E4 S.carrier, ∀ e₂ ∈ smoothCharts E4 S.carrier,
    ∀ p ∈ e₁.source ∩ e₂.source,
      vec e₂ (e₂ p) = jacobian (fun x => e₂ (e₁.symm x)) (e₁ p) *ᵥ vec e₁ (e₁ p)

private lemma exists_smoothTimelikeField (S : SmoothLorentzianSpacetime) (τ : TimeOrientation S) :
    Nonempty (SmoothTimelikeField S τ) := by
  letI : LocallyCompactSpace S.carrier := ChartedSpace.locallyCompactSpace E4 S.carrier
  letI : SigmaCompactSpace S.carrier := sigmaCompactSpace_of_locallyCompact_secondCountable
  letI : IsManifold (modelWithCornersSelf ℝ E4) ∞ S.carrier := IsManifold.of_le le_top
  -- Around each `p : S.carrier`, pick an open neighborhood `U p ⊆ (chartAt E4 p).source`
  -- where the constant vector `v p = τ.vec (chartAt E4 p) (chartAt E4 p p)` stays strictly future timelike.
  have hloc (p : S.carrier) : ∃ U : Set S.carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt E4 p).source ∧
      ∀ q ∈ U,
        let ep := chartAt E4 p
        let vp := τ.vec ep (ep p)
        metricPair (S.metric ep (ep q)) vp vp < 0 ∧
        metricPair (S.metric ep (ep q)) vp (τ.vec ep (ep q)) < 0 := by
    let ep := chartAt E4 p
    have hep : ep ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas p
    let vp := τ.vec ep (ep p)
    have hp_src : p ∈ ep.source := mem_chart_source E4 p
    have hp_tgt : ep p ∈ ep.target := ep.map_source hp_src
    have hcont1 : ContinuousOn (fun x => metricPair (S.metric ep x) vp vp) ep.target :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (continuousOn_const.mul ((S.metric_smooth ep hep i j).continuousOn)).mul continuousOn_const
    have hcont2 : ContinuousOn (fun x => metricPair (S.metric ep x) vp (τ.vec ep x)) ep.target :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (continuousOn_const.mul ((S.metric_smooth ep hep i j).continuousOn)).mul
          ((continuous_apply j).comp_continuousOn (τ.cont ep hep))
    have hneg : metricPair (S.metric ep (ep p)) vp vp < 0 := τ.timelike ep hep (ep p) hp_tgt
    have h1 : ∀ᶠ x in nhds (ep p), metricPair (S.metric ep x) vp vp < 0 :=
      (hcont1.continuousAt (ep.open_target.mem_nhds hp_tgt)).eventually (Iio_mem_nhds hneg)
    have h2 : ∀ᶠ x in nhds (ep p), metricPair (S.metric ep x) vp (τ.vec ep x) < 0 :=
      (hcont2.continuousAt (ep.open_target.mem_nhds hp_tgt)).eventually (Iio_mem_nhds hneg)
    obtain ⟨V, hVsub, hVopen, hpV⟩ :=
      _root_.mem_nhds_iff.mp (Filter.inter_mem (ep.open_target.mem_nhds hp_tgt) (Filter.inter_mem h1 h2))
    let U : Set S.carrier := ep.source ∩ ep ⁻¹' V
    have hUopen : IsOpen U := ep.isOpen_inter_preimage hVopen
    refine ⟨U, hUopen, ⟨hp_src, hpV⟩, inter_subset_left, fun q hq => ?_⟩
    exact (hVsub hq.2).2
  choose U hUopen hpU hUsub hUtl using hloc
  obtain ⟨ρ, hρsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ E4) isClosed_univ U hUopen (fun p _ => mem_iUnion_of_mem p (hpU p))
  -- Define `W e x` via pushforward of the local constant future-timelike vectors.
  let pushLoc (e : OpenPartialHomeomorph S.carrier E4) (p : S.carrier) (x : E4) : E4 :=
    let ep := chartAt E4 p
    jacobian (fun y => e (ep.symm y)) (ep (e.symm x)) *ᵥ τ.vec ep (ep p)
  let W (e : OpenPartialHomeomorph S.carrier E4) (x : E4) : E4 :=
    ∑ᶠ p : S.carrier, ρ p (e.symm x) • pushLoc e p x
  have hW_smooth : ∀ e ∈ smoothCharts E4 S.carrier, ContDiffOn ℝ ∞ (W e) e.target := by
    intro e he x hx
    have hq_src : e.symm x ∈ e.source := e.map_target hx
    obtain ⟨N, hN_nhds, hN_fin⟩ := ρ.locallyFinite (e.symm x)
    let F : Finset S.carrier := hN_fin.toFinset
    have hev_eq : W e =ᶠ[nhds x] fun y => ∑ p ∈ F, ρ p (e.symm y) • pushLoc e p y := by
      have hpre : e.symm ⁻¹' N ∈ nhds x :=
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)).preimage_mem_nhds hN_nhds
      filter_upwards [hpre] with y hy
      dsimp [W]
      refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
      have hρ_ne : ρ p (e.symm y) ≠ 0 := fun h0 => hp (by simp [h0])
      exact hN_fin.mem_toFinset.mpr ⟨e.symm y, hρ_ne, hy⟩
    refine ContDiffAt.contDiffWithinAt ?_
    refine (ContDiffAt.sum fun p _ => ?_).congr_of_eventuallyEq hev_eq
    by_cases hmem : e.symm x ∈ tsupport (ρ p)
    · have hqU : e.symm x ∈ U p := hρsub p hmem
      have hep : chartAt E4 p ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas p
      have hq_ep : e.symm x ∈ (chartAt E4 p).source := hUsub p hqU
      -- Smoothness of `y ↦ ρ p (e.symm y)` at `x`.
      have hρ_at : ContDiffAt ℝ ∞ (fun y => ρ p (e.symm y)) x := by
        have hmd := (ρ p).contMDiff (e.symm x)
        have he_inf : e ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ E4) ∞ S.carrier :=
          IsManifold.maximalAtlas_subset_of_le le_top he
        have hiff := (contMDiffAt_iff_of_mem_maximalAtlas he_inf
          (IsManifold.chart_mem_maximalAtlas (ρ p (e.symm x))) hq_src
          (mem_chart_source ℝ _)).mp hmd
        simpa [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          range_id, contDiffWithinAt_univ, chartAt_self_eq,
          Function.comp_def, e.right_inv hx] using hiff.2
      -- Smoothness of `y ↦ pushLoc e p y` at `x`.
      have hpush_at : ContDiffAt ℝ ∞ (pushLoc e p) x := by
        let ep := chartAt E4 p
        have htrans1 : ContDiffAt ℝ ∞ (fun y => ep (e.symm y)) x := by
          have h := (smoothChart_contDiffAt_trans he hep hq_src hq_ep).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ⊤)
          rwa [e.right_inv hx] at h
        have htrans2_on : ContDiffOn ℝ ∞ (fun z => e (ep.symm z)) (ep.symm.trans e).source :=
          (smoothChart_contDiffOn_trans hep he).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ⊤)
        have hz_mem : ep (e.symm x) ∈ (ep.symm.trans e).source :=
          ⟨ep.map_source hq_ep, by simpa [OpenPartialHomeomorph.symm_symm, ep.left_inv hq_ep] using hq_src⟩
        have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (fun z => e (ep.symm z))) (ep (e.symm x)) :=
          (htrans2_on.fderiv_of_isOpen (ep.symm.trans e).open_source (by simp)).contDiffAt
            ((ep.symm.trans e).open_source.mem_nhds hz_mem)
        have hjac_at : ContDiffAt ℝ ∞
            (fun y => fderiv ℝ (fun z => e (ep.symm z)) (ep (e.symm y)) (τ.vec ep (ep p))) x :=
          (hfd.comp x htrans1).clm_apply contDiffAt_const
        refine hjac_at.congr_of_eventuallyEq ?_
        have hev_mem : ∀ᶠ y in nhds x, ep (e.symm y) ∈ (ep.symm.trans e).source :=
          htrans1.continuousAt.preimage_mem_nhds ((ep.symm.trans e).open_source.mem_nhds hz_mem)
        filter_upwards [hev_mem] with y hy
        dsimp [pushLoc]
        have hd : DifferentiableAt ℝ (fun z => e (ep.symm z)) (ep (e.symm y)) :=
          (htrans2_on.contDiffAt ((ep.symm.trans e).open_source.mem_nhds hy)).differentiableAt (by simp)
        exact jacobian_mulVec_eq_fderiv hd (τ.vec ep (ep p))
      exact hρ_at.smul hpush_at
    · have hzero : (fun y => ρ p (e.symm y) • pushLoc e p y) =ᶠ[nhds x] fun _ => 0 := by
        have hopen : IsOpen (tsupport (ρ p))ᶜ := isClosed_closure.isOpen_compl
        have hpre : e.symm ⁻¹' (tsupport (ρ p))ᶜ ∈ nhds x :=
          (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)).preimage_mem_nhds
            (hopen.mem_nhds hmem)
        filter_upwards [hpre] with y hy
        have h0 : ρ p (e.symm y) = 0 := by
          by_contra hne
          exact hy (subset_tsupport _ hne)
        simp [h0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hW_tl : ∀ e ∈ smoothCharts E4 S.carrier, ∀ x ∈ e.target,
      metricPair (S.metric e x) (W e x) (W e x) < 0 ∧
      metricPair (S.metric e x) (W e x) (τ.vec e x) < 0 := by
    intro e he x hx
    have hq_src : e.symm x ∈ e.source := e.map_target hx
    have hconv := convex_futureTimelikeCone (S.lorentzian e he x hx) (τ.timelike e he x hx)
    have hmem := ρ.finsum_smul_mem_convex (g := fun p q => pushLoc e p (e q))
      (x := e.symm x) (mem_univ _) (fun p hp => by
        have hqU : e.symm x ∈ U p := hρsub p (subset_tsupport _ hp)
        have hq_ep : e.symm x ∈ (chartAt E4 p).source := hUsub p hqU
        have hep : chartAt E4 p ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas p
        have htl := hUtl p (e.symm x) hqU
        have h1 := metricPair_chart_compat hep he hq_ep hq_src
          (τ.vec (chartAt E4 p) ((chartAt E4 p) p)) (τ.vec (chartAt E4 p) ((chartAt E4 p) p))
        have h2 := metricPair_tau_chart_compat τ hep he hq_ep hq_src
          (τ.vec (chartAt E4 p) ((chartAt E4 p) p))
        rw [e.right_inv hx] at h1 h2
        exact ⟨by simpa [pushLoc, e.right_inv hx, h1] using htl.1,
          by simpa [pushLoc, e.right_inv hx, h2] using htl.2⟩) hconv
    simpa [W, e.right_inv hx] using hmem
  have hW_compat : ∀ e₁ ∈ smoothCharts E4 S.carrier, ∀ e₂ ∈ smoothCharts E4 S.carrier,
      ∀ p ∈ e₁.source ∩ e₂.source,
        W e₂ (e₂ p) = jacobian (fun x => e₂ (e₁.symm x)) (e₁ p) *ᵥ W e₁ (e₁ p) := by
    intro e₁ he₁ e₂ he₂ p ⟨hp₁, hp₂⟩
    obtain ⟨N, hN_nhds, hN_fin⟩ := ρ.locallyFinite p
    let F : Finset S.carrier := hN_fin.toFinset
    have hsupp1 : Function.support (fun q : S.carrier => ρ q p • pushLoc e₁ q (e₁ p)) ⊆ F := by
      intro q hq
      have hne : ρ q p ≠ 0 := fun h0 => hq (by simp [h0])
      exact hN_fin.mem_toFinset.mpr ⟨p, hne, mem_of_mem_nhds hN_nhds⟩
    have hsupp2 : Function.support (fun q : S.carrier => ρ q p • pushLoc e₂ q (e₂ p)) ⊆ F := by
      intro q hq
      have hne : ρ q p ≠ 0 := fun h0 => hq (by simp [h0])
      exact hN_fin.mem_toFinset.mpr ⟨p, hne, mem_of_mem_nhds hN_nhds⟩
    dsimp [W]
    rw [e₁.left_inv hp₁, e₂.left_inv hp₂,
      finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2]
    let J := jacobian (fun x => e₂ (e₁.symm x)) (e₁ p)
    have hlin : J *ᵥ (∑ q ∈ F, ρ q p • pushLoc e₁ q (e₁ p)) =
        ∑ q ∈ F, ρ q p • (J *ᵥ pushLoc e₁ q (e₁ p)) := by
      change Matrix.mulVecLin J (∑ q ∈ F, ρ q p • pushLoc e₁ q (e₁ p)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul]; rfl
    rw [hlin]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hρ0 : ρ q p = 0
    · simp [hρ0]
    · have hpq : p ∈ (chartAt E4 q).source := hUsub q (hρsub q (subset_tsupport _ hρ0))
      have heq : chartAt E4 q ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas q
      congr 1
      dsimp [pushLoc, J]
      rw [e₁.left_inv hp₁, e₂.left_inv hp₂]
      exact jacobian_comp_mulVec heq he₁ he₂ hpq hp₁ hp₂ _
  exact ⟨⟨W, hW_smooth, hW_tl, hW_compat⟩⟩

/-- Integral curves of `W` starting at `q₀`, canonicalized outside `dom` to form a `PartialOrder`. -/
private structure IntCurve {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    (W : SmoothTimelikeField S τ) (q₀ : S.carrier) where
  dom : Set ℝ
  curve : ℝ → S.carrier
  open_dom : IsOpen dom
  conn_dom : Set.OrdConnected dom
  zero_mem : (0 : ℝ) ∈ dom
  at_zero : curve 0 = q₀
  cont : ContinuousOn curve dom
  is_sol : ∀ t ∈ dom, ∀ e ∈ smoothCharts E4 S.carrier, curve t ∈ e.source →
    HasDerivAt (fun s => e (curve s)) (W.vec e (e (curve t))) t
  canon : ∀ t ∉ dom, curve t = q₀

private instance {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    (W : SmoothTimelikeField S τ) (q₀ : S.carrier) :
    PartialOrder (IntCurve W q₀) where
  le c₁ c₂ := c₁.dom ⊆ c₂.dom ∧ EqOn c₁.curve c₂.curve c₁.dom
  le_refl c := ⟨Subset.rfl, eqOn_refl _ _⟩
  le_trans _ _ _ h12 h23 := ⟨h12.1.trans h23.1, fun t ht => (h12.2 ht).trans (h23.2 (h12.1 ht))⟩
  le_antisymm c₁ c₂ h12 h21 := by
    have hdom : c₁.dom = c₂.dom := Subset.antisymm h12.1 h21.1
    have hcur : c₁.curve = c₂.curve := by
      funext t
      by_cases ht : t ∈ c₁.dom
      · exact h12.2 ht
      · rw [c₁.canon t ht, c₂.canon t (hdom ▸ ht)]
    cases c₁; cases c₂; simp only at hdom hcur; subst hdom; subst hcur; rfl

private lemma local_intCurve {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    (W : SmoothTimelikeField S τ) (q₀ : S.carrier) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → S.carrier,
      γ t₀ = q₀ ∧ ContinuousOn γ (Ioo (t₀ - ε) (t₀ + ε)) ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ e ∈ smoothCharts E4 S.carrier, γ t ∈ e.source →
        HasDerivAt (fun s => e (γ s)) (W.vec e (e (γ t))) t := by
  let e₀ := chartAt E4 q₀
  have he₀ : e₀ ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas q₀
  have hq₀ : q₀ ∈ e₀.source := mem_chart_source E4 q₀
  have hx₀ : e₀ q₀ ∈ e₀.target := e₀.map_source hq₀
  have hcd : ContDiffAt ℝ 1 (W.vec e₀) (e₀ q₀) :=
    ((W.smooth e₀ he₀).contDiffAt (e₀.open_target.mem_nhds hx₀)).of_le (by simp)
  obtain ⟨α, hα0, ε₁, hε₁, hαd⟩ := hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hαc : ContinuousAt α t₀ :=
    (hαd t₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp
    (hαc.preimage_mem_nhds (e₀.open_target.mem_nhds (by rwa [hα0])))
  let ε := min ε₁ δ
  have hεpos : 0 < ε := lt_min hε₁ hδpos
  let γ : ℝ → S.carrier := fun t => e₀.symm (α t)
  have hα_in : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), α t ∈ e₀.target := by
    intro t ht
    refine hδball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε₁ δ]
  refine ⟨ε, hεpos, γ, by dsimp [γ]; rw [hα0, e₀.left_inv hq₀], ?_, ?_⟩
  · have hα_cont : ContinuousOn α (Ioo (t₀ - ε) (t₀ + ε)) := fun t ht =>
      (hαd t ⟨by linarith [ht.1, min_le_left ε₁ δ], by linarith [ht.2, min_le_left ε₁ δ]⟩).continuousAt.continuousWithinAt
    exact e₀.continuousOn_symm.comp hα_cont hα_in
  · intro t ht e he hγe
    have hαt : α t ∈ e₀.target := hα_in t ht
    have hγe0 : γ t ∈ e₀.source := e₀.map_target hαt
    have hγc : ContinuousAt γ t :=
      (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hαt)).comp
        (hαd t ⟨by linarith [ht.1, min_le_left ε₁ δ], by linarith [ht.2, min_le_left ε₁ δ]⟩).continuousAt
    have hd0 : HasDerivAt (fun s => e₀ (γ s)) (W.vec e₀ (e₀ (γ t))) t := by
      have hev : (fun s => e₀ (γ s)) =ᶠ[nhds t] α := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        dsimp [γ]
        exact e₀.right_inv (hα_in s hs)
      have h1 := hαd t ⟨by linarith [ht.1, min_le_left ε₁ δ], by linarith [ht.2, min_le_left ε₁ δ]⟩
      rw [show e₀ (γ t) = α t by dsimp [γ]; exact e₀.right_inv hαt]
      exact h1.congr_of_eventuallyEq hev
    have hcomp := deriv_chart_comp he₀ he hγc hγe0 hγe hd0
    rwa [← W.compat e₀ he₀ e he (γ t) ⟨hγe0, hγe⟩] at hcomp

private lemma isFutureCurveOn_of_intCurve {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    (W : SmoothTimelikeField S τ) {q₀ : S.carrier} (c : IntCurve W q₀) :
    IsFutureCurveOn S τ false c.dom c.curve := by
  refine ⟨⟨0, c.zero_mem⟩, c.conn_dom, c.cont, fun e he => ?_⟩
  let J := c.dom ∩ c.curve ⁻¹' e.source
  have hJ_open : IsOpen J := by
    obtain ⟨U, hUopen, hUeq⟩ := continuousOn_iff'.mp c.cont e.source e.open_source
    have hJeq : J = U ∩ c.dom := by dsimp only [J]; rw [inter_comm]; exact hUeq
    rw [hJeq]
    exact hUopen.inter c.open_dom
  refine ⟨?_, ?_⟩
  · -- `LocallyLipschitzOn J (e ∘ c.curve)` via bounded derivative on a compact closed ball.
    intro t ht
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hJ_open t ht
    have hIcc_sub : Icc (t - δ / 2) (t + δ / 2) ⊆ J := fun s hs => by
      refine hδball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hcont_d : ContinuousOn (fun s => W.vec e (e (c.curve s))) (Icc (t - δ / 2) (t + δ / 2)) := by
      have hc1 : ContinuousOn (fun s => e (c.curve s)) (Icc (t - δ / 2) (t + δ / 2)) :=
        e.continuousOn.comp (c.cont.mono (hIcc_sub.trans inter_subset_left))
          (fun s hs => (hIcc_sub hs).2)
      exact (W.smooth e he).continuousOn.comp hc1 (fun s hs => e.map_source (hIcc_sub hs).2)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
    let K : NNReal := ⟨max C 0, le_max_right _ _⟩
    refine ⟨K, Icc (t - δ / 2) (t + δ / 2), nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    intro x hx y hy
    have hpair (a b : ℝ) (hab : a ≤ b) (ha : a ∈ Icc (t - δ / 2) (t + δ / 2))
        (hb : b ∈ Icc (t - δ / 2) (t + δ / 2)) :
        ‖e (c.curve b) - e (c.curve a)‖ ≤ (K : ℝ) * (b - a) := by
      have hsub : Icc a b ⊆ Icc (t - δ / 2) (t + δ / 2) := fun s hs =>
        ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
      exact norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs => (c.is_sol s (hIcc_sub (hsub hs)).1 e he (hIcc_sub (hsub hs)).2).hasDerivWithinAt)
        (fun s hs => (hC s (hsub (Ico_subset_Icc_self hs))).trans (le_max_left C 0))
        b (right_mem_Icc.mpr hab)
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    have hle : ‖e (c.curve x) - e (c.curve y)‖ ≤ (K : ℝ) * |x - y| := by
      rcases le_total x y with hxy | hyx
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
        exact hpair x y hxy hx hy
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hpair y x hyx hy hx
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    calc ENNReal.ofReal ‖e (c.curve x) - e (c.curve y)‖
        ≤ ENNReal.ofReal ((K : ℝ) * |x - y|) := ENNReal.ofReal_le_ofReal hle
      _ = (K : ENNReal) * ENNReal.ofReal |x - y| := by
          rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_coe_nnreal]
  · refine ae_restrict_of_forall_mem hJ_open.measurableSet fun t ht => ?_
    have hd := c.is_sol t ht.1 e he ht.2
    have htl := W.timelike e he (e (c.curve t)) (e.map_source ht.2)
    refine ⟨hd.differentiableAt, ?_, ?_⟩
    · rw [hd.deriv]; exact htl.2
    · rw [hd.deriv]; exact htl.1.le

private lemma exists_maximal_intCurve {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    (W : SmoothTimelikeField S τ) (q₀ : S.carrier) :
    ∃ c : IntCurve W q₀,
      IsPastInextendible S c.dom c.curve ∧ IsFutureInextendible S c.dom c.curve := by
  classical
  -- Base element from `local_intCurve` at `t₀ = 0`.
  obtain ⟨ε₀, hε₀, γ₀, hγ₀0, hγ₀c, hγ₀d⟩ := local_intCurve W q₀ 0
  have hγ₀c' : ContinuousOn γ₀ (Ioo (-ε₀) ε₀) := by simpa using hγ₀c
  let c₀ : IntCurve W q₀ :=
    { dom := Ioo (-ε₀) ε₀
      curve := fun t => if t ∈ Ioo (-ε₀) ε₀ then γ₀ t else q₀
      open_dom := isOpen_Ioo
      conn_dom := ordConnected_Ioo
      zero_mem := ⟨by linarith, by linarith⟩
      at_zero := by rw [if_pos ⟨by linarith, by linarith⟩, hγ₀0]
      cont := hγ₀c'.congr fun t ht => if_pos ht
      is_sol := fun t ht e he hmem => by
        have hmem' : γ₀ t ∈ e.source := by rwa [if_pos ht] at hmem
        have hd := hγ₀d t (by simpa using ht) e he hmem'
        have hev : (fun s => e (if s ∈ Ioo (-ε₀) ε₀ then γ₀ s else q₀)) =ᶠ[nhds t]
            fun s => e (γ₀ s) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          rw [if_pos hs]
        rw [if_pos ht]
        exact hd.congr_of_eventuallyEq hev
      canon := fun t ht => if_neg ht }
  -- Apply Zorn's lemma to obtain a maximal `IntCurve W q₀`.
  have hzorn : ∃ m ∈ (Set.univ : Set (IntCurve W q₀)), c₀ ≤ m ∧
      ∀ a ∈ (Set.univ : Set (IntCurve W q₀)), m ≤ a → a ≤ m := by
    suffices hchain_ub : ∀ C ⊆ (Set.univ : Set (IntCurve W q₀)), IsChain (· ≤ ·) C → C.Nonempty →
        ∃ ub ∈ (Set.univ : Set (IntCurve W q₀)), ∀ c ∈ C, c ≤ ub by
      obtain ⟨m, hcm, hmax⟩ := zorn_le_nonempty₀ Set.univ
        (fun C hCs hC c₁ hc₁ => hchain_ub C hCs hC ⟨c₁, hc₁⟩) c₀ (mem_univ _)
      exact ⟨m, mem_univ _, hcm, fun a _ hma => hmax.2 (mem_univ a) hma⟩
    intro C _ hC hCne
    let U : Set ℝ := ⋃ c ∈ C, c.dom
    have hUopen : IsOpen U := isOpen_biUnion fun c _ => c.open_dom
    have hUconn : Set.OrdConnected U := by
      refine ⟨fun x hx y hy z hz => ?_⟩
      obtain ⟨c₁, hc₁, hx₁⟩ := mem_iUnion₂.mp hx
      obtain ⟨c₂, hc₂, hy₂⟩ := mem_iUnion₂.mp hy
      rcases hC.total hc₁ hc₂ with h12 | h21
      · exact mem_biUnion hc₂ (c₂.conn_dom.out (h12.1 hx₁) hy₂ hz)
      · exact mem_biUnion hc₁ (c₁.conn_dom.out hx₁ (h21.1 hy₂) hz)
    obtain ⟨c₁, hc₁⟩ := hCne
    have h0U : (0 : ℝ) ∈ U := mem_biUnion hc₁ c₁.zero_mem
    let γ : ℝ → S.carrier := fun t =>
      if h : ∃ c ∈ C, t ∈ c.dom then h.choose.curve t else q₀
    have hagree (c : IntCurve W q₀) (hc : c ∈ C) : EqOn γ c.curve c.dom := by
      intro t ht
      have hex : ∃ c' ∈ C, t ∈ c'.dom := ⟨c, hc, ht⟩
      dsimp [γ]
      rw [dif_pos hex]
      rcases hC.total hex.choose_spec.1 hc with h1 | h2
      · exact h1.2 hex.choose_spec.2
      · exact (h2.2 ht).symm
    let ub : IntCurve W q₀ :=
      { dom := U
        curve := γ
        open_dom := hUopen
        conn_dom := hUconn
        zero_mem := h0U
        at_zero := by rw [hagree c₁ hc₁ c₁.zero_mem, c₁.at_zero]
        cont := fun t ht => by
          obtain ⟨c, hc, htc⟩ := mem_iUnion₂.mp ht
          have hev : γ =ᶠ[nhds t] c.curve := by
            filter_upwards [c.open_dom.mem_nhds htc] with s hs
            exact hagree c hc hs
          exact ((c.cont.continuousAt (c.open_dom.mem_nhds htc)).congr hev.symm).continuousWithinAt
        is_sol := fun t ht e he hmem => by
          obtain ⟨c, hc, htc⟩ := mem_iUnion₂.mp ht
          have hmem' : c.curve t ∈ e.source := by rwa [← hagree c hc htc]
          have hd := c.is_sol t htc e he hmem'
          have hev : (fun s => e (γ s)) =ᶠ[nhds t] fun s => e (c.curve s) := by
            filter_upwards [c.open_dom.mem_nhds htc] with s hs
            rw [hagree c hc hs]
          simpa [hagree c hc htc] using hd.congr_of_eventuallyEq hev
        canon := fun t ht => by
          dsimp [γ]
          rw [dif_neg]
          rintro ⟨c, hc, htc⟩
          exact ht (mem_biUnion hc htc) }
    exact ⟨ub, mem_univ _, fun c hc => ⟨subset_biUnion_of_mem hc, (hagree c hc).symm⟩⟩
  obtain ⟨m, -, -, hmax⟩ := hzorn
  refine ⟨m, ?_, ?_⟩
  · -- Prove `IsPastInextendible S m.dom m.curve`.
    rintro ⟨qstar, hlim⟩
    let e := chartAt E4 qstar
    have he : e ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas qstar
    have hqs : qstar ∈ e.source := mem_chart_source E4 qstar
    have hqt : e qstar ∈ e.target := e.map_source hqs
    have hw_ne : W.vec e (e qstar) ≠ 0 :=
      ne_zero_of_metricPair_lt_zero (W.timelike e he (e qstar) hqt).2
    by_cases hbb : BddBelow m.dom
    · -- Finite past endpoint `a = sInf m.dom < 0`: glue with local integral curve at `(qstar, a)`.
      let a := sInf m.dom
      have ha_le : a ≤ 0 := csInf_le hbb m.zero_mem
      have ha_not : a ∉ m.dom := by
        intro ham
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp m.open_dom a ham
        have hlt : a - r / 2 ∈ m.dom := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show a - r / 2 - a = -(r / 2) by ring, abs_neg, abs_of_pos (by positivity)]
          linarith)
        linarith [csInf_le hbb hlt]
      have ha_lt : a < 0 := lt_of_le_of_ne ha_le (fun h => ha_not (h ▸ m.zero_mem))
      have hIoc_sub : Ioc a 0 ⊆ m.dom := fun s hs => by
        obtain ⟨r, hr, hrs⟩ := (csInf_lt_iff hbb ⟨0, m.zero_mem⟩).mp hs.1
        exact m.conn_dom.out hr m.zero_mem ⟨hrs.le, hs.2⟩
      obtain ⟨ε, hε, α, hαa, hαc, hαd⟩ := local_intCurve W qstar a
      -- Extract local Lipschitz constant of `W.vec e` near `e qstar`.
      have hW_cd : ContDiffAt ℝ 1 (W.vec e) (e qstar) :=
        ((W.smooth e he).contDiffAt (e.open_target.mem_nhds hqt)).of_le (by simp)
      obtain ⟨K, N, hN_nhds, hLip⟩ := hW_cd.exists_lipschitzOnWith
      have hlim_a : Tendsto m.curve (nhdsWithin a m.dom) (nhds qstar) := by
        simpa [pastEnd, if_pos hbb, a] using hlim
      have hlim_e : Tendsto (fun t => e (m.curve t)) (nhdsWithin a m.dom) (nhds (e qstar)) :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hqs)).tendsto.comp hlim_a
      have hα_cont : ContinuousAt α a := hαc.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
      have hα_e : ContinuousAt (fun t => e (α t)) a :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds (by rwa [hαa]))).comp hα_cont
      have hmem1 : ∀ᶠ t in nhdsWithin a m.dom, m.curve t ∈ e.source ∧ e (m.curve t) ∈ N :=
        (hlim_a.eventually (e.open_source.mem_nhds hqs)).and (hlim_e.eventually hN_nhds)
      have hmem2 : ∀ᶠ t in nhds a, α t ∈ e.source ∧ e (α t) ∈ N :=
        (hα_cont.eventually (e.open_source.mem_nhds (by rwa [hαa]))).and
          (hα_e.eventually (by change N ∈ nhds (e (α a)); rwa [hαa]))
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp hmem1
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.eventually_nhds_iff.mp hmem2
      let δ := min (min δ₁ δ₂) (min (-a) ε) / 2
      have hδpos : 0 < δ := by
        dsimp [δ]
        have : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
        have : 0 < min (-a) ε := lt_min (by linarith) hε
        positivity
      have hδ_lt_neg : a + δ < 0 := by dsimp [δ]; linarith [min_le_right (min δ₁ δ₂) (min (-a) ε), min_le_left (-a) ε]
      have hδ_lt_ε : δ < ε := by dsimp [δ]; linarith [min_le_right (min δ₁ δ₂) (min (-a) ε), min_le_right (-a) ε]
      have hδ_lt1 : δ < δ₁ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) (min (-a) ε), min_le_left δ₁ δ₂]
      have hδ_lt2 : δ < δ₂ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) (min (-a) ε), min_le_right δ₁ δ₂]
      -- Define `f t = if t = a then e qstar else e (m.curve t)` on `Icc a (a + δ)` and apply `ODE_solution_unique_of_mem_Icc_right`.
      let f : ℝ → E4 := fun t => if t = a then e qstar else e (m.curve t)
      let g : ℝ → E4 := fun t => e (α t)
      have hIoc_δ : ∀ t ∈ Ioc a (a + δ), t ∈ m.dom ∧ m.curve t ∈ e.source ∧ e (m.curve t) ∈ N := by
        intro t ht
        have htm : t ∈ m.dom := hIoc_sub ⟨ht.1, ht.2.trans hδ_lt_neg.le⟩
        have hdist : dist t a < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          linarith [ht.2, hδ_lt1]
        have hs := hδ₁_spec ⟨hdist, htm⟩
        exact ⟨htm, hs.1, hs.2⟩
      have hα_δ : ∀ t ∈ Icc a (a + δ), t ∈ Ioo (a - ε) (a + ε) ∧ α t ∈ e.source ∧ e (α t) ∈ N := by
        intro t ht
        have hdist : dist t a < δ₂ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hδ_lt2]
        have hs := hδ₂_spec hdist
        exact ⟨⟨by linarith [ht.1, hε], by linarith [ht.2, hδ_lt_ε]⟩, hs.1, hs.2⟩
      have hf_cont : ContinuousOn f (Icc a (a + δ)) := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · have hten : Tendsto (fun s => e (m.curve s)) (nhdsWithin a (Ioi a)) (nhds (e qstar)) := by
            refine hlim_e.mono_left ?_
            rw [nhdsWithin_le_iff]
            filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : a < 0)))] with s hs
            exact hIoc_sub ⟨mem_Ioi.mp hs.1, (mem_Iio.mp hs.2).le⟩
          have hten2 : Tendsto f (nhdsWithin a (Icc a (a + δ))) (nhds (f a)) := by
            rw [Metric.tendsto_nhdsWithin_nhds] at hten ⊢
            intro r hr
            obtain ⟨ρ, hρ, hρs⟩ := hten r hr
            refine ⟨ρ, hρ, fun s hs hds => ?_⟩
            rcases eq_or_lt_of_le hs.1 with rfl | hsgt
            · simp [hr]
            · simpa [f, hsgt.ne'] using hρs hsgt hds
          exact hten2
        · have hev : f =ᶠ[nhds t] fun s => e (m.curve s) := by
            filter_upwards [Ioi_mem_nhds hgt] with s hs
            simp [f, (mem_Ioi.mp hs).ne']
          have htm := hIoc_δ t ⟨hgt, ht.2⟩
          have hct : ContinuousAt (fun s => e (m.curve s)) t :=
            (e.continuousOn.continuousAt (e.open_source.mem_nhds htm.2.1)).comp
              (m.cont.continuousAt (m.open_dom.mem_nhds htm.1))
          exact (hct.congr hev.symm).continuousWithinAt
      have hf_d : ∀ t ∈ Ico a (a + δ), HasDerivWithinAt f (W.vec e (f t)) (Ici t) t := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · have hf_oo : ∀ s ∈ Ioo a (a + δ), HasDerivAt f (W.vec e (f s)) s := fun s hs => by
            have htm := hIoc_δ s ⟨hs.1, hs.2.le⟩
            have hev : f =ᶠ[nhds s] fun r => e (m.curve r) := by
              filter_upwards [Ioi_mem_nhds hs.1] with r hr
              simp [f, (mem_Ioi.mp hr).ne']
            simpa [f, hs.1.ne'] using (m.is_sol s htm.1 e he htm.2.1).congr_of_eventuallyEq hev
          have hlim_d : Tendsto (fun s => W.vec e (f s)) (nhdsWithin a (Ioi a)) (nhds (W.vec e (f a))) := by
            have hWc : ContinuousAt (W.vec e) (e qstar) :=
              (W.smooth e he).continuousOn.continuousAt (e.open_target.mem_nhds hqt)
            have hf_lim : Tendsto f (nhdsWithin a (Ioi a)) (nhds (e qstar)) := by
              have h1 : Tendsto f (nhdsWithin a (Icc a (a + δ))) (nhds (f a)) := hf_cont a ⟨le_rfl, by linarith⟩
              have h2 : nhdsWithin a (Ioi a) ≤ nhdsWithin a (Icc a (a + δ)) := by
                rw [nhdsWithin_le_iff]
                filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : a < a + δ)))] with s hs
                exact ⟨hs.1.le, hs.2.le⟩
              simpa [f] using h1.mono_left h2
            simpa [Function.comp_def, f] using hWc.tendsto.comp hf_lim
          exact hasDerivWithinAt_Ici_of_tendsto_deriv (by linarith) hf_cont hf_oo hlim_d
        · have htm := hIoc_δ t ⟨hgt, ht.2.le⟩
          have hev : f =ᶠ[nhds t] fun s => e (m.curve s) := by
            filter_upwards [Ioi_mem_nhds hgt] with s hs
            simp [f, (mem_Ioi.mp hs).ne']
          have hsol : HasDerivAt f (W.vec e (f t)) t := by
            simpa [f, hgt.ne'] using (m.is_sol t htm.1 e he htm.2.1).congr_of_eventuallyEq hev
          exact hsol.hasDerivWithinAt
      have hg_cont : ContinuousOn g (Icc a (a + δ)) := fun t ht => by
        have h := hα_δ t ht
        exact ((e.continuousOn.continuousAt (e.open_source.mem_nhds h.2.1)).comp
          (hαc.continuousAt (Ioo_mem_nhds h.1.1 h.1.2))).continuousWithinAt
      have hg_d : ∀ t ∈ Ico a (a + δ), HasDerivWithinAt g (W.vec e (g t)) (Ici t) t := fun t ht => by
        have h := hα_δ t ⟨ht.1, ht.2.le⟩
        exact (hαd t h.1 e he h.2.1).hasDerivWithinAt
      have huniq : EqOn f g (Icc a (a + δ)) :=
        ODE_solution_unique_of_mem_Icc_right (v := fun _ => W.vec e) (s := fun _ => N)
          (fun _ _ => hLip) hf_cont hf_d
          (fun t ht => by
            rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · simpa [f] using mem_of_mem_nhds hN_nhds
            · simpa [f, hgt.ne'] using (hIoc_δ t ⟨hgt, ht.2.le⟩).2.2)
          hg_cont hg_d
          (fun t ht => (hα_δ t ⟨ht.1, ht.2.le⟩).2.2)
          (by simp [f, g, hαa])
      -- Build strict extension of `m` onto `m.dom ∪ Ioo (a - ε) (a + δ)`.
      have hagree_ov : ∀ t ∈ Ioo a (a + δ), m.curve t = α t := fun t ht => by
        have heq := huniq ⟨ht.1.le, ht.2.le⟩
        simp only [f, g, if_neg ht.1.ne'] at heq
        have h1 := (hIoc_δ t ⟨ht.1, ht.2.le⟩).2.1
        have h2 := (hα_δ t ⟨ht.1.le, ht.2.le⟩).2.1
        rw [← e.left_inv h1, ← e.left_inv h2, heq]
      let Uext := m.dom ∪ Ioo (a - ε) (a + δ)
      let γext : ℝ → S.carrier := fun t =>
        if t ∈ m.dom then m.curve t else if t ∈ Ioo (a - ε) (a + δ) then α t else q₀
      have hUext_conn : Set.OrdConnected Uext := by
        refine ⟨fun x hx y hy z hz => ?_⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact Or.inl (m.conn_dom.out hx hy hz)
        · rcases lt_or_ge z (a + δ) with hlt | hge
          · exact Or.inr ⟨by linarith [csInf_le hbb hx, hz.1], hlt⟩
          · exact False.elim (by linarith [hy.2, hz.2])
        · rcases lt_or_ge z (a + δ) with hlt | hge
          · exact Or.inr ⟨hx.1.trans_le hz.1, hlt⟩
          · have ha_mem : a + δ / 2 ∈ m.dom := hIoc_sub ⟨by linarith, by linarith⟩
            exact Or.inl (m.conn_dom.out ha_mem hy ⟨by linarith, hz.2⟩)
        · exact Or.inr (ordConnected_Ioo.out hx hy hz)
      have hev_m : ∀ t ∈ m.dom, γext =ᶠ[nhds t] m.curve := fun t ht => by
        filter_upwards [m.open_dom.mem_nhds ht] with s hs
        simp [γext, hs]
      have hev_α : ∀ t ∈ Ioo (a - ε) (a + δ), γext =ᶠ[nhds t] α := fun t ht => by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        dsimp [γext]
        by_cases hsm : s ∈ m.dom
        · rw [if_pos hsm]
          have hsa : a < s := lt_of_le_of_ne (csInf_le hbb hsm) (fun h => ha_not (h ▸ hsm))
          exact hagree_ov s ⟨hsa, hs.2⟩
        · rw [if_neg hsm, if_pos hs]
      let mext : IntCurve W q₀ :=
        { dom := Uext
          curve := γext
          open_dom := m.open_dom.union isOpen_Ioo
          conn_dom := hUext_conn
          zero_mem := Or.inl m.zero_mem
          at_zero := by simp [γext, m.zero_mem, m.at_zero]
          cont := fun t ht => by
            rcases ht with ht | ht
            · exact ((m.cont.continuousAt (m.open_dom.mem_nhds ht)).congr (hev_m t ht).symm).continuousWithinAt
            · exact ((hαc.continuousAt (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2, hδ_lt_ε]))).congr
                (hev_α t ht).symm).continuousWithinAt
          is_sol := fun t ht e' he' hmem => by
            rcases ht with ht | ht
            · have hmem' : m.curve t ∈ e'.source := by simpa [γext, ht] using hmem
              have hev : (fun s => e' (γext s)) =ᶠ[nhds t] fun s => e' (m.curve s) :=
                (hev_m t ht).mono fun s hs => congrArg e' hs
              simpa [γext, ht] using (m.is_sol t ht e' he' hmem').congr_of_eventuallyEq hev
            · have hα_eq : γext t = α t := (hev_α t ht).self_of_nhds
              have hmem' : α t ∈ e'.source := by rwa [← hα_eq]
              have hev : (fun s => e' (γext s)) =ᶠ[nhds t] fun s => e' (α s) :=
                (hev_α t ht).mono fun s hs => congrArg e' hs
              simpa [hα_eq] using
                (hαd t ⟨by linarith [ht.1], by linarith [ht.2, hδ_lt_ε]⟩ e' he' hmem').congr_of_eventuallyEq hev
          canon := fun t ht => by
            have h1 : t ∉ m.dom := fun h => ht (Or.inl h)
            have h2 : t ∉ Ioo (a - ε) (a + δ) := fun h => ht (Or.inr h)
            dsimp only [γext]; rw [if_neg h1, if_neg h2] }
      have hm_le : m ≤ mext := ⟨subset_union_left, fun t ht => by simp [mext, γext, ht]⟩
      have hback := hmax mext (mem_univ _) hm_le
      exact ha_not (hback.1 (Or.inr ⟨by linarith, by linarith⟩))
    · -- Unbounded past (`¬ BddBelow m.dom`): `Iic 0 ⊆ m.dom`, MVT contradiction.
      have hIic : Iic (0 : ℝ) ⊆ m.dom := fun s hs => by
        rw [bddBelow_def] at hbb
        push Not at hbb
        obtain ⟨r, hr, hrs⟩ := hbb s
        exact m.conn_dom.out hr m.zero_mem ⟨hrs.le, hs⟩
      have hne_k : ∃ k : Fin 4, W.vec e (e qstar) k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw_ne (funext hall)
      obtain ⟨k, hk⟩ := hne_k
      let δ := |W.vec e (e qstar) k| / 2
      have hδpos : 0 < δ := half_pos (abs_pos.mpr hk)
      have hlim_bot : Tendsto m.curve (atBot ⊓ principal m.dom) (nhds qstar) := by
        simpa [pastEnd, if_neg hbb] using hlim
      have hlim_e : Tendsto (fun t => e (m.curve t)) (atBot ⊓ principal m.dom) (nhds (e qstar)) :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hqs)).tendsto.comp hlim_bot
      have hW_cont : ContinuousAt (fun x => |W.vec e x k|) (e qstar) :=
        continuous_abs.continuousAt.comp
          ((continuous_apply k).continuousAt.comp
            ((W.smooth e he).continuousOn.continuousAt (e.open_target.mem_nhds hqt)))
      have hev1 : ∀ᶠ t in atBot ⊓ principal m.dom,
          m.curve t ∈ e.source ∧ |e (m.curve t) k - e qstar k| < 1 ∧ δ < |W.vec e (e (m.curve t)) k| := by
        refine (hlim_bot.eventually (e.open_source.mem_nhds hqs)).and ?_
        refine (hlim_e.eventually (((continuous_apply k).continuousAt.sub continuousAt_const).abs.eventually
          (Iio_mem_nhds (by simp : |e qstar k - e qstar k| < 1)))).and ?_
        exact (hW_cont.tendsto.comp hlim_e).eventually (Ioi_mem_nhds (by dsimp [δ]; linarith [abs_pos.mpr hk]))
      rw [Filter.eventually_inf_principal, Filter.eventually_atBot] at hev1
      obtain ⟨T₀, hT₀⟩ := hev1
      let T := min T₀ 0
      let L := 4 / δ
      have hLpos : 0 < L := by positivity
      have hfc_k : ContinuousOn (fun t => e (m.curve t) k) (Icc (T - L) T) := fun t ht => by
        have htm : t ∈ m.dom := hIic (ht.2.trans (min_le_right T₀ 0))
        have hts : m.curve t ∈ e.source := (hT₀ t (ht.2.trans (min_le_left T₀ 0)) htm).1
        exact ((continuous_apply k).continuousAt.comp
          ((e.continuousOn.continuousAt (e.open_source.mem_nhds hts)).comp
            (m.cont.continuousAt (m.open_dom.mem_nhds htm)))).continuousWithinAt
      have hfd_k : ∀ t ∈ Ioo (T - L) T,
          HasDerivAt (fun s => e (m.curve s) k) (W.vec e (e (m.curve t)) k) t := fun t ht => by
        have htm : t ∈ m.dom := hIic (ht.2.le.trans (min_le_right T₀ 0))
        have hts : m.curve t ∈ e.source := (hT₀ t (ht.2.le.trans (min_le_left T₀ 0)) htm).1
        exact (hasDerivAt_pi.mp (m.is_sol t htm e he hts)) k
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => e (m.curve t) k)
        (fun t => W.vec e (e (m.curve t)) k) (by linarith) hfc_k hfd_k
      have hξ_spec := hT₀ ξ (hξ.2.le.trans (min_le_left T₀ 0)) (hIic (hξ.2.le.trans (min_le_right T₀ 0)))
      have hT_spec := hT₀ T (min_le_left T₀ 0) (hIic (min_le_right T₀ 0))
      have hT1 : T ≤ T₀ := min_le_left T₀ 0
      have hT2 : T ≤ 0 := min_le_right T₀ 0
      have hTL_spec := hT₀ (T - L) (by linarith) (hIic (mem_Iic.mpr (by linarith)))
      have hdiff_lt : |e (m.curve T) k - e (m.curve (T - L)) k| < 2 := by
        have h1 := hT_spec.2.1
        have h2 := hTL_spec.2.1
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      have hdiff_gt : 4 < |e (m.curve T) k - e (m.curve (T - L)) k| := by
        have h1 : |W.vec e (e (m.curve ξ)) k| = |e (m.curve T) k - e (m.curve (T - L)) k| / L := by
          rw [hslope, show T - (T - L) = L by ring, abs_div, abs_of_pos hLpos]
        have h2 : δ < |e (m.curve T) k - e (m.curve (T - L)) k| / L := h1 ▸ hξ_spec.2.2
        have h3 := (lt_div_iff₀ hLpos).mp h2
        have h4 : δ * L = 4 := by dsimp [L]; field_simp [hδpos.ne']
        linarith
      linarith
  · -- Prove `IsFutureInextendible S m.dom m.curve` (exact mirror of past case).
    rintro ⟨qstar, hlim⟩
    let e := chartAt E4 qstar
    have he : e ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas qstar
    have hqs : qstar ∈ e.source := mem_chart_source E4 qstar
    have hqt : e qstar ∈ e.target := e.map_source hqs
    have hw_ne : W.vec e (e qstar) ≠ 0 :=
      ne_zero_of_metricPair_lt_zero (W.timelike e he (e qstar) hqt).2
    by_cases hba : BddAbove m.dom
    · let b := sSup m.dom
      have hb_ge : 0 ≤ b := le_csSup hba m.zero_mem
      have hb_not : b ∉ m.dom := by
        intro hbm
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp m.open_dom b hbm
        have hgt : b + r / 2 ∈ m.dom := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show b + r / 2 - b = r / 2 by ring, abs_of_pos (by positivity)]
          linarith)
        linarith [le_csSup hba hgt]
      have hb_gt : 0 < b := lt_of_le_of_ne hb_ge (fun h => hb_not (h.symm ▸ m.zero_mem))
      have hIco_sub : Ico 0 b ⊆ m.dom := fun s hs => by
        obtain ⟨r, hr, hsr⟩ := (lt_csSup_iff hba ⟨0, m.zero_mem⟩).mp hs.2
        exact m.conn_dom.out m.zero_mem hr ⟨hs.1, hsr.le⟩
      obtain ⟨ε, hε, α, hαb, hαc, hαd⟩ := local_intCurve W qstar b
      have hW_cd : ContDiffAt ℝ 1 (W.vec e) (e qstar) :=
        ((W.smooth e he).contDiffAt (e.open_target.mem_nhds hqt)).of_le (by simp)
      obtain ⟨K, N, hN_nhds, hLip⟩ := hW_cd.exists_lipschitzOnWith
      have hlim_b : Tendsto m.curve (nhdsWithin b m.dom) (nhds qstar) := by
        simpa [futureEnd, if_pos hba, b] using hlim
      have hlim_e : Tendsto (fun t => e (m.curve t)) (nhdsWithin b m.dom) (nhds (e qstar)) :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hqs)).tendsto.comp hlim_b
      have hα_cont : ContinuousAt α b := hαc.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
      have hα_e : ContinuousAt (fun t => e (α t)) b :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds (by rwa [hαb]))).comp hα_cont
      have hmem1 : ∀ᶠ t in nhdsWithin b m.dom, m.curve t ∈ e.source ∧ e (m.curve t) ∈ N :=
        (hlim_b.eventually (e.open_source.mem_nhds hqs)).and (hlim_e.eventually hN_nhds)
      have hmem2 : ∀ᶠ t in nhds b, α t ∈ e.source ∧ e (α t) ∈ N :=
        (hα_cont.eventually (e.open_source.mem_nhds (by rwa [hαb]))).and
          (hα_e.eventually (by change N ∈ nhds (e (α b)); rwa [hαb]))
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp hmem1
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.eventually_nhds_iff.mp hmem2
      let δ := min (min δ₁ δ₂) (min b ε) / 2
      have hδpos : 0 < δ := by
        dsimp [δ]
        have : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
        have : 0 < min b ε := lt_min hb_gt hε
        positivity
      have hδ_gt0 : 0 < b - δ := by dsimp [δ]; linarith [min_le_right (min δ₁ δ₂) (min b ε), min_le_left b ε]
      have hδ_lt_ε : δ < ε := by dsimp [δ]; linarith [min_le_right (min δ₁ δ₂) (min b ε), min_le_right b ε]
      have hδ_lt1 : δ < δ₁ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) (min b ε), min_le_left δ₁ δ₂]
      have hδ_lt2 : δ < δ₂ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) (min b ε), min_le_right δ₁ δ₂]
      let f : ℝ → E4 := fun t => if t = b then e qstar else e (m.curve t)
      let g : ℝ → E4 := fun t => e (α t)
      have hIco_δ : ∀ t ∈ Ico (b - δ) b, t ∈ m.dom ∧ m.curve t ∈ e.source ∧ e (m.curve t) ∈ N := by
        intro t ht
        have htm : t ∈ m.dom := hIco_sub ⟨hδ_gt0.le.trans ht.1, ht.2⟩
        have hdist : dist t b < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          linarith [ht.1, hδ_lt1]
        have hs := hδ₁_spec ⟨hdist, htm⟩
        exact ⟨htm, hs.1, hs.2⟩
      have hα_δ : ∀ t ∈ Icc (b - δ) b, t ∈ Ioo (b - ε) (b + ε) ∧ α t ∈ e.source ∧ e (α t) ∈ N := by
        intro t ht
        have hdist : dist t b < δ₂ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
          linarith [ht.1, hδ_lt2]
        have hs := hδ₂_spec hdist
        exact ⟨⟨by linarith [ht.1, hδ_lt_ε], by linarith [ht.2, hε]⟩, hs.1, hs.2⟩
      have hf_cont : ContinuousOn f (Icc (b - δ) b) := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hten : Tendsto (fun s => e (m.curve s)) (nhdsWithin b (Iio b)) (nhds (e qstar)) := by
            refine hlim_e.mono_left ?_
            rw [nhdsWithin_le_iff]
            filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hb_gt))] with s hs
            exact hIco_sub ⟨hs.2.le, hs.1⟩
          dsimp only [ContinuousWithinAt]
          rw [Metric.tendsto_nhdsWithin_nhds] at hten ⊢
          intro r hr
          obtain ⟨ρ, hρ, hρs⟩ := hten r hr
          refine ⟨ρ, hρ, fun s hs hds => ?_⟩
          rcases eq_or_lt_of_le hs.2 with rfl | hslt
          · simp [hr]
          · simpa [f, hslt.ne] using hρs hslt hds
        · have hev : f =ᶠ[nhds t] fun s => e (m.curve s) := by
            filter_upwards [Iio_mem_nhds hlt] with s hs
            simp [f, (mem_Iio.mp hs).ne]
          have htm := hIco_δ t ⟨ht.1, hlt⟩
          have hct : ContinuousAt (fun s => e (m.curve s)) t :=
            (e.continuousOn.continuousAt (e.open_source.mem_nhds htm.2.1)).comp
              (m.cont.continuousAt (m.open_dom.mem_nhds htm.1))
          exact (hct.congr hev.symm).continuousWithinAt
      have hf_d : ∀ t ∈ Ioc (b - δ) b, HasDerivWithinAt f (W.vec e (f t)) (Iic t) t := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hf_oo : ∀ s ∈ Ioo (b - δ) b, HasDerivAt f (W.vec e (f s)) s := fun s hs => by
            have htm := hIco_δ s ⟨hs.1.le, hs.2⟩
            have hev : f =ᶠ[nhds s] fun r => e (m.curve r) := by
              filter_upwards [Iio_mem_nhds hs.2] with r hr
              simp [f, (mem_Iio.mp hr).ne]
            simpa [f, hs.2.ne] using (m.is_sol s htm.1 e he htm.2.1).congr_of_eventuallyEq hev
          have hlim_d : Tendsto (fun s => W.vec e (f s)) (nhdsWithin b (Iio b)) (nhds (W.vec e (f b))) := by
            have hWc : ContinuousAt (W.vec e) (e qstar) :=
              (W.smooth e he).continuousOn.continuousAt (e.open_target.mem_nhds hqt)
            have hf_lim : Tendsto f (nhdsWithin b (Iio b)) (nhds (e qstar)) := by
              have h1 : Tendsto f (nhdsWithin b (Icc (b - δ) b)) (nhds (f b)) := hf_cont b ⟨by linarith, le_rfl⟩
              have h2 : nhdsWithin b (Iio b) ≤ nhdsWithin b (Icc (b - δ) b) := by
                rw [nhdsWithin_le_iff]
                filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : b - δ < b)))] with s hs
                exact ⟨hs.2.le, hs.1.le⟩
              simpa [f] using h1.mono_left h2
            simpa [Function.comp_def, f] using hWc.tendsto.comp hf_lim
          exact hasDerivWithinAt_Iic_of_tendsto_deriv (by linarith) hf_cont hf_oo hlim_d
        · have htm := hIco_δ t ⟨ht.1.le, hlt⟩
          have hev : f =ᶠ[nhds t] fun s => e (m.curve s) := by
            filter_upwards [Iio_mem_nhds hlt] with s hs
            simp [f, (mem_Iio.mp hs).ne]
          have hsol : HasDerivAt f (W.vec e (f t)) t := by
            simpa [f, hlt.ne] using (m.is_sol t htm.1 e he htm.2.1).congr_of_eventuallyEq hev
          exact hsol.hasDerivWithinAt
      have hg_cont : ContinuousOn g (Icc (b - δ) b) := fun t ht => by
        have h := hα_δ t ht
        exact ((e.continuousOn.continuousAt (e.open_source.mem_nhds h.2.1)).comp
          (hαc.continuousAt (Ioo_mem_nhds h.1.1 h.1.2))).continuousWithinAt
      have hg_d : ∀ t ∈ Ioc (b - δ) b, HasDerivWithinAt g (W.vec e (g t)) (Iic t) t := fun t ht => by
        have h := hα_δ t ⟨ht.1.le, ht.2⟩
        exact (hαd t h.1 e he h.2.1).hasDerivWithinAt
      have huniq : EqOn f g (Icc (b - δ) b) :=
        ODE_solution_unique_of_mem_Icc_left (v := fun _ => W.vec e) (s := fun _ => N)
          (fun _ _ => hLip) hf_cont hf_d
          (fun t ht => by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · simpa [f] using mem_of_mem_nhds hN_nhds
            · simpa [f, hlt.ne] using (hIco_δ t ⟨ht.1.le, hlt⟩).2.2)
          hg_cont hg_d
          (fun t ht => (hα_δ t ⟨ht.1.le, ht.2⟩).2.2)
          (by simp [f, g, hαb])
      have hagree_ov : ∀ t ∈ Ioo (b - δ) b, m.curve t = α t := fun t ht => by
        have heq := huniq ⟨ht.1.le, ht.2.le⟩
        simp only [f, g, if_neg ht.2.ne] at heq
        have h1 := (hIco_δ t ⟨ht.1.le, ht.2⟩).2.1
        have h2 := (hα_δ t ⟨ht.1.le, ht.2.le⟩).2.1
        rw [← e.left_inv h1, ← e.left_inv h2, heq]
      let Uext := m.dom ∪ Ioo (b - δ) (b + ε)
      let γext : ℝ → S.carrier := fun t =>
        if t ∈ m.dom then m.curve t else if t ∈ Ioo (b - δ) (b + ε) then α t else q₀
      have hUext_conn : Set.OrdConnected Uext := by
        refine ⟨fun x hx y hy z hz => ?_⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact Or.inl (m.conn_dom.out hx hy hz)
        · rcases lt_or_ge (b - δ) z with hgt | hle
          · exact Or.inr ⟨hgt, hz.2.trans_lt hy.2⟩
          · have hb_mem : b - δ / 2 ∈ m.dom := hIco_sub ⟨by linarith, by linarith⟩
            exact Or.inl (m.conn_dom.out hx hb_mem ⟨hz.1, by linarith⟩)
        · rcases lt_or_ge (b - δ) z with hgt | hle
          · exact Or.inr ⟨hgt, by linarith [le_csSup hba hy, hz.2]⟩
          · exact Or.inl (m.conn_dom.out (hIco_sub ⟨hδ_gt0.le.trans hx.1.le, by linarith [le_csSup hba hy, hz.1, hz.2]⟩) hy hz)
        · exact Or.inr (ordConnected_Ioo.out hx hy hz)
      have hev_m : ∀ t ∈ m.dom, γext =ᶠ[nhds t] m.curve := fun t ht => by
        filter_upwards [m.open_dom.mem_nhds ht] with s hs
        simp [γext, hs]
      have hev_α : ∀ t ∈ Ioo (b - δ) (b + ε), γext =ᶠ[nhds t] α := fun t ht => by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        dsimp [γext]
        by_cases hsm : s ∈ m.dom
        · rw [if_pos hsm]
          have hsb : s < b := lt_of_le_of_ne (le_csSup hba hsm) (fun h => hb_not (h ▸ hsm))
          exact hagree_ov s ⟨hs.1, hsb⟩
        · rw [if_neg hsm, if_pos hs]
      let mext : IntCurve W q₀ :=
        { dom := Uext
          curve := γext
          open_dom := m.open_dom.union isOpen_Ioo
          conn_dom := hUext_conn
          zero_mem := Or.inl m.zero_mem
          at_zero := by simp [γext, m.zero_mem, m.at_zero]
          cont := fun t ht => by
            rcases ht with ht | ht
            · exact ((m.cont.continuousAt (m.open_dom.mem_nhds ht)).congr (hev_m t ht).symm).continuousWithinAt
            · exact ((hαc.continuousAt (Ioo_mem_nhds (by linarith [ht.1, hδ_lt_ε]) (by linarith [ht.2]))).congr
                (hev_α t ht).symm).continuousWithinAt
          is_sol := fun t ht e' he' hmem => by
            rcases ht with ht | ht
            · have hmem' : m.curve t ∈ e'.source := by simpa [γext, ht] using hmem
              have hev : (fun s => e' (γext s)) =ᶠ[nhds t] fun s => e' (m.curve s) :=
                (hev_m t ht).mono fun s hs => congrArg e' hs
              simpa [γext, ht] using (m.is_sol t ht e' he' hmem').congr_of_eventuallyEq hev
            · have hα_eq : γext t = α t := (hev_α t ht).self_of_nhds
              have hmem' : α t ∈ e'.source := by rwa [← hα_eq]
              have hev : (fun s => e' (γext s)) =ᶠ[nhds t] fun s => e' (α s) :=
                (hev_α t ht).mono fun s hs => congrArg e' hs
              simpa [hα_eq] using
                (hαd t ⟨by linarith [ht.1, hδ_lt_ε], by linarith [ht.2]⟩ e' he' hmem').congr_of_eventuallyEq hev
          canon := fun t ht => by
            have h1 : t ∉ m.dom := fun h => ht (Or.inl h)
            have h2 : t ∉ Ioo (b - δ) (b + ε) := fun h => ht (Or.inr h)
            dsimp only [γext]; rw [if_neg h1, if_neg h2] }
      have hm_le : m ≤ mext := ⟨subset_union_left, fun t ht => by simp [mext, γext, ht]⟩
      have hback := hmax mext (mem_univ _) hm_le
      exact hb_not (hback.1 (Or.inr ⟨by linarith, by linarith⟩))
    · have hIci : Ici (0 : ℝ) ⊆ m.dom := fun s hs => by
        rw [bddAbove_def] at hba
        push Not at hba
        obtain ⟨r, hr, hsr⟩ := hba s
        exact m.conn_dom.out m.zero_mem hr ⟨hs, hsr.le⟩
      have hne_k : ∃ k : Fin 4, W.vec e (e qstar) k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw_ne (funext hall)
      obtain ⟨k, hk⟩ := hne_k
      let δ := |W.vec e (e qstar) k| / 2
      have hδpos : 0 < δ := half_pos (abs_pos.mpr hk)
      have hlim_top : Tendsto m.curve (atTop ⊓ principal m.dom) (nhds qstar) := by
        simpa [futureEnd, if_neg hba] using hlim
      have hlim_e : Tendsto (fun t => e (m.curve t)) (atTop ⊓ principal m.dom) (nhds (e qstar)) :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hqs)).tendsto.comp hlim_top
      have hW_cont : ContinuousAt (fun x => |W.vec e x k|) (e qstar) :=
        continuous_abs.continuousAt.comp
          ((continuous_apply k).continuousAt.comp
            ((W.smooth e he).continuousOn.continuousAt (e.open_target.mem_nhds hqt)))
      have hev1 : ∀ᶠ t in atTop ⊓ principal m.dom,
          m.curve t ∈ e.source ∧ |e (m.curve t) k - e qstar k| < 1 ∧ δ < |W.vec e (e (m.curve t)) k| := by
        refine (hlim_top.eventually (e.open_source.mem_nhds hqs)).and ?_
        refine (hlim_e.eventually (((continuous_apply k).continuousAt.sub continuousAt_const).abs.eventually
          (Iio_mem_nhds (by simp : |e qstar k - e qstar k| < 1)))).and ?_
        exact (hW_cont.tendsto.comp hlim_e).eventually (Ioi_mem_nhds (by dsimp [δ]; linarith [abs_pos.mpr hk]))
      rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev1
      obtain ⟨T₀, hT₀⟩ := hev1
      let T := max T₀ 0
      let L := 4 / δ
      have hLpos : 0 < L := by positivity
      have hfc_k : ContinuousOn (fun t => e (m.curve t) k) (Icc T (T + L)) := fun t ht => by
        have htm : t ∈ m.dom := hIci ((le_max_right T₀ 0).trans ht.1)
        have hts : m.curve t ∈ e.source := (hT₀ t ((le_max_left T₀ 0).trans ht.1) htm).1
        exact ((continuous_apply k).continuousAt.comp
          ((e.continuousOn.continuousAt (e.open_source.mem_nhds hts)).comp
            (m.cont.continuousAt (m.open_dom.mem_nhds htm)))).continuousWithinAt
      have hfd_k : ∀ t ∈ Ioo T (T + L),
          HasDerivAt (fun s => e (m.curve s) k) (W.vec e (e (m.curve t)) k) t := fun t ht => by
        have htm : t ∈ m.dom := hIci ((le_max_right T₀ 0).trans ht.1.le)
        have hts : m.curve t ∈ e.source := (hT₀ t ((le_max_left T₀ 0).trans ht.1.le) htm).1
        exact (hasDerivAt_pi.mp (m.is_sol t htm e he hts)) k
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => e (m.curve t) k)
        (fun t => W.vec e (e (m.curve t)) k) (by linarith) hfc_k hfd_k
      have hξ_spec := hT₀ ξ ((le_max_left T₀ 0).trans hξ.1.le) (hIci ((le_max_right T₀ 0).trans hξ.1.le))
      have hT_spec := hT₀ T (le_max_left T₀ 0) (hIci (le_max_right T₀ 0))
      have hT1 : T₀ ≤ T := le_max_left T₀ 0
      have hT2 : 0 ≤ T := le_max_right T₀ 0
      have hTL_spec := hT₀ (T + L) (by linarith) (hIci (mem_Ici.mpr (by linarith)))
      have hdiff_lt : |e (m.curve (T + L)) k - e (m.curve T) k| < 2 := by
        have h1 := hT_spec.2.1
        have h2 := hTL_spec.2.1
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      have hdiff_gt : 4 < |e (m.curve (T + L)) k - e (m.curve T) k| := by
        have h1 : |W.vec e (e (m.curve ξ)) k| = |e (m.curve (T + L)) k - e (m.curve T) k| / L := by
          rw [hslope, show T + L - T = L by ring, abs_div, abs_of_pos hLpos]
        have h2 : δ < |e (m.curve (T + L)) k - e (m.curve T) k| / L := h1 ▸ hξ_spec.2.2
        have h3 := (lt_div_iff₀ hLpos).mp h2
        have h4 : δ * L = 4 := by dsimp [L]; field_simp [hδpos.ne']
        linarith
      linarith

/-- Affine reparameterization of a future causal curve with positive slope. -/
private lemma isFutureCurveOn_affine {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {I J : Set ℝ} {γ : ℝ → S.carrier} {a b : ℝ} (ha : 0 < a)
    (hγ : IsFutureCurveOn S τ false J γ)
    (hIne : I.Nonempty) (hIconn : Set.OrdConnected I)
    (hmap : MapsTo (fun s => a * s + b) I J) :
    IsFutureCurveOn S τ false I (fun s => γ (a * s + b)) := by
  let φ : ℝ → ℝ := fun s => a * s + b
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
  refine ⟨hIne, hIconn, hγ.2.2.1.comp hφ_cont.continuousOn hmap, fun e he => ?_⟩
  obtain ⟨hLip, hae⟩ := hγ.2.2.2 e he
  let A := I ∩ (fun s => γ (φ s)) ⁻¹' e.source
  let B := J ∩ γ ⁻¹' e.source
  have hAB : MapsTo φ A B := fun s hs => ⟨hmap hs.1, hs.2⟩
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨K, t, ht, hK⟩ := hLip (hAB hs)
    have htend : Tendsto φ (nhdsWithin s A) (nhdsWithin (φ s) B) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun r hr => hAB hr)
    have hpre : φ ⁻¹' t ∈ nhdsWithin s A := htend ht
    let aNN : NNReal := ⟨a, ha.le⟩
    let Ka : NNReal := K * aNN
    refine ⟨Ka, φ ⁻¹' t, hpre, fun x hx y hy => ?_⟩
    have h1 := hK hx hy
    have hed : edist (φ x) (φ y) = (aNN : ENNReal) * edist x y := by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      have hsub : φ x - φ y = (aNN : ℝ) * (x - y) := by
        change (a * x + b) - (a * y + b) = a * (x - y)
        ring
      rw [hsub, abs_mul, abs_of_nonneg aNN.coe_nonneg, ENNReal.ofReal_mul aNN.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
    calc edist (e (γ (φ x))) (e (γ (φ y)))
        ≤ (K : ENNReal) * edist (φ x) (φ y) := h1
      _ = (Ka : ENNReal) * edist x y := by rw [hed]; dsimp [Ka]; simp only [mul_assoc]
  · have h1 := ae_imp_of_ae_restrict hae
    let BadB : Set ℝ := {u | ¬ (u ∈ B → DifferentiableAt ℝ (fun r => e (γ r)) u ∧
      metricPair (S.metric e (e (γ u))) (deriv (fun r => e (γ r)) u)
        (τ.vec e (e (γ u))) < 0 ∧
      metricPair (S.metric e (e (γ u))) (deriv (fun r => e (γ r)) u)
        (deriv (fun r => e (γ r)) u) ≤ 0)}
    have hBadB0 : volume BadB = 0 := by rwa [ae_iff] at h1
    have hpre0 : volume (φ ⁻¹' BadB) = 0 := by
      have hpre_eq : φ ⁻¹' BadB = (fun s : ℝ => a * s) ⁻¹' ((fun u : ℝ => u + b) ⁻¹' BadB) := by
        ext s; simp [φ]
      rw [hpre_eq, Real.volume_preimage_mul_left ha.ne', measure_preimage_add_right, hBadB0,
        mul_zero]
    have hA_meas : MeasurableSet A := by
      have hI_meas : MeasurableSet I := hIconn.measurableSet
      have hcontA : ContinuousOn (fun s => γ (φ s)) I := hγ.2.2.1.comp hφ_cont.continuousOn hmap
      obtain ⟨U, hUopen, hUeq⟩ := continuousOn_iff'.mp hcontA e.source e.open_source
      have hAeq : A = U ∩ I := by dsimp only [A]; rw [inter_comm]; exact hUeq
      rw [hAeq]
      exact hUopen.measurableSet.inter hI_meas
    rw [ae_restrict_iff' hA_meas, ae_iff]
    refine measure_mono_null (fun s hs => ?_) hpre0
    simp only [mem_setOf_eq, _root_.not_imp] at hs
    intro hgood
    apply hs.2
    obtain ⟨hd, hlt, hle⟩ := hgood (hAB hs.1)
    have hφd : HasDerivAt φ a s := by
      simpa [φ] using ((hasDerivAt_id s).const_mul a).add_const b
    have hcomp : HasDerivAt (fun r => e (γ (φ r))) (a • deriv (fun r => e (γ r)) (φ s)) s := by
      have := hd.hasDerivAt.scomp s hφd
      simpa [Function.comp_def, smul_eq_mul] using this
    refine ⟨hcomp.differentiableAt, ?_, ?_⟩
    · rw [hcomp.deriv, metricPair_smul_left]
      exact mul_neg_of_pos_of_neg ha hlt
    · rw [hcomp.deriv, metricPair_smul_left, metricPair_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos ha.le (mul_nonpos_of_nonneg_of_nonpos ha.le hle)

/-- Glue two future causal curves meeting at a junction point `b`. -/
private lemma isFutureCurveOn_glue {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {I₁ I₂ : Set ℝ} {γ₁ γ₂ : ℝ → S.carrier} {b : ℝ}
    (hb₁ : b ∈ I₁) (hb₂ : b ∈ I₂)
    (hI₁_le : I₁ ⊆ Iic b) (hI₂_ge : I₂ ⊆ Ici b)
    (hγ₁ : IsFutureCurveOn S τ false I₁ γ₁) (hγ₂ : IsFutureCurveOn S τ false I₂ γ₂)
    (heq : γ₁ b = γ₂ b) :
    IsFutureCurveOn S τ false (I₁ ∪ I₂) (fun t => if t ≤ b then γ₁ t else γ₂ t) := by
  let γ : ℝ → S.carrier := fun t => if t ≤ b then γ₁ t else γ₂ t
  have hγ_on1 : EqOn γ γ₁ I₁ := fun t ht => if_pos (hI₁_le ht)
  have hγ_on2 : EqOn γ γ₂ I₂ := fun t ht => by
    dsimp [γ]
    rcases eq_or_lt_of_le (mem_Ici.mp (hI₂_ge ht)) with rfl | hgt
    · rw [if_pos le_rfl, heq]
    · rw [if_neg (not_le.mpr hgt)]
  have hconn : Set.OrdConnected (I₁ ∪ I₂) := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hγ₁.2.1.out hx hy hz)
    · rcases le_total z b with hzb | hbz
      · exact Or.inl (hγ₁.2.1.out hx hb₁ ⟨hz.1, hzb⟩)
      · exact Or.inr (hγ₂.2.1.out hb₂ hy ⟨hbz, hz.2⟩)
    · have hxb : b ≤ x := mem_Ici.mp (hI₂_ge hx)
      have hyb : y ≤ b := mem_Iic.mp (hI₁_le hy)
      have hzb : z = b := le_antisymm (hz.2.trans hyb) (hxb.trans hz.1)
      exact Or.inl (hzb ▸ hb₁)
    · exact Or.inr (hγ₂.2.1.out hx hy hz)
  have hcont : ContinuousOn γ (I₁ ∪ I₂) := by
    intro t ht
    have h1 : ContinuousOn γ I₁ := hγ₁.2.2.1.congr hγ_on1
    have h2 : ContinuousOn γ I₂ := hγ₂.2.2.1.congr hγ_on2
    rcases lt_trichotomy t b with hlt | htb | hgt
    · have ht1 : t ∈ I₁ := ht.resolve_right fun h => hlt.not_ge (mem_Ici.mp (hI₂_ge h))
      refine (h1 t ht1).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Iio b, isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ => hs2.resolve_right fun h => (mem_Iio.mp hs1).not_ge (mem_Ici.mp (hI₂_ge h))⟩
    · subst htb
      rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
      exact ⟨h1 t hb₁, h2 t hb₂⟩
    · have ht2 : t ∈ I₂ := ht.resolve_left fun h => hgt.not_ge (mem_Iic.mp (hI₁_le h))
      refine (h2 t ht2).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Ioi b, isOpen_Ioi, hgt, fun s ⟨hs1, hs2⟩ => hs2.resolve_left fun h => (mem_Ioi.mp hs1).not_ge (mem_Iic.mp (hI₁_le h))⟩
  refine ⟨⟨b, Or.inl hb₁⟩, hconn, hcont, fun e he => ?_⟩
  obtain ⟨hLip₁, hae₁⟩ := hγ₁.2.2.2 e he
  obtain ⟨hLip₂, hae₂⟩ := hγ₂.2.2.2 e he
  let J := (I₁ ∪ I₂) ∩ γ ⁻¹' e.source
  let J₁ := I₁ ∩ γ₁ ⁻¹' e.source
  let J₂ := I₂ ∩ γ₂ ⁻¹' e.source
  have hJ_eq : J = J₁ ∪ J₂ := by
    ext t
    constructor
    · rintro ⟨ht | ht, hsrc⟩
      · exact Or.inl ⟨ht, by change γ₁ t ∈ e.source; rwa [← hγ_on1 ht]⟩
      · exact Or.inr ⟨ht, by change γ₂ t ∈ e.source; rwa [← hγ_on2 ht]⟩
    · rintro (⟨ht, hsrc⟩ | ⟨ht, hsrc⟩)
      · exact ⟨Or.inl ht, by change γ t ∈ e.source; rwa [hγ_on1 ht]⟩
      · exact ⟨Or.inr ht, by change γ t ∈ e.source; rwa [hγ_on2 ht]⟩
  refine ⟨?_, ?_⟩
  · -- `LocallyLipschitzOn J (e ∘ γ)`.
    intro t ht
    rcases lt_trichotomy t b with hlt | htb | hgt
    · have ht₁ : t ∈ J₁ := by change t ∈ J at ht; rw [hJ_eq] at ht; exact ht.resolve_right fun h => hlt.not_ge (mem_Ici.mp (hI₂_ge h.1))
      obtain ⟨K, U, hU, hK⟩ := hLip₁ ht₁
      obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
      have hmemJ : (V ∩ Iio b) ∩ J ∈ nhdsWithin t J :=
        inter_mem (nhdsWithin_le_nhds (inter_mem hV (Iio_mem_nhds hlt))) self_mem_nhdsWithin
      refine ⟨K, (V ∩ Iio b) ∩ J, hmemJ, fun x hx y hy => ?_⟩
      have hx₁ : x ∈ J₁ := by rw [hJ_eq] at hx; exact hx.2.resolve_right fun h => (mem_Iio.mp hx.1.2).not_ge (mem_Ici.mp (hI₂_ge h.1))
      have hy₁ : y ∈ J₁ := by rw [hJ_eq] at hy; exact hy.2.resolve_right fun h => (mem_Iio.mp hy.1.2).not_ge (mem_Ici.mp (hI₂_ge h.1))
      simpa [γ, (mem_Iio.mp hx.1.2).le, (mem_Iio.mp hy.1.2).le] using hK (hVU ⟨hx.1.1, hx₁⟩) (hVU ⟨hy.1.1, hy₁⟩)
    · subst htb
      have hb_src : γ t ∈ e.source := ht.2
      have hb₁_J : t ∈ J₁ := ⟨hb₁, by change γ₁ t ∈ e.source; rwa [← hγ_on1 hb₁]⟩
      have hb₂_J : t ∈ J₂ := ⟨hb₂, by change γ₂ t ∈ e.source; rwa [← hγ_on2 hb₂]⟩
      obtain ⟨K₁, U₁, hU₁, hK₁⟩ := hLip₁ hb₁_J
      obtain ⟨K₂, U₂, hU₂, hK₂⟩ := hLip₂ hb₂_J
      obtain ⟨V₁, hV₁, hVU₁⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU₁
      obtain ⟨V₂, hV₂, hVU₂⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU₂
      let K := max K₁ K₂
      have hmemJ : (V₁ ∩ V₂) ∩ J ∈ nhdsWithin t J :=
        inter_mem (nhdsWithin_le_nhds (inter_mem hV₁ hV₂)) self_mem_nhdsWithin
      refine ⟨K, (V₁ ∩ V₂) ∩ J, hmemJ, fun x hx y hy => ?_⟩
      have hpair (u v : ℝ) (hu : u ∈ (V₁ ∩ V₂) ∩ J) (hv : v ∈ (V₁ ∩ V₂) ∩ J) (huv : u ≤ v) :
          edist (e (γ u)) (e (γ v)) ≤ K * edist u v := by
        by_cases hvb : v ≤ t
        · have hub : u ≤ t := huv.trans hvb
          have hu₁ : u ∈ J₁ := by
            have hu2 := hu.2; rw [hJ_eq] at hu2
            rcases hu2 with h | h
            · exact h
            · have hub' : u = t := le_antisymm hub (mem_Ici.mp (hI₂_ge h.1))
              exact hub' ▸ hb₁_J
          have hv₁ : v ∈ J₁ := by
            have hv2 := hv.2; rw [hJ_eq] at hv2
            rcases hv2 with h | h
            · exact h
            · have hvb' : v = t := le_antisymm hvb (mem_Ici.mp (hI₂_ge h.1))
              exact hvb' ▸ hb₁_J
          have h1 := hK₁ (hVU₁ ⟨hu.1.1, hu₁⟩) (hVU₁ ⟨hv.1.1, hv₁⟩)
          have h2 : (K₁ : ENNReal) * edist u v ≤ (K : ENNReal) * edist u v := by
            gcongr; exact le_max_left K₁ K₂
          simpa [γ, hub, hvb] using h1.trans h2
        · push Not at hvb
          have hv₂ : v ∈ J₂ := by have hv2 := hv.2; rw [hJ_eq] at hv2; exact hv2.resolve_left fun h => hvb.not_ge (mem_Iic.mp (hI₁_le h.1))
          by_cases hub : u ≤ t
          · have hu₁ : u ∈ J₁ := by
              have hu2 := hu.2; rw [hJ_eq] at hu2
              rcases hu2 with h | h
              · exact h
              · have hub' : u = t := le_antisymm hub (mem_Ici.mp (hI₂_ge h.1))
                exact hub' ▸ hb₁_J
            have hbU1 : t ∈ U₁ := hVU₁ ⟨mem_of_mem_nhds hV₁, hb₁_J⟩
            have hbU2 : t ∈ U₂ := hVU₂ ⟨mem_of_mem_nhds hV₂, hb₂_J⟩
            have h1 : edist (e (γ u)) (e (γ t)) ≤ K * edist u t := by
              have h1a := hK₁ (hVU₁ ⟨hu.1.1, hu₁⟩) hbU1
              have h1b : (K₁ : ENNReal) * edist u t ≤ (K : ENNReal) * edist u t := by
                gcongr; exact le_max_left K₁ K₂
              simpa [γ, hub, le_rfl] using h1a.trans h1b
            have h2 : edist (e (γ t)) (e (γ v)) ≤ K * edist t v := by
              have h2a := hK₂ hbU2 (hVU₂ ⟨hv.1.2, hv₂⟩)
              have h2b : (K₂ : ENNReal) * edist t v ≤ (K : ENNReal) * edist t v := by
                gcongr; exact le_max_right K₁ K₂
              simpa [γ, le_rfl, heq, not_le.mpr hvb] using h2a.trans h2b
            have hadd : edist u t + edist t v = edist u v := by
              rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
                abs_of_nonpos (sub_nonpos.mpr hub), abs_of_neg (sub_neg.mpr hvb),
                abs_of_neg (sub_neg.mpr (hub.trans_lt hvb)), ← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 1; ring
            calc edist (e (γ u)) (e (γ v))
                ≤ edist (e (γ u)) (e (γ t)) + edist (e (γ t)) (e (γ v)) := edist_triangle _ _ _
              _ ≤ K * edist u t + K * edist t v := add_le_add h1 h2
              _ = K * (edist u t + edist t v) := by rw [mul_add]
              _ = K * edist u v := by rw [hadd]
          · push Not at hub
            have hu₂ : u ∈ J₂ := by have hu2 := hu.2; rw [hJ_eq] at hu2; exact hu2.resolve_left fun h => hub.not_ge (mem_Iic.mp (hI₁_le h.1))
            have h2a := hK₂ (hVU₂ ⟨hu.1.2, hu₂⟩) (hVU₂ ⟨hv.1.2, hv₂⟩)
            have h2b : (K₂ : ENNReal) * edist u v ≤ (K : ENNReal) * edist u v := by
              gcongr; exact le_max_right K₁ K₂
            simpa [γ, not_le.mpr hub, not_le.mpr hvb] using h2a.trans h2b
      rcases le_total x y with hxy | hyx
      · exact hpair x y hx hy hxy
      · rw [edist_comm, edist_comm x y]
        exact hpair y x hy hx hyx
    · have ht₂ : t ∈ J₂ := by change t ∈ J at ht; rw [hJ_eq] at ht; exact ht.resolve_left fun h => hgt.not_ge (mem_Iic.mp (hI₁_le h.1))
      obtain ⟨K, U, hU, hK⟩ := hLip₂ ht₂
      obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
      have hmemJ : (V ∩ Ioi b) ∩ J ∈ nhdsWithin t J :=
        inter_mem (nhdsWithin_le_nhds (inter_mem hV (Ioi_mem_nhds hgt))) self_mem_nhdsWithin
      refine ⟨K, (V ∩ Ioi b) ∩ J, hmemJ, fun x hx y hy => ?_⟩
      have hx₂ : x ∈ J₂ := by rw [hJ_eq] at hx; exact hx.2.resolve_left fun h => (mem_Ioi.mp hx.1.2).not_ge (mem_Iic.mp (hI₁_le h.1))
      have hy₂ : y ∈ J₂ := by rw [hJ_eq] at hy; exact hy.2.resolve_left fun h => (mem_Ioi.mp hy.1.2).not_ge (mem_Iic.mp (hI₁_le h.1))
      simpa [γ, not_le.mpr (mem_Ioi.mp hx.1.2), not_le.mpr (mem_Ioi.mp hy.1.2)] using hK (hVU ⟨hx.1.1, hx₂⟩) (hVU ⟨hy.1.1, hy₂⟩)
  · -- `∀ᵐ t ∂volume.restrict J`: split into `J₁ ∩ Iio b`, `{b}`, `J₂ ∩ Ioi b`.
    have hJ_sub : J ⊆ (J₁ ∩ Iio b) ∪ ({b} ∪ (J₂ ∩ Ioi b)) := by
      intro t ht
      rcases lt_trichotomy t b with hlt | rfl | hgt
      · exact Or.inl ⟨by rw [hJ_eq] at ht; exact ht.resolve_right (fun h => hlt.not_ge (mem_Ici.mp (hI₂_ge h.1))), hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨by rw [hJ_eq] at ht; exact ht.resolve_left (fun h => hgt.not_ge (mem_Iic.mp (hI₁_le h.1))), hgt⟩)
    refine ae_restrict_of_ae_restrict_of_subset hJ_sub ?_
    rw [ae_restrict_union_iff, ae_restrict_union_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hae1' := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := Iio b)) hae₁
      have hmem_io : ∀ᵐ t ∂volume.restrict (J₁ ∩ Iio b), t ∈ Iio b :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem measurableSet_Iio)
      filter_upwards [hae1', hmem_io] with t ht hlt
      have hlt' : t < b := mem_Iio.mp hlt
      have hev : (fun s => e (γ s)) =ᶠ[nhds t] fun s => e (γ₁ s) := by
        filter_upwards [Iio_mem_nhds hlt'] with s hs
        simp [γ, (mem_Iio.mp hs).le]
      refine ⟨hev.differentiableAt_iff.mpr ht.1, ?_, ?_⟩
      · rw [hev.deriv_eq]; simpa [γ, hlt'.le] using ht.2.1
      · rw [hev.deriv_eq]; simpa [γ, hlt'.le] using ht.2.2
    · have hvol0 : volume.restrict ({b} : Set ℝ) = 0 := by
        rw [Measure.restrict_eq_zero]; simp
      rw [hvol0]; simp
    · have hae2' := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := Ioi b)) hae₂
      have hmem_oi : ∀ᵐ t ∂volume.restrict (J₂ ∩ Ioi b), t ∈ Ioi b :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae2', hmem_oi] with t ht hgt
      have hgt' : b < t := mem_Ioi.mp hgt
      have hev : (fun s => e (γ s)) =ᶠ[nhds t] fun s => e (γ₂ s) := by
        filter_upwards [Ioi_mem_nhds hgt'] with s hs
        simp [γ, not_le.mpr (mem_Ioi.mp hs)]
      refine ⟨hev.differentiableAt_iff.mpr ht.1, ?_, ?_⟩
      · rw [hev.deriv_eq]; simpa [γ, not_le.mpr hgt'] using ht.2.1
      · rw [hev.deriv_eq]; simpa [γ, not_le.mpr hgt'] using ht.2.2

private lemma isFutureCurveOn_mono_dom {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {I J : Set ℝ} {γ : ℝ → S.carrier} (hIJ : I ⊆ J)
    (hIne : I.Nonempty) (hIconn : Set.OrdConnected I)
    (hγ : IsFutureCurveOn S τ false J γ) :
    IsFutureCurveOn S τ false I γ := by
  refine ⟨hIne, hIconn, hγ.2.2.1.mono hIJ, fun e he => ?_⟩
  obtain ⟨hLip, hae⟩ := hγ.2.2.2 e he
  exact ⟨hLip.mono (inter_subset_inter_left _ hIJ),
    ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ hIJ) hae⟩

/-- Acausality of the Cauchy hypersurface `Set.range D.embed`. -/
private lemma cauchy_acausal {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) {η : ℝ → D.spacetime.carrier}
    (hη : IsFutureCurveOn D.spacetime D.timeOrient false (Icc 0 1) η)
    (h0 : η 0 ∈ Set.range D.embed) (h1 : η 1 ∈ Set.range D.embed) : False := by
  obtain ⟨W⟩ := exists_smoothTimelikeField D.spacetime D.timeOrient
  obtain ⟨c_past, hcp_past, -⟩ := exists_maximal_intCurve W (η 0)
  obtain ⟨c_fut, -, hcf_fut⟩ := exists_maximal_intCurve W (η 1)
  -- Restrict `c_past` to `I_p = c_past.dom ∩ Iic 0` and shift `c_fut` to `I_f = (· + 1) '' (c_fut.dom ∩ Ici 0)`.
  let I_p : Set ℝ := c_past.dom ∩ Iic 0
  let I_f : Set ℝ := (fun s => s - 1) ⁻¹' c_fut.dom ∩ Ici 1
  have hIp_fc : IsFutureCurveOn D.spacetime D.timeOrient false I_p c_past.curve :=
    isFutureCurveOn_mono_dom inter_subset_left ⟨0, c_past.zero_mem, mem_Iic.mpr le_rfl⟩
      (c_past.conn_dom.inter ordConnected_Iic) (isFutureCurveOn_of_intCurve W c_past)
  have hIf_fc : IsFutureCurveOn D.spacetime D.timeOrient false I_f (fun t => c_fut.curve (t - 1)) := by
    have hmap : MapsTo (fun s => 1 * s + (-1)) I_f c_fut.dom := fun s hs => by
      simpa [sub_eq_add_neg] using hs.1
    have hconn : Set.OrdConnected I_f := by
      refine ⟨fun x hx y hy z hz => ⟨?_, hx.2.trans hz.1⟩⟩
      exact c_fut.conn_dom.out hx.1 hy.1 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simpa [sub_eq_add_neg] using isFutureCurveOn_affine one_pos
      (isFutureCurveOn_of_intCurve W c_fut) (⟨1, by simpa using c_fut.zero_mem, mem_Ici.mpr le_rfl⟩ : I_f.Nonempty) hconn hmap
  -- Glue `I_p` and `Icc 0 1` at `0`, then glue with `I_f` at `1`.
  let ζ₁ : ℝ → D.spacetime.carrier := fun t => if t ≤ 0 then c_past.curve t else η t
  have hζ₁ : IsFutureCurveOn D.spacetime D.timeOrient false (I_p ∪ Icc 0 1) ζ₁ :=
    isFutureCurveOn_glue (⟨c_past.zero_mem, mem_Iic.mpr le_rfl⟩ : (0 : ℝ) ∈ I_p)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      inter_subset_right (fun _ h => h.1) hIp_fc hη c_past.at_zero
  let ζ : ℝ → D.spacetime.carrier := fun t => if t ≤ 1 then ζ₁ t else c_fut.curve (t - 1)
  let J : Set ℝ := (I_p ∪ Icc 0 1) ∪ I_f
  have hζ : IsFutureCurveOn D.spacetime D.timeOrient false J ζ :=
    isFutureCurveOn_glue (Or.inr ⟨zero_le_one, le_rfl⟩)
      (⟨by simpa using c_fut.zero_mem, mem_Ici.mpr le_rfl⟩ : (1 : ℝ) ∈ I_f)
      (union_subset (inter_subset_right.trans (Iic_subset_Iic.mpr zero_le_one)) (fun _ h => h.2))
      inter_subset_right hζ₁ hIf_fc
      (by simp [ζ₁, c_fut.at_zero])
  -- Show `J` is open.
  have hJ_open : IsOpen J := by
    obtain ⟨rp, hrp, hbp⟩ := Metric.isOpen_iff.mp c_past.open_dom 0 c_past.zero_mem
    obtain ⟨rf, hrf, hbf⟩ := Metric.isOpen_iff.mp c_fut.open_dom 0 c_fut.zero_mem
    have hJ_eq : J = (c_past.dom ∩ Iio 0) ∪ Ioo (-rp) (1 + rf) ∪ ((fun s => s - 1) ⁻¹' c_fut.dom ∩ Ioi 1) := by
      ext t
      constructor
      · rintro ((⟨htp, ht0⟩ | ⟨ht0, ht1⟩) | ⟨htf, ht1⟩)
        · rcases eq_or_lt_of_le (mem_Iic.mp ht0) with rfl | hlt
          · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
          · exact Or.inl (Or.inl ⟨htp, hlt⟩)
        · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
        · rcases eq_or_lt_of_le (mem_Ici.mp ht1) with rfl | hgt
          · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
          · exact Or.inr ⟨htf, hgt⟩
      · rintro ((⟨htp, ht0⟩ | ⟨ht1, ht2⟩) | ⟨htf, ht1⟩)
        · exact Or.inl (Or.inl ⟨htp, mem_Iic.mpr (mem_Iio.mp ht0).le⟩)
        · by_cases h0' : t ≤ 0
          · refine Or.inl (Or.inl ⟨hbp ?_, mem_Iic.mpr h0'⟩)
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos h0']; linarith
          · by_cases h1' : t ≤ 1
            · exact Or.inl (Or.inr ⟨by linarith, h1'⟩)
            · refine Or.inr ⟨hbf ?_, mem_Ici.mpr (by linarith)⟩
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
        · exact Or.inr ⟨htf, mem_Ici.mpr (mem_Ioi.mp ht1).le⟩
    rw [hJ_eq]
    exact ((c_past.open_dom.inter isOpen_Iio).union isOpen_Ioo).union
      ((c_fut.open_dom.preimage (continuous_id.sub continuous_const)).inter isOpen_Ioi)
  -- Show `IsPastInextendible D.spacetime J ζ`.
  have hζ_past : IsPastInextendible D.spacetime J ζ := by
    rintro ⟨q, hq⟩
    apply hcp_past
    refine ⟨q, ?_⟩
    have hbb_iff : BddBelow J ↔ BddBelow c_past.dom := by
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨min m 0, fun x hx => ?_⟩
        by_cases hx0 : x ≤ 0
        · exact (min_le_left _ _).trans (hm (Or.inl (Or.inl ⟨hx, hx0⟩)))
        · exact (min_le_right _ _).trans (le_of_not_ge hx0)
      · rintro ⟨m, hm⟩
        refine ⟨min m 0, ?_⟩
        rintro x ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨_, hx⟩)
        · exact (min_le_left _ _).trans (hm hx)
        · exact (min_le_right _ _).trans hx
        · exact (min_le_right _ _).trans (zero_le_one.trans hx)
    have hagree_neg : ∀ t < (0 : ℝ), ζ t = c_past.curve t := fun t ht => by
      simp [ζ, ζ₁, ht.le, show t ≤ 1 by linarith]
    by_cases hbb : BddBelow c_past.dom
    · have hbbJ : BddBelow J := hbb_iff.mpr hbb
      have hinf_eq : sInf J = sInf c_past.dom := by
        apply le_antisymm
        · refine le_csInf ⟨0, c_past.zero_mem⟩ fun x hx => ?_
          by_cases hx0 : x ≤ 0
          · exact csInf_le hbbJ (Or.inl (Or.inl ⟨hx, hx0⟩))
          · exact (csInf_le hbbJ (Or.inl (Or.inr ⟨le_rfl, zero_le_one⟩))).trans (le_of_not_ge hx0)
        · refine le_csInf ⟨0, Or.inl (Or.inr ⟨le_rfl, zero_le_one⟩)⟩ ?_
          rintro x ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨_, hx⟩)
          · exact csInf_le hbb hx
          · exact (csInf_le hbb c_past.zero_mem).trans hx
          · exact (csInf_le hbb c_past.zero_mem).trans (zero_le_one.trans hx)
      have ha_lt : sInf c_past.dom < 0 := by
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c_past.open_dom 0 c_past.zero_mem
        have hm : -r / 2 ∈ c_past.dom := hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, neg_div, abs_neg, abs_of_pos (half_pos hr)]
          linarith)
        exact lt_of_le_of_lt (csInf_le hbb hm) (by linarith)
      simp only [pastEnd, if_pos hbbJ, if_pos hbb, hinf_eq] at hq ⊢
      have hle : nhdsWithin (sInf c_past.dom) c_past.dom ≤ nhdsWithin (sInf c_past.dom) J := by
        rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha_lt)] with s hs hlt
        exact Or.inl (Or.inl ⟨hs, mem_Iic.mpr (mem_Iio.mp hlt).le⟩)
      refine (hq.mono_left hle).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha_lt)] with s hlt
      exact hagree_neg s (mem_Iio.mp hlt)
    · have hbbJ : ¬ BddBelow J := fun h => hbb (hbb_iff.mp h)
      simp only [pastEnd, if_neg hbbJ, if_neg hbb] at hq ⊢
      have hle : atBot ⊓ principal c_past.dom ≤ atBot ⊓ principal J := by
        rw [le_inf_iff]
        refine ⟨inf_le_left, ?_⟩
        rw [le_principal_iff, Filter.mem_inf_principal]
        filter_upwards [Iio_mem_atBot (0 : ℝ)] with s hs hsm
        exact Or.inl (Or.inl ⟨hsm, mem_Iic.mpr (mem_Iio.mp hs).le⟩)
      refine (hq.mono_left hle).congr' ?_
      filter_upwards [Filter.mem_inf_of_left (Iio_mem_atBot (0 : ℝ))] with s hs
      exact hagree_neg s (mem_Iio.mp hs)
  -- Show `IsFutureInextendible D.spacetime J ζ`.
  have hζ_fut : IsFutureInextendible D.spacetime J ζ := by
    rintro ⟨q, hq⟩
    apply hcf_fut
    refine ⟨q, ?_⟩
    have hba_iff : BddAbove J ↔ BddAbove c_fut.dom := by
      constructor
      · rintro ⟨M, hM⟩
        refine ⟨max (M - 1) 0, fun x hx => ?_⟩
        by_cases hx0 : 0 ≤ x
        · have hmem : x + 1 ∈ J :=
            Or.inr ⟨by show x + 1 - 1 ∈ c_fut.dom; simpa using hx, mem_Ici.mpr (by linarith)⟩
          linarith [hM hmem, le_max_left (M - 1) 0]
        · exact (le_max_right _ _).trans' (le_of_not_ge hx0)
      · rintro ⟨M, hM⟩
        refine ⟨max (M + 1) 1, ?_⟩
        rintro x ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨hx, _⟩)
        · exact (le_max_right _ _).trans' ((mem_Iic.mp hx).trans zero_le_one)
        · exact (le_max_right _ _).trans' hx
        · linarith [hM hx, le_max_left (M + 1) 1]
    have hagree_gt1 : ∀ t > (1 : ℝ), ζ t = c_fut.curve (t - 1) := fun t ht => by
      simp [ζ, not_le.mpr ht]
    by_cases hba : BddAbove c_fut.dom
    · have hbaJ : BddAbove J := hba_iff.mpr hba
      have hsup_eq : sSup J = sSup c_fut.dom + 1 := by
        apply le_antisymm
        · refine csSup_le ⟨1, Or.inl (Or.inr ⟨zero_le_one, le_rfl⟩)⟩ ?_
          rintro x ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨hx, _⟩)
          · have hx' : x ≤ 0 := mem_Iic.mp hx
            linarith [le_csSup hba c_fut.zero_mem]
          · linarith [le_csSup hba c_fut.zero_mem]
          · linarith [le_csSup hba hx]
        · have hle : sSup c_fut.dom ≤ sSup J - 1 := by
            refine csSup_le ⟨0, c_fut.zero_mem⟩ fun x hx => ?_
            by_cases hx0 : 0 ≤ x
            · have hxmem : x + 1 ∈ J :=
                Or.inr ⟨by show x + 1 - 1 ∈ c_fut.dom; simpa using hx, mem_Ici.mpr (by linarith)⟩
              linarith [le_csSup hbaJ hxmem]
            · linarith [le_csSup hbaJ (Or.inl (Or.inr ⟨zero_le_one, le_rfl⟩))]
          linarith
      have hb_gt : 0 < sSup c_fut.dom := by
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c_fut.open_dom 0 c_fut.zero_mem
        have hm : r / 2 ∈ c_fut.dom := hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
          linarith)
        exact lt_of_lt_of_le (by linarith) (le_csSup hba hm)
      simp only [futureEnd, if_pos hbaJ, if_pos hba, hsup_eq] at hq ⊢
      have hshift : Tendsto (fun s : ℝ => s + 1) (nhdsWithin (sSup c_fut.dom) c_fut.dom)
          (nhdsWithin (sSup c_fut.dom + 1) J) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((continuous_id.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hb_gt)] with s hs hpos
        have hpos' : 0 < s := mem_Ioi.mp hpos
        exact Or.inr ⟨by show s + 1 - 1 ∈ c_fut.dom; simpa using hs, mem_Ici.mpr (by linarith)⟩
      refine (hq.comp hshift).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb_gt)] with s hs
      have hs' : 0 < s := mem_Ioi.mp hs
      simp [Function.comp_apply, hagree_gt1 (s + 1) (by linarith)]
    · have hbaJ : ¬ BddAbove J := fun h => hba (hba_iff.mp h)
      simp only [futureEnd, if_neg hbaJ, if_neg hba] at hq ⊢
      have hshift : Tendsto (fun s : ℝ => s + 1) (atTop ⊓ principal c_fut.dom) (atTop ⊓ principal J) := by
        rw [tendsto_inf]
        refine ⟨(tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).mono_left inf_le_left, ?_⟩
        rw [tendsto_principal, Filter.eventually_inf_principal]
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs hsm
        have hs' : 0 < s := mem_Ioi.mp hs
        exact Or.inr ⟨by show s + 1 - 1 ∈ c_fut.dom; simpa using hsm, mem_Ici.mpr (by linarith)⟩
      refine (hq.comp hshift).congr' ?_
      filter_upwards [Filter.mem_inf_of_left (Ioi_mem_atTop (0 : ℝ))] with s hs
      have hs' : 0 < s := mem_Ioi.mp hs
      simp [Function.comp_apply, hagree_gt1 (s + 1) (by linarith)]
  -- Contradiction from `D.cauchy J ζ`: both `0` and `1` hit `Set.range D.embed`!
  obtain ⟨t_u, _, huniq⟩ := D.cauchy J ζ hJ_open hζ hζ_past hζ_fut
  have h0_mem : (0 : ℝ) ∈ J ∧ ζ 0 ∈ Set.range D.embed :=
    ⟨Or.inl (Or.inr ⟨le_rfl, zero_le_one⟩), by simpa [ζ, ζ₁, c_past.at_zero] using h0⟩
  have h1_mem : (1 : ℝ) ∈ J ∧ ζ 1 ∈ Set.range D.embed :=
    ⟨Or.inl (Or.inr ⟨zero_le_one, le_rfl⟩), by simpa [ζ, ζ₁, not_le.mpr zero_lt_one] using h1⟩
  have h01 : (0 : ℝ) = 1 := (huniq 0 h0_mem).trans (huniq 1 h1_mem).symm
  norm_num at h01

private lemma futureOf_true_disjoint_slice {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (p : M3.carrier) :
    D.embed p ∉ futureOf D.spacetime D.timeOrient true (Set.range D.embed) := by
  rintro ⟨q, hq, ⟨hfalse, _⟩ | ⟨γ, hγ, hγ0, hγ1⟩⟩
  · cases hfalse
  · have hγf : IsFutureCurveOn D.spacetime D.timeOrient false (Icc 0 1) γ := by
      refine ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun e he => ?_⟩
      obtain ⟨hLip, hae⟩ := hγ.2.2.2 e he
      exact ⟨hLip, hae.mono fun t ht => ⟨ht.1, ht.2.1, ht.2.2.le⟩⟩
    exact cauchy_acausal D hγf (hγ0.symm ▸ hq) (hγ1.symm ▸ ⟨p, rfl⟩)

private lemma isFutureCurveOn_of_nullRay {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {H : Set S.carrier} {I : Set ℝ} {γ : ℝ → S.carrier}
    (hγ : IsNullRayOn S τ H I γ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    IsFutureCurveOn S τ false (Icc a b) γ := by
  have hsub : Icc a b ⊆ I := fun s hs => hγ.2.2.1.out ha hb hs
  refine ⟨⟨a, left_mem_Icc.mpr hab.le⟩, ordConnected_Icc, hγ.2.2.2.2.2.1.mono hsub, fun e he => ?_⟩
  let J := Icc a b ∩ γ ⁻¹' e.source
  refine ⟨?_, ?_⟩
  · intro t ht
    have hcd := (hγ.2.2.2.2.2.2 t (hsub ht.1) e he ht.2).1
    obtain ⟨K, u, hu, hK⟩ := (hcd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).exists_lipschitzOnWith
    exact ⟨K, u, nhdsWithin_le_nhds hu, hK⟩
  · have hJ_meas : MeasurableSet J := by
      obtain ⟨U, hUopen, hUeq⟩ := continuousOn_iff'.mp (hγ.2.2.2.2.2.1.mono hsub) e.source e.open_source
      have hJeq : J = U ∩ Icc a b := by dsimp only [J]; rw [inter_comm]; exact hUeq
      rw [hJeq]
      exact hUopen.measurableSet.inter measurableSet_Icc
    refine ae_restrict_of_forall_mem hJ_meas fun t ht => ?_
    obtain ⟨hcd, hnull, hfut, _⟩ := hγ.2.2.2.2.2.2 t (hsub ht.1) e he ht.2
    exact ⟨hcd.differentiableAt (by norm_num), hfut, hnull.le⟩

private lemma nullRay_notMem_slice_of_pos {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) {H : Set D.spacetime.carrier} {I : Set ℝ}
    {γ : ℝ → D.spacetime.carrier} (hγ : IsNullRayOn D.spacetime D.timeOrient H I γ)
    (h0 : γ 0 ∈ Set.range D.embed) {t : ℝ} (ht : t ∈ I) (hpos : 0 < t) :
    γ t ∉ Set.range D.embed := by
  intro ht_slice
  have hfc := isFutureCurveOn_of_nullRay hγ hγ.1 ht hpos
  have hmap : MapsTo (fun s => t * s + 0) (Icc (0 : ℝ) 1) (Icc 0 t) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hfc01 := isFutureCurveOn_affine hpos hfc ⟨0, left_mem_Icc.mpr zero_le_one⟩
    ordConnected_Icc hmap
  exact cauchy_acausal D hfc01 (by simpa using h0) (by simpa using ht_slice)

private lemma futureOf_false_trans {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {B : Set S.carrier} {q₁ q₂ : S.carrier}
    (hq₁ : q₁ ∈ futureOf S τ false B)
    {η : ℝ → S.carrier} (hη : IsFutureCurveOn S τ false (Icc 0 1) η)
    (hη0 : η 0 = q₁) (hη1 : η 1 = q₂) :
    q₂ ∈ futureOf S τ false B := by
  obtain ⟨p, hp, ⟨_, rfl⟩ | ⟨η₀, hη₀, h00, h01⟩⟩ := hq₁
  · exact ⟨p, hp, Or.inr ⟨η, hη, hη0, hη1⟩⟩
  · have h1 : IsFutureCurveOn S τ false (Icc (0 : ℝ) (1 / 2)) (fun s => η₀ (2 * s + 0)) :=
      isFutureCurveOn_affine (by norm_num) hη₀ ⟨0, by norm_num⟩ ordConnected_Icc
        (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h2 : IsFutureCurveOn S τ false (Icc (1 / 2 : ℝ) 1) (fun s => η (2 * s + (-1))) :=
      isFutureCurveOn_affine (by norm_num) hη ⟨1, by norm_num⟩ ordConnected_Icc
        (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hgl := isFutureCurveOn_glue (b := (1 / 2 : ℝ))
      (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2))
      (⟨le_rfl, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1)
      (fun _ h => h.2) (fun _ h => h.1) h1 h2 (by norm_num [h01, hη0])
    have hun : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 = Icc 0 1 :=
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [hun] at hgl
    refine ⟨p, hp, Or.inr ⟨_, hgl, ?_, ?_⟩⟩
    · norm_num [h00]
    · norm_num [hη1]

private lemma isFutureCurveOn_chart_curve {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {e : OpenPartialHomeomorph S.carrier E4} (he : e ∈ smoothCharts E4 S.carrier)
    {c c' : ℝ → E4} {a b : ℝ} (hab : a < b)
    (hc_in : ∀ s ∈ Icc a b, c s ∈ e.target)
    (hc_d : ∀ s ∈ Icc a b, HasDerivAt c (c' s) s)
    (hc'_cont : ContinuousOn c' (Icc a b))
    (hc_tl : ∀ s ∈ Icc a b,
      metricPair (S.metric e (c s)) (c' s) (τ.vec e (c s)) < 0 ∧
      metricPair (S.metric e (c s)) (c' s) (c' s) ≤ 0) :
    IsFutureCurveOn S τ false (Icc a b) (fun s => e.symm (c s)) := by
  have hc_cont : ContinuousOn c (Icc a b) := fun s hs => (hc_d s hs).continuousAt.continuousWithinAt
  have hγ_cont : ContinuousOn (fun s => e.symm (c s)) (Icc a b) :=
    e.continuousOn_symm.comp hc_cont hc_in
  refine ⟨⟨a, left_mem_Icc.mpr hab.le⟩, ordConnected_Icc, hγ_cont, fun e' he' => ?_⟩
  let J := Icc a b ∩ (fun s => e.symm (c s)) ⁻¹' e'.source
  have hJ_meas : MeasurableSet J := by
    obtain ⟨U, hUopen, hUeq⟩ := continuousOn_iff'.mp hγ_cont e'.source e'.open_source
    have hJeq : J = U ∩ Icc a b := by dsimp only [J]; rw [inter_comm]; exact hUeq
    rw [hJeq]
    exact hUopen.measurableSet.inter measurableSet_Icc
  have hderiv_all : ∀ s ∈ J, HasDerivAt (fun r => e' (e.symm (c r)))
      (jacobian (fun x => e' (e.symm x)) (c s) *ᵥ c' s) s := fun s hs => by
    have hγc : ContinuousAt (fun r => e.symm (c r)) s :=
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hc_in s hs.1))).comp
        (hc_d s hs.1).continuousAt
    have hsrc_e : e.symm (c s) ∈ e.source := e.map_target (hc_in s hs.1)
    have hd_e : HasDerivAt (fun r => e (e.symm (c r))) (c' s) s := by
      have hev : (fun r => e (e.symm (c r))) =ᶠ[nhds s] c := by
        filter_upwards [(hc_d s hs.1).continuousAt.preimage_mem_nhds
          (e.open_target.mem_nhds (hc_in s hs.1))] with r hr
        exact e.right_inv hr
      exact (hc_d s hs.1).congr_of_eventuallyEq hev
    have hcomp := deriv_chart_comp he he' hγc hsrc_e hs.2 hd_e
    rwa [e.right_inv (hc_in s hs.1)] at hcomp
  refine ⟨?_, ?_⟩
  · intro s hs
    have hcd_tr : ContDiffAt ℝ 1 (fun x => e' (e.symm x)) (c s) := by
      have hsrc_e : e.symm (c s) ∈ e.source := e.map_target (hc_in s hs.1)
      have h1 := (smoothChart_contDiffAt_trans he he' hsrc_e hs.2).of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)
      rwa [e.right_inv (hc_in s hs.1)] at h1
    obtain ⟨K₁, V, hV, hLip₁⟩ := hcd_tr.exists_lipschitzOnWith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'_cont
    let K₂ : NNReal := ⟨max C 0, le_max_right _ _⟩
    have hpre : c ⁻¹' V ∈ nhds s := (hc_d s hs.1).continuousAt.preimage_mem_nhds hV
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨K₁ * K₂, Metric.ball s δ ∩ Icc a b,
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδpos))
        (mem_of_superset self_mem_nhdsWithin inter_subset_left), ?_⟩
    intro x hx y hy
    have hpair (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
        ‖c v - c u‖ ≤ (K₂ : ℝ) * (v - u) := by
      have hsub : Icc u v ⊆ Icc a b := fun r hr => ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
      exact norm_image_sub_le_of_norm_deriv_le_segment'
        (fun r hr => (hc_d r (hsub hr)).hasDerivWithinAt)
        (fun r hr => (hC r (hsub (Ico_subset_Icc_self hr))).trans (le_max_left C 0))
        v (right_mem_Icc.mpr huv)
    have h1 := hLip₁ (hδball hx.1) (hδball hy.1)
    have h2 : edist (c x) (c y) ≤ K₂ * edist x y := by
      rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
      have hle : ‖c x - c y‖ ≤ (K₂ : ℝ) * |x - y| := by
        rcases le_total x y with hxy | hyx
        · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
          exact hpair x y hx.2 hy.2 hxy
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
          exact hpair y x hy.2 hx.2 hyx
      calc ENNReal.ofReal ‖c x - c y‖
          ≤ ENNReal.ofReal ((K₂ : ℝ) * |x - y|) := ENNReal.ofReal_le_ofReal hle
        _ = (K₂ : ENNReal) * ENNReal.ofReal |x - y| := by
            rw [ENNReal.ofReal_mul K₂.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    calc edist (e' (e.symm (c x))) (e' (e.symm (c y)))
        ≤ K₁ * edist (c x) (c y) := h1
      _ ≤ K₁ * (K₂ * edist x y) := by gcongr
      _ = (K₁ * K₂ : NNReal) * edist x y := by push_cast; rw [mul_assoc]
  · refine ae_restrict_of_forall_mem hJ_meas fun s hs => ?_
    have hd := hderiv_all s hs
    have hsrc_e : e.symm (c s) ∈ e.source := e.map_target (hc_in s hs.1)
    have htl := hc_tl s hs.1
    have h1 := metricPair_tau_chart_compat τ he he' hsrc_e hs.2 (c' s)
    have h2 := metricPair_chart_compat he he' hsrc_e hs.2 (c' s) (c' s)
    rw [e.right_inv (hc_in s hs.1)] at h1 h2
    refine ⟨hd.differentiableAt, ?_, ?_⟩
    · rw [hd.deriv, h1]; exact htl.1
    · rw [hd.deriv, h2]; exact htl.2

end GlobalTimelikeFieldAndAcausality

section CaseOneCornerRoundingAndPushForward

/-- Corner rounding: if `γ` meets an outgoing generator `α` transversely at `γ t = α s₀`
(`g(v_γ, v_α) < 0`), then shortly after `t`, `γ (t + ε)` lies in `interior J⁺(B₀)`. -/
private lemma corner_rounding {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B₀ : InitialDomain M3)
    {H : Set D.spacetime.carrier} {I I₀ : Set ℝ}
    {γ α : ℝ → D.spacetime.carrier} {p₀ : M3.carrier}
    (hγ : IsNullRayOn D.spacetime D.timeOrient H I γ)
    (hα_gen : IsNullGenerator D B₀ true (outgoingBoundary D B₀) p₀ I₀ α)
    {t u s₀ : ℝ} (ht : t ∈ I) (hu : u ∈ I) (htu : t < u)
    (hs₀ : s₀ ∈ I₀) (hs₀_pos : 0 < s₀) (hmeet : α s₀ = γ t)
    {e : OpenPartialHomeomorph D.spacetime.carrier E4}
    (he : e ∈ smoothCharts E4 D.spacetime.carrier) (hqe : γ t ∈ e.source)
    (htrans : metricPair (D.spacetime.metric e (e (γ t)))
      (deriv (fun s => e (γ s)) t) (deriv (fun s => e (α s)) s₀) < 0) :
    ∃ ε > (0 : ℝ), t + ε < u ∧
      γ (t + ε) ∈ interior (futureOf D.spacetime D.timeOrient false (D.embed '' B₀.region)) := by
  let S := D.spacetime
  let τ := D.timeOrient
  let Jplus := futureOf S τ false (D.embed '' B₀.region)
  let hα := hα_gen.2.2.1
  let x₀ := e (γ t)
  let vγ := deriv (fun s => e (γ s)) t
  let vα := deriv (fun s => e (α s)) s₀
  let w₀ := vγ + vα
  have hx₀ : x₀ ∈ e.target := e.map_source hqe
  have hγ_ray := hγ.2.2.2.2.2.2 t ht e he hqe
  have hα_ray := hα.2.2.2.2.2.2 s₀ hs₀ e he (hmeet.symm ▸ hqe)
  have hg_symm : (S.metric e x₀).IsSymm := (S.lorentzian e he x₀ hx₀).1
  have hw₀_tl : metricPair (S.metric e x₀) w₀ w₀ < 0 := by
    have hvγ_null : metricPair (S.metric e x₀) vγ vγ = 0 := hγ_ray.2.1
    have hvα_null : metricPair (S.metric e x₀) vα vα = 0 := by simpa [x₀, hmeet] using hα_ray.2.1
    dsimp [w₀]
    rw [metricPair_add_left, metricPair_add_right, metricPair_add_right,
      metricPair_symm hg_symm vα vγ, hvγ_null, hvα_null]
    linarith
  have hw₀_fut : metricPair (S.metric e x₀) w₀ (τ.vec e x₀) < 0 := by
    have h1 : metricPair (S.metric e x₀) vγ (τ.vec e x₀) < 0 := hγ_ray.2.2.1
    have h2 : metricPair (S.metric e x₀) vα (τ.vec e x₀) < 0 := by simpa [x₀, hmeet] using hα_ray.2.2.1
    dsimp [w₀]
    rw [metricPair_add_left]
    linarith
  -- Choose balls around `x₀` and `w₀` where the metric pairing stays strictly negative.
  have hcont_qq : ContinuousAt (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 p.2) (x₀, w₀) := by
    have hon : ContinuousOn (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 p.2) (e.target ×ˢ Set.univ) := by
      unfold metricPair
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have h1 : ContinuousOn (fun p : E4 × E4 => p.2 i) (e.target ×ˢ Set.univ) :=
        ((continuous_apply i).comp continuous_snd).continuousOn
      have h2 : ContinuousOn (fun p : E4 × E4 => S.metric e p.1 i j) (e.target ×ˢ Set.univ) :=
        (S.metric_smooth e he i j).continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
      have h3 : ContinuousOn (fun p : E4 × E4 => p.2 j) (e.target ×ˢ Set.univ) :=
        ((continuous_apply j).comp continuous_snd).continuousOn
      exact (h1.mul h2).mul h3
    exact hon.continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
  have hcont_qt : ContinuousAt (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 (τ.vec e p.1)) (x₀, w₀) := by
    have hon : ContinuousOn (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 (τ.vec e p.1)) (e.target ×ˢ Set.univ) := by
      unfold metricPair
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have h1 : ContinuousOn (fun p : E4 × E4 => p.2 i) (e.target ×ˢ Set.univ) :=
        ((continuous_apply i).comp continuous_snd).continuousOn
      have h2 : ContinuousOn (fun p : E4 × E4 => S.metric e p.1 i j) (e.target ×ˢ Set.univ) :=
        (S.metric_smooth e he i j).continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
      have h3 : ContinuousOn (fun p : E4 × E4 => τ.vec e p.1 j) (e.target ×ˢ Set.univ) :=
        ((continuous_apply j).comp_continuousOn (τ.cont e he)).comp continuousOn_fst (fun _ hp => hp.1)
      exact (h1.mul h2).mul h3
    exact hon.continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
  have hprod_ev : ∀ᶠ p in nhds x₀ ×ˢ nhds w₀,
      p.1 ∈ e.target ∧ metricPair (S.metric e p.1) p.2 p.2 < 0 ∧
      metricPair (S.metric e p.1) p.2 (τ.vec e p.1) < 0 := by
    have h1 : ∀ᶠ p : E4 × E4 in nhds (x₀, w₀), p.1 ∈ e.target :=
      continuousAt_fst.preimage_mem_nhds (e.open_target.mem_nhds hx₀)
    have h2 : ∀ᶠ p : E4 × E4 in nhds (x₀, w₀), metricPair (S.metric e p.1) p.2 p.2 < 0 :=
      hcont_qq.eventually (Iio_mem_nhds hw₀_tl)
    have h3 : ∀ᶠ p : E4 × E4 in nhds (x₀, w₀), metricPair (S.metric e p.1) p.2 (τ.vec e p.1) < 0 :=
      hcont_qt.eventually (Iio_mem_nhds hw₀_fut)
    rw [← nhds_prod_eq]
    exact h1.and (h2.and h3)
  rw [Filter.eventually_prod_iff] at hprod_ev
  obtain ⟨Px, hPx, Pw, hPw, hPxw⟩ := hprod_ev
  obtain ⟨r_x, hr_x, hball_x⟩ := Metric.eventually_nhds_iff.mp hPx
  obtain ⟨r_w, hr_w, hball_w⟩ := Metric.eventually_nhds_iff.mp hPw
  have hgood_xw : ∀ x ∈ Metric.closedBall x₀ (r_x / 2), ∀ w ∈ Metric.ball w₀ r_w,
      x ∈ e.target ∧ metricPair (S.metric e x) w w < 0 ∧
      metricPair (S.metric e x) w (τ.vec e x) < 0 := fun x hx w hw =>
    hPxw (hball_x (lt_of_le_of_lt hx (half_lt_self hr_x))) (hball_w hw)
  -- Use `hasDerivAt_iff_tendsto_slope` on `e ∘ γ` at `t` and `e ∘ α` at `s₀`.
  have hγ_d : HasDerivAt (fun s => e (γ s)) vγ t := (hγ_ray.1.differentiableAt (by norm_num)).hasDerivAt
  have hα_d : HasDerivAt (fun s => e (α s)) vα s₀ := (hα_ray.1.differentiableAt (by norm_num)).hasDerivAt
  have hslope_γ : Tendsto (fun ε : ℝ => ε⁻¹ • (e (γ (t + ε)) - x₀)) (nhdsWithin 0 (Ioi 0)) (nhds vγ) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hγ_d)
    have h2 : Tendsto (fun ε : ℝ => t + ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin t {t}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      have h2a : Tendsto (fun ε : ℝ => t + ε) (nhdsWithin 0 (Ioi 0)) (nhds t) := by
        simpa using (tendsto_const_nhds (x := t)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))))
      refine ⟨h2a, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith [mem_Ioi.mp hε]
    refine (h1.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp [Function.comp_apply, slope_def_module, x₀]
  have hslope_α : Tendsto (fun ε : ℝ => ε⁻¹ • (x₀ - e (α (s₀ - ε)))) (nhdsWithin 0 (Ioi 0)) (nhds vα) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hα_d)
    have h2 : Tendsto (fun ε : ℝ => s₀ - ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin s₀ {s₀}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      have h2a : Tendsto (fun ε : ℝ => s₀ - ε) (nhdsWithin 0 (Ioi 0)) (nhds s₀) := by
        simpa using (tendsto_const_nhds (x := s₀)).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))))
      refine ⟨h2a, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith [mem_Ioi.mp hε]
    refine (h1.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, slope_def_module, x₀, ← hmeet, sub_sub_cancel_left,
      inv_neg, neg_smul, ← smul_neg, neg_sub]
  have hslope_sum : Tendsto (fun ε : ℝ => ε⁻¹ • (e (γ (t + ε)) - e (α (s₀ - ε))))
      (nhdsWithin 0 (Ioi 0)) (nhds w₀) := by
    refine (hslope_γ.add hslope_α).congr fun ε => ?_
    rw [← smul_add, sub_add_sub_cancel]
  have hγ_lim : Tendsto (fun ε : ℝ => e (γ (t + ε))) (nhdsWithin 0 (Ioi 0)) (nhds x₀) := by
    have h1 : Tendsto (fun ε : ℝ => t + ε) (nhdsWithin 0 (Ioi 0)) (nhds t) := by
      simpa using (tendsto_const_nhds (x := t)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))))
    exact hγ_d.continuousAt.tendsto.comp h1
  have hα_lim : Tendsto (fun ε : ℝ => e (α (s₀ - ε))) (nhdsWithin 0 (Ioi 0)) (nhds x₀) := by
    have h1 : Tendsto (fun ε : ℝ => s₀ - ε) (nhdsWithin 0 (Ioi 0)) (nhds s₀) := by
      simpa using (tendsto_const_nhds (x := s₀)).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))))
    simpa [Function.comp_def, x₀, hmeet] using hα_d.continuousAt.tendsto.comp h1
  have hγ_src_lim : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), γ (t + ε) ∈ e.source := by
    have hcontI : ContinuousWithinAt γ I t := hγ.2.2.2.2.2.1 t ht
    have htend : Tendsto (fun ε : ℝ => t + ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin t I) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using (tendsto_const_nhds (x := t)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))), ?_⟩
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htu)))] with ε hε
      exact hγ.2.2.1.out ht hu ⟨by linarith [mem_Ioi.mp hε.1], by linarith [mem_Iio.mp hε.2]⟩
    exact (hcontI.tendsto.comp htend) (e.open_source.mem_nhds hqe)
  have hα_src_lim : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), α (s₀ - ε) ∈ e.source := by
    have hcontI : ContinuousWithinAt α I₀ s₀ := hα.2.2.2.2.2.1 s₀ hs₀
    have htend : Tendsto (fun ε : ℝ => s₀ - ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin s₀ I₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using (tendsto_const_nhds (x := s₀)).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))), ?_⟩
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hs₀_pos))] with ε hε
      exact hα.2.2.1.out hα.1 hs₀ ⟨by linarith [mem_Iio.mp hε.2], by linarith [mem_Ioi.mp hε.1]⟩
    exact (hcontI.tendsto.comp htend) (e.open_source.mem_nhds (hmeet.symm ▸ hqe))
  have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < ε ∧ t + ε < u ∧ 0 < s₀ - ε ∧
      γ (t + ε) ∈ e.source ∧ α (s₀ - ε) ∈ e.source ∧
      e (γ (t + ε)) ∈ Metric.ball x₀ (r_x / 4) ∧
      e (α (s₀ - ε)) ∈ Metric.ball x₀ (r_x / 4) ∧
      ε⁻¹ • (e (γ (t + ε)) - e (α (s₀ - ε))) ∈ Metric.ball w₀ (r_w / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (sub_pos.mpr htu) hs₀_pos)),
      hγ_src_lim, hα_src_lim,
      hγ_lim.eventually (Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < r_x / 4)),
      hα_lim.eventually (Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < r_x / 4)),
      hslope_sum.eventually (Metric.ball_mem_nhds w₀ (by positivity : (0 : ℝ) < r_w / 2))] with ε hε1 hε2 hγs hαs h1 h2 h3
    have hε2' := lt_min_iff.mp (mem_Iio.mp hε2)
    exact ⟨mem_Ioi.mp hε1, by linarith, by linarith, hγs, hαs, h1, h2, h3⟩
  obtain ⟨ε, hεpos, hεu, hεs₀, hγ_src, hα_src, hx2_ball, hx1_ball, hslope_ball⟩ := hall.exists
  let x₁ := e (α (s₀ - ε))
  let x₂ := e (γ (t + ε))
  let δ := min (r_x / 4) (ε * r_w / 8)
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  -- Show `α (s₀ - ε) ∈ closure Jplus`.
  have hs₀ε_mem : s₀ - ε ∈ I₀ := hα.2.2.1.out hα.1 hs₀ ⟨hεs₀.le, by linarith⟩
  have hα_cl : α (s₀ - ε) ∈ closure Jplus := by
    have hmemS : α (s₀ - ε) ∈ outgoingBoundary D B₀ := hα.2.2.2.2.1 hs₀ε_mem
    have hnot_slice : α (s₀ - ε) ∉ Set.range D.embed :=
      nullRay_notMem_slice_of_pos D hα ⟨p₀, hα_gen.2.1.1.symm⟩ hs₀ε_mem hεs₀
    rcases hmemS with ⟨hfr, _⟩ | ⟨p', _, hp'⟩
    · exact frontier_subset_closure hfr
    · exact (hnot_slice ⟨p', hp'⟩).elim
  -- Pick `q' ∈ Jplus` inside the open neighborhood `e.source ∩ e ⁻¹' Metric.ball x₁ δ` of `α (s₀ - ε)`.
  have hopen1 : IsOpen (e.source ∩ e ⁻¹' Metric.ball x₁ δ) := e.isOpen_inter_preimage Metric.isOpen_ball
  have hmem1 : α (s₀ - ε) ∈ e.source ∩ e ⁻¹' Metric.ball x₁ δ := ⟨hα_src, Metric.mem_ball_self hδpos⟩
  obtain ⟨q', ⟨hq'_src, hq'_ball⟩, hq'_J⟩ := mem_closure_iff.mp hα_cl _ hopen1 hmem1
  let x' := e q'
  -- Show the whole open neighborhood `e.source ∩ e ⁻¹' Metric.ball x₂ δ` of `γ (t + ε)` lies in `Jplus`!
  have hopen2 : IsOpen (e.source ∩ e ⁻¹' Metric.ball x₂ δ) := e.isOpen_inter_preimage Metric.isOpen_ball
  have hsub2 : e.source ∩ e ⁻¹' Metric.ball x₂ δ ⊆ Jplus := by
    intro q ⟨hq_src, hq_ball⟩
    let y := e q
    let c : ℝ → E4 := fun lam => (1 - lam) • x' + lam • y
    have hx'_cl : x' ∈ Metric.closedBall x₀ (r_x / 2) := by
      rw [Metric.mem_closedBall]
      have hlt : dist x' x₀ < r_x / 2 :=
        calc dist x' x₀ ≤ dist x' x₁ + dist x₁ x₀ := dist_triangle _ _ _
          _ < δ + r_x / 4 := add_lt_add hq'_ball hx1_ball
          _ ≤ r_x / 4 + r_x / 4 := add_le_add (min_le_left (r_x / 4) (ε * r_w / 8)) le_rfl
          _ = r_x / 2 := by ring
      exact hlt.le
    have hy_cl : y ∈ Metric.closedBall x₀ (r_x / 2) := by
      rw [Metric.mem_closedBall]
      have hlt : dist y x₀ < r_x / 2 :=
        calc dist y x₀ ≤ dist y x₂ + dist x₂ x₀ := dist_triangle _ _ _
          _ < δ + r_x / 4 := add_lt_add hq_ball hx2_ball
          _ ≤ r_x / 4 + r_x / 4 := add_le_add (min_le_left (r_x / 4) (ε * r_w / 8)) le_rfl
          _ = r_x / 2 := by ring
      exact hlt.le
    have hc_cl : ∀ lam ∈ Icc (0 : ℝ) 1, c lam ∈ Metric.closedBall x₀ (r_x / 2) := fun lam hlam =>
      (convex_closedBall x₀ (r_x / 2)) hx'_cl hy_cl (by linarith [hlam.2]) hlam.1 (by ring)
    have hdir_ball : ε⁻¹ • (y - x') ∈ Metric.ball w₀ r_w := by
      rw [Metric.mem_ball]
      have hdiff : dist (ε⁻¹ • (y - x')) (ε⁻¹ • (x₂ - x₁)) < r_w / 2 := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hεpos.le)]
        have hsub : (y - x') - (x₂ - x₁) = (y - x₂) + (x₁ - x') := by abel
        rw [hsub]
        have htri : ‖(y - x₂) + (x₁ - x')‖ < 2 * δ := by
          calc ‖(y - x₂) + (x₁ - x')‖ ≤ ‖y - x₂‖ + ‖x₁ - x'‖ := norm_add_le _ _
            _ = dist y x₂ + dist x' x₁ := by rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x₁ x']
            _ < δ + δ := add_lt_add hq_ball hq'_ball
            _ = 2 * δ := by ring
        have hδ_le : 2 * δ ≤ ε * r_w / 4 := by linarith [min_le_right (r_x / 4) (ε * r_w / 8)]
        calc ε⁻¹ * ‖(y - x₂) + (x₁ - x')‖ < ε⁻¹ * (2 * δ) := mul_lt_mul_of_pos_left htri (inv_pos.mpr hεpos)
          _ ≤ ε⁻¹ * (ε * r_w / 4) := mul_le_mul_of_nonneg_left hδ_le (inv_nonneg.mpr hεpos.le)
          _ = r_w / 4 := by field_simp [hεpos.ne']
          _ < r_w / 2 := by linarith
      calc dist (ε⁻¹ • (y - x')) w₀
          ≤ dist (ε⁻¹ • (y - x')) (ε⁻¹ • (x₂ - x₁)) + dist (ε⁻¹ • (x₂ - x₁)) w₀ := dist_triangle _ _ _
        _ < r_w / 2 + r_w / 2 := add_lt_add hdiff hslope_ball
        _ = r_w := by ring
    have hc_d : ∀ lam ∈ Icc (0 : ℝ) 1, HasDerivAt c (y - x') lam := fun lam _ => by
      have h1 : HasDerivAt (fun r : ℝ => (1 - r) • x') ((-1 : ℝ) • x') lam := by
        have h1a := ((hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)).smul_const x'
        simpa using h1a
      have h2 : HasDerivAt (fun r : ℝ => r • y) ((1 : ℝ) • y) lam :=
        (hasDerivAt_id lam).smul_const y
      have hadd : HasDerivAt c ((-1 : ℝ) • x' + (1 : ℝ) • y) lam := h1.add h2
      have heq : (-1 : ℝ) • x' + (1 : ℝ) • y = y - x' := by rw [neg_one_smul, one_smul]; abel
      rwa [heq] at hadd
    have hfc : IsFutureCurveOn S τ false (Icc 0 1) (fun lam => e.symm (c lam)) := by
      refine isFutureCurveOn_chart_curve he zero_lt_one
        (fun lam hlam => (hgood_xw (c lam) (hc_cl lam hlam) _ hdir_ball).1)
        hc_d continuousOn_const fun lam hlam => ?_
      have hg := hgood_xw (c lam) (hc_cl lam hlam) _ hdir_ball
      set w := ε⁻¹ • (y - x')
      have hyx : y - x' = ε • w := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hεpos.ne', one_smul]
      refine ⟨?_, ?_⟩
      · rw [hyx, metricPair_smul_left]
        exact mul_neg_of_pos_of_neg hεpos hg.2.2
      · rw [hyx, metricPair_smul_left, metricPair_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos hεpos.le
          (mul_nonpos_of_nonneg_of_nonpos hεpos.le hg.2.1.le)
    have h0 : e.symm (c 0) = q' := by
      simp only [c, sub_zero, one_smul, zero_smul, add_zero, x']
      exact e.left_inv hq'_src
    have h1 : e.symm (c 1) = q := by
      simp only [c, sub_self, zero_smul, one_smul, zero_add, y]
      exact e.left_inv hq_src
    exact futureOf_false_trans hq'_J hfc h0 h1
  exact ⟨ε, hεpos, hεu, interior_maximal hsub2 hopen2 ⟨hγ_src, Metric.mem_ball_self hδpos⟩⟩

/-- Local causal push-forward of `interior J⁺(B₀)` along the null ray `γ`. -/
private lemma local_push_interior {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B₀ : InitialDomain M3)
    {H : Set D.spacetime.carrier} {I : Set ℝ} {γ : ℝ → D.spacetime.carrier}
    (hγ : IsNullRayOn D.spacetime D.timeOrient H I γ) {sstar : ℝ} (hsstar : sstar ∈ I) :
    ∃ r > (0 : ℝ), ∀ a b : ℝ, a ∈ I → b ∈ I →
      sstar - r < a → a < b → b < sstar + r →
      γ a ∈ interior (futureOf D.spacetime D.timeOrient false (D.embed '' B₀.region)) →
      γ b ∈ interior (futureOf D.spacetime D.timeOrient false (D.embed '' B₀.region)) := by
  let S := D.spacetime
  let τ := D.timeOrient
  let Jplus := futureOf S τ false (D.embed '' B₀.region)
  let e := chartAt E4 (γ sstar)
  have he : e ∈ smoothCharts E4 S.carrier := IsManifold.chart_mem_maximalAtlas (γ sstar)
  have hqs : γ sstar ∈ e.source := mem_chart_source E4 (γ sstar)
  let xstar := e (γ sstar)
  have hxt : xstar ∈ e.target := e.map_source hqs
  let vstar := deriv (fun s => e (γ s)) sstar
  let τstar := τ.vec e xstar
  have hray_star := hγ.2.2.2.2.2.2 sstar hsstar e he hqs
  have hτ_neg : metricPair (S.metric e xstar) τstar τstar < 0 := τ.timelike e he xstar hxt
  have hvτ_neg : metricPair (S.metric e xstar) vstar τstar < 0 := hray_star.2.2.1
  let cgood : ℝ := -(metricPair (S.metric e xstar) vstar τstar) / 2
  have hcgood : 0 < cgood := by dsimp [cgood]; linarith
  -- Choose `r_x > 0` and `r_v > 0` so `closedBall xstar r_x ⊆ e.target` and inequalities hold uniformly.
  have hcont_1 : ContinuousAt (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 τstar) (xstar, vstar) := by
    have hon : ContinuousOn (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 τstar) (e.target ×ˢ Set.univ) := by
      unfold metricPair
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (((continuous_apply i).comp continuous_snd).continuousOn.mul
        ((S.metric_smooth e he i j).continuousOn.comp continuousOn_fst (fun _ hp => hp.1))).mul
        continuousOn_const
    exact hon.continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hxt, mem_univ _⟩)
  have hcont_2 : ContinuousAt (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 (τ.vec e p.1)) (xstar, vstar) := by
    have hon : ContinuousOn (fun p : E4 × E4 => metricPair (S.metric e p.1) p.2 (τ.vec e p.1)) (e.target ×ˢ Set.univ) := by
      unfold metricPair
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (((continuous_apply i).comp continuous_snd).continuousOn.mul
        ((S.metric_smooth e he i j).continuousOn.comp continuousOn_fst (fun _ hp => hp.1))).mul
        (((continuous_apply j).comp_continuousOn (τ.cont e he)).comp continuousOn_fst (fun _ hp => hp.1))
    exact hon.continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hxt, mem_univ _⟩)
  have hcont_3 : ContinuousAt (fun x : E4 => metricPair (S.metric e x) τstar τstar) xstar := by
    have hon : ContinuousOn (fun x : E4 => metricPair (S.metric e x) τstar τstar) e.target := by
      unfold metricPair
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (continuousOn_const.mul (S.metric_smooth e he i j).continuousOn).mul continuousOn_const
    exact hon.continuousAt (e.open_target.mem_nhds hxt)
  have hcont_4 : ContinuousAt (fun x : E4 => metricPair (S.metric e x) τstar (τ.vec e x)) xstar := by
    have hon : ContinuousOn (fun x : E4 => metricPair (S.metric e x) τstar (τ.vec e x)) e.target := by
      unfold metricPair
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (continuousOn_const.mul (S.metric_smooth e he i j).continuousOn).mul
        ((continuous_apply j).comp_continuousOn (τ.cont e he))
    exact hon.continuousAt (e.open_target.mem_nhds hxt)
  have hprod_ev : ∀ᶠ p in nhds xstar ×ˢ nhds vstar,
      p.1 ∈ e.target ∧
      metricPair (S.metric e p.1) p.2 τstar < -cgood ∧
      metricPair (S.metric e p.1) p.2 (τ.vec e p.1) < 0 ∧
      metricPair (S.metric e p.1) τstar τstar < 0 ∧
      metricPair (S.metric e p.1) τstar (τ.vec e p.1) < 0 := by
    rw [← nhds_prod_eq]
    refine (continuousAt_fst.tendsto.eventually (e.open_target.mem_nhds hxt)).and ?_
    refine (hcont_1.eventually (Iio_mem_nhds (by dsimp [cgood]; linarith))).and ?_
    refine (hcont_2.eventually (Iio_mem_nhds hvτ_neg)).and ?_
    refine ((hcont_3.comp_of_eq (continuousAt_fst (p := (xstar, vstar))) rfl).eventually (Iio_mem_nhds hτ_neg)).and ?_
    exact (hcont_4.comp_of_eq (continuousAt_fst (p := (xstar, vstar))) rfl).eventually (Iio_mem_nhds hτ_neg)
  rw [Filter.eventually_prod_iff] at hprod_ev
  obtain ⟨Px, hPx, Pv, hPv, hPxv⟩ := hprod_ev
  obtain ⟨rx0, hrx0, hball_x0⟩ := Metric.eventually_nhds_iff.mp hPx
  obtain ⟨rv, hrv, hball_v⟩ := Metric.eventually_nhds_iff.mp hPv
  let rx := rx0 / 2
  have hrx : 0 < rx := half_pos hrx0
  have hKx_sub : Metric.closedBall xstar rx ⊆ e.target := fun x hx =>
    (hPxv (hball_x0 (lt_of_le_of_lt hx (half_lt_self hrx0))) (hball_v (Metric.mem_ball_self hrv))).1
  -- Uniform Lipschitz constant `L_g` for all entries `S.metric e · i j` on `closedBall xstar rx`.
  have hLip_entry (i j : Fin 4) : ∃ K : NNReal,
      LipschitzOnWith K (fun x => S.metric e x i j) (Metric.closedBall xstar rx) :=
    ((S.metric_smooth e he i j).mono hKx_sub).exists_lipschitzOnWith (by simp)
      (convex_closedBall xstar rx) (isCompact_closedBall xstar rx)
  choose K_ij hK_ij using hLip_entry
  let L_g : ℝ := (Finset.univ.sup fun p : Fin 4 × Fin 4 => (K_ij p.1 p.2 : NNReal) : NNReal) + 1
  have hLg_pos : 0 < L_g := by dsimp [L_g]; positivity
  have hmetric_lip (i j : Fin 4) {x y : E4} (hx : x ∈ Metric.closedBall xstar rx)
      (hy : y ∈ Metric.closedBall xstar rx) :
      |S.metric e x i j - S.metric e y i j| ≤ L_g * ‖x - y‖ := by
    have hK_le : (K_ij i j : ℝ) ≤ L_g := by
      have hsup : K_ij i j ≤ Finset.univ.sup fun p : Fin 4 × Fin 4 => K_ij p.1 p.2 :=
        Finset.le_sup (f := fun p : Fin 4 × Fin 4 => K_ij p.1 p.2) (Finset.mem_univ (i, j))
      have hR : (K_ij i j : ℝ) ≤ (Finset.univ.sup fun p : Fin 4 × Fin 4 => K_ij p.1 p.2 : NNReal) :=
        NNReal.coe_le_coe.mpr hsup
      dsimp [L_g]; linarith
    have hed := hK_ij i j hx hy
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (K_ij i j).coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (K_ij i j).coe_nonneg (norm_nonneg _))] at hed
    exact hed.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
  let Mv : ℝ := ‖vstar‖ + rv + 1
  have hMv_pos : 0 < Mv := by dsimp [Mv]; positivity
  -- Choose `r > 0` so on `I ∩ Ioo (sstar - r) (sstar + r)`, `γ s ∈ e.source`, `e (γ s) ∈ ball xstar (rx/2)`,
  -- `deriv (e ∘ γ) s ∈ ball vstar rv`, and `32 * L_g * Mv^2 * r * (‖τstar‖ + 1) ≤ cgood / 2`.
  have hγ_c_at : ContinuousAt (fun s => e (γ s)) sstar := (hray_star.1.differentiableAt (by norm_num)).continuousAt
  have hγ_d_at : ContinuousAt (deriv (fun s => e (γ s))) sstar :=
    (hray_star.1.derivWithin (m := 1) (by norm_num)).continuousAt
  have hsrc_ev : ∀ᶠ s in nhdsWithin sstar I, γ s ∈ e.source :=
    (hγ.2.2.2.2.2.1 sstar hsstar) (e.open_source.mem_nhds hqs)
  have hev_all : ∀ᶠ s in nhdsWithin sstar I,
      γ s ∈ e.source ∧ e (γ s) ∈ Metric.ball xstar (rx / 2) ∧
      deriv (fun u => e (γ u)) s ∈ Metric.ball vstar rv := by
    refine hsrc_ev.and ?_
    refine ((hγ_c_at.eventually (Metric.ball_mem_nhds xstar (half_pos hrx))).filter_mono nhdsWithin_le_nhds).and ?_
    exact (hγ_d_at.eventually (Metric.ball_mem_nhds vstar hrv)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r₁, hr₁, hr₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
  let r := min r₁ (cgood / (64 * L_g * Mv ^ 2 * (‖τstar‖ + 1)))
  have hrpos : 0 < r := lt_min hr₁ (by positivity)
  refine ⟨r, hrpos, fun a b ha hb hlo hab hhi hga_int => ?_⟩
  have hIcc_sub : Icc a b ⊆ I := fun s hs => hγ.2.2.1.out ha hb hs
  have hIcc_good : ∀ s ∈ Icc a b,
      γ s ∈ e.source ∧ e (γ s) ∈ Metric.ball xstar (rx / 2) ∧
      deriv (fun u => e (γ u)) s ∈ Metric.ball vstar rv := fun s hs => by
    refine hr₁_spec ⟨?_, hIcc_sub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hrle : r ≤ r₁ := min_le_left _ _
    constructor <;> linarith [hs.1, hs.2]
  -- Extract an open ball around `e (γ a)` mapped by `e.symm` into `Jplus`.
  have hga_src : γ a ∈ e.source := (hIcc_good a (left_mem_Icc.mpr hab.le)).1
  have hgb_src : γ b ∈ e.source := (hIcc_good b (right_mem_Icc.mpr hab.le)).1
  have hpre_int : e.symm ⁻¹' interior Jplus ∈ nhds (e (γ a)) :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hga_src))).preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa [e.left_inv hga_src] using hga_int))
  obtain ⟨ρa0, hρa0, hball_a0⟩ := Metric.mem_nhds_iff.mp hpre_int
  let ρa := min ρa0 (rx / 2)
  have hρa : 0 < ρa := lt_min hρa0 (half_pos hrx)
  let lam : ℝ := ρa / (4 * (b - a) * (‖τstar‖ + 1))
  have hlam : 0 < lam := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  let δy : ℝ := min (ρa / 2) (cgood * lam / (32 * L_g * Mv ^ 2))
  have hδy : 0 < δy := lt_min (half_pos hρa) (by positivity)
  -- Show the open neighborhood `e.source ∩ e ⁻¹' Metric.ball (e (γ b)) δy` of `γ b` lies in `Jplus`!
  have hopen_b : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e (γ b)) δy) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  have hsub_b : e.source ∩ e ⁻¹' Metric.ball (e (γ b)) δy ⊆ Jplus := by
    intro q ⟨hq_src, hq_ball⟩
    let y := e q
    let c : ℝ → E4 := fun s => e (γ s) + (y - e (γ b)) - (lam * (b - s)) • τstar
    let c' : ℝ → E4 := fun s => deriv (fun u => e (γ u)) s + lam • τstar
    have hc_dist : ∀ s ∈ Icc a b, ‖c s - e (γ s)‖ < δy + lam * (b - a) * (‖τstar‖ + 1) := fun s hs => by
      have hsub : c s - e (γ s) = (y - e (γ b)) - (lam * (b - s)) • τstar := by dsimp [c]; abel
      rw [hsub]
      have h1 : ‖y - e (γ b)‖ < δy := by simpa [dist_eq_norm] using hq_ball
      have h2 : ‖(lam * (b - s)) • τstar‖ ≤ lam * (b - a) * (‖τstar‖ + 1) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hs.2))]
        have hle1 : b - s ≤ b - a := by linarith only [hs.1]
        have hle2 : ‖τstar‖ ≤ ‖τstar‖ + 1 := by linarith
        calc lam * (b - s) * ‖τstar‖
            ≤ lam * (b - a) * ‖τstar‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 hlam.le) (norm_nonneg τstar)
          _ ≤ lam * (b - a) * (‖τstar‖ + 1) :=
              mul_le_mul_of_nonneg_left hle2 (mul_nonneg hlam.le (sub_nonneg.mpr hab.le))
      calc ‖(y - e (γ b)) - (lam * (b - s)) • τstar‖
          ≤ ‖y - e (γ b)‖ + ‖(lam * (b - s)) • τstar‖ := norm_sub_le _ _
        _ < δy + lam * (b - a) * (‖τstar‖ + 1) := add_lt_add_of_lt_of_le h1 h2
    have hlam_bound : lam * (b - a) * (‖τstar‖ + 1) = ρa / 4 := by
      dsimp [lam]
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hτp : ‖τstar‖ + 1 ≠ 0 := by positivity
      field_simp [hba, hτp]
    have hc_cl : ∀ s ∈ Icc a b, c s ∈ Metric.closedBall xstar rx := fun s hs => by
      have h1 := hc_dist s hs
      have h2 := (hIcc_good s hs).2.1
      rw [Metric.mem_closedBall]
      exact le_of_lt <|
        calc dist (c s) xstar ≤ dist (c s) (e (γ s)) + dist (e (γ s)) xstar := dist_triangle _ _ _
          _ < (δy + lam * (b - a) * (‖τstar‖ + 1)) + rx / 2 := add_lt_add (by rwa [dist_eq_norm]) h2
          _ ≤ (ρa / 2 + ρa / 4) + rx / 2 := by
              rw [hlam_bound]
              linarith only [show δy ≤ ρa / 2 from min_le_left _ _]
          _ ≤ rx := by linarith only [show ρa ≤ rx / 2 from min_le_right _ _, hrx]
    have hc_d : ∀ s ∈ Icc a b, HasDerivAt c (c' s) s := fun s hs => by
      have hray := hγ.2.2.2.2.2.2 s (hIcc_sub hs) e he (hIcc_good s hs).1
      have h1 : HasDerivAt (fun u => e (γ u)) (deriv (fun u => e (γ u)) s) s :=
        (hray.1.differentiableAt (by norm_num)).hasDerivAt
      have h2 : HasDerivAt (fun u => e (γ u) + (y - e (γ b))) (deriv (fun u => e (γ u)) s) s :=
        h1.add_const _
      have h3 : HasDerivAt (fun u => (lam * (b - u)) • τstar) ((-lam) • τstar) s := by
        have ha1 : HasDerivAt (fun u => lam * (b - u)) (-lam) s := by
          have := ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul lam
          simpa using this
        exact ha1.smul_const τstar
      have h4 : HasDerivAt c (deriv (fun u => e (γ u)) s - (-lam) • τstar) s := h2.sub h3
      rwa [neg_smul, sub_neg_eq_add] at h4
    have hc'_cont : ContinuousOn c' (Icc a b) := fun s hs => by
      have hray := hγ.2.2.2.2.2.2 s (hIcc_sub hs) e he (hIcc_good s hs).1
      exact ((hray.1.derivWithin (m := 1) (by norm_num)).continuousAt.add continuousAt_const).continuousWithinAt
    have hfc_ab : IsFutureCurveOn S τ false (Icc a b) (fun s => e.symm (c s)) := by
      refine isFutureCurveOn_chart_curve he hab (fun s hs => hKx_sub (hc_cl s hs))
        hc_d hc'_cont fun s hs => ?_
      set v := deriv (fun u => e (γ u)) s
      have hv_ball : v ∈ Metric.ball vstar rv := (hIcc_good s hs).2.2
      have hcs_lt : dist (c s) xstar < rx0 := lt_of_le_of_lt (hc_cl s hs) (half_lt_self hrx0)
      have hpxv := hPxv (hball_x0 hcs_lt) (hball_v hv_ball)
      have hray := hγ.2.2.2.2.2.2 s (hIcc_sub hs) e he (hIcc_good s hs).1
      have hg_symm : (S.metric e (c s)).IsSymm := (S.lorentzian e he (c s) hpxv.1).1
      refine ⟨?_, ?_⟩
      · dsimp [c']
        rw [metricPair_add_left, metricPair_smul_left]
        linarith only [hpxv.2.2.1, mul_neg_of_pos_of_neg hlam hpxv.2.2.2.2]
      · dsimp [c']
        rw [metricPair_add_left, metricPair_add_right, metricPair_add_right,
          metricPair_smul_left, metricPair_smul_right, metricPair_smul_left, metricPair_smul_right,
          metricPair_symm hg_symm τstar v]
        have hvv_null : metricPair (S.metric e (e (γ s))) v v = 0 := hray.2.1
        have hv_norm : ‖v‖ ≤ Mv := by
          have h1 : ‖v - vstar‖ < rv := by simpa [dist_eq_norm] using hv_ball
          calc ‖v‖ = ‖(v - vstar) + vstar‖ := by abel_nf
            _ ≤ ‖v - vstar‖ + ‖vstar‖ := norm_add_le _ _
            _ ≤ Mv := by dsimp [Mv]; linarith only [h1]
        have hγs_cl : e (γ s) ∈ Metric.closedBall xstar rx :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (half_le_self hrx.le))
            (hIcc_good s hs).2.1
        have hvv_err : metricPair (S.metric e (c s)) v v ≤ 16 * L_g * Mv ^ 2 * ‖c s - e (γ s)‖ := by
          have hsub : metricPair (S.metric e (c s)) v v =
              ∑ i : Fin 4, ∑ j : Fin 4, v i * (S.metric e (c s) i j - S.metric e (e (γ s)) i j) * v j := by
            have := congrArg (fun z => metricPair (S.metric e (c s)) v v - z) hvv_null
            simp only [sub_zero] at this
            rw [← this]
            unfold metricPair
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hsub]
          have hterm (i j : Fin 4) :
              v i * (S.metric e (c s) i j - S.metric e (e (γ s)) i j) * v j ≤
                L_g * Mv ^ 2 * ‖c s - e (γ s)‖ := by
            have hvi : |v i| ≤ Mv := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans hv_norm
            have hvj : |v j| ≤ Mv := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v j).trans hv_norm
            have hml := hmetric_lip i j (hc_cl s hs) hγs_cl
            calc v i * (S.metric e (c s) i j - S.metric e (e (γ s)) i j) * v j
                ≤ |v i * (S.metric e (c s) i j - S.metric e (e (γ s)) i j) * v j| := le_abs_self _
              _ = |v i| * |S.metric e (c s) i j - S.metric e (e (γ s)) i j| * |v j| := by
                  rw [abs_mul, abs_mul]
              _ ≤ Mv * (L_g * ‖c s - e (γ s)‖) * Mv := by
                  have h1 : |v i| * |S.metric e (c s) i j - S.metric e (e (γ s)) i j| ≤
                      Mv * (L_g * ‖c s - e (γ s)‖) :=
                    mul_le_mul hvi hml (abs_nonneg _) hMv_pos.le
                  exact mul_le_mul h1 hvj (abs_nonneg _) (by positivity)
              _ = L_g * Mv ^ 2 * ‖c s - e (γ s)‖ := by ring
          calc ∑ i : Fin 4, ∑ j : Fin 4, v i * (S.metric e (c s) i j - S.metric e (e (γ s)) i j) * v j
              ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, L_g * Mv ^ 2 * ‖c s - e (γ s)‖ :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
            _ = 16 * L_g * Mv ^ 2 * ‖c s - e (γ s)‖ := by simp; ring
        have herr1 : 16 * L_g * Mv ^ 2 * δy ≤ cgood * lam / 2 := by
          have h1 : δy ≤ cgood * lam / (32 * L_g * Mv ^ 2) := min_le_right _ _
          have h2 : 16 * L_g * Mv ^ 2 * (cgood * lam / (32 * L_g * Mv ^ 2)) = cgood * lam / 2 := by
            field_simp [hLg_pos.ne', hMv_pos.ne']; ring
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2.le
        have herr2 : 16 * L_g * Mv ^ 2 * (lam * (b - a) * (‖τstar‖ + 1)) ≤ cgood * lam / 2 := by
          have hba : b - a ≤ 2 * r := by linarith only [hlo, hhi]
          have hr_le : r ≤ cgood / (64 * L_g * Mv ^ 2 * (‖τstar‖ + 1)) := min_le_right _ _
          have hstep : 16 * L_g * Mv ^ 2 * (2 * r) * (‖τstar‖ + 1) ≤ cgood / 2 := by
            have h1 : 32 * L_g * Mv ^ 2 * (‖τstar‖ + 1) * r ≤
                32 * L_g * Mv ^ 2 * (‖τstar‖ + 1) * (cgood / (64 * L_g * Mv ^ 2 * (‖τstar‖ + 1))) :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
            have h2 : 32 * L_g * Mv ^ 2 * (‖τstar‖ + 1) * (cgood / (64 * L_g * Mv ^ 2 * (‖τstar‖ + 1))) =
                cgood / 2 := by
              have hτp : ‖τstar‖ + 1 ≠ 0 := by positivity
              field_simp [hLg_pos.ne', hMv_pos.ne', hτp]; ring
            have h3 : 16 * L_g * Mv ^ 2 * (2 * r) * (‖τstar‖ + 1) =
                32 * L_g * Mv ^ 2 * (‖τstar‖ + 1) * r := by ring
            linarith only [h1, h2, h3]
          have hmul : 16 * L_g * Mv ^ 2 * (b - a) * (‖τstar‖ + 1) ≤ cgood / 2 := by
            calc 16 * L_g * Mv ^ 2 * (b - a) * (‖τstar‖ + 1)
                ≤ 16 * L_g * Mv ^ 2 * (2 * r) * (‖τstar‖ + 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hba (by positivity))
                    (by positivity)
              _ ≤ cgood / 2 := hstep
          have hrew : 16 * L_g * Mv ^ 2 * (lam * (b - a) * (‖τstar‖ + 1)) =
              lam * (16 * L_g * Mv ^ 2 * (b - a) * (‖τstar‖ + 1)) := by ring
          have hrhs : lam * (cgood / 2) = cgood * lam / 2 := by ring
          linarith only [mul_le_mul_of_nonneg_left hmul hlam.le, hrew, hrhs]
        have hvv_small : metricPair (S.metric e (c s)) v v < cgood * lam := by
          have h1 : 16 * L_g * Mv ^ 2 * ‖c s - e (γ s)‖ <
              16 * L_g * Mv ^ 2 * (δy + lam * (b - a) * (‖τstar‖ + 1)) :=
            mul_lt_mul_of_pos_left (hc_dist s hs) (by positivity)
          linarith only [hvv_err, h1, herr1, herr2]
        have hterm2 : 2 * (lam * metricPair (S.metric e (c s)) v τstar) < -(2 * cgood * lam) := by
          have h1 : lam * metricPair (S.metric e (c s)) v τstar < lam * (-cgood) :=
            mul_lt_mul_of_pos_left hpxv.2.1 hlam
          linarith only [h1]
        have hterm3 : lam * (lam * metricPair (S.metric e (c s)) τstar τstar) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlam.le
            (mul_nonpos_of_nonneg_of_nonpos hlam.le hpxv.2.2.2.1.le)
        have hcg_lam : 0 < cgood * lam := mul_pos hcgood hlam
        linarith only [hvv_small, hterm2, hterm3, hcg_lam]
    have hfc01 : IsFutureCurveOn S τ false (Icc 0 1) (fun μ => e.symm (c ((b - a) * μ + a))) :=
      isFutureCurveOn_affine (sub_pos.mpr hab) hfc_ab ⟨0, left_mem_Icc.mpr zero_le_one⟩
        ordConnected_Icc (fun μ hμ => ⟨by nlinarith only [hab, hμ.1], by nlinarith only [hab, hμ.2]⟩)
    have hca_J : e.symm (c a) ∈ Jplus := by
      have hdist_a : dist (c a) (e (γ a)) < ρa0 := by
        have h1 := hc_dist a (left_mem_Icc.mpr hab.le)
        rw [dist_eq_norm]
        calc ‖c a - e (γ a)‖ < δy + lam * (b - a) * (‖τstar‖ + 1) := h1
          _ ≤ ρa / 2 + ρa / 4 := by
              rw [hlam_bound]
              linarith only [min_le_left (ρa / 2) (cgood * lam / (32 * L_g * Mv ^ 2))]
          _ < ρa := by linarith only [hρa]
          _ ≤ ρa0 := min_le_left _ _
      exact interior_subset (hball_a0 hdist_a)
    have h0 : e.symm (c ((b - a) * 0 + a)) = e.symm (c a) := by ring_nf
    have h1 : e.symm (c ((b - a) * 1 + a)) = q := by
      rw [mul_one, sub_add_cancel]
      simp only [c, sub_self, mul_zero, zero_smul, sub_zero, add_sub_cancel, y]
      exact e.left_inv hq_src
    exact futureOf_false_trans hca_J hfc01 h0 h1
  exact interior_maximal hsub_b hopen_b ⟨hgb_src, Metric.mem_ball_self hδy⟩

/-- Complete Case 1: transverse intersection contradicts `γ u ∈ frontier J⁺(B₀)`. -/
private lemma case_one_contradiction {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B₀ : InitialDomain M3)
    {H : Set D.spacetime.carrier} {I I₀ : Set ℝ}
    {γ α : ℝ → D.spacetime.carrier} {p₀ : M3.carrier}
    (hγ : IsNullRayOn D.spacetime D.timeOrient H I γ)
    (hα_gen : IsNullGenerator D B₀ true (outgoingBoundary D B₀) p₀ I₀ α)
    {t u s₀ : ℝ} (ht : t ∈ I) (hu : u ∈ I) (htu : t < u)
    (hs₀ : s₀ ∈ I₀) (hs₀_pos : 0 < s₀) (hmeet : α s₀ = γ t)
    (hu_fr : γ u ∈ frontier (futureOf D.spacetime D.timeOrient false (D.embed '' B₀.region)))
    {e : OpenPartialHomeomorph D.spacetime.carrier E4}
    (he : e ∈ smoothCharts E4 D.spacetime.carrier) (hqe : γ t ∈ e.source)
    (htrans : metricPair (D.spacetime.metric e (e (γ t)))
      (deriv (fun s => e (γ s)) t) (deriv (fun s => e (α s)) s₀) < 0) : False := by
  let Jplus := futureOf D.spacetime D.timeOrient false (D.embed '' B₀.region)
  obtain ⟨ε, hεpos, hεu, hε_int⟩ :=
    corner_rounding D B₀ hγ hα_gen ht hu htu hs₀ hs₀_pos hmeet he hqe htrans
  let A : Set ℝ := {s ∈ Icc (t + ε) u | γ s ∈ interior Jplus}
  have hAne : A.Nonempty := ⟨t + ε, ⟨le_rfl, hεu.le⟩, hε_int⟩
  have hAbdd : BddAbove A := ⟨u, fun _ hs => hs.1.2⟩
  let sstar := sSup A
  have hsstar_lo : t + ε ≤ sstar := le_csSup hAbdd ⟨⟨le_rfl, hεu.le⟩, hε_int⟩
  have hsstar_hi : sstar ≤ u := csSup_le hAne (fun _ hs => hs.1.2)
  have hsstar_I : sstar ∈ I := hγ.2.2.1.out ht hu ⟨by linarith, hsstar_hi⟩
  obtain ⟨r, hrpos, hpush⟩ := local_push_interior D B₀ hγ hsstar_I
  have hsstar_in : sstar ∈ A := by
    rcases eq_or_lt_of_le hsstar_lo with h0 | hlt
    · rw [← h0]; exact ⟨⟨le_rfl, hεu.le⟩, hε_int⟩
    · have hmax : max (t + ε) (sstar - r) < sstar := max_lt hlt (by linarith)
      obtain ⟨a, haA, hlt_a⟩ := (lt_csSup_iff hAbdd hAne).mp hmax
      have ha_le : a ≤ sstar := le_csSup hAbdd haA
      rcases eq_or_lt_of_le ha_le with rfl | ha_lt
      · exact haA
      · have ha_I : a ∈ I := hγ.2.2.1.out ht hu ⟨by linarith [haA.1.1], haA.1.2⟩
        exact ⟨⟨hsstar_lo, hsstar_hi⟩,
          hpush a sstar ha_I hsstar_I (lt_of_le_of_lt (le_max_right _ _) hlt_a) ha_lt (by linarith) haA.2⟩
  have hsstar_eq : sstar = u := by
    by_contra hne
    have hlt : sstar < u := lt_of_le_of_ne hsstar_hi hne
    let b := min u (sstar + r / 2)
    have hb_gt : sstar < b := lt_min hlt (by linarith)
    have hb_le : b ≤ u := min_le_left _ _
    have hb_I : b ∈ I := hγ.2.2.1.out ht hu ⟨by linarith, hb_le⟩
    have hb_int : γ b ∈ interior Jplus :=
      hpush sstar b hsstar_I hb_I (by linarith) hb_gt (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hsstar_in.2
    have hb_A : b ∈ A := ⟨⟨hsstar_lo.trans hb_gt.le, hb_le⟩, hb_int⟩
    exact (le_csSup hAbdd hb_A).not_gt hb_gt
  have hu_int : γ u ∈ interior Jplus := hsstar_eq ▸ hsstar_in.2
  exact hu_fr.2 hu_int

end CaseOneCornerRoundingAndPushForward

section CaseTwoGeodesicUniqueness

/-- Rescaled null ray `β s = α (s₀ + c * (s - t))` satisfies the same geodesic ODE in every chart. -/
private lemma rescaled_geodesic_ode {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {H : Set S.carrier} {I₀ : Set ℝ} {α : ℝ → S.carrier}
    (hα : IsNullRayOn S τ H I₀ α) {s₀ t c : ℝ} (hc : 0 < c)
    {s : ℝ} (hψ : s₀ + c * (s - t) ∈ I₀)
    {e : OpenPartialHomeomorph S.carrier E4} (he : e ∈ smoothCharts E4 S.carrier)
    (hmem : α (s₀ + c * (s - t)) ∈ e.source) :
    let β : ℝ → S.carrier := fun r => α (s₀ + c * (r - t))
    let cβ : ℝ → E4 := fun r => e (β r)
    ContDiffAt ℝ 2 cβ s ∧
    deriv cβ s = c • deriv (fun u => e (α u)) (s₀ + c * (s - t)) ∧
    ∀ k : Fin 4, deriv (deriv cβ) s k +
      ∑ i : Fin 4, ∑ j : Fin 4,
        christoffel (S.metric e) (cβ s) k i j * deriv cβ s i * deriv cβ s j = 0 := by
  intro β cβ
  let ψ : ℝ → ℝ := fun r => s₀ + c * (r - t)
  have hψ_smooth : ContDiff ℝ 2 ψ :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hψ_d (r : ℝ) : HasDerivAt ψ c r := by
    have := (((hasDerivAt_id r).sub_const t).const_mul c).const_add s₀
    simpa [ψ, mul_one] using this
  have hray := hα.2.2.2.2.2.2 (ψ s) hψ e he hmem
  have hcα_cd : ContDiffAt ℝ 2 (fun u => e (α u)) (ψ s) := hray.1
  have hcβ_cd : ContDiffAt ℝ 2 cβ s := hcα_cd.comp s hψ_smooth.contDiffAt
  have hderiv_ev : deriv cβ =ᶠ[nhds s] fun r => c • deriv (fun u => e (α u)) (ψ r) := by
    have hev_cd : ∀ᶠ u in nhds (ψ s), ContDiffAt ℝ 2 (fun w => e (α w)) u :=
      hcα_cd.eventually (by simp)
    have hpre : ∀ᶠ r in nhds s, ContDiffAt ℝ 2 (fun w => e (α w)) (ψ r) :=
      hψ_smooth.continuous.continuousAt.preimage_mem_nhds hev_cd
    filter_upwards [hpre] with r hr
    have hd1 : HasDerivAt (fun w => e (α w)) (deriv (fun w => e (α w)) (ψ r)) (ψ r) :=
      (hr.differentiableAt (by norm_num)).hasDerivAt
    have hcomp : HasDerivAt cβ (c • deriv (fun w => e (α w)) (ψ r)) r := by
      have := hd1.scomp r (hψ_d r)
      simpa [cβ, β, ψ, Function.comp_def, smul_eq_mul] using this
    exact hcomp.deriv
  have hderiv_at : deriv cβ s = c • deriv (fun u => e (α u)) (ψ s) := hderiv_ev.self_of_nhds
  have hderiv2_at : deriv (deriv cβ) s = (c * c) • deriv (deriv (fun u => e (α u))) (ψ s) := by
    have hd_α1 : DifferentiableAt ℝ (deriv (fun u => e (α u))) (ψ s) :=
      (hcα_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun r => deriv (fun u => e (α u)) (ψ r))
        (c • deriv (deriv (fun u => e (α u))) (ψ s)) s := by
      have := hd_α1.hasDerivAt.scomp s (hψ_d s)
      simpa [Function.comp_def, smul_eq_mul] using this
    have hsmul : HasDerivAt (fun r => c • deriv (fun u => e (α u)) (ψ r))
        (c • (c • deriv (deriv (fun u => e (α u))) (ψ s))) s := hcomp.const_smul c
    rw [hderiv_ev.deriv_eq, hsmul.deriv, smul_smul]
  refine ⟨hcβ_cd, hderiv_at, fun k => ?_⟩
  have hode := hray.2.2.2 k
  rw [hderiv2_at, hderiv_at]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hfactor : c * c * deriv (deriv (fun u => e (α u))) (ψ s) k +
      ∑ i : Fin 4, ∑ j : Fin 4,
        christoffel (S.metric e) (cβ s) k i j * (c * deriv (fun u => e (α u)) (ψ s) i) *
          (c * deriv (fun u => e (α u)) (ψ s) j) =
      c * c * (deriv (deriv (fun u => e (α u))) (ψ s) k +
        ∑ i : Fin 4, ∑ j : Fin 4,
          christoffel (S.metric e) (e (α (ψ s))) k i j * deriv (fun u => e (α u)) (ψ s) i *
            deriv (fun u => e (α u)) (ψ s) j) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [cβ, β, ψ]; ring
  rw [hfactor, hode, mul_zero]

/-- Backward uniqueness of two solutions of the geodesic ODE matching position and velocity at `t`. -/
private lemma geodesic_backward_unique {S : SmoothLorentzianSpacetime} {τ : TimeOrientation S}
    {H H₀ : Set S.carrier} {I I₀ : Set ℝ} {γ α : ℝ → S.carrier}
    (hγ : IsNullRayOn S τ H I γ) (hα : IsNullRayOn S τ H₀ I₀ α)
    {t s₀ c : ℝ} (ht : t ∈ I) (hs₀ : s₀ ∈ I₀) (hc : 0 < c) (ht_pos : 0 < t) (hs₀_pos : 0 < s₀)
    (hmeet : α s₀ = γ t)
    {e₀ : OpenPartialHomeomorph S.carrier E4} (he₀ : e₀ ∈ smoothCharts E4 S.carrier)
    (hqe₀ : γ t ∈ e₀.source)
    (hvel : deriv (fun s => e₀ (γ s)) t = c • deriv (fun u => e₀ (α u)) s₀) :
    let smin := max (0 : ℝ) (t - s₀ / c)
    γ smin = α (s₀ + c * (smin - t)) := by
  intro smin
  let β : ℝ → S.carrier := fun s => α (s₀ + c * (s - t))
  have hsmin_lt : smin < t := max_lt ht_pos (by have : 0 < s₀ / c := div_pos hs₀_pos hc; linarith)
  have hsubI : ∀ s ∈ Icc smin t, s ∈ I := fun s hs =>
    hγ.2.2.1.out hγ.1 ht ⟨(le_max_left _ _).trans hs.1, hs.2⟩
  have hsubI₀ : ∀ s ∈ Icc smin t, s₀ + c * (s - t) ∈ I₀ := fun s hs => by
    have h1 : 0 ≤ s₀ + c * (s - t) := by
      have hge : t - s₀ / c ≤ s := (le_max_right _ _).trans hs.1
      have hmul : c * (t - s₀ / c) ≤ c * s := mul_le_mul_of_nonneg_left hge hc.le
      have hct : c * (t - s₀ / c) = c * t - s₀ := by field_simp [hc.ne']
      linarith
    have h2 : s₀ + c * (s - t) ≤ s₀ := by nlinarith [hs.2]
    exact hα.2.2.1.out hα.1 hs₀ ⟨h1, h2⟩
  have hβ_cont : ContinuousOn β (Icc smin t) :=
    hα.2.2.2.2.2.1.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      hsubI₀
  have hγ_cont : ContinuousOn γ (Icc smin t) := hγ.2.2.2.2.2.1.mono hsubI
  let EqSet : Set ℝ := {s ∈ Icc smin t | ∀ r ∈ Icc s t, γ r = β r}
  have ht_Eq : t ∈ EqSet := ⟨right_mem_Icc.mpr hsmin_lt.le, fun r hr => by
    have hrt : r = t := le_antisymm hr.2 hr.1
    rw [hrt]; dsimp [β]; simp [hmeet]⟩
  have hEq_bdd : BddBelow EqSet := ⟨smin, fun _ hs => hs.1.1⟩
  let sstar := sInf EqSet
  have hsstar_lo : smin ≤ sstar := le_csInf ⟨t, ht_Eq⟩ fun _ hs => hs.1.1
  have hsstar_hi : sstar ≤ t := csInf_le hEq_bdd ht_Eq
  -- Show `sstar ∈ EqSet` by continuity and Hausdorffness.
  have hsstar_Eq : sstar ∈ EqSet := by
    refine ⟨⟨hsstar_lo, hsstar_hi⟩, fun r hr => ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · rcases eq_or_lt_of_le hsstar_hi with hst | hst
      · rw [hst]; dsimp [β]; simp [hmeet]
      · have hagree_oi : ∀ z ∈ Ioc sstar t, γ z = β z := fun z hz => by
          obtain ⟨s₁, hs₁, hs₁z⟩ := (csInf_lt_iff hEq_bdd ⟨t, ht_Eq⟩).mp hz.1
          exact hs₁.2 z ⟨hs₁z.le, hz.2⟩
        have hnebot : (nhdsWithin sstar (Ioc sstar t)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioc hst.ne ▸ left_mem_Icc.mpr hst.le)
        have hγ_lim : Tendsto γ (nhdsWithin sstar (Ioc sstar t)) (nhds (γ sstar)) :=
          (hγ_cont sstar ⟨hsstar_lo, hsstar_hi⟩).mono_left
            (nhdsWithin_mono sstar fun z hz => ⟨hsstar_lo.trans hz.1.le, hz.2⟩)
        have hβ_lim : Tendsto β (nhdsWithin sstar (Ioc sstar t)) (nhds (β sstar)) :=
          (hβ_cont sstar ⟨hsstar_lo, hsstar_hi⟩).mono_left
            (nhdsWithin_mono sstar fun z hz => ⟨hsstar_lo.trans hz.1.le, hz.2⟩)
        have hβ_lim' : Tendsto γ (nhdsWithin sstar (Ioc sstar t)) (nhds (β sstar)) :=
          hβ_lim.congr' (eventually_nhdsWithin_of_forall fun z hz => (hagree_oi z hz).symm)
        exact tendsto_nhds_unique' hnebot hγ_lim hβ_lim'
    · obtain ⟨s₁, hs₁, hs₁r⟩ := (csInf_lt_iff hEq_bdd ⟨t, ht_Eq⟩).mp hgt
      exact hs₁.2 r ⟨hs₁r.le, hr.2⟩
  -- Pick chart `e` at `γ sstar = β sstar` (using `e₀` if `sstar = t`) and show derivatives agree at `sstar`.
  let e : OpenPartialHomeomorph S.carrier E4 :=
    if sstar = t then e₀ else chartAt E4 (γ sstar)
  have he : e ∈ smoothCharts E4 S.carrier := by
    dsimp [e]; split_ifs
    · exact he₀
    · exact IsManifold.chart_mem_maximalAtlas (γ sstar)
  have hqs : γ sstar ∈ e.source := by
    dsimp [e]; split_ifs with hst
    · rwa [hst]
    · exact mem_chart_source E4 (γ sstar)
  have hβs_eq : β sstar = γ sstar := (hsstar_Eq.2 sstar ⟨le_rfl, hsstar_hi⟩).symm
  have hγ_ray := hγ.2.2.2.2.2.2 sstar (hsubI sstar ⟨hsstar_lo, hsstar_hi⟩) e he hqs
  have hβ_mem : α (s₀ + c * (sstar - t)) ∈ e.source := by
    change β sstar ∈ e.source; rw [hβs_eq]; exact hqs
  have hβ_ode := rescaled_geodesic_ode hα hc (hsubI₀ sstar ⟨hsstar_lo, hsstar_hi⟩) he hβ_mem
  have hderiv_eq : deriv (fun r => e (γ r)) sstar = deriv (fun r => e (β r)) sstar := by
    rcases eq_or_lt_of_le hsstar_hi with hst | hst
    · have he_eq : e = e₀ := by dsimp [e]; rw [if_pos hst]
      rw [he_eq, hst]
      have hβ_ode0 := rescaled_geodesic_ode (t := t) (s := t) hα hc (by simpa using hs₀) he₀
        (by simpa [hmeet] using hqe₀)
      rw [hβ_ode0.2.1]
      simpa using hvel
    · -- `sstar < t`: `e ∘ γ` and `e ∘ β` agree on `Icc sstar t`, so right derivatives at `sstar` agree.
      have hdγ : HasDerivAt (fun r => e (γ r)) (deriv (fun r => e (γ r)) sstar) sstar :=
        (hγ_ray.1.differentiableAt (by norm_num)).hasDerivAt
      have hdβ : HasDerivAt (fun r => e (β r)) (deriv (fun r => e (β r)) sstar) sstar :=
        (hβ_ode.1.differentiableAt (by norm_num)).hasDerivAt
      have hcongr : HasDerivWithinAt (fun r => e (γ r)) (deriv (fun r => e (β r)) sstar) (Icc sstar t) sstar :=
        hdβ.hasDerivWithinAt.congr (fun r hr => congrArg e (hsstar_Eq.2 r hr))
          (congrArg e (hsstar_Eq.2 sstar ⟨le_rfl, hst.le⟩))
      have huniq : UniqueDiffWithinAt ℝ (Icc sstar t) sstar := uniqueDiffOn_Icc hst sstar (left_mem_Icc.mpr hst.le)
      rw [← hdγ.hasDerivWithinAt.derivWithin huniq, hcongr.derivWithin huniq]
  -- Show `sstar = smin` using Picard-Lindelof (`ODE_solution_unique_of_mem_Icc_left`) on `E4 × E4`.
  have hsstar_eq : sstar = smin := by
    by_contra hne
    have hgt : smin < sstar := lt_of_le_of_ne hsstar_lo (Ne.symm hne)
    let F : E4 × E4 → E4 × E4 := fun p =>
      (p.2, fun k => -(∑ i : Fin 4, ∑ j : Fin 4, christoffel (S.metric e) p.1 k i j * p.2 i * p.2 j))
    have hF_smooth : ContDiffOn ℝ ∞ F (e.target ×ˢ Set.univ) := by
      refine contDiffOn_snd.prodMk (contDiffOn_pi' fun k => ?_)
      refine ContDiffOn.neg (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
      have hch : ContDiffOn ℝ ∞ (fun p : E4 × E4 => christoffel (S.metric e) p.1 k i j) (e.target ×ˢ Set.univ) :=
        (contDiffOn_christoffel S he k i j).comp contDiffOn_fst (fun _ hp => hp.1)
      have hpi : ContDiffOn ℝ ∞ (fun p : E4 × E4 => p.2 i) (e.target ×ˢ Set.univ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.comp_contDiffOn contDiffOn_snd
      have hpj : ContDiffOn ℝ ∞ (fun p : E4 × E4 => p.2 j) (e.target ×ˢ Set.univ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).contDiff.comp_contDiffOn contDiffOn_snd
      exact (hch.mul hpi).mul hpj
    let zstar : E4 × E4 := (e (γ sstar), deriv (fun r => e (γ r)) sstar)
    have hz_in : zstar ∈ e.target ×ˢ Set.univ := ⟨e.map_source hqs, mem_univ _⟩
    have hF_cd1 : ContDiffAt ℝ 1 F zstar :=
      (hF_smooth.contDiffAt ((e.open_target.prod isOpen_univ).mem_nhds hz_in)).of_le (by simp)
    obtain ⟨K, N, hN_nhds, hLip⟩ := hF_cd1.exists_lipschitzOnWith
    let f : ℝ → E4 × E4 := fun s => (e (γ s), deriv (fun r => e (γ r)) s)
    let g : ℝ → E4 × E4 := fun s => (e (β s), deriv (fun r => e (β r)) s)
    have hf_at : f sstar = zstar := rfl
    have hg_at : g sstar = zstar := Prod.ext (congrArg e hβs_eq) hderiv_eq.symm
    have hf_c : ContinuousAt f sstar :=
      (hγ_ray.1.differentiableAt (by norm_num)).continuousAt.prodMk
        (hγ_ray.1.derivWithin (m := 1) (by norm_num)).continuousAt
    have hg_c : ContinuousAt g sstar :=
      (hβ_ode.1.differentiableAt (by norm_num)).continuousAt.prodMk
        (hβ_ode.1.derivWithin (m := 1) (by norm_num)).continuousAt
    have hev_all : ∀ᶠ s in nhdsWithin sstar (Icc smin t),
        γ s ∈ e.source ∧ β s ∈ e.source ∧ f s ∈ N ∧ g s ∈ N := by
      have h1 : ∀ᶠ s in nhdsWithin sstar (Icc smin t), γ s ∈ e.source :=
        (hγ_cont sstar ⟨hsstar_lo, hsstar_hi⟩) (e.open_source.mem_nhds hqs)
      have h2 : ∀ᶠ s in nhdsWithin sstar (Icc smin t), β s ∈ e.source :=
        (hβ_cont sstar ⟨hsstar_lo, hsstar_hi⟩) (e.open_source.mem_nhds (hβs_eq.symm ▸ hqs))
      have h3 : ∀ᶠ s in nhdsWithin sstar (Icc smin t), f s ∈ N :=
        nhdsWithin_le_nhds (hf_c.preimage_mem_nhds (hf_at.symm ▸ hN_nhds))
      have h4 : ∀ᶠ s in nhdsWithin sstar (Icc smin t), g s ∈ N :=
        nhdsWithin_le_nhds (hg_c.preimage_mem_nhds (hg_at.symm ▸ hN_nhds))
      exact h1.and (h2.and (h3.and h4))
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
    let δ := min (δ₀ / 2) (sstar - smin)
    have hδpos : 0 < δ := lt_min (half_pos hδ₀) (sub_pos.mpr hgt)
    have hδ_spec : ∀ s ∈ Icc (sstar - δ) sstar,
        s ∈ Icc smin t ∧ γ s ∈ e.source ∧ β s ∈ e.source ∧ f s ∈ N ∧ g s ∈ N := fun s hs => by
      have hs_Icc : s ∈ Icc smin t :=
        ⟨by linarith [hs.1, min_le_right (δ₀ / 2) (sstar - smin)], hs.2.trans hsstar_hi⟩
      have hdist : s ∈ Metric.ball sstar δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hs.1, min_le_left (δ₀ / 2) (sstar - smin)]
      have h := hδ₀_spec ⟨hdist, hs_Icc⟩
      exact ⟨hs_Icc, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hf_ode : ∀ s ∈ Icc (sstar - δ) sstar, HasDerivAt f (F (f s)) s := fun s hs => by
      have hsp := hδ_spec s hs
      have hray := hγ.2.2.2.2.2.2 s (hsubI s hsp.1) e he hsp.2.1
      have hd1 : HasDerivAt (fun r => e (γ r)) (deriv (fun r => e (γ r)) s) s :=
        (hray.1.differentiableAt (by norm_num)).hasDerivAt
      have hd2 : HasDerivAt (deriv (fun r => e (γ r))) (deriv (deriv (fun r => e (γ r))) s) s :=
        ((hray.1.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
      have heq2 : deriv (deriv (fun r => e (γ r))) s = (F (f s)).2 := by
        funext k
        exact eq_neg_of_add_eq_zero_left (hray.2.2.2 k)
      rw [heq2] at hd2
      exact hd1.prodMk hd2
    have hg_ode : ∀ s ∈ Icc (sstar - δ) sstar, HasDerivAt g (F (g s)) s := fun s hs => by
      have hsp := hδ_spec s hs
      have hode := rescaled_geodesic_ode hα hc (hsubI₀ s hsp.1) he hsp.2.2.1
      have hd1 : HasDerivAt (fun r => e (β r)) (deriv (fun r => e (β r)) s) s :=
        (hode.1.differentiableAt (by norm_num)).hasDerivAt
      have hd2 : HasDerivAt (deriv (fun r => e (β r))) (deriv (deriv (fun r => e (β r))) s) s :=
        ((hode.1.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
      have heq2 : deriv (deriv (fun r => e (β r))) s = (F (g s)).2 := by
        funext k
        exact eq_neg_of_add_eq_zero_left (hode.2.2 k)
      rw [heq2] at hd2
      exact hd1.prodMk hd2
    have huniq : EqOn f g (Icc (sstar - δ) sstar) :=
      ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => N)
        (fun _ _ => hLip)
        (fun s hs => (hf_ode s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf_ode s (Ioc_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s hs => (hδ_spec s (Ioc_subset_Icc_self hs)).2.2.2.1)
        (fun s hs => (hg_ode s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_ode s (Ioc_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s hs => (hδ_spec s (Ioc_subset_Icc_self hs)).2.2.2.2)
        (hf_at.trans hg_at.symm)
    have hmem_Eq : sstar - δ ∈ EqSet := by
      refine ⟨⟨by linarith [min_le_right (δ₀ / 2) (sstar - smin)], by linarith⟩, fun r hr => ?_⟩
      rcases le_or_gt r sstar with hle | hgt'
      · have hfg := congrArg Prod.fst (huniq ⟨hr.1, hle⟩)
        have hsp := hδ_spec r ⟨hr.1, hle⟩
        dsimp [f, g] at hfg
        rw [← e.left_inv hsp.2.1, ← e.left_inv hsp.2.2.1, hfg]
      · exact hsstar_Eq.2 r ⟨hgt'.le, hr.2⟩
    linarith [csInf_le hEq_bdd hmem_Eq]
  rw [← hsstar_eq]
  exact hsstar_Eq.2 sstar ⟨le_rfl, hsstar_hi⟩

end CaseTwoGeodesicUniqueness

private lemma h2_no_distinct_crossings {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d)
    (B₀ B : InitialDomain M3) (hB₀B : closure B₀.region ⊆ B.region)
    (hgen₀ : IsGeneratedBoundary D B₀ true (outgoingBoundary D B₀))
    {p : M3.carrier} {I : Set ℝ} {γ : ℝ → D.spacetime.carrier}
    (hγ_gen : IsNullGenerator D B false (incomingBoundary D B) p I γ)
    {t u : ℝ} (ht : t ∈ I) (htS : γ t ∈ outgoingBoundary D B₀)
    (hu : u ∈ I) (huS : γ u ∈ outgoingBoundary D B₀) (htu : t < u) : False := by
  let S := outgoingBoundary D B₀
  let Jplus := futureOf D.spacetime D.timeOrient false (D.embed '' B₀.region)
  have hγ := hγ_gen.2.2.1
  have hp_fr : p ∈ frontier B.region := hγ_gen.1
  have hγ0 : γ 0 = D.embed p := hγ_gen.2.1.1
  have hp_def0 : B.definingFunction p = 0 := by
    have := B.boundary_eq
    rw [this] at hp_fr
    exact hp_fr
  -- First show `0 < t`.
  have ht_pos : 0 < t := by
    have ht0 : 0 ≤ t := hγ.2.1 ht
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · exfalso
      have hp_S : D.embed p ∈ S := by rw [← hγ0, h0]; exact htS
      rcases hp_S with ⟨_, hfut⟩ | ⟨p', hp', hpeq⟩
      · exact futureOf_true_disjoint_slice D p hfut
      · have hp_eq : p' = p := D.induces.1.injective hpeq
        rw [hp_eq] at hp'
        have hp_B : p ∈ B.region := hB₀B (frontier_subset_closure hp')
        rw [B.region_eq] at hp_B
        change B.definingFunction p < 0 at hp_B
        linarith
    · exact hpos
  have hu_pos : 0 < u := ht_pos.trans htu
  -- Show `γ u ∈ frontier Jplus`.
  have hu_fr : γ u ∈ frontier Jplus := by
    have hu_nsl : γ u ∉ Set.range D.embed :=
      nullRay_notMem_slice_of_pos D hγ ⟨p, hγ0.symm⟩ hu hu_pos
    rcases huS with ⟨hfr, _⟩ | ⟨p', _, hp'⟩
    · exact hfr
    · exact (hu_nsl ⟨p', hp'⟩).elim
  -- Extract an outgoing generator `α` through `γ t`.
  obtain ⟨p₀, I₀, α, hα_gen, s₀, hs₀, hmeet⟩ := hgen₀.2 (γ t) htS
  have hα := hα_gen.2.2.1
  have hα0 : α 0 = D.embed p₀ := hα_gen.2.1.1
  have hp₀_B : p₀ ∈ B.region := hB₀B (frontier_subset_closure hα_gen.1)
  have hp_ne_p₀ : p ≠ p₀ := by
    intro heq
    rw [← heq, B.region_eq] at hp₀_B
    change B.definingFunction p < 0 at hp₀_B
    linarith
  have hs₀_pos : 0 < s₀ := by
    have hs0 : 0 ≤ s₀ := hα.2.1 hs₀
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · exfalso
      have ht_sl : γ t ∈ Set.range D.embed := ⟨p₀, by rw [← hα0, h0, hmeet]⟩
      exact nullRay_notMem_slice_of_pos D hγ ⟨p, hγ0.symm⟩ ht ht_pos ht_sl
    · exact hpos
  -- Compare null velocities `vγ` and `vα` in chart `e₀` at `γ t = α s₀`.
  let e₀ := chartAt E4 (γ t)
  have he₀ : e₀ ∈ smoothCharts E4 D.spacetime.carrier := IsManifold.chart_mem_maximalAtlas (γ t)
  have hqe₀ : γ t ∈ e₀.source := mem_chart_source E4 (γ t)
  have hγ_ray := hγ.2.2.2.2.2.2 t ht e₀ he₀ hqe₀
  have hα_ray := hα.2.2.2.2.2.2 s₀ hs₀ e₀ he₀ (hmeet.symm ▸ hqe₀)
  have hlor := D.spacetime.lorentzian e₀ he₀ (e₀ (γ t)) (e₀.map_source hqe₀)
  have hτ_tl := D.timeOrient.timelike e₀ he₀ (e₀ (γ t)) (e₀.map_source hqe₀)
  have hcase := future_null_pair_le_zero_or_collinear hlor hτ_tl
    hγ_ray.2.1 hγ_ray.2.2.1 (by simpa [hmeet] using hα_ray.2.1) (by simpa [hmeet] using hα_ray.2.2.1)
  rcases hcase with htrans | ⟨c, hc, hvel⟩
  · -- Case 1: Transverse intersection (`g(v_γ, v_α) < 0`).
    exact case_one_contradiction D B₀ hγ hα_gen ht hu htu hs₀ hs₀_pos hmeet hu_fr he₀ hqe₀ htrans
  · -- Case 2: Collinear tangents (`v_γ = c • v_α`, `c > 0`).
    have hback := geodesic_backward_unique hγ hα ht hs₀ hc ht_pos hs₀_pos hmeet he₀ hqe₀ hvel
    set smin : ℝ := max (0 : ℝ) (t - s₀ / c)
    change γ smin = α (s₀ + c * (smin - t)) at hback
    rcases lt_trichotomy (s₀ - c * t) 0 with hneg | hzero | hpos
    · have hts_pos : 0 < t - s₀ / c := by
        have h1 : s₀ / c < t := (div_lt_iff₀ hc).mpr (by linarith)
        linarith
      have hsmin_eq : smin = t - s₀ / c := max_eq_right hts_pos.le
      have harg0 : s₀ + c * (smin - t) = 0 := by
        rw [hsmin_eq]; field_simp [hc.ne']; ring
      rw [harg0, hα0] at hback
      have hsmin_lt : smin < t := by rw [hsmin_eq]; have : 0 < s₀ / c := div_pos hs₀_pos hc; linarith
      have hsmin_I : smin ∈ I := hγ.2.2.1.out hγ.1 ht ⟨by rw [hsmin_eq]; exact hts_pos.le, hsmin_lt.le⟩
      exact nullRay_notMem_slice_of_pos D hγ ⟨p, hγ0.symm⟩ hsmin_I (by rw [hsmin_eq]; exact hts_pos)
        ⟨p₀, hback.symm⟩
    · have hts_eq : t - s₀ / c = 0 := by
        have h1 : s₀ / c = t := (div_eq_iff hc.ne').mpr (by linarith)
        linarith
      have hsmin_eq : smin = 0 := by dsimp [smin]; rw [hts_eq, max_self]
      have harg0 : s₀ + c * (smin - t) = 0 := by rw [hsmin_eq]; linarith
      rw [harg0, hsmin_eq, hγ0, hα0] at hback
      exact hp_ne_p₀ (D.induces.1.injective hback)
    · have hts_neg : t - s₀ / c < 0 := by
        have h1 : t < s₀ / c := (lt_div_iff₀ hc).mpr (by linarith)
        linarith
      have hsmin_eq : smin = 0 := max_eq_left hts_neg.le
      let r : ℝ := s₀ - c * t
      have harg : s₀ + c * (smin - t) = r := by rw [hsmin_eq]; dsimp [r]; ring
      rw [harg, hsmin_eq, hγ0] at hback
      have hr_I₀ : r ∈ I₀ := hα.2.2.1.out hα.1 hs₀ ⟨hpos.le, by dsimp [r]; nlinarith⟩
      exact nullRay_notMem_slice_of_pos D hα ⟨p₀, hα0.symm⟩ hr_I₀ hpos ⟨p, hback⟩

end

end OMA.Proof_wpc_weak_cosmic_censorship_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wpc_weak_cosmic_censorship_R1_H3_R1.H2 := by
  intro M d _ D _ B₀ B hB₀B S T hgen₀ _ _ p I γ hγ_gen t ht htS _ u hu huS _
  rcases lt_trichotomy t u with hlt | heq | hgt
  · exact (OMA.Proof_wpc_weak_cosmic_censorship_R1_H3_R1_H2.h2_no_distinct_crossings
      D B₀ B hB₀B hgen₀ hγ_gen ht htS hu huS hlt).elim
  · exact heq
  · exact (OMA.Proof_wpc_weak_cosmic_censorship_R1_H3_R1_H2.h2_no_distinct_crossings
      D B₀ B hB₀B hgen₀ hγ_gen hu huS ht htS hgt).elim


