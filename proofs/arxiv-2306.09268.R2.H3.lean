import OMAReductions.R_arxiv_2306_09268_R2

-- Proof of arxiv-2306.09268.R2.H3 (compactness, polarity, and stationary first moments
-- at a minimizer of Funk volume).

namespace OMA.H3Proof

open MeasureTheory Real Set Filter Topology
open scoped BigOperators ENNReal Pointwise Matrix

abbrev E (n : ℕ) := Fin n → ℝ

def dot {n : ℕ} (x y : E n) : ℝ := ∑ j : Fin n, x j * y j

def IsBody {n : ℕ} (J : Set (E n)) : Prop :=
  Convex ℝ J ∧ IsCompact J ∧ (0 : E n) ∈ interior J

def polar {n : ℕ} (J : Set (E n)) : Set (E n) :=
  {z : E n | ∀ w ∈ J, (∑ j : Fin n, z j * w j) ≤ 1}

def polarAt {n : ℕ} (J : Set (E n)) (x : E n) : Set (E n) :=
  {z : E n | ∀ w ∈ J, (∑ i : Fin n, z i * (w - x) i) ≤ 1}

noncomputable def funkV {n : ℕ} (r : ℝ) (J : Set (E n)) : ℝ :=
  ∫ x in (fun y : E n => (0 : E n) + (1 - exp (-r)) • (y - 0)) '' J,
    (volume (polarAt J x)).toReal

/-! ### Section 1: Basic geometry, polarity, and bipolar theorem -/

lemma dot_comm {n : ℕ} (x y : E n) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add_left {n : ℕ} (x y z : E n) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (x y z : E n) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_right {n : ℕ} (x y z : E n) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : E n) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma dot_smul_right {n : ℕ} (c : ℝ) (x y : E n) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_zero_left {n : ℕ} (y : E n) : dot 0 y = 0 := by
  simp [dot]

lemma dot_zero_right {n : ℕ} (x : E n) : dot x 0 = 0 := by
  simp [dot]

lemma abs_dot_le {n : ℕ} (x y : E n) : |dot x y| ≤ (n : ℝ) * ‖x‖ * ‖y‖ := by
  calc |dot x y| = |∑ i : Fin n, x i * y i| := rfl
    _ ≤ ∑ i : Fin n, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |x i| * |y i| := by simp only [abs_mul]
    _ ≤ ∑ _i : Fin n, ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖x‖ * ‖y‖ := by simp [mul_assoc]

lemma dot_continuous {n : ℕ} : Continuous (fun p : E n × E n => dot p.1 p.2) := by
  unfold dot
  fun_prop

lemma isBody_zero_mem {n : ℕ} {J : Set (E n)} (hJ : IsBody J) : (0 : E n) ∈ J :=
  interior_subset hJ.2.2

lemma isBody_measurableSet {n : ℕ} {J : Set (E n)} (hJ : IsBody J) : MeasurableSet J :=
  hJ.2.1.isClosed.measurableSet

lemma isBody_exists_radii {n : ℕ} {J : Set (E n)} (hJ : IsBody J) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ Metric.closedBall (0 : E n) ρ ⊆ J ∧ J ⊆ Metric.closedBall 0 R := by
  obtain ⟨r1, hr1, hsub1⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hJ.2.2)
  obtain ⟨R1, hR1⟩ := hJ.2.1.isBounded.subset_closedBall (0 : E n)
  refine ⟨r1 / 2, max R1 1, by linarith, by positivity, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (by linarith)).trans hsub1
  · exact hR1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))

lemma smul_mem_interior_of_isBody {n : ℕ} {J : Set (E n)} (hJ : IsBody J)
    {x : E n} (hx : x ∈ J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • x ∈ interior J := by
  obtain ⟨ρ, _, hρ, _, hball, _⟩ := isBody_exists_radii hJ
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(1 - t) * ρ, by positivity, fun z hz => ?_⟩
  have h1t : 0 < 1 - t := by linarith
  let u : E n := (1 - t)⁻¹ • (z - t • x)
  have hu : u ∈ Metric.closedBall (0 : E n) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : ‖z - t • x‖ ≤ (1 - t) * ρ := hz.le
    calc (1 - t)⁻¹ * ‖z - t • x‖ ≤ (1 - t)⁻¹ * ((1 - t) * ρ) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr h1t.le)
      _ = ρ := by field_simp [h1t.ne']
  have hz_eq : z = t • x + (1 - t) • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [hz_eq]
  exact hJ.1 hx (hball hu) ht0 h1t.le (by ring)

lemma dot_lt_one_of_mem_interior {n : ℕ} {J : Set (E n)} {a y : E n}
    (ha : a ∈ interior J) (hy : y ∈ polar J) : dot a y < 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  by_cases hy0 : y = 0
  · subst hy0; simp [dot]
  · have hex : ∃ i : Fin n, y i ≠ 0 := by
      by_contra! h
      exact hy0 (funext h)
    obtain ⟨i, hi⟩ := hex
    let s : ℝ := if 0 < y i then δ / 2 else -(δ / 2)
    let w : E n := a + Pi.single i s
    have hw : w ∈ J := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, show w - a = Pi.single i s by simp [w]]
      have hnorm : ‖(Pi.single i s : E n)‖ ≤ δ / 2 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        by_cases hj : j = i
        · subst hj; simp only [Pi.single_eq_same, Real.norm_eq_abs, s]
          split_ifs
          · rw [abs_of_pos (by linarith : 0 < δ / 2)]
          · rw [abs_neg, abs_of_pos (by linarith : 0 < δ / 2)]
        · simp only [Pi.single_eq_of_ne hj, norm_zero]; positivity
      linarith
    have hle : (∑ j : Fin n, y j * w j) ≤ 1 := hy w hw
    have hsplit : (∑ j : Fin n, y j * w j) = dot a y + y i * s := by
      simp only [w, Pi.add_apply, mul_add, Finset.sum_add_distrib, dot]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
    have hpos : 0 < y i * s := by
      dsimp only [s]
      split_ifs with h
      · exact mul_pos h (by linarith)
      · have hlt : y i < 0 := lt_of_le_of_ne (not_lt.mp h) hi
        exact mul_pos_of_neg_of_neg hlt (by linarith)
    linarith

lemma polar_isBody {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J) :
    IsBody (polar J) := by
  obtain ⟨ρ, R, hρ, hR, hball, hsub⟩ := isBody_exists_radii hJ
  have hconv : Convex ℝ (polar J) := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab w hw
    have h1 := hz₁ w hw
    have h2 := hz₂ w hw
    have hsum : (∑ j : Fin n, (a • z₁ + b • z₂) j * w j) =
        a * (∑ j : Fin n, z₁ j * w j) + b * (∑ j : Fin n, z₂ j * w j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [hsum]
    nlinarith
  have hclosed : IsClosed (polar J) := by
    have heq : polar J = ⋂ w ∈ J, {z : E n | (∑ j : Fin n, z j * w j) ≤ 1} := by
      ext z; simp [polar]
    rw [heq]
    exact isClosed_biInter fun w _ =>
      isClosed_le (by fun_prop) continuous_const
  have hcomp : IsCompact (polar J) := by
    refine (isCompact_closedBall (0 : E n) (1 / ρ)).of_isClosed_subset hclosed fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hpos_w : (Pi.single i ρ : E n) ∈ J := by
      apply hball
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ.le]
      intro j
      by_cases hj : j = i
      · subst hj; simp [abs_of_pos hρ]
      · simp [Pi.single_eq_of_ne hj, hρ.le]
    have hneg_w : (Pi.single i (-ρ) : E n) ∈ J := by
      apply hball
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ.le]
      intro j
      by_cases hj : j = i
      · subst hj; simp [abs_of_pos hρ]
      · simp [Pi.single_eq_of_ne hj, hρ.le]
    have h1 := hz _ hpos_w
    have h2 := hz _ hneg_w
    have hs1 : (∑ j : Fin n, z j * (Pi.single i ρ : E n) j) = z i * ρ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs2 : (∑ j : Fin n, z j * (Pi.single i (-ρ) : E n) j) = -(z i * ρ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hs1] at h1
    rw [hs2] at h2
    constructor
    · rw [← neg_div, div_le_iff₀ hρ]; linarith
    · rw [le_div_iff₀ hρ]; linarith
  have hint : (0 : E n) ∈ interior (polar J) := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    have hnR : (0 : ℝ) < (n : ℝ) * R := by positivity
    refine ⟨1 / ((n : ℝ) * R), by positivity, fun z hz w hw => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hwR : ‖w‖ ≤ R := by
      have := hsub hw
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hdot := abs_dot_le z w
    have hle : dot z w ≤ (n : ℝ) * ‖z‖ * ‖w‖ := (le_abs_self _).trans hdot
    have hprod : (n : ℝ) * ‖z‖ * ‖w‖ ≤ (n : ℝ) * (1 / ((n : ℝ) * R)) * R := by
      have h1 : (n : ℝ) * ‖z‖ ≤ (n : ℝ) * (1 / ((n : ℝ) * R)) :=
        mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg n)
      exact mul_le_mul h1 hwR (norm_nonneg w) (by positivity)
    have heq1 : (n : ℝ) * (1 / ((n : ℝ) * R)) * R = 1 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn0, hR.ne']
    exact hle.trans (hprod.trans_eq heq1)
  exact ⟨hconv, hcomp, hint⟩

lemma polar_polar {n : ℕ} {J : Set (E n)} (hJ : IsBody J) : polar (polar J) = J := by
  ext x
  constructor
  · intro hx
    by_contra hxJ
    obtain ⟨f, c, hfJ, hfc⟩ := geometric_hahn_banach_closed_point hJ.1 hJ.2.1.isClosed hxJ
    have hc : 0 < c := by
      have h0 := hfJ 0 (isBody_zero_mem hJ)
      simpa using h0
    let z : E n := fun i => f (Pi.single i 1) / c
    have hf_eq : ∀ v : E n, f v = c * ∑ i : Fin n, z i * v i := by
      intro v
      have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : E n) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, Finset.mul_sum, z]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hc.ne']
    have hz : z ∈ polar J := by
      intro w hw
      have hlt := hfJ w hw
      rw [hf_eq w] at hlt
      have : ∑ i : Fin n, z i * w i < 1 := by nlinarith
      exact this.le
    have hx_le := hx z hz
    have hgt : c < c * ∑ i : Fin n, z i * x i := by
      rwa [← hf_eq x]
    have hcomm : ∑ i : Fin n, z i * x i = ∑ i : Fin n, x i * z i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm] at hgt
    nlinarith
  · intro hx z hz
    have hcomm : ∑ i : Fin n, x i * z i = ∑ i : Fin n, z i * x i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    exact hz x hx

/-! ### Section 2: Rank-1 determinant and projective change of variables -/

lemma dot_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : E n) :
    dot (A *ᵥ u) v = dot u (Aᵀ *ᵥ v) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma det_one_add_vecMulVec {n : ℕ} (y w : E n) :
    (1 + Matrix.vecMulVec y w).det = 1 + dot y w := by
  let A : Matrix (Fin n) Unit ℝ := fun i _ => y i
  let B : Matrix Unit (Fin n) ℝ := fun _ j => w j
  have hAB : A * B = Matrix.vecMulVec y w := by
    ext i j
    rw [Matrix.mul_apply, Matrix.vecMulVec_apply]
    change (∑ _ : Unit, y i * w j) = y i * w j
    rw [Fintype.sum_unique]
  rw [← hAB, Matrix.det_one_add_mul_comm A B, Matrix.det_unique]
  have h1 : ((1 : Matrix Unit Unit ℝ) + B * A) default default = 1 + ∑ i : Fin n, w i * y i := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
  rw [h1, dot]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma projective_hasFDerivAt {n : ℕ} (a y : E n) (hden : 1 - dot a y ≠ 0) :
    let d := 1 - dot a y
    let L : E n →L[ℝ] E n :=
      (d⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (E n) +
        ((d ^ 2)⁻¹ : ℝ) • ((∑ j : Fin n, a j • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => ℝ) j).smulRight y)
    HasFDerivAt (fun u : E n => (1 - dot a u)⁻¹ • u) L y := by
  intro d L
  let φ : E n →L[ℝ] ℝ :=
    ∑ j : Fin n, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have hdot_eq : (fun u : E n => dot a u) = φ := by
    ext u; simp [φ, dot]
  have hdot : HasFDerivAt (fun u : E n => dot a u) φ y := hdot_eq ▸ φ.hasFDerivAt
  have hsub : HasFDerivAt (fun u : E n => 1 - dot a u) (-φ) y := by
    simpa using hdot.const_sub (1 : ℝ)
  have hinv : HasFDerivAt (fun u : E n => (1 - dot a u)⁻¹) (((d ^ 2)⁻¹ : ℝ) • φ) y := by
    have h1 : HasFDerivAt (fun u : E n => (1 - dot a u)⁻¹) ((-(d ^ 2)⁻¹ : ℝ) • (-φ)) y :=
      (hasDerivAt_inv hden).comp_hasFDerivAt y hsub
    simpa [smul_neg, neg_smul, neg_neg] using h1
  have hsmul : HasFDerivAt (fun u : E n => (1 - dot a u)⁻¹ • u)
      ((1 - dot a y)⁻¹ • ContinuousLinearMap.id ℝ (E n) +
        (((d ^ 2)⁻¹ : ℝ) • φ).smulRight y) y :=
    (hinv.smul (hasFDerivAt_id y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by simp)
  have hL : L = (1 - dot a y)⁻¹ • ContinuousLinearMap.id ℝ (E n) +
      (((d ^ 2)⁻¹ : ℝ) • φ).smulRight y := by
    ext v i
    simp [L, d, φ, ContinuousLinearMap.smulRight_apply]
    ring
  rw [hL]
  exact hsmul

lemma projective_det {n : ℕ} (a y : E n) (hden : 0 < 1 - dot a y) :
    let d := 1 - dot a y
    let L : E n →L[ℝ] E n :=
      (d⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (E n) +
        ((d ^ 2)⁻¹ : ℝ) • ((∑ j : Fin n, a j • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => ℝ) j).smulRight y)
    L.det = (d ^ (n + 1))⁻¹ := by
  intro d L
  have hM : LinearMap.toMatrix' (L : E n →ₗ[ℝ] E n) =
      d⁻¹ • (1 + Matrix.vecMulVec y (d⁻¹ • a)) := by
    ext i j
    have hφ : (∑ k : Fin n, a k • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) k) (Pi.single j (1 : ℝ)) = a j := by
      simp [Pi.single_apply]
    change (d⁻¹ • (Pi.single j (1 : ℝ) : E n) +
        ((d ^ 2)⁻¹ : ℝ) • ((∑ k : Fin n, a k • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => ℝ) k) (Pi.single j (1 : ℝ)) • y)) i =
      (d⁻¹ • (1 + Matrix.vecMulVec y (d⁻¹ • a))) i j
    rw [hφ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
    have hdne : d ≠ 0 := hden.ne'
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, ↓reduceIte]
      field_simp [hdne]
    · simp only [Pi.single_eq_of_ne hij, hij, ↓reduceIte, mul_zero, zero_add]
      field_simp [hdne]
  have hdet : L.det = (LinearMap.toMatrix' (L : E n →ₗ[ℝ] E n)).det := by
    change LinearMap.det (L : E n →ₗ[ℝ] E n) = _
    rw [LinearMap.det_toMatrix']
  rw [hdet, hM, Matrix.det_smul, Fintype.card_fin, det_one_add_vecMulVec, dot_smul_right, dot_comm]
  have h1 : 1 + d⁻¹ * dot a y = d⁻¹ := by
    dsimp only [d]
    field_simp [hden.ne']
    ring
  rw [h1, pow_succ, mul_inv, inv_pow]

lemma polarAt_eq_projective_image {n : ℕ} {J : Set (E n)} (hJ : IsBody J)
    {a : E n} (ha : a ∈ interior J) :
    polarAt J a = (fun y : E n => (1 - dot a y)⁻¹ • y) '' polar J := by
  ext z
  constructor
  · intro hz
    obtain ⟨ρ, _, hρ, _, hball, _⟩ := isBody_exists_radii hJ
    have hpos : 0 < 1 + dot a z := by
      by_cases ha0 : a = 0
      · subst ha0; simp [dot]
      · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        let ε : ℝ := ρ / ‖a‖
        have hε : 0 < ε := div_pos hρ hna
        have hmem : (-ε) • a ∈ J := by
          apply hball
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_neg, abs_of_pos hε]
          dsimp only [ε]
          rw [div_mul_cancel₀ _ hna.ne']
        have hle := hz ((-ε) • a) hmem
        have hcalc : (∑ i : Fin n, z i * ((-ε) • a - a) i) = -(1 + ε) * dot a z := by
          have : (-ε) • a - a = (-(1 + ε)) • a := by ext i; simp; ring
          rw [this]
          calc (∑ i : Fin n, z i * ((-(1 + ε)) • a) i) = dot z ((-(1 + ε)) • a) := rfl
            _ = -(1 + ε) * dot z a := dot_smul_right _ _ _
            _ = -(1 + ε) * dot a z := by rw [dot_comm]
        rw [hcalc] at hle
        nlinarith
    let y : E n := (1 + dot a z)⁻¹ • z
    have hy : y ∈ polar J := by
      intro w hw
      have hle := hz w hw
      have hdot : (∑ j : Fin n, y j * w j) = (1 + dot a z)⁻¹ * ((∑ i : Fin n, z i * (w - a) i) + dot a z) := by
        change dot ((1 + dot a z)⁻¹ • z) w = (1 + dot a z)⁻¹ * (dot z (w - a) + dot a z)
        rw [dot_smul_left, dot_sub_right, dot_comm a z]
        ring
      rw [hdot, inv_mul_le_iff₀ hpos]
      linarith
    have hden : 1 - dot a y = (1 + dot a z)⁻¹ := by
      rw [show y = (1 + dot a z)⁻¹ • z from rfl, dot_smul_right]
      field_simp [hpos.ne']
      ring
    refine ⟨y, hy, ?_⟩
    dsimp only
    rw [hden, inv_inv]
    simp only [y, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · rintro ⟨y, hy, rfl⟩ w hw
    have hden : 0 < 1 - dot a y := sub_pos.mpr (dot_lt_one_of_mem_interior ha hy)
    have hle : dot y w ≤ 1 := hy w hw
    change dot ((1 - dot a y)⁻¹ • y) (w - a) ≤ 1
    rw [dot_smul_left, dot_sub_right, dot_comm y a, inv_mul_le_iff₀ hden]
    linarith

lemma projective_injOn {n : ℕ} {J : Set (E n)} {a : E n} (ha : a ∈ interior J) :
    InjOn (fun y : E n => (1 - dot a y)⁻¹ • y) (polar J) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hd1 : 0 < 1 - dot a y₁ := sub_pos.mpr (dot_lt_one_of_mem_interior ha hy₁)
  have hd2 : 0 < 1 - dot a y₂ := sub_pos.mpr (dot_lt_one_of_mem_interior ha hy₂)
  have hdot := congrArg (dot a) heq
  simp only [dot_smul_right] at hdot
  have h1 : (1 - dot a y₁)⁻¹ * dot a y₁ = (1 - dot a y₁)⁻¹ - 1 := by
    field_simp [hd1.ne']; ring
  have h2 : (1 - dot a y₂)⁻¹ * dot a y₂ = (1 - dot a y₂)⁻¹ - 1 := by
    field_simp [hd2.ne']; ring
  rw [h1, h2] at hdot
  have hinv : (1 - dot a y₁)⁻¹ = (1 - dot a y₂)⁻¹ := by linarith
  dsimp only at heq
  rw [hinv] at heq
  exact smul_right_injective (E n) (inv_ne_zero hd2.ne') heq

lemma volume_polarAt_eq_integral {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {a : E n} (ha : a ∈ interior J) :
    (volume (polarAt J a)).toReal =
      ∫ y in polar J, ((1 - dot a y) ^ (n + 1))⁻¹ := by
  have hP := polar_isBody hn hJ
  let φ : E n → E n := fun y => (1 - dot a y)⁻¹ • y
  have himg := polarAt_eq_projective_image hJ ha
  have hderiv : ∀ y ∈ polar J, HasFDerivWithinAt φ
      (((1 - dot a y)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (E n) +
        (((1 - dot a y) ^ 2)⁻¹ : ℝ) • ((∑ j : Fin n, a j • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => ℝ) j).smulRight y)) (polar J) y := fun y hy =>
    (projective_hasFDerivAt a y (sub_ne_zero.mpr (dot_lt_one_of_mem_interior ha hy).ne')).hasFDerivWithinAt
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isBody_measurableSet hP) hderiv (projective_injOn ha) (fun _ : E n => (1 : ℝ))
  rw [← himg] at hchg
  have hlhs : ∫ _z in polarAt J a, (1 : ℝ) = (volume (polarAt J a)).toReal := by
    simp [Measure.real]
  rw [hlhs] at hchg
  rw [hchg]
  refine setIntegral_congr_fun (isBody_measurableSet hP) fun y hy => ?_
  have hden : 0 < 1 - dot a y := sub_pos.mpr (dot_lt_one_of_mem_interior ha hy)
  rw [projective_det a y hden, abs_of_pos (inv_pos.mpr (pow_pos hden _)), smul_eq_mul, mul_one]

lemma funkV_eq_double_integral {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {r : ℝ} (hr : 0 < r) :
    let t := 1 - exp (-r)
    funkV r J = t ^ n * ∫ x in J, ∫ y in polar J, ((1 - t * dot x y) ^ (n + 1))⁻¹ := by
  intro t
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  let ψ : E n → E n := fun y => (0 : E n) + t • (y - 0)
  have hψ_eq : ψ = fun y => t • y := by ext y i; simp [ψ]
  have hderiv : ∀ y ∈ J, HasFDerivWithinAt ψ (t • ContinuousLinearMap.id ℝ (E n)) J y := by
    intro y _
    rw [hψ_eq]
    exact ((hasFDerivAt_id y).const_smul t).hasFDerivWithinAt
  have hinj : InjOn ψ J := by
    rw [hψ_eq]
    intro x₁ _ x₂ _ h
    exact smul_right_injective (E n) ht0.ne' h
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isBody_measurableSet hJ) hderiv hinj (fun x => (volume (polarAt J x)).toReal)
  have hdet : |(t • ContinuousLinearMap.id ℝ (E n)).det| = t ^ n := by
    change |LinearMap.det (t • LinearMap.id : E n →ₗ[ℝ] E n)| = t ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one,
      abs_of_pos (pow_pos ht0 n)]
  unfold funkV
  change ∫ x in ψ '' J, (volume (polarAt J x)).toReal = _
  rw [hchg]
  simp_rw [hdet, smul_eq_mul]
  rw [integral_const_mul]
  congr 1
  refine setIntegral_congr_fun (isBody_measurableSet hJ) fun x hx => ?_
  have hψx : ψ x = t • x := by simp [ψ]
  rw [hψx, volume_polarAt_eq_integral hn hJ (smul_mem_interior_of_isBody hJ hx ht0.le ht1)]
  refine setIntegral_congr_fun (isBody_measurableSet (polar_isBody hn hJ)) fun y _ => ?_
  rw [dot_smul_left]

lemma integrableOn_kernel {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IntegrableOn (fun p : E n × E n => ((1 - t * dot p.1 p.2) ^ (n + 1))⁻¹)
      (J ×ˢ polar J) (volume.prod volume) := by
  have hP := polar_isBody hn hJ
  have hcomp : IsCompact (J ×ˢ polar J) := hJ.2.1.prod hP.2.1
  have hcont : ContinuousOn (fun p : E n × E n => ((1 - t * dot p.1 p.2) ^ (n + 1))⁻¹) (J ×ˢ polar J) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (continuous_const.sub (continuous_const.mul dot_continuous)).continuousOn.pow _
    · intro p hp
      have hdot : dot p.1 p.2 ≤ 1 := by rw [dot_comm]; exact hp.2 p.1 hp.1
      have hpos : 0 < 1 - t * dot p.1 p.2 := by nlinarith
      exact pow_ne_zero _ hpos.ne'
  exact hcont.integrableOn_compact hcomp

lemma funkV_polar {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {r : ℝ} (hr : 0 < r) :
    funkV r (polar J) = funkV r J := by
  have hP := polar_isBody hn hJ
  set t := 1 - exp (-r)
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  rw [funkV_eq_double_integral hn hP hr, funkV_eq_double_integral hn hJ hr, polar_polar hJ]
  congr 1
  have hint := integrableOn_kernel hn hJ ht0.le ht1
  have hswap := MeasureTheory.integral_integral_swap (μ := volume.restrict J)
    (ν := volume.restrict (polar J)) (f := fun x y => ((1 - t * dot x y) ^ (n + 1))⁻¹)
  rw [Measure.prod_restrict] at hswap
  rw [hswap hint]
  refine setIntegral_congr_fun (isBody_measurableSet hP) fun y _ => ?_
  refine setIntegral_congr_fun (isBody_measurableSet hJ) fun x _ => ?_
  rw [dot_comm]

lemma funkV_translate {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {a : E n} (ha : a ∈ interior J) {r : ℝ} (hr : 0 < r) :
    let t := 1 - exp (-r)
    let Ja := (fun x : E n => x - a) '' J
    IsBody Ja ∧
      funkV r Ja = t ^ n * ∫ x in J, ∫ y in polar J,
        ((1 - t * dot x y - (1 - t) * dot a y) ^ (n + 1))⁻¹ := by
  intro t Ja
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  have hJa_eq : Ja = (fun x => x + (-a)) '' J := by ext z; simp [Ja, sub_eq_add_neg]
  have hJa : IsBody Ja := by
    refine ⟨?_, hJ.2.1.image (continuous_id.sub continuous_const), ?_⟩
    · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
      refine ⟨c₁ • x₁ + c₂ • x₂, hJ.1 hx₁ hx₂ hc₁ hc₂ hsum, ?_⟩
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc c₁ * x₁ i + c₂ * x₂ i - a i
          = c₁ * x₁ i + c₂ * x₂ i - (c₁ + c₂) * a i := by rw [hsum, one_mul]
        _ = c₁ * (x₁ i - a i) + c₂ * (x₂ i - a i) := by ring
    · let hhomeo := Homeomorph.subRight a
      have h1 : (0 : E n) ∈ interior (hhomeo '' J) := by
        rw [← hhomeo.image_interior]
        exact ⟨a, ha, by simp [hhomeo]⟩
      simpa [Ja, hhomeo] using h1
  refine ⟨hJa, ?_⟩
  let ψ : E n → E n := fun y => (0 : E n) + t • (y - 0)
  have hψ_eq : ψ = fun y => t • y := by ext y i; simp [ψ]
  let φ : E n → E n := fun x => t • (x - a)
  have himg : ψ '' Ja = φ '' J := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by simp [ψ, φ]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w - a, ⟨w, hw, rfl⟩, by simp [ψ, φ]⟩
  have hderiv : ∀ x ∈ J, HasFDerivWithinAt φ (t • ContinuousLinearMap.id ℝ (E n)) J x := by
    intro x _
    have h1 : HasFDerivAt φ (t • ContinuousLinearMap.id ℝ (E n)) x :=
      ((hasFDerivAt_id x).sub_const a).const_smul t
    exact h1.hasFDerivWithinAt
  have hinj : InjOn φ J := by
    intro x₁ _ x₂ _ h
    have h1 := smul_right_injective (E n) ht0.ne' h
    exact sub_left_injective h1
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isBody_measurableSet hJ) hderiv hinj (fun z => (volume (polarAt Ja z)).toReal)
  have hdet : |(t • ContinuousLinearMap.id ℝ (E n)).det| = t ^ n := by
    change |LinearMap.det (t • LinearMap.id : E n →ₗ[ℝ] E n)| = t ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one,
      abs_of_pos (pow_pos ht0 n)]
  unfold funkV
  change ∫ z in ψ '' Ja, (volume (polarAt Ja z)).toReal = _
  rw [himg, hchg]
  simp_rw [hdet, smul_eq_mul]
  rw [integral_const_mul]
  congr 1
  refine setIntegral_congr_fun (isBody_measurableSet hJ) fun x hx => ?_
  let p : E n := t • x + (1 - t) • a
  have hp_int : p ∈ interior J := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    have h1t : 0 < 1 - t := by linarith
    refine ⟨(1 - t) * δ, by positivity, fun z hz => ?_⟩
    let u : E n := a + (1 - t)⁻¹ • (z - p)
    have hu : u ∈ J := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, show u - a = (1 - t)⁻¹ • (z - p) by simp [u],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc (1 - t)⁻¹ * ‖z - p‖ < (1 - t)⁻¹ * ((1 - t) * δ) :=
            mul_lt_mul_of_pos_left hz (inv_pos.mpr h1t)
        _ = δ := by field_simp [h1t.ne']
    have hz_eq : z = t • x + (1 - t) • u := by
      ext i; simp only [u, p, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [h1t.ne']; ring
    rw [hz_eq]
    exact hJ.1 hx hu ht0.le h1t.le (by ring)
  have hpol_eq : polarAt Ja (φ x) = polarAt J p := by
    ext z
    simp only [polarAt, Set.mem_ofPred_eq, Ja, φ, p]
    constructor
    · intro hz w hw
      have := hz (w - a) ⟨w, hw, rfl⟩
      convert this using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rintro hz _ ⟨w, hw, rfl⟩
      have := hz w hw
      convert this using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [hpol_eq, volume_polarAt_eq_integral hn hJ hp_int]
  refine setIntegral_congr_fun (isBody_measurableSet (polar_isBody hn hJ)) fun y _ => ?_
  have hdot : 1 - dot p y = 1 - t * dot x y - (1 - t) * dot a y := by
    simp only [p, dot_add_left, dot_smul_left]
    ring
  rw [hdot]

lemma funkV_linearEquiv {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    (L : E n ≃ₗ[ℝ] E n) {r : ℝ} (hr : 0 < r) :
    IsBody (L '' J) ∧ funkV r (L '' J) = funkV r J := by
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L.toLinearMap
  have hM_mulVec : ∀ x : E n, L x = M *ᵥ x := fun x => by
    simp [M]
  have hM_det_ne : M.det ≠ 0 := by
    let N : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L.symm.toLinearMap
    have hMN : M * N = 1 := by
      dsimp only [M, N]
      rw [← LinearMap.toMatrix'_comp]
      have : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.toMatrix'_id]
    have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det_ne.isUnit
  have hM_inv' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det_ne.isUnit
  let Lc : E n ≃L[ℝ] E n := L.toContinuousLinearEquiv
  have hLJ : IsBody (L '' J) := by
    refine ⟨hJ.1.linear_image L.toLinearMap, hJ.2.1.image Lc.continuous, ?_⟩
    have h1 : Lc.toHomeomorph 0 ∈ interior (Lc.toHomeomorph '' J) := by
      rw [← Lc.toHomeomorph.image_interior]
      exact ⟨0, hJ.2.2, rfl⟩
    simpa [Lc] using h1
  refine ⟨hLJ, ?_⟩
  let Q : Matrix (Fin n) (Fin n) ℝ := (M⁻¹)ᵀ
  have hMQ : Mᵀ * Q = 1 := by
    dsimp only [Q]
    rw [← Matrix.transpose_mul, hM_inv', Matrix.transpose_one]
  have hQ_dot : ∀ x y : E n, dot (M *ᵥ x) (Q *ᵥ y) = dot x y := by
    intro x y
    rw [dot_mulVec, Matrix.mulVec_mulVec, hMQ, Matrix.one_mulVec]
  have hQ_det : |M.det| * |Q.det| = 1 := by
    rw [← abs_mul]
    simp only [Q, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [mul_inv_cancel₀ hM_det_ne, abs_one]
  have hP_img : polar (L '' J) = (fun y : E n => Q *ᵥ y) '' polar J := by
    ext z
    constructor
    · intro hz
      refine ⟨Mᵀ *ᵥ z, ?_, ?_⟩
      · intro w hw
        have hle := hz (L w) ⟨w, hw, rfl⟩
        rw [hM_mulVec] at hle
        change dot (Mᵀ *ᵥ z) w ≤ 1
        rw [dot_mulVec, Matrix.transpose_transpose]
        exact hle
      · dsimp only
        rw [Matrix.mulVec_mulVec]
        have : Q * Mᵀ = 1 := by
          dsimp only [Q]
          rw [← Matrix.transpose_mul, hM_inv, Matrix.transpose_one]
        rw [this, Matrix.one_mulVec]
    · rintro ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩
      rw [hM_mulVec]
      change dot (Q *ᵥ y) (M *ᵥ w) ≤ 1
      rw [dot_comm, hQ_dot, dot_comm]
      exact hy w hw
  set t := 1 - exp (-r)
  rw [funkV_eq_double_integral hn hLJ hr, funkV_eq_double_integral hn hJ hr]
  congr 1
  have hP := polar_isBody hn hJ
  have hL_deriv : ∀ x ∈ J, HasFDerivWithinAt (fun x : E n => L x) Lc.toContinuousLinearMap J x :=
    fun x _ => Lc.hasFDerivAt.hasFDerivWithinAt
  let hQ_clm : E n →L[ℝ] E n := (Matrix.toLin' Q).toContinuousLinearMap
  have hQ_apply : (hQ_clm : E n → E n) = fun y : E n => Q *ᵥ y := by
    ext y i; rfl
  have hQ_deriv : ∀ y ∈ polar J, HasFDerivWithinAt (fun y : E n => Q *ᵥ y) hQ_clm (polar J) y :=
    fun y _ => hQ_apply ▸ hQ_clm.hasFDerivAt.hasFDerivWithinAt
  have hQ_inj : InjOn (fun y : E n => Q *ᵥ y) (polar J) := by
    intro y₁ _ y₂ _ heq
    have h1 := congrArg (fun v => Mᵀ *ᵥ v) heq
    simp only [Matrix.mulVec_mulVec] at h1
    have hMQ : Mᵀ * Q = 1 := by
      dsimp only [Q]
      rw [← Matrix.transpose_mul, hM_inv', Matrix.transpose_one]
    simpa [hMQ] using h1
  have hchg_x := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isBody_measurableSet hJ) hL_deriv L.injective.injOn
    (fun x => ∫ y in polar (L '' J), ((1 - t * dot x y) ^ (n + 1))⁻¹)
  rw [hchg_x]
  have hdet_L : |Lc.toContinuousLinearMap.det| = |M.det| := by
    change |LinearMap.det L.toLinearMap| = |M.det|
    rw [LinearMap.det_toMatrix']
  have hdet_Q : |hQ_clm.det| = |Q.det| := by
    change |LinearMap.det (hQ_clm : E n →ₗ[ℝ] E n)| = |Q.det|
    have hlin : (hQ_clm : E n →ₗ[ℝ] E n) = Matrix.toLin' Q := rfl
    rw [hlin, LinearMap.det_toLin']
  simp_rw [hdet_L, smul_eq_mul]
  rw [integral_const_mul]
  have hinner : ∀ x ∈ J,
      (∫ y in polar (L '' J), ((1 - t * dot (L x) y) ^ (n + 1))⁻¹) =
      |Q.det| * ∫ y in polar J, ((1 - t * dot x y) ^ (n + 1))⁻¹ := by
    intro x _
    rw [hP_img]
    have hchg_y := integral_image_eq_integral_abs_det_fderiv_smul volume
      (isBody_measurableSet hP) hQ_deriv hQ_inj (fun y => ((1 - t * dot (L x) y) ^ (n + 1))⁻¹)
    rw [hchg_y]
    simp_rw [hdet_Q, smul_eq_mul]
    rw [integral_const_mul]
    congr 1
    refine setIntegral_congr_fun (isBody_measurableSet hP) fun y _ => ?_
    rw [hM_mulVec, hQ_dot]
  rw [setIntegral_congr_fun (isBody_measurableSet hJ) hinner, integral_const_mul, ← mul_assoc,
    hQ_det, one_mul]

/-! ### Section 3 (Preview): Stationary first moments at a global minimizer -/

lemma second_moment_zero_of_isMin {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {J : Set (E n)} (hJ : IsBody J)
    (hmin : ∀ J' : Set (E n), IsBody J' → funkV r J ≤ funkV r J') (i : Fin n) :
    (∫ x in J, ∫ y in polar J,
      y i / (1 - (1 - exp (-r)) * (∑ j : Fin n, x j * y j)) ^ (n + 2)) = 0 := by
  have hP := polar_isBody hn hJ
  set t := 1 - exp (-r)
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  have h1t : 0 < 1 - t := by linarith
  obtain ⟨ρJ, _, hρJ, _, hballJ, _⟩ := isBody_exists_radii hJ
  obtain ⟨_, RP, _, hRP, _, hsubP⟩ := isBody_exists_radii hP
  let δ : ℝ := min (ρJ / 2) (1 / (2 * RP))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let F : ℝ → E n × E n → ℝ := fun ε p =>
    ((1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i) ^ (n + 1))⁻¹
  let F' : ℝ → E n × E n → ℝ := fun ε p =>
    ((n + 1 : ℝ) * (1 - t) * p.2 i) / (1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i) ^ (n + 2)
  let μ : Measure (E n × E n) := (volume.restrict J).prod (volume.restrict (polar J))
  have hμ_fin : IsFiniteMeasure μ := by
    have : IsFiniteMeasure (volume.restrict J) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hJ.2.1.measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (polar J)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hP.2.1.measure_lt_top⟩
    infer_instance
  have hden_ge : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ p ∈ J ×ˢ polar J,
      (1 - t) / 2 ≤ 1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i := by
    intro ε hε p hp
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have hdot : dot p.1 p.2 ≤ 1 := by rw [dot_comm]; exact hp.2 p.1 hp.1
    have hyi : |p.2 i| ≤ RP := by
      have h1 : ‖p.2‖ ≤ RP := by
        have := hsubP hp.2
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact (norm_le_pi_norm p.2 i).trans h1
    have hε_le : |ε| ≤ 1 / (2 * RP) := hε.le.trans (min_le_right _ _)
    have hprod : |ε * p.2 i| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |ε| * |p.2 i| ≤ (1 / (2 * RP)) * RP :=
            mul_le_mul hε_le hyi (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hRP.ne']
    have hεy : ε * p.2 i ≤ 1 / 2 := (le_abs_self _).trans hprod
    have h1 : 1 - t ≤ 1 - t * dot p.1 p.2 := by nlinarith
    have h2 : (1 - t) * (ε * p.2 i) ≤ (1 - t) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hεy h1t.le
    linarith
  have hF_deriv : ∀ p ∈ J ×ˢ polar J, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun u => F u p) (F' ε p) ε := by
    intro p hp ε hε
    have hd : 0 < 1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i :=
      lt_of_lt_of_le (by positivity) (hden_ge ε hε p hp)
    have hlin : HasDerivAt (fun u : ℝ => 1 - t * dot p.1 p.2 - (1 - t) * u * p.2 i)
        (-((1 - t) * p.2 i)) ε := by
      have h1 : HasDerivAt (fun u : ℝ => (1 - t) * u * p.2 i) ((1 - t) * p.2 i) ε := by
        simpa using ((hasDerivAt_id ε).const_mul (1 - t)).mul_const (p.2 i)
      exact h1.const_sub (1 - t * dot p.1 p.2)
    have hpow := (hlin.pow (n + 1)).inv (pow_ne_zero (n + 1) hd.ne')
    have hpow' : HasDerivAt (fun u => F u p)
        (-(↑(n + 1) * (1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i) ^ (n + 1 - 1) *
          -((1 - t) * p.2 i)) /
          ((1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i) ^ (n + 1)) ^ 2) ε := by
      have heq : (fun u => F u p) = ((fun u => 1 - t * dot p.1 p.2 - (1 - t) * u * p.2 i) ^ (n + 1))⁻¹ := by
        ext u; simp [F]
      rw [heq]
      exact hpow
    have hderiv_eq :
        (-(↑(n + 1) * (1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i) ^ (n + 1 - 1) *
          -((1 - t) * p.2 i)) /
          ((1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i) ^ (n + 1)) ^ 2) = F' ε p := by
      have hdne : 1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i ≠ 0 := hd.ne'
      dsimp only [F']
      simp only [Nat.add_sub_cancel]
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      field_simp [hdne]
      ring
    rwa [hderiv_eq] at hpow'
  let B : ℝ := ((n + 1 : ℝ) * (1 - t) * RP) / ((1 - t) / 2) ^ (n + 2)
  have hB_bound : ∀ p ∈ J ×ˢ polar J, ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖F' ε p‖ ≤ B := by
    intro p hp ε hε
    have hd := hden_ge ε hε p hp
    have hdpos : 0 < 1 - t * dot p.1 p.2 - (1 - t) * ε * p.2 i :=
      lt_of_lt_of_le (by positivity) hd
    have hyi : |p.2 i| ≤ RP := by
      have h1 : ‖p.2‖ ≤ RP := by
        have := hsubP hp.2
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact (norm_le_pi_norm p.2 i).trans h1
    rw [Real.norm_eq_abs]
    dsimp only [F', B]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ)),
      abs_of_pos h1t, abs_of_pos (pow_pos hdpos _)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) hd _)
    exact mul_le_mul_of_nonneg_left hyi (by positivity)
  have hμ_eq : μ = (volume.prod volume).restrict (J ×ˢ polar J) :=
    Measure.prod_restrict J (polar J)
  have hmeas_prod : ∀ᵐ p ∂μ, p ∈ J ×ˢ polar J := by
    rw [hμ_eq]
    exact ae_restrict_mem ((isBody_measurableSet hJ).prod (isBody_measurableSet hP))
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) μ := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun ε hε => ?_
    rw [hμ_eq]
    have hcont : ContinuousOn (F ε) (J ×ˢ polar J) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · exact (continuous_const.sub (continuous_const.mul dot_continuous) |>.sub
          ((continuous_const.mul (continuous_apply i)).comp continuous_snd)).continuousOn.pow _
      · intro p hp
        exact pow_ne_zero _ (lt_of_lt_of_le (by positivity) (hden_ge ε hε p hp)).ne'
    exact hcont.aestronglyMeasurable ((isBody_measurableSet hJ).prod (isBody_measurableSet hP))
  have hF0_int : Integrable (F 0) μ := by
    rw [hμ_eq]
    have h0 : F 0 = fun p : E n × E n => ((1 - t * dot p.1 p.2) ^ (n + 1))⁻¹ := by
      ext p; simp [F]
    rw [h0]
    exact integrableOn_kernel hn hJ ht0.le ht1
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    rw [hμ_eq]
    have hcont : ContinuousOn (F' 0) (J ×ˢ polar J) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact ((continuous_const.mul (continuous_apply i)).comp continuous_snd).continuousOn
      · exact (continuous_const.sub (continuous_const.mul dot_continuous) |>.sub
          ((continuous_const.mul (continuous_apply i)).comp continuous_snd)).continuousOn.pow _
      · intro p hp
        exact pow_ne_zero _ (lt_of_lt_of_le (by positivity)
          (hden_ge 0 (Metric.mem_ball_self hδ) p hp)).ne'
    exact hcont.aestronglyMeasurable ((isBody_measurableSet hJ).prod (isBody_measurableSet hP))
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas hF0_int hF'_meas
    (hmeas_prod.mono fun p hp ε hε => hB_bound p hp ε hε)
    (integrable_const B)
    (hmeas_prod.mono fun p hp ε hε => hF_deriv p hp ε hε)).2
  have hloc_min : IsLocalMin (fun ε : ℝ => ∫ p, F ε p ∂μ) 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun ε hε => ?_
    let a : E n := ε • Pi.single i (1 : ℝ)
    have ha_int : a ∈ interior J := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      have hε_le : |ε| ≤ ρJ / 2 := hε.le.trans (min_le_left _ _)
      refine ⟨ρJ / 2, by positivity, fun z hz => ?_⟩
      apply hballJ
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have ha_norm : ‖a‖ ≤ ρJ / 2 := by
        dsimp only [a]
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖(Pi.single i (1 : ℝ) : E n)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg (by norm_num)]
          intro j; by_cases hj : j = i
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        nlinarith [abs_nonneg ε]
      calc ‖z‖ = ‖(z - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ ρJ := by linarith
    obtain ⟨hJε, hVε⟩ := funkV_translate hn hJ ha_int hr
    have hle := hmin _ hJε
    rw [funkV_eq_double_integral hn hJ hr, hVε] at hle
    have hle' := (mul_le_mul_iff_right₀ (pow_pos ht0 n)).mp hle
    have hF_int : ∀ u ∈ Metric.ball (0 : ℝ) δ,
        (∫ p, F u p ∂μ) = ∫ x in J, ∫ y in polar J, F u (x, y) := by
      intro u hu
      have hint_u : Integrable (F u) μ := by
        rw [hμ_eq]
        have hcont : ContinuousOn (F u) (J ×ˢ polar J) := by
          refine ContinuousOn.inv₀ ?_ ?_
          · exact (continuous_const.sub (continuous_const.mul dot_continuous) |>.sub
              ((continuous_const.mul (continuous_apply i)).comp continuous_snd)).continuousOn.pow _
          · intro p hp
            exact pow_ne_zero _ (lt_of_lt_of_le (by positivity) (hden_ge u hu p hp)).ne'
        exact hcont.integrableOn_compact (hJ.2.1.prod hP.2.1)
      exact MeasureTheory.integral_prod (F u) hint_u
    dsimp only
    rw [hF_int 0 (Metric.mem_ball_self hδ), hF_int ε hε]
    have hdot_a : ∀ y : E n, dot a y = ε * y i := by
      intro y
      dsimp only [a]
      rw [dot_smul_left]
      congr 1
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have heq0 : (∫ x in J, ∫ y in polar J, F 0 (x, y)) =
        ∫ x in J, ∫ y in polar J, ((1 - t * dot x y) ^ (n + 1))⁻¹ := by
      simp [F]
    have heqε : (∫ x in J, ∫ y in polar J, F ε (x, y)) =
        ∫ x in J, ∫ y in polar J,
          ((1 - t * dot x y - (1 - t) * dot a y) ^ (n + 1))⁻¹ := by
      refine setIntegral_congr_fun (isBody_measurableSet hJ) fun x _ => ?_
      refine setIntegral_congr_fun (isBody_measurableSet hP) fun y _ => ?_
      simp [F, hdot_a, mul_assoc]
    rw [heq0, heqε]
    exact hle'
  have hzero : (∫ p, F' 0 p ∂μ) = 0 := hloc_min.hasDerivAt_eq_zero hdiff
  have hint_F'0 : Integrable (F' 0) μ := by
    rw [hμ_eq]
    have hcont : ContinuousOn (F' 0) (J ×ˢ polar J) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact ((continuous_const.mul (continuous_apply i)).comp continuous_snd).continuousOn
      · exact (continuous_const.sub (continuous_const.mul dot_continuous) |>.sub
          ((continuous_const.mul (continuous_apply i)).comp continuous_snd)).continuousOn.pow _
      · intro p hp
        exact pow_ne_zero _ (lt_of_lt_of_le (by positivity)
          (hden_ge 0 (Metric.mem_ball_self hδ) p hp)).ne'
    exact hcont.integrableOn_compact (hJ.2.1.prod hP.2.1)
  rw [MeasureTheory.integral_prod (F' 0) hint_F'0] at hzero
  have hfactor : (∫ x in J, ∫ y in polar J, F' 0 (x, y)) =
      ((n + 1 : ℝ) * (1 - t)) * ∫ x in J, ∫ y in polar J,
        y i / (1 - t * dot x y) ^ (n + 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isBody_measurableSet hJ) fun x _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isBody_measurableSet hP) fun y _ => ?_
    dsimp only [F']
    simp only [mul_zero, zero_mul, sub_zero]
    ring
  rw [hfactor] at hzero
  have hcne : (n + 1 : ℝ) * (1 - t) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hzero).resolve_left hcne

lemma balanced_of_isMin {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {J : Set (E n)} (hJ : IsBody J)
    (hmin : ∀ J' : Set (E n), IsBody J' → funkV r J ≤ funkV r J') (i : Fin n) :
    (∫ x in J, ∫ y in polar J,
      x i / (1 - (1 - exp (-r)) * (∑ j : Fin n, x j * y j)) ^ (n + 2)) = 0 ∧
    (∫ x in J, ∫ y in polar J,
      y i / (1 - (1 - exp (-r)) * (∑ j : Fin n, x j * y j)) ^ (n + 2)) = 0 := by
  refine ⟨?_, second_moment_zero_of_isMin hn hr hJ hmin i⟩
  have hP := polar_isBody hn hJ
  have hminP : ∀ J' : Set (E n), IsBody J' → funkV r (polar J) ≤ funkV r J' := fun J' hJ' => by
    rw [funkV_polar hn hJ hr]; exact hmin J' hJ'
  have h2 := second_moment_zero_of_isMin hn hr hP hminP i
  rw [polar_polar hJ] at h2
  set t := 1 - exp (-r)
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  have hint : IntegrableOn (fun p : E n × E n =>
      p.1 i / (1 - t * dot p.1 p.2) ^ (n + 2)) (J ×ˢ polar J) (volume.prod volume) := by
    have hcont : ContinuousOn (fun p : E n × E n =>
        p.1 i / (1 - t * dot p.1 p.2) ^ (n + 2)) (J ×ˢ polar J) := by
      refine ContinuousOn.div ((continuous_apply i).comp continuous_fst).continuousOn ?_ ?_
      · exact (continuous_const.sub (continuous_const.mul dot_continuous)).continuousOn.pow _
      · intro p hp
        have hdot : dot p.1 p.2 ≤ 1 := by rw [dot_comm]; exact hp.2 p.1 hp.1
        exact pow_ne_zero _ (by nlinarith : (0 : ℝ) < 1 - t * dot p.1 p.2).ne'
    exact hcont.integrableOn_compact (hJ.2.1.prod hP.2.1)
  have hswap := MeasureTheory.integral_integral_swap (μ := volume.restrict J)
    (ν := volume.restrict (polar J))
    (f := fun x y => x i / (1 - t * dot x y) ^ (n + 2))
  rw [Measure.prod_restrict] at hswap
  change ∫ x in J, ∫ y in polar J, x i / (1 - t * dot x y) ^ (n + 2) = 0
  rw [hswap hint]
  convert h2 using 1
  refine setIntegral_congr_fun (isBody_measurableSet hP) fun y _ => ?_
  refine setIntegral_congr_fun (isBody_measurableSet hJ) fun x _ => ?_
  simp only [dot, mul_comm]

/-! ### Section 4: Simplex Normalization and Polar-Slice Doubling-Shell Coercivity -/

/-- Standard k-simplex in `E k`. -/
def simplex (k : ℕ) : Set (E k) :=
  {y | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1}

/-- Scaled k-simplex `{u ≥ 0 | ∑ u ≤ s}`. -/
def scaledSimplex (k : ℕ) (s : ℝ) : Set (E k) :=
  {u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ s}

lemma volume_univ_fin_zero : volume (univ : Set (E 0)) = 1 := by
  have h : (volume : Measure (E 0)) = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) := rfl
  rw [h, show (univ : Set (E 0)) = Set.univ.pi (fun _ => univ) by ext; simp, Measure.pi_pi]
  simp

lemma closedBall_eq_univ_pi {k : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Metric.closedBall (0 : E k) R = Set.univ.pi (fun _ : Fin k => Set.Icc (-R) R) := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR,
    Real.norm_eq_abs, abs_le, Set.mem_univ_pi, Set.mem_Icc]

lemma volume_closedBall {k : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : E k) R) = ENNReal.ofReal ((2 * R) ^ k) := by
  rw [closedBall_eq_univ_pi hR]
  have hvol : (volume : Measure (E k)) = Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) := rfl
  rw [hvol, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

lemma isBody_volume_pos {n : ℕ} {J : Set (E n)} (hJ : IsBody J) :
    0 < (volume J).toReal := by
  obtain ⟨ρ, _, hρ, _, hball, _⟩ := isBody_exists_radii hJ
  have hle : ENNReal.ofReal ((2 * ρ) ^ n) ≤ volume J := by
    rw [← volume_closedBall hρ.le]
    exact measure_mono hball
  have hle' : (2 * ρ) ^ n ≤ (volume J).toReal := by
    have := ENNReal.toReal_mono hJ.2.1.measure_lt_top.ne hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  exact lt_of_lt_of_le (by positivity) hle'

lemma isClosed_scaledSimplex (k : ℕ) (s : ℝ) : IsClosed (scaledSimplex k s) := by
  have h1 : IsClosed {u : E k | ∀ i, 0 ≤ u i} := by
    rw [show {u : E k | ∀ i, 0 ≤ u i} = ⋂ i : Fin k, {u : E k | 0 ≤ u i} by ext; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {u : E k | (∑ i, u i) ≤ s} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma measurableSet_scaledSimplex (k : ℕ) (s : ℝ) : MeasurableSet (scaledSimplex k s) :=
  (isClosed_scaledSimplex k s).measurableSet

lemma measurableSet_simplex (k : ℕ) : MeasurableSet (simplex k) :=
  measurableSet_scaledSimplex k 1

lemma scaledSimplex_eq_smul (k : ℕ) {s : ℝ} (hs : 0 < s) :
    scaledSimplex k s = s • simplex k := by
  ext u
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨s⁻¹ • u, ⟨fun i => mul_nonneg (inv_nonneg.mpr hs.le) (h1 i), ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact (inv_mul_le_iff₀ hs).mpr (by linarith)
    · ext i; simp [hs.ne']
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨fun i => mul_nonneg hs.le (h1 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    nlinarith

lemma volume_scaledSimplex (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume (scaledSimplex k s) = ENNReal.ofReal (s ^ k) * volume (simplex k) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · cases k with
    | zero =>
      have : scaledSimplex 0 0 = univ := by ext u; simp [scaledSimplex]
      have h1 : simplex 0 = univ := by ext u; simp [simplex]
      simp [this, h1]
    | succ k =>
      have hsub : scaledSimplex (k + 1) 0 ⊆ {0} := by
        intro u ⟨h1, h2⟩
        ext i
        have hle : u i ≤ ∑ j, u j := Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)
        exact le_antisymm (hle.trans h2) (h1 i)
      have hv0 : volume (scaledSimplex (k + 1) 0) = 0 :=
        measure_mono_null hsub (measure_singleton 0)
      simp [hv0]
  · rw [scaledSimplex_eq_smul k hpos, Measure.addHaar_smul]
    simp [abs_of_pos (pow_pos hpos k)]

lemma volume_simplex (k : ℕ) :
    volume (simplex k) = ENNReal.ofReal (1 / (k.factorial : ℝ)) := by
  induction k with
  | zero =>
    have : simplex 0 = univ := by ext u; simp [simplex]
    rw [this, volume_univ_fin_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    let S : Set (ℝ × E k) :=
      {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ scaledSimplex k (1 - p.1)}
    have hpre : e ⁻¹' S = simplex (k + 1) := by
      ext u
      have he : e u = (u 0, fun i : Fin k => u i.succ) :=
        Prod.ext rfl (funext fun i => by
          change u (Fin.succAbove 0 i) = u i.succ
          rw [Fin.succAbove_zero])
      simp only [mem_preimage, he, S, mem_ofPred_eq, simplex, scaledSimplex, Fin.sum_univ_succ]
      constructor
      · rintro ⟨h0, _, h1, h2⟩
        refine ⟨fun i => Fin.cases h0 h1 i, by linarith⟩
      · rintro ⟨hall, hsum⟩
        have h0 : 0 ≤ u 0 := hall 0
        have h1 : ∀ i : Fin k, 0 ≤ u i.succ := fun i => hall i.succ
        have hsum1 : 0 ≤ ∑ i : Fin k, u i.succ := Finset.sum_nonneg fun i _ => h1 i
        exact ⟨h0, by linarith, h1, by linarith⟩
    have hS : MeasurableSet S := by
      have h1 : S = e.symm ⁻¹' simplex (k + 1) := by
        rw [← hpre]; ext p; simp
      rw [h1]
      exact e.symm.measurable (measurableSet_simplex (k + 1))
    rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet]
    change (volume.prod volume) S = _
    rw [Measure.prod_apply hS]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S) =
        Set.indicator (Icc (0 : ℝ) 1) (fun t => ENNReal.ofReal ((1 - t) ^ k) * volume (simplex k)) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have hEq : Prod.mk t ⁻¹' S = scaledSimplex k (1 - t) := by
          ext v; simp [S, ht.1, ht.2]
        rw [hEq, volume_scaledSimplex k (sub_nonneg.mpr ht.2)]
      · rw [Set.indicator_of_notMem ht]
        have hEq : Prod.mk t ⁻¹' S = ∅ := by
          ext v; simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact ht ⟨h1, h2⟩
        rw [hEq, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc, ih]
    have hint : IntegrableOn (fun t : ℝ => (1 - t) ^ k * (1 / (k.factorial : ℝ))) (Icc 0 1) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) ^ k * (1 / (k.factorial : ℝ)) := fun t ht =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (by positivity)
    have hli : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ k) * ENNReal.ofReal (1 / (k.factorial : ℝ)) =
        ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, (1 - t) ^ k * (1 / (k.factorial : ℝ))) := by
      have hcongr : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ k) * ENNReal.ofReal (1 / (k.factorial : ℝ)) =
          ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ k * (1 / (k.factorial : ℝ))) :=
        setLIntegral_congr_fun measurableSet_Icc fun t ht =>
          (ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr ht.2) k)).symm
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint.integrable
        (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
    rw [hli]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_mul_const]
    have hpow : ∫ t in (0 : ℝ)..1, (1 - t) ^ k = 1 / ((k : ℝ) + 1) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) (1 : ℝ)
        (a := (0 : ℝ)) (b := 1)
      simp only [sub_self, sub_zero] at h1
      rw [h1, integral_pow]
      norm_num
    rw [hpow, Nat.factorial_succ]
    push_cast
    rw [one_div, one_div, one_div, ← mul_inv]

lemma simplex_subset_of_convex {n : ℕ} {J : Set (E n)} (hconv : Convex ℝ J)
    (h0 : (0 : E n) ∈ J) (he : ∀ i : Fin n, (Pi.single i (1 : ℝ) : E n) ∈ J) :
    simplex n ⊆ J := by
  intro y ⟨hy0, hysum⟩
  let w : Option (Fin n) → ℝ := fun o => Option.elim o (1 - ∑ i : Fin n, y i) y
  let p : Option (Fin n) → E n := fun o => Option.elim o 0 (fun i => Pi.single i (1 : ℝ))
  have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
    intro o _
    cases o with
    | none => simp [w]; linarith
    | some i => exact hy0 i
  have hwsum : ∑ o : Option (Fin n), w o = 1 := by
    rw [Fintype.sum_option]
    simp [w]
  have hp : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), p o ∈ J := by
    intro o _
    cases o with
    | none => exact h0
    | some i => exact he i
  have hmem := hconv.sum_mem hw0 hwsum hp
  have hEq : ∑ o : Option (Fin n), w o • p o = y := by
    rw [Fintype.sum_option]
    ext j
    simp [w, p, Finset.sum_apply, Pi.single_apply]
  rwa [hEq] at hmem

lemma continuous_matrix_of_det {n : ℕ} :
    Continuous (fun v : Fin n → E n => (Matrix.of v).det) := by
  have hEq : (fun v : Fin n → E n => (Matrix.of v).det) =
      fun v => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, v (σ i) i := by
    ext v
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_apply i).comp (continuous_apply (σ i))

lemma det_replace_col {n : ℕ} (i : Fin n) (y : E n) :
    (Matrix.of fun a b : Fin n => if b = i then y a else (1 : Matrix (Fin n) (Fin n) ℝ) a b).det =
      y i := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki
      simp [hki, Matrix.one_apply_eq]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro σ _ hσ1
    have hex : ∃ k : Fin n, k ≠ i ∧ σ k ≠ k := by
      by_contra h
      push Not at h
      apply hσ1
      refine Equiv.ext fun j => ?_
      change σ j = j
      by_cases hji : j = i
      · rw [hji]
        by_contra hne
        have h1 : σ (σ i) = σ i := h (σ i) hne
        exact hne (σ.injective h1)
      · exact h j hji
    obtain ⟨k, hki, hσk⟩ := hex
    have hprod0 : (∏ j : Fin n,
        (Matrix.of fun a b : Fin n =>
          if b = i then y a else (1 : Matrix (Fin n) (Fin n) ℝ) a b) (σ j) j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [hki, Matrix.one_apply_ne hσk]
    rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ 1) h

lemma exists_normalized_body {n : ℕ} {J : Set (E n)} (hJ : IsBody J) :
    ∃ L : E n ≃ₗ[ℝ] E n,
      IsBody (L '' J) ∧ simplex n ⊆ L '' J ∧ L '' J ⊆ Metric.closedBall 0 1 := by
  let Kmat : Set (Fin n → E n) := Set.univ.pi (fun _ : Fin n => J)
  have hKcomp : IsCompact Kmat := isCompact_univ_pi fun _ => hJ.2.1
  have hKne : Kmat.Nonempty := ⟨fun _ => 0, fun _ _ => isBody_zero_mem hJ⟩
  have hcont : Continuous (fun v : Fin n → E n => |(Matrix.of v).det|) :=
    continuous_abs.comp continuous_matrix_of_det
  obtain ⟨v, hv_mem, hv_max⟩ := hKcomp.exists_isMaxOn hKne hcont.continuousOn
  obtain ⟨ρ, _, hρ, _, hball, _⟩ := isBody_exists_radii hJ
  let v0 : Fin n → E n := fun i => Pi.single i ρ
  have hv0_mem : v0 ∈ Kmat := by
    intro i _
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ.le]
    intro j
    by_cases hji : j = i
    · subst hji; simp [v0, abs_of_pos hρ]
    · simp [v0, Pi.single_eq_of_ne hji, hρ.le]
  have hv0_det : (Matrix.of v0).det = ρ ^ n := by
    have hEq : Matrix.of v0 = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [v0, Matrix.one_apply_eq]
      · simp [v0, Pi.single_eq_of_ne (Ne.symm hij), Matrix.one_apply_ne hij]
    rw [hEq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdet_pos : 0 < |(Matrix.of v).det| := by
    have hge : |(Matrix.of v0).det| ≤ |(Matrix.of v).det| := hv_max hv0_mem
    rw [hv0_det, abs_of_pos (pow_pos hρ n)] at hge
    exact lt_of_lt_of_le (pow_pos hρ n) hge
  let M : Matrix (Fin n) (Fin n) ℝ := (Matrix.of v)ᵀ
  have hM_det_ne : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact abs_pos.mp hdet_pos
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det_ne.isUnit
  have hM_inv' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det_ne.isUnit
  let L : E n ≃ₗ[ℝ] E n := LinearEquiv.ofLinearMap (Matrix.toLin' M⁻¹) (Matrix.toLin' M)
    (by
      ext x i
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, hM_inv', Matrix.one_mulVec])
    (by
      ext x i
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec])
  have hL_apply : ∀ x : E n, L x = M⁻¹ *ᵥ x := fun _ => rfl
  have hL_symm_apply : ∀ y : E n, L.symm y = M *ᵥ y := fun _ => rfl
  have hLJ : IsBody (L '' J) := by
    let Lc : E n ≃L[ℝ] E n := L.toContinuousLinearEquiv
    refine ⟨hJ.1.linear_image L.toLinearMap, hJ.2.1.image Lc.continuous, ?_⟩
    have h1 : Lc.toHomeomorph 0 ∈ interior (Lc.toHomeomorph '' J) := by
      rw [← Lc.toHomeomorph.image_interior]
      exact ⟨0, hJ.2.2, rfl⟩
    simpa [Lc] using h1
  have hM_single : ∀ i : Fin n, M *ᵥ (Pi.single i (1 : ℝ) : E n) = v i := by
    intro i
    ext j
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [M]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hL_vi : ∀ i : Fin n, L (v i) = Pi.single i (1 : ℝ) := by
    intro i
    rw [hL_apply, ← hM_single i, Matrix.mulVec_mulVec, hM_inv', Matrix.one_mulVec]
  have hsimplex : simplex n ⊆ L '' J := by
    refine simplex_subset_of_convex hLJ.1 ?_ ?_
    · exact ⟨0, isBody_zero_mem hJ, map_zero L⟩
    · intro i
      exact ⟨v i, hv_mem i (Set.mem_univ i), hL_vi i⟩
  have hsub : L '' J ⊆ Metric.closedBall 0 1 := by
    rintro y ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    let y0 : E n := L w
    have hMy : M *ᵥ y0 = w := by
      rw [← hL_symm_apply, LinearEquiv.symm_apply_apply]
    let v' : Fin n → E n := Function.update v i w
    have hv'_mem : v' ∈ Kmat := by
      intro j _
      by_cases hji : j = i
      · subst hji; simp [v', hw]
      · simp [v', hji, hv_mem j (Set.mem_univ j)]
    let U : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun a b => if b = i then y0 a else (1 : Matrix (Fin n) (Fin n) ℝ) a b
    have hMU : M * U = (Matrix.of v')ᵀ := by
      ext a b
      rw [Matrix.mul_apply]
      by_cases hbi : b = i
      · subst hbi
        have hsum : ∑ k : Fin n, M a k * U k b = (M *ᵥ y0) a := by
          simp [Matrix.mulVec, dotProduct, U]
        rw [hsum, hMy]
        simp [v']
      · simp only [U, Matrix.of_apply, hbi, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.one_apply_eq, M, v', hbi]
        · intro k _ hkb
          simp [Matrix.one_apply_ne hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
    have hdet' : |(Matrix.of v').det| = |(Matrix.of v).det| * |y0 i| := by
      rw [← Matrix.det_transpose (Matrix.of v'), ← hMU, Matrix.det_mul, det_replace_col i y0,
        abs_mul, Matrix.det_transpose]
    have hle : |(Matrix.of v').det| ≤ |(Matrix.of v).det| := hv_max hv'_mem
    rw [hdet'] at hle
    have hmul : |(Matrix.of v).det| * |y0 i| ≤ |(Matrix.of v).det| * 1 := by linarith
    exact (mul_le_mul_iff_right₀ hdet_pos).mp hmul
  exact ⟨L, hLJ, hsimplex, hsub⟩

lemma volume_toReal_image_linearEquiv {n : ℕ} (L : E n ≃ₗ[ℝ] E n) {S : Set (E n)}
    (hS : MeasurableSet S) :
    (volume (L '' S)).toReal = |(LinearMap.toMatrix' L.toLinearMap).det| * (volume S).toReal := by
  let Lc : E n ≃L[ℝ] E n := L.toContinuousLinearEquiv
  have hderiv : ∀ x ∈ S, HasFDerivWithinAt (fun x : E n => L x) Lc.toContinuousLinearMap S x :=
    fun x _ => Lc.hasFDerivAt.hasFDerivWithinAt
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume
    hS hderiv L.injective.injOn (fun _ : E n => (1 : ℝ))
  have hdet : |Lc.toContinuousLinearMap.det| = |(LinearMap.toMatrix' L.toLinearMap).det| := by
    change |LinearMap.det L.toLinearMap| = _
    rw [LinearMap.det_toMatrix']
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hchg
  simp_rw [hdet, smul_eq_mul, mul_one] at hchg
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hchg
  exact hchg

lemma exists_abs_eq_one_of_norm_eq_one {n : ℕ} (hn : 0 < n) {u : E n} (hu : ‖u‖ = 1) :
    ∃ i : Fin n, |u i| = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => |u j|)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · have := norm_le_pi_norm u i
    rwa [Real.norm_eq_abs, hu] at this
  · rw [← hu, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    rw [Real.norm_eq_abs]
    exact hi j (Finset.mem_univ j)

lemma slab_volume_le {n : ℕ} (hn : 0 < n) {u : E n} (hu : ‖u‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    volume {w : E n | w ∈ Metric.closedBall (0 : E n) 1 ∧ a ≤ dot u w ∧ dot u w ≤ b} ≤
      ENNReal.ofReal (2 ^ (n - 1) * (b - a)) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    obtain ⟨i0, hi0⟩ := exists_abs_eq_one_of_norm_eq_one (Nat.succ_pos m) hu
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i0
    let A : Set (E (m + 1)) :=
      {w | w ∈ Metric.closedBall (0 : E (m + 1)) 1 ∧ a ≤ dot u w ∧ dot u w ≤ b}
    have hA_meas : MeasurableSet A := by
      have h1 : IsClosed (Metric.closedBall (0 : E (m + 1)) 1) := Metric.isClosed_closedBall
      have h2 : IsClosed {w : E (m + 1) | a ≤ dot u w} :=
        isClosed_le continuous_const (dot_continuous.comp (continuous_const.prodMk continuous_id))
      have h3 : IsClosed {w : E (m + 1) | dot u w ≤ b} :=
        isClosed_le (dot_continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
      exact (h1.inter (h2.inter h3)).measurableSet
    let S : Set (ℝ × E m) := e.symm ⁻¹' A
    have hS_meas : MeasurableSet S := e.symm.measurable hA_meas
    have hpre : e ⁻¹' S = A := by ext w; simp [S]
    rw [show volume A = (volume.prod volume) S from by
      rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]; rfl]
    rw [Measure.prod_apply_symm hS_meas]
    let Bm : Set (E m) := Metric.closedBall (0 : E m) 1
    have hslice : ∀ v : E m,
        volume {t : ℝ | (t, v) ∈ S} ≤
          Set.indicator Bm (fun _ => ENNReal.ofReal (b - a)) v := by
      intro v
      by_cases hv : v ∈ Bm
      · rw [Set.indicator_of_mem hv]
        let c : ℝ := ∑ j : Fin m, u (i0.succAbove j) * v j
        have hdot_symm : ∀ t : ℝ, dot u (e.symm (t, v)) = u i0 * t + c := by
          intro t
          unfold dot
          rw [Fin.sum_univ_succAbove _ i0]
          have h1 : (e.symm (t, v)) i0 = t :=
            congrArg Prod.fst (e.apply_symm_apply (t, v))
          have h2 : ∀ j : Fin m, (e.symm (t, v)) (i0.succAbove j) = v j :=
            fun j => congrFun (congrArg Prod.snd (e.apply_symm_apply (t, v))) j
          simp only [h1, h2, c]
        rcases eq_or_eq_neg_of_abs_eq hi0 with hpos | hneg
        · have hsub : {t : ℝ | (t, v) ∈ S} ⊆ Set.Icc (a - c) (b - c) := by
            intro t ht
            have h1 : a ≤ dot u (e.symm (t, v)) := ht.2.1
            have h2 : dot u (e.symm (t, v)) ≤ b := ht.2.2
            rw [hdot_symm, hpos, one_mul] at h1 h2
            exact ⟨by linarith, by linarith⟩
          calc volume {t : ℝ | (t, v) ∈ S}
              ≤ volume (Set.Icc (a - c) (b - c)) := measure_mono hsub
            _ = ENNReal.ofReal (b - a) := by rw [Real.volume_Icc]; congr 1; ring
        · have hsub : {t : ℝ | (t, v) ∈ S} ⊆ Set.Icc (c - b) (c - a) := by
            intro t ht
            have h1 : a ≤ dot u (e.symm (t, v)) := ht.2.1
            have h2 : dot u (e.symm (t, v)) ≤ b := ht.2.2
            rw [hdot_symm, hneg, neg_one_mul] at h1 h2
            exact ⟨by linarith, by linarith⟩
          calc volume {t : ℝ | (t, v) ∈ S}
              ≤ volume (Set.Icc (c - b) (c - a)) := measure_mono hsub
            _ = ENNReal.ofReal (b - a) := by rw [Real.volume_Icc]; congr 1; ring
      · rw [Set.indicator_of_notMem hv]
        have hempty : {t : ℝ | (t, v) ∈ S} = ∅ := by
          ext t
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro ht
          apply hv
          have hball : e.symm (t, v) ∈ Metric.closedBall (0 : E (m + 1)) 1 := ht.1
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hball ⊢
          intro j
          have h2 : (e.symm (t, v)) (i0.succAbove j) = v j :=
            congrFun (congrArg Prod.snd (e.apply_symm_apply (t, v))) j
          rw [← h2]
          exact hball (i0.succAbove j)
        rw [hempty, measure_empty]
    calc ∫⁻ v, volume {t : ℝ | (t, v) ∈ S} ∂volume
        ≤ ∫⁻ v, Set.indicator Bm (fun _ => ENNReal.ofReal (b - a)) v ∂volume :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (b - a) * volume Bm := by
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
      _ = ENNReal.ofReal (2 ^ m * (b - a)) := by
          rw [volume_closedBall (by norm_num : (0 : ℝ) ≤ 1), mul_one,
            ← ENNReal.ofReal_mul (sub_nonneg.mpr hab), mul_comm]

lemma polar_slice_volume_lower {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {u : E n} {ρ s t : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) (ht0 : 0 < t) (ht1 : t < 1)
    (hJ_le : ∀ w ∈ J, dot u w ≤ ρ) :
    let S : ℝ → Set (E n) := fun r => {w ∈ J | -r ≤ dot u w}
    let c_n : ℝ := 1 / (10 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ n)
    ∀ x ∈ S s, c_n / (volume (S s)).toReal ≤ (volume (polarAt J (t • x))).toReal := by
  intro S c_n x hx
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := lt_of_lt_of_le hρ hρs
  have hS5_body : IsBody (S (5 * s)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w1 hw1 w2 hw2 a b ha hb hab
      refine ⟨hJ.1 hw1.1 hw2.1 ha hb hab, ?_⟩
      rw [dot_add_right, dot_smul_right, dot_smul_right]
      nlinarith [hw1.2, hw2.2]
    · have hclosed : IsClosed {w : E n | -(5 * s) ≤ dot u w} :=
        isClosed_le continuous_const (dot_continuous.comp (continuous_const.prodMk continuous_id))
      exact hJ.2.1.of_isClosed_subset (hJ.2.1.isClosed.inter hclosed) fun _ h => h.1
    · have hopen : IsOpen (interior J ∩ {w : E n | -(5 * s) < dot u w}) :=
        isOpen_interior.inter (isOpen_lt continuous_const
          (dot_continuous.comp (continuous_const.prodMk continuous_id)))
      have hsub : interior J ∩ {w : E n | -(5 * s) < dot u w} ⊆ S (5 * s) :=
        fun w hw => ⟨interior_subset hw.1, hw.2.le⟩
      have h0 : (0 : E n) ∈ interior J ∩ {w : E n | -(5 * s) < dot u w} := by
        refine ⟨hJ.2.2, ?_⟩
        simp only [mem_ofPred_eq, dot_zero_right]
        linarith
      exact interior_mono hsub (hopen.interior_eq.symm ▸ h0)
  have hS_body : IsBody (S s) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w1 hw1 w2 hw2 a b ha hb hab
      refine ⟨hJ.1 hw1.1 hw2.1 ha hb hab, ?_⟩
      rw [dot_add_right, dot_smul_right, dot_smul_right]
      nlinarith [hw1.2, hw2.2]
    · have hclosed : IsClosed {w : E n | -s ≤ dot u w} :=
        isClosed_le continuous_const (dot_continuous.comp (continuous_const.prodMk continuous_id))
      exact hJ.2.1.of_isClosed_subset (hJ.2.1.isClosed.inter hclosed) fun _ h => h.1
    · have hopen : IsOpen (interior J ∩ {w : E n | -s < dot u w}) :=
        isOpen_interior.inter (isOpen_lt continuous_const
          (dot_continuous.comp (continuous_const.prodMk continuous_id)))
      have hsub : interior J ∩ {w : E n | -s < dot u w} ⊆ S s :=
        fun w hw => ⟨interior_subset hw.1, hw.2.le⟩
      have h0 : (0 : E n) ∈ interior J ∩ {w : E n | -s < dot u w} := by
        refine ⟨hJ.2.2, ?_⟩
        simp only [mem_ofPred_eq, dot_zero_right]
        linarith
      exact interior_mono hsub (hopen.interior_eq.symm ▸ h0)
  let D5 : Set (E n) := {z | ∃ a ∈ S (5 * s), ∃ b ∈ S (5 * s), z = a - b}
  have hPD5_closed : IsClosed (polar D5) := by
    have heq : polar D5 = ⋂ z ∈ D5, {y : E n | (∑ j : Fin n, y j * z j) ≤ 1} := by
      ext y; simp [polar]
    rw [heq]
    exact isClosed_biInter fun z _ => isClosed_le (by fun_prop) continuous_const
  have hPD5_sub : polar D5 ⊆ polar (S (5 * s)) := by
    intro y hy w hw
    have hwD : w ∈ D5 := ⟨w, hw, 0, isBody_zero_mem hS5_body, by simp⟩
    exact hy w hwD
  have hPD5_fin : volume (polar D5) < ⊤ :=
    lt_of_le_of_lt (measure_mono hPD5_sub) (polar_isBody hn hS5_body).2.1.measure_lt_top
  -- Step 1: (1/2) • polar D5 + (1/(8*s)) • u ⊆ polarAt J (t • x)
  have htx_S5 : t • x ∈ S (5 * s) := by
    refine ⟨?_, ?_⟩
    · have h0 := isBody_zero_mem hJ
      have hconv := hJ.1 h0 hx.1 (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      simpa using hconv
    · rw [dot_smul_right]
      nlinarith [hx.2]
  let shift : E n := (1 / (8 * s)) • u
  have hincl : (fun y : E n => y + shift) '' ((1 / 2 : ℝ) • polar D5) ⊆ polarAt J (t • x) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ w hw
    let z : E n := w - t • x
    change dot ((1 / 2 : ℝ) • y + shift) z ≤ 1
    have hdot_uz_upper : dot u z ≤ 2 * s := by
      have hw_le : dot u w ≤ ρ := hJ_le w hw
      have hux_ge : -s ≤ dot u x := hx.2
      simp only [z, dot_sub_right, dot_smul_right]
      nlinarith
    have hdot_expand : dot ((1 / 2 : ℝ) • y + shift) z =
        (1 / 2 : ℝ) * dot y z + (1 / (8 * s)) * dot u z := by
      simp only [shift, dot_add_left, dot_smul_left]
    rw [hdot_expand]
    by_cases hcase : -(4 * s) ≤ dot u z
    · have hw_S5 : w ∈ S (5 * s) := by
        refine ⟨hw, ?_⟩
        have hux_ge : -s ≤ dot u x := hx.2
        have : dot u z = dot u w - t * dot u x := by
          simp only [z, dot_sub_right, dot_smul_right]
        nlinarith
      have hz_D5 : z ∈ D5 := ⟨w, hw_S5, t • x, htx_S5, rfl⟩
      have hyz : dot y z ≤ 1 := hy z hz_D5
      have hterm2 : (1 / (8 * s)) * dot u z ≤ 1 / 4 := by
        calc (1 / (8 * s)) * dot u z ≤ (1 / (8 * s)) * (2 * s) :=
              mul_le_mul_of_nonneg_left hdot_uz_upper (by positivity)
          _ = 1 / 4 := by field_simp [hs.ne']; ring
      linarith
    · push Not at hcase
      have hneg_pos : 0 < -dot u z := by linarith
      let α : ℝ := (4 * s) / (-dot u z)
      have hα0 : 0 < α := by positivity
      have hα1 : α < 1 := (div_lt_one hneg_pos).mpr (by linarith)
      let w' : E n := (1 - α) • (t • x) + α • w
      have hw'_J : w' ∈ J := hJ.1 htx_S5.1 hw (sub_nonneg.mpr hα1.le) hα0.le (by ring)
      have hw'_diff : w' - t • x = α • z := by
        ext j; simp only [w', z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hdot_αz : dot u (α • z) = -(4 * s) := by
        rw [dot_smul_right]
        dsimp only [α]
        have hne : -dot u z ≠ 0 := hneg_pos.ne'
        rw [div_mul_eq_mul_div, div_eq_iff hne]
        ring
      have hw'_S5 : w' ∈ S (5 * s) := by
        refine ⟨hw'_J, ?_⟩
        have : w' = t • x + α • z := by rw [← hw'_diff]; abel
        rw [this, dot_add_right, hdot_αz, dot_smul_right]
        nlinarith [hx.2]
      have hαz_D5 : α • z ∈ D5 := ⟨w', hw'_S5, t • x, htx_S5, hw'_diff.symm⟩
      have hyαz : α * dot y z ≤ 1 := by
        have h1 : dot y (α • z) ≤ 1 := hy (α • z) hαz_D5
        rwa [dot_smul_right] at h1
      have hyz : dot y z ≤ (-dot u z) / (4 * s) := by
        have h1 : dot y z ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
        have h2 : 1 / α = (-dot u z) / (4 * s) := by
          dsimp only [α]; field_simp [hs.ne', hneg_pos.ne']
        rwa [h2] at h1
      have hle0 : (1 / 2 : ℝ) * dot y z + (1 / (8 * s)) * dot u z ≤ 0 := by
        have h1 : (1 / 2 : ℝ) * dot y z ≤ (1 / 2 : ℝ) * ((-dot u z) / (4 * s)) :=
          mul_le_mul_of_nonneg_left hyz (by norm_num)
        have h2 : (1 / 2 : ℝ) * ((-dot u z) / (4 * s)) + (1 / (8 * s)) * dot u z = 0 := by
          field_simp [hs.ne']; ring
        linarith
      linarith
  have htx_int : t • x ∈ interior J := smul_mem_interior_of_isBody hJ hx.1 ht0.le ht1
  have hpol_fin : volume (polarAt J (t • x)) < ⊤ := by
    rw [polarAt_eq_projective_image hJ htx_int]
    have hcont : ContinuousOn (fun y : E n => (1 - dot (t • x) y)⁻¹ • y) (polar J) := by
      have h1 : ContinuousOn (fun y : E n => (1 - dot (t • x) y)⁻¹) (polar J) := by
        refine ContinuousOn.inv₀ ?_ ?_
        · exact (by unfold dot; fun_prop : Continuous (fun y : E n => 1 - dot (t • x) y)).continuousOn
        · intro y hy
          exact (sub_pos.mpr (dot_lt_one_of_mem_interior htx_int hy)).ne'
      exact h1.smul continuousOn_id
    exact ((polar_isBody hn hJ).2.1.image_of_continuousOn hcont).measure_lt_top
  have hvol_step1 : (1 / 2 : ℝ) ^ n * (volume (polar D5)).toReal ≤
      (volume (polarAt J (t • x))).toReal := by
    have h1 : volume ((fun y : E n => y + shift) '' ((1 / 2 : ℝ) • polar D5)) ≤
        volume (polarAt J (t • x)) := measure_mono hincl
    have h2 : volume ((fun y : E n => y + shift) '' ((1 / 2 : ℝ) • polar D5)) =
        volume ((1 / 2 : ℝ) • polar D5) := by
      have heq : (fun y : E n => y + shift) '' ((1 / 2 : ℝ) • polar D5) =
          (fun y : E n => y + (-shift)) ⁻¹' ((1 / 2 : ℝ) • polar D5) := by
        ext z; simp
      rw [heq, measure_preimage_add_right]
    rw [h2, Measure.addHaar_smul, Module.finrank_fin_fun] at h1
    have h1' := ENNReal.toReal_mono hpol_fin.ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)] at h1'
    exact h1'
  -- Step 2: Volume product (volume (S (5*s))).toReal * (volume (polar D5)).toReal ≥ 1/(n!*n^n)
  obtain ⟨L, hLS5_body, hLS5_simp, hLS5_ball⟩ := exists_normalized_body hS5_body
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L.toLinearMap
  have hM_mulVec : ∀ w : E n, L w = M *ᵥ w := fun w => by
    change L.toLinearMap w = (Matrix.toLin' M) w
    rw [Matrix.toLin'_toMatrix']
  have hM_det_ne : M.det ≠ 0 := by
    let N := LinearMap.toMatrix' L.symm.toLinearMap
    have hMN : M * N = 1 := by
      dsimp only [M, N]
      rw [← LinearMap.toMatrix'_comp]
      have : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det_ne.isUnit
  have hM_inv' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det_ne.isUnit
  let Q : Matrix (Fin n) (Fin n) ℝ := (M⁻¹)ᵀ
  have hMQ : Mᵀ * Q = 1 := by
    dsimp only [Q]; rw [← Matrix.transpose_mul, hM_inv', Matrix.transpose_one]
  have hQM : Q * Mᵀ = 1 := by
    dsimp only [Q]; rw [← Matrix.transpose_mul, hM_inv, Matrix.transpose_one]
  let LQ : E n ≃ₗ[ℝ] E n := LinearEquiv.ofLinearMap (Matrix.toLin' Q) (Matrix.toLin' Mᵀ)
    (by
      ext v j
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, hQM, Matrix.one_mulVec])
    (by
      ext v j
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, hMQ, Matrix.one_mulVec])
  have hPD5_img : polar (L '' D5) = LQ '' polar D5 := by
    ext y
    constructor
    · intro hy
      refine ⟨Mᵀ *ᵥ y, ?_, ?_⟩
      · intro z hz
        have hle := hy (L z) ⟨z, hz, rfl⟩
        rw [hM_mulVec] at hle
        change dot (Mᵀ *ᵥ y) z ≤ 1
        rw [dot_mulVec, Matrix.transpose_transpose]
        exact hle
      · change Q *ᵥ (Mᵀ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, hQM, Matrix.one_mulVec]
    · rintro ⟨w, hw, rfl⟩ _ ⟨z, hz, rfl⟩
      rw [hM_mulVec]
      change dot (Q *ᵥ w) (M *ᵥ z) ≤ 1
      rw [dot_comm, dot_mulVec, Matrix.mulVec_mulVec, hMQ, Matrix.one_mulVec, dot_comm]
      exact hw z hz
  have hLD5_ball : L '' D5 ⊆ Metric.closedBall 0 2 := by
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rw [map_sub, Metric.mem_closedBall, dist_zero_right]
    have ha1 : ‖L a‖ ≤ 1 := by
      have := hLS5_ball ⟨a, ha, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hb1 : ‖L b‖ ≤ 1 := by
      have := hLS5_ball ⟨b, hb, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc ‖L a - L b‖ ≤ ‖L a‖ + ‖L b‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hball_PD5 : Metric.closedBall (0 : E n) (1 / (2 * (n : ℝ))) ⊆ polar (L '' D5) := by
    intro y hy z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hz2 : ‖z‖ ≤ 2 := by
      have := hLD5_ball hz
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hdot := (le_abs_self _).trans (abs_dot_le y z)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc dot y z ≤ (n : ℝ) * ‖y‖ * ‖z‖ := hdot
      _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) * 2 := by
          have h1 : (n : ℝ) * ‖y‖ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)
          exact mul_le_mul h1 hz2 (norm_nonneg z) (by positivity)
      _ = 1 := by field_simp [hn0]
  have hLS5_vol : 1 / (n.factorial : ℝ) ≤ |M.det| * (volume (S (5 * s))).toReal := by
    have h1 : volume (simplex n) ≤ volume (L '' S (5 * s)) := measure_mono hLS5_simp
    have h1' := ENNReal.toReal_mono hLS5_body.2.1.measure_lt_top.ne h1
    rw [volume_simplex, ENNReal.toReal_ofReal (by positivity),
      volume_toReal_image_linearEquiv L (isBody_measurableSet hS5_body)] at h1'
    exact h1'
  have hPD5_vol : (1 / (n : ℝ)) ^ n ≤ |Q.det| * (volume (polar D5)).toReal := by
    have hLD5_fin : volume (polar (L '' D5)) < ⊤ := by
      rw [hPD5_img]
      have hsub' : LQ '' polar D5 ⊆ LQ '' polar (S (5 * s)) := Set.image_mono hPD5_sub
      exact lt_of_le_of_lt (measure_mono hsub')
        ((polar_isBody hn hS5_body).2.1.image LQ.toContinuousLinearEquiv.continuous).measure_lt_top
    have h1 : volume (Metric.closedBall (0 : E n) (1 / (2 * (n : ℝ)))) ≤ volume (polar (L '' D5)) :=
      measure_mono hball_PD5
    have h1' := ENNReal.toReal_mono hLD5_fin.ne h1
    rw [volume_closedBall (by positivity), ENNReal.toReal_ofReal (by positivity), hPD5_img,
      volume_toReal_image_linearEquiv LQ hPD5_closed.measurableSet] at h1'
    have hQmat : LinearMap.toMatrix' LQ.toLinearMap = Q := by
      change LinearMap.toMatrix' (Matrix.toLin' Q) = Q
      exact LinearMap.toMatrix'_toLin' Q
    rw [hQmat] at h1'
    have h2 : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn0]
    rwa [h2] at h1'
  have hQ_det : |M.det| * |Q.det| = 1 := by
    rw [← abs_mul]
    simp only [Q, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [mul_inv_cancel₀ hM_det_ne, abs_one]
  have hprod : 1 / ((n.factorial : ℝ) * (n : ℝ) ^ n) ≤
      (volume (S (5 * s))).toReal * (volume (polar D5)).toReal := by
    have hmul := mul_le_mul hLS5_vol hPD5_vol (by positivity) (by positivity)
    have hLHS : 1 / (n.factorial : ℝ) * (1 / (n : ℝ)) ^ n =
        1 / ((n.factorial : ℝ) * (n : ℝ) ^ n) := by
      rw [one_div_pow]; ring
    have hRHS : (|M.det| * (volume (S (5 * s))).toReal) * (|Q.det| * (volume (polar D5)).toReal) =
        (volume (S (5 * s))).toReal * (volume (polar D5)).toReal := by
      calc (|M.det| * (volume (S (5 * s))).toReal) * (|Q.det| * (volume (polar D5)).toReal)
          = (|M.det| * |Q.det|) * ((volume (S (5 * s))).toReal * (volume (polar D5)).toReal) := by
            ring
        _ = (volume (S (5 * s))).toReal * (volume (polar D5)).toReal := by rw [hQ_det, one_mul]
    rw [hLHS, hRHS] at hmul
    exact hmul
  -- Step 3: (volume (S (5*s))).toReal ≤ 5^n * (volume (S s)).toReal
  have hS5_le : (volume (S (5 * s))).toReal ≤ 5 ^ n * (volume (S s)).toReal := by
    have hsub5 : (1 / 5 : ℝ) • S (5 * s) ⊆ S s := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · have h0 := isBody_zero_mem hJ
        have hconv := hJ.1 h0 hw.1 (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 5)
          (by norm_num)
        simpa using hconv
      · rw [dot_smul_right]
        linarith [hw.2]
    have h1 : volume ((1 / 5 : ℝ) • S (5 * s)) ≤ volume (S s) := measure_mono hsub5
    rw [Measure.addHaar_smul, Module.finrank_fin_fun] at h1
    have h1' := ENNReal.toReal_mono hS_body.2.1.measure_lt_top.ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 5) n)] at h1'
    have h5pos : (0 : ℝ) < 5 ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1' h5pos.le
    have hcancel : (5 : ℝ) ^ n * ((1 / 5 : ℝ) ^ n * (volume (S (5 * s))).toReal) =
        (volume (S (5 * s))).toReal := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    linarith
  -- Combine Steps 1, 2, 3
  have hS_pos : 0 < (volume (S s)).toReal := isBody_volume_pos hS_body
  have hS5_pos : 0 < (volume (S (5 * s))).toReal := isBody_volume_pos hS5_body
  have hPD5_ge : 1 / ((5 : ℝ) ^ n * (n.factorial : ℝ) * (n : ℝ) ^ n * (volume (S s)).toReal) ≤
      (volume (polar D5)).toReal := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (volume (S (5 * s))).toReal * (volume (polar D5)).toReal ≤
        (5 ^ n * (volume (S s)).toReal) * (volume (polar D5)).toReal :=
      mul_le_mul_of_nonneg_right hS5_le ENNReal.toReal_nonneg
    have h2 := hprod.trans h1
    have h3 : 1 ≤ ((5 ^ n * (volume (S s)).toReal) * (volume (polar D5)).toReal) *
        ((n.factorial : ℝ) * (n : ℝ) ^ n) :=
      (div_le_iff₀ (by positivity)).mp h2
    linarith
  have hcomb : c_n / (volume (S s)).toReal ≤ (1 / 2 : ℝ) ^ n * (volume (polar D5)).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hPD5_ge (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
    have hEq : (1 / 2 : ℝ) ^ n *
        (1 / ((5 : ℝ) ^ n * (n.factorial : ℝ) * (n : ℝ) ^ n * (volume (S s)).toReal)) =
        c_n / (volume (S s)).toReal := by
      dsimp only [c_n]
      have h10 : (10 : ℝ) ^ n = (2 : ℝ) ^ n * (5 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      rw [one_div_pow, h10]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h5ne : (5 : ℝ) ^ n ≠ 0 := by positivity
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      have hnne : (n : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2ne, h5ne, hfac, hnne, hS_pos.ne']
    rwa [hEq] at h1
  exact hcomb.trans hvol_step1

lemma funkV_eq_smul_integral {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {r : ℝ} (hr : 0 < r) :
    let t := 1 - exp (-r)
    funkV r J = t ^ n * ∫ x in J, (volume (polarAt J (t • x))).toReal := by
  intro t
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  rw [funkV_eq_double_integral hn hJ hr]
  congr 1
  refine setIntegral_congr_fun (isBody_measurableSet hJ) fun x hx => ?_
  rw [volume_polarAt_eq_integral hn hJ (smul_mem_interior_of_isBody hJ hx ht0.le ht1)]
  refine setIntegral_congr_fun (isBody_measurableSet (polar_isBody hn hJ)) fun y _ => ?_
  simp only [dot_smul_left, t]

lemma coercivity_inradius {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ J : Set (E n), IsBody J → simplex n ⊆ J →
      J ⊆ Metric.closedBall 0 1 → funkV r J ≤ M → Metric.closedBall 0 ρ0 ⊆ J := by
  set t := 1 - exp (-r)
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  let c_n : ℝ := 1 / (10 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ n)
  have hc_pos : 0 < c_n := by positivity
  let step : ℝ := t ^ n * c_n / 2
  have hstep_pos : 0 < step := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / step)
  have hNM : M < (N : ℝ) * step := by
    have h1 : max M 0 < (N : ℝ) * step := (div_lt_iff₀ hstep_pos).mp hN
    exact lt_of_le_of_lt (le_max_left M 0) h1
  let ρ0 : ℝ := 1 / (2 * (n : ℝ) * (2 : ℝ) ^ n * (n.factorial : ℝ) * (2 : ℝ) ^ N)
  refine ⟨ρ0, by positivity, fun J hJ hsimp hsub hVM => ?_⟩
  by_contra hnot
  rw [Set.not_subset] at hnot
  obtain ⟨p, hp_ball, hp_notJ⟩ := hnot
  obtain ⟨f, c, hfJ, hfc⟩ := geometric_hahn_banach_closed_point hJ.1 hJ.2.1.isClosed hp_notJ
  have hc_pos : 0 < c := by
    have h0 := hfJ 0 (isBody_zero_mem hJ)
    simpa using h0
  let a : E n := fun i => f (Pi.single i (1 : ℝ))
  have hf_eq : ∀ v : E n, f v = dot a v := by
    intro v
    have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : E n) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dot, a]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have ha_ne : a ≠ 0 := by
    intro h0
    have : f p = 0 := by rw [hf_eq, h0, dot_zero_left]
    linarith
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  let u : E n := ‖a‖⁻¹ • a
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_norm_pos.le),
      inv_mul_cancel₀ ha_norm_pos.ne']
  let ρ : ℝ := (n : ℝ) * ρ0
  have hρ_pos : 0 < ρ := by positivity
  have hρ_eq : ρ = 1 / (2 * (2 : ℝ) ^ n * (n.factorial : ℝ) * (2 : ℝ) ^ N) := by
    dsimp only [ρ, ρ0]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  have hJ_le : ∀ w ∈ J, dot u w ≤ ρ := by
    intro w hw
    have hw_lt : dot a w < dot a p := by
      rw [← hf_eq w, ← hf_eq p]
      exact lt_trans (hfJ w hw) hfc
    have hu_lt : dot u w < dot u p := by
      simp only [u, dot_smul_left]
      exact mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr ha_norm_pos)
    have hp_norm : ‖p‖ ≤ ρ0 := by
      rwa [Metric.mem_closedBall, dist_zero_right] at hp_ball
    have hup_le : dot u p ≤ ρ := by
      calc dot u p ≤ |dot u p| := le_abs_self _
        _ ≤ (n : ℝ) * ‖u‖ * ‖p‖ := abs_dot_le u p
        _ = (n : ℝ) * ‖p‖ := by rw [hu_norm, mul_one]
        _ ≤ (n : ℝ) * ρ0 := mul_le_mul_of_nonneg_left hp_norm (Nat.cast_nonneg n)
    exact (lt_of_lt_of_le hu_lt hup_le).le
  let S : ℝ → Set (E n) := fun s => {w ∈ J | -s ≤ dot u w}
  have hS_meas : ∀ s : ℝ, MeasurableSet (S s) := fun s =>
    (isBody_measurableSet hJ).inter
      (isClosed_le continuous_const
        (dot_continuous.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hS_fin : ∀ s : ℝ, volume (S s) < ⊤ := fun s =>
    lt_of_le_of_lt (measure_mono fun _ h => h.1) hJ.2.1.measure_lt_top
  let volF : ℝ → ℝ := fun s => (volume (S s)).toReal
  have hvolF_mono : Monotone volF := fun s1 s2 hle => by
    refine ENNReal.toReal_mono (hS_fin s2).ne (measure_mono fun w hw => ⟨hw.1, by linarith [hw.2]⟩)
  have hvolF_cont : Continuous volF := by
    rw [Metric.continuous_iff]
    intro s0 ε hε
    let L : ℝ := 2 ^ (n - 1)
    have hL : 0 < L := by positivity
    refine ⟨ε / L, by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have hdiff_le : ∀ a b : ℝ, a ≤ b → volF b - volF a ≤ L * (b - a) := by
      intro a b hab
      have hsub_s : S a ⊆ S b := fun w hw => ⟨hw.1, by linarith [hw.2]⟩
      have hdiff_sub : S b \ S a ⊆
          {w : E n | w ∈ Metric.closedBall (0 : E n) 1 ∧ -b ≤ dot u w ∧ dot u w ≤ -a} := by
        intro w ⟨hwb, hwa⟩
        refine ⟨hsub hwb.1, hwb.2, ?_⟩
        by_contra hgt
        push Not at hgt
        exact hwa ⟨hwb.1, hgt.le⟩
      have hmeas_diff : volume (S b) - volume (S a) = volume (S b \ S a) :=
        (measure_sdiff hsub_s (hS_meas a).nullMeasurableSet (hS_fin a).ne).symm
      have h1 : volF b - volF a = (volume (S b \ S a)).toReal := by
        dsimp only [volF]
        rw [← ENNReal.toReal_sub_of_le (measure_mono hsub_s) (hS_fin b).ne, hmeas_diff]
      rw [h1]
      have h2 := measure_mono hdiff_sub |>.trans (slab_volume_le hn hu_norm (neg_le_neg hab))
      have h2' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))] at h2'
      simpa [L, sub_neg_eq_add, neg_add_eq_sub] using h2'
    rcases le_total s0 s with hle | hle
    · have h0 : 0 ≤ volF s - volF s0 := sub_nonneg.mpr (hvolF_mono hle)
      rw [abs_of_nonneg h0]
      have h1 := hdiff_le s0 s hle
      have h2 : s - s0 < ε / L := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hs
      have h3 : L * (s - s0) < ε := by rwa [lt_div_iff₀' hL] at h2
      linarith
    · have h0 : 0 ≤ volF s0 - volF s := sub_nonneg.mpr (hvolF_mono hle)
      rw [abs_sub_comm, abs_of_nonneg h0]
      have h1 := hdiff_le s s0 hle
      have h2 : s0 - s < ε / L := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hs; exact hs
      have h3 : L * (s0 - s) < ε := by rwa [lt_div_iff₀' hL] at h2
      linarith
  have hSρ_body : IsBody (S ρ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w1 hw1 w2 hw2 c1 c2 hc1 hc2 hsum
      refine ⟨hJ.1 hw1.1 hw2.1 hc1 hc2 hsum, ?_⟩
      rw [dot_add_right, dot_smul_right, dot_smul_right]
      nlinarith [hw1.2, hw2.2]
    · have hclosed : IsClosed {w : E n | -ρ ≤ dot u w} :=
        isClosed_le continuous_const (dot_continuous.comp (continuous_const.prodMk continuous_id))
      exact hJ.2.1.of_isClosed_subset (hJ.2.1.isClosed.inter hclosed) fun _ h => h.1
    · have hopen : IsOpen (interior J ∩ {w : E n | -ρ < dot u w}) :=
        isOpen_interior.inter (isOpen_lt continuous_const
          (dot_continuous.comp (continuous_const.prodMk continuous_id)))
      have hsub' : interior J ∩ {w : E n | -ρ < dot u w} ⊆ S ρ :=
        fun w hw => ⟨interior_subset hw.1, hw.2.le⟩
      have h0 : (0 : E n) ∈ interior J ∩ {w : E n | -ρ < dot u w} := by
        refine ⟨hJ.2.2, ?_⟩
        simp only [mem_ofPred_eq, dot_zero_right]
        linarith
      exact interior_mono hsub' (hopen.interior_eq.symm ▸ h0)
  have hvolρ_pos : 0 < volF ρ := isBody_volume_pos hSρ_body
  have hvolρ_le : volF ρ ≤ (2 : ℝ) ^ n * ρ := by
    have hsub_slab : S ρ ⊆
        {w : E n | w ∈ Metric.closedBall (0 : E n) 1 ∧ -ρ ≤ dot u w ∧ dot u w ≤ ρ} :=
      fun w hw => ⟨hsub hw.1, hw.2, hJ_le w hw.1⟩
    have h1 := (measure_mono hsub_slab).trans (slab_volume_le hn hu_norm (by linarith))
    have h1' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))] at h1'
    have h2 : (2 : ℝ) ^ (n - 1) * (ρ - -ρ) = (2 : ℝ) ^ n * ρ := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rwa [h2] at h1'
  have hSn_eq : S (n : ℝ) = J := by
    ext w
    simp only [S, mem_ofPred_eq, and_iff_left_iff_imp]
    intro hw
    have hw1 : ‖w‖ ≤ 1 := by
      have := hsub hw
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hdot := abs_dot_le u w
    rw [hu_norm, mul_one] at hdot
    have hle : |dot u w| ≤ (n : ℝ) := hdot.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact (abs_le.mp hle).1
  have hvoln_ge : 1 / (n.factorial : ℝ) ≤ volF (n : ℝ) := by
    dsimp only [volF]
    rw [hSn_eq]
    have hJfin : volume J < ⊤ := hJ.2.1.measure_lt_top
    have h1 := ENNReal.toReal_mono hJfin.ne (measure_mono hsimp)
    rwa [volume_simplex, ENNReal.toReal_ofReal (by positivity)] at h1
  have hρ_le_n : ρ ≤ (n : ℝ) := by
    rw [hρ_eq]
    have h1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ n * (n.factorial : ℝ) * (2 : ℝ) ^ N := by
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have h12 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by linarith
      have h34 : (1 : ℝ) ≤ (n.factorial : ℝ) * (2 : ℝ) ^ N := by nlinarith
      nlinarith
    have h2 : 1 / (2 * (2 : ℝ) ^ n * (n.factorial : ℝ) * (2 : ℝ) ^ N) ≤ 1 :=
      div_le_one_of_le₀ h1 (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_le : ∀ k : ℕ, k ≤ N → (2 : ℝ) ^ k * volF ρ ≤ volF (n : ℝ) := by
    intro k hk
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk
    calc (2 : ℝ) ^ k * volF ρ
        ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ n * ρ) :=
          mul_le_mul h2k hvolρ_le hvolρ_pos.le (by positivity)
      _ = 1 / (2 * (n.factorial : ℝ)) := by
          rw [hρ_eq]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
          have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [h2n, h2N, hfac]
      _ ≤ 1 / (n.factorial : ℝ) := by
          have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
          exact div_le_div_of_nonneg_left (by norm_num) hfac (by linarith)
      _ ≤ volF (n : ℝ) := hvoln_ge
  have hex_s : ∀ k : ℕ, k ≤ N → ∃ s ∈ Set.Icc ρ (n : ℝ), volF s = (2 : ℝ) ^ k * volF ρ := by
    intro k hk
    have hmem : (2 : ℝ) ^ k * volF ρ ∈ Set.Icc (volF ρ) (volF (n : ℝ)) := by
      refine ⟨?_, hpow_le k hk⟩
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    exact intermediate_value_Icc hρ_le_n hvolF_cont.continuousOn hmem
  choose s hs_mem hs_val using fun k : Fin (N + 1) => hex_s k.1 (Nat.lt_succ_iff.mp k.2)
  have hs_strict : ∀ i j : Fin (N + 1), i < j → s i < s j := by
    intro i j hij
    by_contra hnot
    push Not at hnot
    have hle : volF (s j) ≤ volF (s i) := hvolF_mono hnot
    rw [hs_val i, hs_val j] at hle
    have hlt : (2 : ℝ) ^ i.1 < (2 : ℝ) ^ j.1 :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hij
    nlinarith
  let A : Fin N → Set (E n) := fun k => S (s k.succ) \ S (s k.castSucc)
  have hA_meas : ∀ k : Fin N, MeasurableSet (A k) := fun k =>
    (hS_meas _).diff (hS_meas _)
  have hA_sub : ∀ k : Fin N, A k ⊆ J := fun k _ hw => hw.1.1
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : s i.succ ≤ s j.castSucc := by
        have hidx : i.succ ≤ j.castSucc := by
          change i.1 + 1 ≤ j.1; exact hlt
        rcases eq_or_lt_of_le hidx with heq | hlt'
        · rw [heq]
        · exact (hs_strict _ _ hlt').le
      exact hwj.2 ⟨hwi.1.1, by linarith [hwi.1.2]⟩
    · have hle : s j.succ ≤ s i.castSucc := by
        have hidx : j.succ ≤ i.castSucc := by
          change j.1 + 1 ≤ i.1; exact hgt
        rcases eq_or_lt_of_le hidx with heq | hlt'
        · rw [heq]
        · exact (hs_strict _ _ hlt').le
      exact hwi.2 ⟨hwj.1.1, by linarith [hwj.1.2]⟩
  have hA_vol : ∀ k : Fin N, (volume (A k)).toReal = (1 / 2 : ℝ) * volF (s k.succ) := by
    intro k
    have hlt : s k.castSucc < s k.succ := hs_strict k.castSucc k.succ Fin.castSucc_lt_succ
    have hsub_s : S (s k.castSucc) ⊆ S (s k.succ) :=
      fun w hw => ⟨hw.1, by linarith [hw.2]⟩
    have hdiff : volume (A k) = volume (S (s k.succ)) - volume (S (s k.castSucc)) :=
      measure_sdiff hsub_s (hS_meas _).nullMeasurableSet (hS_fin _).ne
    rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hsub_s) (hS_fin _).ne]
    change volF (s k.succ) - volF (s k.castSucc) = (1 / 2 : ℝ) * volF (s k.succ)
    rw [hs_val k.succ, hs_val k.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  let g : E n → ℝ := fun x => (volume (polarAt J (t • x))).toReal
  have hg_nonneg : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
  have hg_int : IntegrableOn g J volume := by
    have hint_k := integrableOn_kernel hn hJ ht0.le ht1
    have hprod_int : Integrable (fun p : E n × E n => ((1 - t * dot p.1 p.2) ^ (n + 1))⁻¹)
        ((volume.restrict J).prod (volume.restrict (polar J))) := by
      rwa [Measure.prod_restrict]
    have hfst : IntegrableOn (fun x : E n => ∫ y in polar J, ((1 - t * dot x y) ^ (n + 1))⁻¹)
        J volume := hprod_int.integral_prod_left
    refine hfst.congr_fun (fun x hx => ?_) (isBody_measurableSet hJ)
    dsimp only [g]
    rw [volume_polarAt_eq_integral hn hJ (smul_mem_interior_of_isBody hJ hx ht0.le ht1)]
    refine setIntegral_congr_fun (isBody_measurableSet (polar_isBody hn hJ)) fun y _ => ?_
    simp only [dot_smul_left]
  have hA_int_ge : ∀ k : Fin N, c_n / 2 ≤ ∫ x in A k, g x := by
    intro k
    have hvol_pos : 0 < volF (s k.succ) := by
      rw [hs_val k.succ]; positivity
    have hpoint : ∀ x ∈ A k, c_n / volF (s k.succ) ≤ g x := fun x hx =>
      polar_slice_volume_lower hn hJ hρ_pos (hs_mem k.succ).1 ht0 ht1 hJ_le x hx.1
    have hconst_int : IntegrableOn (fun _ : E n => c_n / volF (s k.succ)) (A k) volume :=
      integrableOn_const (hs := (lt_of_le_of_lt (measure_mono (hA_sub k))
        hJ.2.1.measure_lt_top).ne)
    have hle := setIntegral_mono_on hconst_int (hg_int.mono_set (hA_sub k)) (hA_meas k) hpoint
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hA_vol k] at hle
    have hEq : (1 / 2 : ℝ) * volF (s k.succ) * (c_n / volF (s k.succ)) = c_n / 2 := by
      field_simp [hvol_pos.ne']
    linarith
  have hunion_sub : (⋃ k ∈ (Finset.univ : Finset (Fin N)), A k) ⊆ J := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx
    obtain ⟨k, hk⟩ := hx
    exact hA_sub k hk
  have hint_ge : (N : ℝ) * (c_n / 2) ≤ ∫ x in J, g x := by
    have hsum_le : ∑ k : Fin N, (c_n / 2) ≤ ∑ k : Fin N, ∫ x in A k, g x :=
      Finset.sum_le_sum fun k _ => hA_int_ge k
    have hsum_eq : ∑ k : Fin N, (c_n / 2) = (N : ℝ) * (c_n / 2) := by
      simp [Finset.sum_const]
    have hunion_eq : (∫ x in ⋃ k ∈ (Finset.univ : Finset (Fin N)), A k, g x) =
        ∑ k : Fin N, ∫ x in A k, g x :=
      integral_biUnion_finset Finset.univ (fun k _ => hA_meas k)
        (fun i _ j _ hij => hA_disj hij)
        (fun k _ => hg_int.mono_set (hA_sub k))
    have hmono : (∫ x in ⋃ k ∈ (Finset.univ : Finset (Fin N)), A k, g x) ≤ ∫ x in J, g x :=
      setIntegral_mono_set hg_int (Filter.Eventually.of_forall hg_nonneg)
        (Filter.Eventually.of_forall hunion_sub)
    linarith
  have hV_ge : (N : ℝ) * step ≤ funkV r J := by
    rw [funkV_eq_smul_integral hn hJ hr]
    have hmul := mul_le_mul_of_nonneg_left hint_ge (pow_nonneg ht0.le n)
    have hEq : t ^ n * ((N : ℝ) * (c_n / 2)) = (N : ℝ) * step := by
      dsimp only [step]; ring
    linarith
  linarith

/-! ### Section 5: Support-Function Compactness, DCT Convergence, and Global Minimizer -/

def unitSphere (n : ℕ) : Set (E n) := {u : E n | ‖u‖ = 1}

lemma unitSphere_eq_sphere (n : ℕ) : unitSphere n = Metric.sphere (0 : E n) 1 := by
  ext u; simp [unitSphere]

lemma isCompact_unitSphere (n : ℕ) : IsCompact (unitSphere n) := by
  rw [unitSphere_eq_sphere]
  exact isCompact_sphere (0 : E n) 1

noncomputable def supp {n : ℕ} (J : Set (E n)) (u : E n) : ℝ :=
  sSup ((fun w : E n => dot u w) '' J)

lemma supp_bddAbove {n : ℕ} {J : Set (E n)} (hJ : IsBody J) (u : E n) :
    BddAbove ((fun w : E n => dot u w) '' J) := by
  have hcont : Continuous (fun w : E n => dot u w) := by unfold dot; fun_prop
  exact (hJ.2.1.image hcont).bddAbove

lemma dot_le_supp {n : ℕ} {J : Set (E n)} (hJ : IsBody J) (u : E n) {w : E n} (hw : w ∈ J) :
    dot u w ≤ supp J u :=
  le_csSup (supp_bddAbove hJ u) ⟨w, hw, rfl⟩

lemma supp_mem_Icc {n : ℕ} (hn : 0 < n) {J : Set (E n)} (hJ : IsBody J)
    {ρ0 : ℝ} (hρ0 : 0 < ρ0) (hball : Metric.closedBall (0 : E n) ρ0 ⊆ J)
    (hsub : J ⊆ Metric.closedBall (0 : E n) 1) {u : E n} (hu : u ∈ unitSphere n) :
    supp J u ∈ Set.Icc ρ0 (n : ℝ) := by
  have hu_norm : ‖u‖ = 1 := hu
  constructor
  · obtain ⟨i, hi⟩ := exists_abs_eq_one_of_norm_eq_one hn hu_norm
    let s : ℝ := if u i = 1 then ρ0 else -ρ0
    let w : E n := Pi.single i s
    have hw_ball : w ∈ Metric.closedBall (0 : E n) ρ0 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ0.le]
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [w, Pi.single_eq_same, Real.norm_eq_abs, s]
        split_ifs
        · rw [abs_of_pos hρ0]
        · rw [abs_neg, abs_of_pos hρ0]
      · simp only [w, Pi.single_eq_of_ne hji, norm_zero]; exact hρ0.le
    have hdot : dot u w = ρ0 := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp only [w, Pi.single_eq_same, s]
        rcases eq_or_eq_neg_of_abs_eq hi with h1 | h2
        · simp [h1]
        · simp [h2]
          norm_num
      · intro j _ hji; simp [w, Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← hdot]
    exact dot_le_supp hJ u (hball hw_ball)
  · refine csSup_le ((Set.Nonempty.image _ ⟨0, isBody_zero_mem hJ⟩)) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ ≤ 1 := by
      have := hsub hw
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc dot u w ≤ |dot u w| := le_abs_self _
      _ ≤ (n : ℝ) * ‖u‖ * ‖w‖ := abs_dot_le u w
      _ = (n : ℝ) * ‖w‖ := by rw [hu_norm, mul_one]
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := mul_one _

lemma supp_lipschitz {n : ℕ} {J : Set (E n)} (hJ : IsBody J)
    (hsub : J ⊆ Metric.closedBall (0 : E n) 1) (u v : E n) :
    |supp J u - supp J v| ≤ (n : ℝ) * ‖u - v‖ := by
  have hle : ∀ a b : E n, supp J a - supp J b ≤ (n : ℝ) * ‖a - b‖ := by
    intro a b
    have hcs : supp J a ≤ supp J b + (n : ℝ) * ‖a - b‖ := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, isBody_zero_mem hJ⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ ≤ 1 := by
        have := hsub hw
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hdiff : dot a w - dot b w = dot (a - b) w := by
        simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hbound : dot (a - b) w ≤ (n : ℝ) * ‖a - b‖ := by
        calc dot (a - b) w ≤ |dot (a - b) w| := le_abs_self _
          _ ≤ (n : ℝ) * ‖a - b‖ * ‖w‖ := abs_dot_le (a - b) w
          _ ≤ (n : ℝ) * ‖a - b‖ * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
          _ = (n : ℝ) * ‖a - b‖ := mul_one _
      have hb := dot_le_supp hJ b hw
      linarith
    linarith
  rw [abs_le]
  refine ⟨?_, hle u v⟩
  have hba := hle v u
  rw [norm_sub_rev] at hba
  linarith

lemma mem_iff_forall_dot_le_supp {n : ℕ} {J : Set (E n)} (hJ : IsBody J) (x : E n) :
    x ∈ J ↔ ∀ u ∈ unitSphere n, dot u x ≤ supp J u := by
  constructor
  · intro hx u _
    exact dot_le_supp hJ u hx
  · intro hall
    by_contra hxJ
    obtain ⟨f, c, hfJ, hfc⟩ := geometric_hahn_banach_closed_point hJ.1 hJ.2.1.isClosed hxJ
    have hc : 0 < c := by
      have h0 := hfJ 0 (isBody_zero_mem hJ)
      simpa using h0
    let a : E n := fun i => f (Pi.single i (1 : ℝ))
    have hf_eq : ∀ v : E n, f v = dot a v := by
      intro v
      have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : E n) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dot, a]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have ha_ne : a ≠ 0 := by
      intro h0
      have : f x = 0 := by rw [hf_eq, h0, dot_zero_left]
      linarith
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let u : E n := ‖a‖⁻¹ • a
    have hu : u ∈ unitSphere n := by
      show ‖u‖ = 1
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
    have hsupp_le : supp J u ≤ ‖a‖⁻¹ * c := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, isBody_zero_mem hJ⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      simp only [u, dot_smul_left]
      have hw_lt : dot a w < c := by rw [← hf_eq]; exact hfJ w hw
      exact (mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr ha_pos)).le
    have hux_gt : ‖a‖⁻¹ * c < dot u x := by
      simp only [u, dot_smul_left]
      have hx_gt : c < dot a x := by rwa [← hf_eq]
      exact mul_lt_mul_of_pos_left hx_gt (inv_pos.mpr ha_pos)
    have := hall u hu
    linarith

lemma smul_subset_of_le {n : ℕ} {B : Set (E n)} (hB : IsBody B) {c1 c2 : ℝ}
    (hc1 : 0 ≤ c1) (hle : c1 ≤ c2) (hc2 : 0 < c2) :
    c1 • B ⊆ c2 • B := by
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨(c1 / c2) • b, ?_, ?_⟩
  · have h0 := isBody_zero_mem hB
    have hratio_le : c1 / c2 ≤ 1 := (div_le_one hc2).mpr hle
    have hconv := hB.1 h0 hb (sub_nonneg.mpr hratio_le) (div_nonneg hc1 hc2.le) (by ring)
    simpa using hconv
  · dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hc2.ne']

lemma polar_smul {n : ℕ} {A : Set (E n)} {c : ℝ} (hc : 0 < c) :
    polar (c • A) = c⁻¹ • polar A := by
  ext z
  constructor
  · intro hz
    refine ⟨c • z, ?_, by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
    intro w hw
    have h1 := hz (c • w) ⟨w, hw, rfl⟩
    change dot z (c • w) ≤ 1 at h1
    change dot (c • z) w ≤ 1
    rwa [dot_smul_left, ← dot_smul_right]
  · rintro ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩
    change dot (c⁻¹ • y) (c • w) ≤ 1
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    exact hy w hw

lemma polar_anti {n : ℕ} {A B : Set (E n)} (hAB : A ⊆ B) : polar B ⊆ polar A :=
  fun _ hz w hw => hz w (hAB hw)

lemma ae_mem_iff_of_radial_sandwich {n : ℕ} {B : Set (E n)} (hB : IsBody B)
    (Bs : ℕ → Set (E n)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hsand : ∀ᶠ j in atTop, 0 < 1 - δ j ∧ (1 - δ j) • B ⊆ Bs j ∧ Bs j ⊆ (1 + δ j) • B) :
    ∃ N : Set (E n), volume N = 0 ∧ ∀ x ∉ N, ∀ᶠ j in atTop, (x ∈ Bs j ↔ x ∈ B) := by
  let intB : Set (E n) := ⋃ m : ℕ, (1 - 1 / ((m : ℝ) + 2)) • B
  let extB : Set (E n) := ⋂ m : ℕ, (1 + 1 / ((m : ℝ) + 1)) • B
  have hB_fin : volume B < ⊤ := hB.2.1.measure_lt_top
  have hint_sub : intB ⊆ B := by
    intro x hx
    simp only [intB, Set.mem_iUnion] at hx
    obtain ⟨m, hm⟩ := hx
    have hle : (1 - 1 / ((m : ℝ) + 2)) • B ⊆ (1 : ℝ) • B :=
      smul_subset_of_le hB (by
        have h2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : 1 / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith)
        (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]) (by norm_num)
    simpa using hle hm
  have hext_sup : B ⊆ extB := by
    intro x hx
    simp only [extB, Set.mem_iInter]
    intro m
    have hle : (1 : ℝ) • B ⊆ (1 + 1 / ((m : ℝ) + 1)) • B :=
      smul_subset_of_le hB (by norm_num)
        (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]) (by positivity)
    exact hle (by simpa using hx)
  have hvol_int : volume (B \ intB) = 0 := by
    have hfin : volume (B \ intB) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) hB_fin
    have hle_m : ∀ m : ℕ, (volume (B \ intB)).toReal ≤
        (1 - (1 - 1 / ((m : ℝ) + 2)) ^ n) * (volume B).toReal := by
      intro m
      let c : ℝ := 1 - 1 / ((m : ℝ) + 2)
      have hc0 : 0 < c := by
        dsimp only [c]
        have h1 : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      have hc1 : c ≤ 1 := by
        dsimp only [c]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
      have hcB_sub : c • B ⊆ B := by
        simpa using smul_subset_of_le hB hc0.le hc1 (by norm_num)
      have hcB_meas : MeasurableSet (c • B) :=
        (hB.2.1.image (continuous_const_smul c)).isClosed.measurableSet
      have hdiff_sub : B \ intB ⊆ B \ (c • B) := fun x ⟨hxB, hxnot⟩ =>
        ⟨hxB, fun hxc => hxnot (Set.mem_iUnion.mpr ⟨m, hxc⟩)⟩
      have h1 : volume (B \ intB) ≤ volume B - volume (c • B) := by
        rw [← measure_sdiff hcB_sub hcB_meas.nullMeasurableSet
          (lt_of_le_of_lt (measure_mono hcB_sub) hB_fin).ne]
        exact measure_mono hdiff_sub
      have h1' := ENNReal.toReal_mono (lt_of_le_of_lt tsub_le_self hB_fin).ne h1
      rw [ENNReal.toReal_sub_of_le (measure_mono hcB_sub) hB_fin.ne,
        Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hc0 n)] at h1'
      linarith
    have hlim : Tendsto (fun m : ℕ => (1 - (1 - 1 / ((m : ℝ) + 2)) ^ n) * (volume B).toReal)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        have hEq : (fun m : ℕ => 1 / ((m : ℝ) + 2)) =
            (fun k : ℕ => 1 / ((k : ℝ) + 1)) ∘ (fun m : ℕ => m + 1) := by
          ext m; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        rw [hEq]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun m : ℕ => (1 - (1 - 1 / ((m : ℝ) + 2)) ^ n) * (volume B).toReal)
          atTop (𝓝 ((1 - (1 - 0) ^ n) * (volume B).toReal)) :=
        ((tendsto_const_nhds.sub ((tendsto_const_nhds.sub hinv).pow n)).mul tendsto_const_nhds)
      simpa using h1
    have hle0 : (volume (B \ intB)).toReal ≤ 0 :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall hle_m)
    have h0 : (volume (B \ intB)).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin.ne
  have hvol_ext : volume (extB \ B) = 0 := by
    have hext_sub2 : extB ⊆ (2 : ℝ) • B := fun x hx => by
      have h0 := Set.mem_iInter.mp hx 0
      norm_num at h0
      exact h0
    have h2B_fin : volume ((2 : ℝ) • B) < ⊤ :=
      (hB.2.1.image (continuous_const_smul (2 : ℝ))).measure_lt_top
    have hfin : volume (extB \ B) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans hext_sub2)) h2B_fin
    have hle_m : ∀ m : ℕ, (volume (extB \ B)).toReal ≤
        ((1 + 1 / ((m : ℝ) + 1)) ^ n - 1) * (volume B).toReal := by
      intro m
      let c : ℝ := 1 + 1 / ((m : ℝ) + 1)
      have hc0 : 0 < c := by positivity
      have hc1 : 1 ≤ c := by
        dsimp only [c]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      have hB_sub_c : B ⊆ c • B := by
        simpa using smul_subset_of_le hB (by norm_num) hc1 hc0
      have hcB_fin : volume (c • B) < ⊤ :=
        (hB.2.1.image (continuous_const_smul c)).measure_lt_top
      have hdiff_sub : extB \ B ⊆ (c • B) \ B := fun x ⟨hxext, hxnot⟩ =>
        ⟨Set.mem_iInter.mp hxext m, hxnot⟩
      have h1 : volume (extB \ B) ≤ volume (c • B) - volume B := by
        rw [← measure_sdiff hB_sub_c (isBody_measurableSet hB).nullMeasurableSet hB_fin.ne]
        exact measure_mono hdiff_sub
      have h1' := ENNReal.toReal_mono (lt_of_le_of_lt tsub_le_self hcB_fin).ne h1
      rw [ENNReal.toReal_sub_of_le (measure_mono hB_sub_c) hcB_fin.ne,
        Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hc0 n)] at h1'
      linarith
    have hlim : Tendsto (fun m : ℕ => ((1 + 1 / ((m : ℝ) + 1)) ^ n - 1) * (volume B).toReal)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun m : ℕ => ((1 + 1 / ((m : ℝ) + 1)) ^ n - 1) * (volume B).toReal)
          atTop (𝓝 (((1 + 0) ^ n - 1) * (volume B).toReal)) :=
        ((((tendsto_const_nhds.add hinv).pow n).sub tendsto_const_nhds).mul tendsto_const_nhds)
      simpa using h1
    have hle0 : (volume (extB \ B)).toReal ≤ 0 :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall hle_m)
    have h0 : (volume (extB \ B)).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin.ne
  refine ⟨extB \ intB, ?_, fun x hx => ?_⟩
  · have hsubN : extB \ intB ⊆ (extB \ B) ∪ (B \ intB) := fun x ⟨he, hi⟩ => by
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxB, hi⟩
      · exact Or.inl ⟨he, hxB⟩
    exact measure_mono_null hsubN (measure_union_null hvol_ext hvol_int)
  · by_cases hxint : x ∈ intB
    · have hxB : x ∈ B := hint_sub hxint
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxint
      have hδ_lt : ∀ᶠ j in atTop, δ j < 1 / ((m : ℝ) + 2) :=
        hδ.eventually (gt_mem_nhds (by positivity))
      filter_upwards [hsand, hδ_lt] with j ⟨hpos, hlo, _⟩ hlt
      refine ⟨fun _ => hxB, fun _ => hlo ?_⟩
      have hc0 : 0 ≤ 1 - 1 / ((m : ℝ) + 2) := by
        have h1 : 1 / ((m : ℝ) + 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        linarith
      exact smul_subset_of_le hB hc0 (by linarith) hpos hm
    · have hxnotext : x ∉ extB := fun h => hx ⟨h, hxint⟩
      have hxnotB : x ∉ B := fun h => hxnotext (hext_sup h)
      have hexm : ∃ m : ℕ, x ∉ (1 + 1 / ((m : ℝ) + 1)) • B := by
        by_contra hall
        push Not at hall
        exact hxnotext (Set.mem_iInter.mpr hall)
      obtain ⟨m, hm⟩ := hexm
      have hδ_lt : ∀ᶠ j in atTop, δ j < 1 / ((m : ℝ) + 1) :=
        hδ.eventually (gt_mem_nhds (by positivity))
      have hδ_gt : ∀ᶠ j in atTop, (-1 : ℝ) < δ j :=
        hδ.eventually (lt_mem_nhds (by norm_num))
      filter_upwards [hsand, hδ_lt, hδ_gt] with j ⟨hpos, _, hhi⟩ hlt hgt
      refine ⟨fun hxj => False.elim (hm ?_), fun h => False.elim (hxnotB h)⟩
      have h1δ : 0 ≤ 1 + δ j := by linarith
      exact smul_subset_of_le hB h1δ (by linarith) (by positivity) (hhi hxj)

lemma exists_convergent_body_subseq {n : ℕ} (hn : 0 < n) {r ρ0 : ℝ} (hr : 0 < r) (hρ0 : 0 < ρ0)
    (Js : ℕ → Set (E n)) (hJs : ∀ k, IsBody (Js k))
    (hball : ∀ k, Metric.closedBall (0 : E n) ρ0 ⊆ Js k)
    (hsub : ∀ k, Js k ⊆ Metric.closedBall (0 : E n) 1) :
    ∃ (Jstar : Set (E n)) (φ : ℕ → ℕ),
      IsBody Jstar ∧ StrictMono φ ∧
        Tendsto (fun j => funkV r (Js (φ j))) atTop (𝓝 (funkV r Jstar)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Step 1: Compactness in the product space `unitSphere n → Icc ρ0 n`
  let X := (u : unitSphere n) → Set.Icc ρ0 (n : ℝ)
  have : CompactSpace (Set.Icc ρ0 (n : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace X := Pi.compactSpace
  let F : ℕ → X := fun k u => ⟨supp (Js k) u.1, supp_mem_Icc hn (hJs k) hρ0 (hball k) (hsub k) u.2⟩
  obtain ⟨hstar, _, hcl⟩ := (isCompact_univ (X := X)).exists_clusterPt (f := Filter.map F atTop)
    (by simp)
  have hfreq : ∀ (T : Finset (unitSphere n)) (δ : ℝ), 0 < δ → ∀ N : ℕ,
      ∃ k ≥ N, ∀ u ∈ T, |supp (Js k) u.1 - (hstar u : ℝ)| < δ := by
    intro T δ hδ N
    let U : Set X := {g : X | ∀ u ∈ T, |(g u : ℝ) - (hstar u : ℝ)| < δ}
    have hU_open : IsOpen U := by
      have hEq : U = ⋂ u ∈ T, {g : X | |(g u : ℝ) - (hstar u : ℝ)| < δ} := by
        ext g; simp [U]
      rw [hEq]
      refine T.finite_toSet.isOpen_biInter fun u _ => ?_
      exact isOpen_lt (continuous_abs.comp
        ((continuous_subtype_val.comp (continuous_apply u)).sub continuous_const)) continuous_const
    have hU_mem : U ∈ 𝓝 hstar := hU_open.mem_nhds fun u _ => by simp [hδ]
    let V : Set X := F '' Set.Ici N
    have hV_mem : V ∈ Filter.map F atTop :=
      Filter.mem_map.mpr (Filter.mem_of_superset (Filter.Ici_mem_atTop N) fun k hk => ⟨k, hk, rfl⟩)
    have hne : (U ∩ V).Nonempty := hcl.neBot.nonempty_of_mem (Filter.inter_mem_inf hU_mem hV_mem)
    obtain ⟨_, hgU, k, hkN, rfl⟩ := hne
    exact ⟨k, hkN, hgU⟩
  -- Step 2: hstar is n-Lipschitz and ≤ 1 on ±e_i
  have hhstar_lip : ∀ u v : unitSphere n, |(hstar u : ℝ) - (hstar v : ℝ)| ≤ (n : ℝ) * ‖u.1 - v.1‖ := by
    intro u v
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, _, hk⟩ := hfreq ({u, v} : Finset (unitSphere n)) (ε / 2) (by positivity) 0
    have hku := hk u (by simp)
    have hkv := hk v (by simp)
    have hlip := supp_lipschitz (hJs k) (hsub k) u.1 v.1
    have htri : |(hstar u : ℝ) - (hstar v : ℝ)| ≤
        |(hstar u : ℝ) - supp (Js k) u.1| + |supp (Js k) u.1 - supp (Js k) v.1| +
          |supp (Js k) v.1 - (hstar v : ℝ)| := by
      have h1 : (hstar u : ℝ) - (hstar v : ℝ) =
          ((hstar u : ℝ) - supp (Js k) u.1) + (supp (Js k) u.1 - supp (Js k) v.1) +
            (supp (Js k) v.1 - (hstar v : ℝ)) := by ring
      rw [h1]
      linarith [abs_add_le (((hstar u : ℝ) - supp (Js k) u.1) + (supp (Js k) u.1 - supp (Js k) v.1))
        (supp (Js k) v.1 - (hstar v : ℝ)),
        abs_add_le ((hstar u : ℝ) - supp (Js k) u.1) (supp (Js k) u.1 - supp (Js k) v.1)]
    rw [abs_sub_comm (hstar u : ℝ) (supp (Js k) u.1)] at htri
    linarith
  have hhstar_coord : ∀ (i : Fin n) (s : ℝ), |s| = 1 →
      ∀ hmem : (Pi.single i s : E n) ∈ unitSphere n,
      (hstar ⟨Pi.single i s, hmem⟩ : ℝ) ≤ 1 := by
    intro i s hs hmem
    let u : unitSphere n := ⟨Pi.single i s, hmem⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, _, hk⟩ := hfreq ({u} : Finset (unitSphere n)) ε hε 0
    have hku := hk u (by simp)
    have hsupp_le1 : supp (Js k) u.1 ≤ 1 := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, isBody_zero_mem (hJs k)⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hdot : dot u.1 w = s * w i := by
        unfold dot
        rw [Finset.sum_eq_single i]
        · simp [u]
        · intro j _ hji; simp [u, Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      change dot u.1 w ≤ 1
      rw [hdot]
      have hw1 : |w i| ≤ 1 := by
        have h1 := hsub k hw
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact (norm_le_pi_norm w i).trans h1
      have habs : |s * w i| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hw1
      exact (le_abs_self _).trans habs
    linarith [(abs_sub_le_iff.mp hku.le).2]
  -- Step 3: Extract uniformly convergent subsequence φ
  have hex_step : ∀ (j N : ℕ), ∃ k ≥ N,
      ∀ u : unitSphere n, |supp (Js k) u.1 - (hstar u : ℝ)| < 1 / ((j : ℝ) + 1) := by
    intro j N
    let δ : ℝ := 1 / (3 * ((j : ℝ) + 1))
    let η : ℝ := δ / (n : ℝ)
    have hδ : 0 < δ := by positivity
    have hη : 0 < η := by positivity
    obtain ⟨t, ht⟩ := (isCompact_unitSphere n).elim_finite_subcover
      (fun v : unitSphere n => Metric.ball v.1 η) (fun _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hη⟩)
    obtain ⟨k, hkN, hkt⟩ := hfreq t δ hδ N
    refine ⟨k, hkN, fun u => ?_⟩
    have hu_cov := ht u.2
    simp only [Set.mem_iUnion, exists_prop] at hu_cov
    obtain ⟨v, hvt, huv⟩ := hu_cov
    rw [Metric.mem_ball, dist_eq_norm] at huv
    have h1 := supp_lipschitz (hJs k) (hsub k) u.1 v.1
    have h2 := hkt v hvt
    have h3 := hhstar_lip v u
    rw [norm_sub_rev] at h3
    have htri : |supp (Js k) u.1 - (hstar u : ℝ)| ≤
        |supp (Js k) u.1 - supp (Js k) v.1| + |supp (Js k) v.1 - (hstar v : ℝ)| +
          |(hstar v : ℝ) - (hstar u : ℝ)| := by
      have hEq : supp (Js k) u.1 - (hstar u : ℝ) =
          (supp (Js k) u.1 - supp (Js k) v.1) + (supp (Js k) v.1 - (hstar v : ℝ)) +
            ((hstar v : ℝ) - (hstar u : ℝ)) := by ring
      rw [hEq]
      linarith [abs_add_le ((supp (Js k) u.1 - supp (Js k) v.1) + (supp (Js k) v.1 - (hstar v : ℝ)))
        ((hstar v : ℝ) - (hstar u : ℝ)),
        abs_add_le (supp (Js k) u.1 - supp (Js k) v.1) (supp (Js k) v.1 - (hstar v : ℝ))]
    have hnη : (n : ℝ) * ‖u.1 - v.1‖ < δ := by
      have := mul_lt_mul_of_pos_left huv hnpos
      have hEq : (n : ℝ) * η = δ := by dsimp only [η]; field_simp [hnpos.ne']
      linarith
    have h3δ : 3 * δ = 1 / ((j : ℝ) + 1) := by dsimp only [δ]; field_simp
    linarith
  choose pick hpick_ge hpick_unif using hex_step
  let φ : ℕ → ℕ := Nat.rec (pick 0 0) (fun j prev => pick (j + 1) (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_succ_le (hpick_ge (j + 1) (φ j + 1))
  have hφ_unif : ∀ j : ℕ, ∀ u : unitSphere n,
      |supp (Js (φ j)) u.1 - (hstar u : ℝ)| < 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero => exact hpick_unif 0 0
    | succ j => exact hpick_unif (j + 1) (φ j + 1)
  -- Step 4: Construct limit body Jstar and verify IsBody Jstar
  let Jstar : Set (E n) := {x : E n | ∀ u : unitSphere n, dot u.1 x ≤ (hstar u : ℝ)}
  have hJstar_sub : Jstar ⊆ Metric.closedBall (0 : E n) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hmem_pos : (Pi.single i (1 : ℝ) : E n) ∈ unitSphere n := by
      show ‖(Pi.single i (1 : ℝ) : E n)‖ = 1
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro j; by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · have := norm_le_pi_norm (Pi.single i (1 : ℝ) : E n) i
        simpa using this
    have hmem_neg : (Pi.single i (-1 : ℝ) : E n) ∈ unitSphere n := by
      show ‖(Pi.single i (-1 : ℝ) : E n)‖ = 1
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro j; by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · have := norm_le_pi_norm (Pi.single i (-1 : ℝ) : E n) i
        simpa using this
    have h1 := hx ⟨Pi.single i (1 : ℝ), hmem_pos⟩
    have h2 := hx ⟨Pi.single i (-1 : ℝ), hmem_neg⟩
    have hc1 := hhstar_coord i 1 (by norm_num) hmem_pos
    have hc2 := hhstar_coord i (-1) (by norm_num) hmem_neg
    have hd1 : dot (Pi.single i (1 : ℝ) : E n) x = x i := by
      unfold dot; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hd2 : dot (Pi.single i (-1 : ℝ) : E n) x = -x i := by
      unfold dot; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hd1] at h1; rw [hd2] at h2
    exact ⟨by linarith, by linarith⟩
  have hJstar_ball : Metric.closedBall (0 : E n) (ρ0 / (n : ℝ)) ⊆ Jstar := by
    intro x hx u
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hu_norm : ‖u.1‖ = 1 := u.2
    have hle : dot u.1 x ≤ ρ0 := by
      calc dot u.1 x ≤ |dot u.1 x| := le_abs_self _
        _ ≤ (n : ℝ) * ‖u.1‖ * ‖x‖ := abs_dot_le u.1 x
        _ = (n : ℝ) * ‖x‖ := by rw [hu_norm, mul_one]
        _ ≤ (n : ℝ) * (ρ0 / (n : ℝ)) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)
        _ = ρ0 := by field_simp [hnpos.ne']
    exact hle.trans (hstar u).2.1
  have hJstar_body : IsBody Jstar := by
    refine ⟨?_, ?_, ?_⟩
    · intro x1 hx1 x2 hx2 a b ha hb hab u
      have h1 : dot u.1 x1 ≤ (hstar u : ℝ) := hx1 u
      have h2 : dot u.1 x2 ≤ (hstar u : ℝ) := hx2 u
      change dot u.1 (a • x1 + b • x2) ≤ (hstar u : ℝ)
      rw [dot_add_right, dot_smul_right, dot_smul_right]
      have hm1 : a * dot u.1 x1 ≤ a * (hstar u : ℝ) := mul_le_mul_of_nonneg_left h1 ha
      have hm2 : b * dot u.1 x2 ≤ b * (hstar u : ℝ) := mul_le_mul_of_nonneg_left h2 hb
      have hsum : a * (hstar u : ℝ) + b * (hstar u : ℝ) = (hstar u : ℝ) := by
        rw [← add_mul, hab, one_mul]
      linarith
    · have hclosed : IsClosed Jstar := by
        have hEq : Jstar = ⋂ u : unitSphere n, {x : E n | dot u.1 x ≤ (hstar u : ℝ)} := by
          ext x; simp [Jstar]
        rw [hEq]
        exact isClosed_iInter fun u =>
          isClosed_le (by unfold dot; fun_prop) continuous_const
      exact (isCompact_closedBall (0 : E n) 1).of_isClosed_subset hclosed hJstar_sub
    · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      exact ⟨ρ0 / (n : ℝ), by positivity, fun x hx => hJstar_ball (Metric.ball_subset_closedBall hx)⟩
  -- Step 5: Radial sandwich for J (φ j) and polar (J (φ j))
  let ε : ℕ → ℝ := fun j => (1 / ((j : ℝ) + 1)) / ρ0
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.div_const ρ0
    simpa [ε] using h1
  have hsand_J : ∀ᶠ j in atTop,
      0 < 1 - ε j ∧ (1 - ε j) • Jstar ⊆ Js (φ j) ∧ Js (φ j) ⊆ (1 + ε j) • Jstar := by
    have hlt : ∀ᶠ j in atTop, ε j < 1 / 2 :=
      hε_lim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hlt] with j hj
    have h1ε : 0 < 1 - ε j := by linarith
    have h1ε_add : 0 < 1 + ε j := by
      have : 0 ≤ ε j := by dsimp only [ε]; positivity
      linarith
    refine ⟨h1ε, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_iff_forall_dot_le_supp (hJs (φ j))]
      intro u hu
      let u' : unitSphere n := ⟨u, hu⟩
      have hux : dot u x ≤ (hstar u' : ℝ) := hx u'
      have hunif := hφ_unif j u'
      have hlo : (hstar u' : ℝ) - 1 / ((j : ℝ) + 1) ≤ supp (Js (φ j)) u := by
        linarith [(abs_sub_le_iff.mp hunif.le).2]
      have hε_mul : 1 / ((j : ℝ) + 1) ≤ ε j * (hstar u' : ℝ) := by
        have hρ_le : ρ0 ≤ (hstar u' : ℝ) := (hstar u').2.1
        calc 1 / ((j : ℝ) + 1) = ε j * ρ0 := by dsimp only [ε]; field_simp [hρ0.ne']
          _ ≤ ε j * (hstar u' : ℝ) := mul_le_mul_of_nonneg_left hρ_le (by dsimp only [ε]; positivity)
      rw [dot_smul_right]
      have hmul : (1 - ε j) * dot u x ≤ (1 - ε j) * (hstar u' : ℝ) :=
        mul_le_mul_of_nonneg_left hux h1ε.le
      linarith
    · intro y hy
      refine ⟨(1 + ε j)⁻¹ • y, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ h1ε_add.ne', one_smul]⟩
      intro u'
      have hyu : dot u'.1 y ≤ supp (Js (φ j)) u'.1 := dot_le_supp (hJs (φ j)) u'.1 hy
      have hunif := hφ_unif j u'
      have hhi : supp (Js (φ j)) u'.1 ≤ (hstar u' : ℝ) + 1 / ((j : ℝ) + 1) := by
        linarith [(abs_sub_le_iff.mp hunif.le).1]
      have hε_mul : 1 / ((j : ℝ) + 1) ≤ ε j * (hstar u' : ℝ) := by
        have hρ_le : ρ0 ≤ (hstar u' : ℝ) := (hstar u').2.1
        calc 1 / ((j : ℝ) + 1) = ε j * ρ0 := by dsimp only [ε]; field_simp [hρ0.ne']
          _ ≤ ε j * (hstar u' : ℝ) := mul_le_mul_of_nonneg_left hρ_le (by dsimp only [ε]; positivity)
      rw [dot_smul_right]
      have hmul : dot u'.1 y ≤ (1 + ε j) * (hstar u' : ℝ) := by linarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1ε_add.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h1ε_add.ne', one_mul] at hdiv
  let δP : ℕ → ℝ := fun j => max (1 - (1 + ε j)⁻¹) ((1 - ε j)⁻¹ - 1)
  have hδP_lim : Tendsto δP atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 1 - (1 + ε j)⁻¹) atTop (𝓝 0) := by
      have hadd : Tendsto (fun j => (1 : ℝ) + ε j) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hε_lim
      have h1' : Tendsto (fun j => (1 : ℝ) - (1 + ε j)⁻¹) atTop (𝓝 (1 - (1 + 0)⁻¹)) :=
        tendsto_const_nhds.sub (hadd.inv₀ (by norm_num))
      simpa using h1'
    have h2 : Tendsto (fun j => (1 - ε j)⁻¹ - 1) atTop (𝓝 0) := by
      have hsub' : Tendsto (fun j => (1 : ℝ) - ε j) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hε_lim
      have h2' : Tendsto (fun j => (1 - ε j)⁻¹ - (1 : ℝ)) atTop (𝓝 ((1 - 0)⁻¹ - 1)) :=
        (hsub'.inv₀ (by norm_num)).sub tendsto_const_nhds
      simpa using h2'
    simpa [δP] using h1.max h2
  have hPstar_body : IsBody (polar Jstar) := polar_isBody hn hJstar_body
  have hsand_P : ∀ᶠ j in atTop,
      0 < 1 - δP j ∧ (1 - δP j) • polar Jstar ⊆ polar (Js (φ j)) ∧
        polar (Js (φ j)) ⊆ (1 + δP j) • polar Jstar := by
    have hlt : ∀ᶠ j in atTop, ε j < 1 / 3 :=
      hε_lim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hsand_J, hlt] with j ⟨h1ε, hJlo, hJhi⟩ hj
    have hε0 : 0 ≤ ε j := by dsimp only [ε]; positivity
    have h1ε_add : 0 < 1 + ε j := by linarith
    have hinv_lo : 0 < (1 + ε j)⁻¹ := inv_pos.mpr h1ε_add
    have hinv_hi : 0 < (1 - ε j)⁻¹ := inv_pos.mpr h1ε
    have hδP_lt1 : δP j < 1 := by
      dsimp only [δP]
      rw [max_lt_iff]
      refine ⟨by linarith, ?_⟩
      have h1 : (1 - ε j)⁻¹ < 2 := by
        rw [inv_lt_comm₀ h1ε (by norm_num)]; linarith
      linarith
    have h1δP : 0 < 1 - δP j := by linarith
    have hPlo : (1 + ε j)⁻¹ • polar Jstar ⊆ polar (Js (φ j)) := by
      rw [← polar_smul h1ε_add]; exact polar_anti hJhi
    have hPhi : polar (Js (φ j)) ⊆ (1 - ε j)⁻¹ • polar Jstar := by
      rw [← polar_smul h1ε]; exact polar_anti hJlo
    have hle1 : 1 - δP j ≤ (1 + ε j)⁻¹ := by
      have : 1 - (1 + ε j)⁻¹ ≤ δP j := le_max_left _ _
      linarith
    have hle2 : (1 - ε j)⁻¹ ≤ 1 + δP j := by
      have : (1 - ε j)⁻¹ - 1 ≤ δP j := le_max_right _ _
      linarith
    refine ⟨h1δP, ?_, ?_⟩
    · exact (smul_subset_of_le hPstar_body h1δP.le hle1 hinv_lo).trans hPlo
    · exact hPhi.trans (smul_subset_of_le hPstar_body hinv_hi.le hle2 (by linarith))
  -- Step 6: DCT on fixed compact box `closedBall 0 1 ×ˢ closedBall 0 ((n : ℝ) / ρ0)`
  obtain ⟨N1, hN1_zero, hN1_ae⟩ := ae_mem_iff_of_radial_sandwich hJstar_body (fun j => Js (φ j))
    ε hε_lim hsand_J
  obtain ⟨N2, hN2_zero, hN2_ae⟩ := ae_mem_iff_of_radial_sandwich hPstar_body
    (fun j => polar (Js (φ j))) δP hδP_lim hsand_P
  let RP : ℝ := (n : ℝ) / ρ0
  have hRP_pos : 0 < RP := by positivity
  let Box1 : Set (E n) := Metric.closedBall (0 : E n) 1
  let Box2 : Set (E n) := Metric.closedBall (0 : E n) RP
  let Box : Set (E n × E n) := Box1 ×ˢ Box2
  have hP_in_Box2 : ∀ {A : Set (E n)}, Metric.closedBall (0 : E n) (ρ0 / (n : ℝ)) ⊆ A →
      polar A ⊆ Box2 := by
    intro A hAball y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRP_pos.le]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    let rA : ℝ := ρ0 / (n : ℝ)
    have hrA : 0 < rA := by positivity
    have hw1 : (Pi.single i rA : E n) ∈ A := by
      apply hAball
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hrA.le]
      intro j; by_cases hj : j = i
      · subst hj; simp [abs_of_pos hrA]
      · simp only [Pi.single_eq_of_ne hj, norm_zero]; exact hrA.le
    have hw2 : (Pi.single i (-rA) : E n) ∈ A := by
      apply hAball
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hrA.le]
      intro j; by_cases hj : j = i
      · subst hj; simp [abs_of_pos hrA]
      · simp only [Pi.single_eq_of_ne hj, norm_zero]; exact hrA.le
    have h1 := hy _ hw1
    have h2 := hy _ hw2
    have hs1 : (∑ j : Fin n, y j * (Pi.single i rA : E n) j) = y i * rA := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs2 : (∑ j : Fin n, y j * (Pi.single i (-rA) : E n) j) = -(y i * rA) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hs1] at h1; rw [hs2] at h2
    have hRP_eq : RP = 1 / rA := by dsimp only [RP, rA]; field_simp [hρ0.ne', hnpos.ne']
    rw [hRP_eq]
    constructor
    · rw [← neg_div, div_le_iff₀ hrA]; linarith
    · rw [le_div_iff₀ hrA]; linarith
  have hJs_ball_small : ∀ k, Metric.closedBall (0 : E n) (ρ0 / (n : ℝ)) ⊆ Js k := fun k =>
    (Metric.closedBall_subset_closedBall (div_le_self hρ0.le (by exact_mod_cast hn))).trans (hball k)
  have hJs_prod_sub : ∀ k, Js k ×ˢ polar (Js k) ⊆ Box := fun k =>
    Set.prod_mono (hsub k) (hP_in_Box2 (hJs_ball_small k))
  have hJstar_prod_sub : Jstar ×ˢ polar Jstar ⊆ Box :=
    Set.prod_mono hJstar_sub (hP_in_Box2 hJstar_ball)
  set t := 1 - exp (-r)
  have ht0 : 0 < t := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have ht1 : t < 1 := by dsimp only [t]; linarith [exp_pos (-r)]
  have h1t : 0 < 1 - t := by linarith
  let μ : Measure (E n × E n) := (volume.prod volume).restrict Box
  have hBox_meas : MeasurableSet Box :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hBox_fin : (volume.prod volume) Box < ⊤ :=
    ((isCompact_closedBall (0 : E n) 1).prod (isCompact_closedBall (0 : E n) RP)).measure_lt_top
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hBox_fin⟩
  let ker : E n × E n → ℝ := fun p => ((1 - t * dot p.1 p.2) ^ (n + 1))⁻¹
  let H : ℕ → E n × E n → ℝ := fun j => Set.indicator (Js (φ j) ×ˢ polar (Js (φ j))) ker
  let Hstar : E n × E n → ℝ := Set.indicator (Jstar ×ˢ polar Jstar) ker
  have hH_meas : ∀ j : ℕ, AEStronglyMeasurable (H j) μ := by
    intro j
    have hsmeas : MeasurableSet (Js (φ j) ×ˢ polar (Js (φ j))) :=
      (isBody_measurableSet (hJs (φ j))).prod (isBody_measurableSet (polar_isBody hn (hJs (φ j))))
    rw [aestronglyMeasurable_indicator_iff hsmeas]
    have hrest : μ.restrict (Js (φ j) ×ˢ polar (Js (φ j))) =
        (volume.prod volume).restrict (Js (φ j) ×ˢ polar (Js (φ j))) := by
      dsimp only [μ]
      rw [Measure.restrict_restrict hsmeas, Set.inter_eq_left.mpr (hJs_prod_sub (φ j))]
    rw [hrest]
    exact (integrableOn_kernel hn (hJs (φ j)) ht0.le ht1).aestronglyMeasurable
  let C : ℝ := ((1 - t) ^ (n + 1))⁻¹
  have hC_pos : 0 < C := by positivity
  have hH_bound : ∀ j : ℕ, ∀ᵐ p ∂μ, ‖H j p‖ ≤ C := by
    intro j
    refine Filter.Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ Js (φ j) ×ˢ polar (Js (φ j))
    · simp only [H, Set.indicator_of_mem hp, ker, Real.norm_eq_abs]
      have hdot : dot p.1 p.2 ≤ 1 := by rw [dot_comm]; exact hp.2 p.1 hp.1
      have hden : 1 - t ≤ 1 - t * dot p.1 p.2 := by nlinarith
      have hden_pos : 0 < 1 - t * dot p.1 p.2 := lt_of_lt_of_le h1t hden
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ (pow_pos h1t _) (pow_le_pow_left₀ h1t.le hden _)
    · simp only [H, Set.indicator_of_notMem hp, norm_zero]
      exact hC_pos.le
  have hH_lim : ∀ᵐ p ∂μ, Tendsto (fun j => H j p) atTop (𝓝 (Hstar p)) := by
    let Nprod : Set (E n × E n) := (N1 ×ˢ Box2) ∪ (Box1 ×ˢ N2)
    have hNprod_zero : (volume.prod volume) Nprod = 0 := by
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hN1_zero, zero_mul]
      · rw [Measure.prod_prod, hN2_zero, mul_zero]
    have hμ_null : μ Nprod = 0 := by
      dsimp only [μ]
      rw [Measure.restrict_apply']
      · exact measure_mono_null Set.inter_subset_left hNprod_zero
      · exact hBox_meas
    have hae_not : ∀ᵐ p ∂μ, p ∈ Box ∧ p ∉ Nprod :=
      (ae_restrict_mem hBox_meas).and (compl_mem_ae_iff.mpr hμ_null)
    refine hae_not.mono fun p ⟨hpBox, hpN⟩ => ?_
    have hp1 : p.1 ∉ N1 := fun h => hpN (Or.inl ⟨h, hpBox.2⟩)
    have hp2 : p.2 ∉ N2 := fun h => hpN (Or.inr ⟨hpBox.1, h⟩)
    have hev : ∀ᶠ j in atTop, H j p = Hstar p := by
      filter_upwards [hN1_ae p.1 hp1, hN2_ae p.2 hp2] with j h1 h2
      have hiff : p ∈ Js (φ j) ×ˢ polar (Js (φ j)) ↔ p ∈ Jstar ×ˢ polar Jstar :=
        and_congr h1 h2
      by_cases hp : p ∈ Jstar ×ˢ polar Jstar
      · simp [H, Hstar, hp, hiff.mpr hp]
      · simp [H, Hstar, hp, mt hiff.mp hp]
    exact tendsto_const_nhds.congr' (hev.mono fun j hj => hj.symm)
  have hdct := tendsto_integral_of_dominated_convergence (fun _ => C) hH_meas (integrable_const C)
    hH_bound hH_lim
  have hint_eq : ∀ (A : Set (E n)) (hA : IsBody A), A ×ˢ polar A ⊆ Box →
      (∫ p, Set.indicator (A ×ˢ polar A) ker p ∂μ) =
        ∫ x in A, ∫ y in polar A, ((1 - t * dot x y) ^ (n + 1))⁻¹ := by
    intro A hA hAsub
    have hPA := polar_isBody hn hA
    have hsmeas : MeasurableSet (A ×ˢ polar A) :=
      (isBody_measurableSet hA).prod (isBody_measurableSet hPA)
    dsimp only [μ]
    rw [integral_indicator hsmeas, Measure.restrict_restrict hsmeas,
      Set.inter_eq_left.mpr hAsub, ← Measure.prod_restrict]
    have hint_A : Integrable ker ((volume.restrict A).prod (volume.restrict (polar A))) := by
      rw [Measure.prod_restrict]
      exact integrableOn_kernel hn hA ht0.le ht1
    exact MeasureTheory.integral_prod ker hint_A
  have hV_lim : Tendsto (fun j => funkV r (Js (φ j))) atTop (𝓝 (funkV r Jstar)) := by
    have hmul := hdct.const_mul (t ^ n)
    refine hmul.congr' (Filter.Eventually.of_forall fun j => ?_) |> fun h => by
      rwa [hint_eq Jstar hJstar_body hJstar_prod_sub,
        ← funkV_eq_double_integral hn hJstar_body hr] at h
    rw [hint_eq (Js (φ j)) (hJs (φ j)) (hJs_prod_sub (φ j)),
      ← funkV_eq_double_integral hn (hJs (φ j)) hr]
  exact ⟨Jstar, φ, hJstar_body, hφ_strict, hV_lim⟩

lemma exists_global_minimizer {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {K : Set (E n)} (hK : IsBody K) :
    ∃ J : Set (E n), IsBody J ∧ ∀ J' : Set (E n), IsBody J' → funkV r J ≤ funkV r J' := by
  let Svals : Set ℝ := {v | ∃ J : Set (E n), IsBody J ∧ funkV r J = v}
  have hSne : Svals.Nonempty := ⟨funkV r K, K, hK, rfl⟩
  have hS_bdd : BddBelow Svals := by
    refine ⟨0, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    rw [funkV_eq_smul_integral hn hJ hr]
    have ht0 : 0 < 1 - exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    exact mul_nonneg (pow_nonneg ht0.le n) (setIntegral_nonneg (isBody_measurableSet hJ)
      fun _ _ => ENNReal.toReal_nonneg)
  let m : ℝ := sInf Svals
  have hm_le : ∀ J : Set (E n), IsBody J → m ≤ funkV r J := fun J hJ =>
    csInf_le hS_bdd ⟨J, hJ, rfl⟩
  have hex_seq : ∀ k : ℕ, ∃ J : Set (E n), IsBody J ∧ simplex n ⊆ J ∧
      J ⊆ Metric.closedBall 0 1 ∧ funkV r J < m + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : m < m + 1 / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨v, ⟨J0, hJ0, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hSne hlt
    obtain ⟨L, hLJ, hsimp, hsub⟩ := exists_normalized_body hJ0
    obtain ⟨_, hVeq⟩ := funkV_linearEquiv hn hJ0 L hr
    exact ⟨L '' J0, hLJ, hsimp, hsub, by linarith⟩
  choose Js hJs_body hJs_simp hJs_sub hJs_lt using hex_seq
  obtain ⟨ρ0, hρ0, hcoerc⟩ := coercivity_inradius hn hr (m + 1)
  have hJs_ball : ∀ k : ℕ, Metric.closedBall (0 : E n) ρ0 ⊆ Js k := by
    intro k
    have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact hcoerc (Js k) (hJs_body k) (hJs_simp k) (hJs_sub k) (by linarith [hJs_lt k])
  obtain ⟨Jstar, φ, hJstar, hφ_strict, hV_lim⟩ :=
    exists_convergent_body_subseq hn hr hρ0 Js hJs_body hJs_ball hJs_sub
  have hm_lim : Tendsto (fun j => funkV r (Js (φ j))) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have h1 : Tendsto (fun j : ℕ => m + 1 / ((j : ℝ) + 1)) atTop (𝓝 (m + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1)
      (fun j => hm_le (Js (φ j)) (hJs_body (φ j)))
      (fun j => ?_)
    have hφ_ge : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ_strict.id_le j
    have h1 : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    rw [← one_div]
    linarith [hJs_lt (φ j)]
  have hVstar : funkV r Jstar = m := tendsto_nhds_unique hV_lim hm_lim
  exact ⟨Jstar, hJstar, fun J' hJ' => by rw [hVstar]; exact hm_le J' hJ'⟩

end OMA.H3Proof

theorem OMA.solution : OMA.R_arxiv_2306_09268_R2.H3 := by
  intro n hn K hK_conv hK_comp hK_int r hr
  have hK : OMA.H3Proof.IsBody K := ⟨hK_conv, hK_comp, hK_int⟩
  obtain ⟨J, hJ, hmin⟩ := OMA.H3Proof.exists_global_minimizer hn hr hK
  exact ⟨J, hJ.1, hJ.2.1, hJ.2.2,
    fun i => OMA.H3Proof.balanced_of_isMin hn hr hJ hmin i, hmin K hK⟩
