import OMAStatements.S_mo_181824_c2

open MeasureTheory
open scoped Manifold ContDiff Pointwise

namespace OMA.P_mo_181824_c2
open OMA.S_mo_181824_c2

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

/-- Two points of the positive set of a quadratic form with nonnegative mutual product are
joined inside the positive set. -/
lemma joined (T : E3 →ₗ[ℝ] E3) (hT : T.IsSymmetric) (p q : S2)
    (hp : 0 < inner ℝ (T p.1) p.1) (hq : 0 < inner ℝ (T q.1) q.1)
    (hpq : 0 ≤ inner ℝ (T p.1) q.1) :
    q ∈ connectedComponentIn {x : S2 | 0 < inner ℝ (T x.1) x.1} p := by
  have key : ∀ t : unitInterval,
      0 < inner ℝ (T ((1 - t.1) • p.1 + t.1 • q.1)) ((1 - t.1) • p.1 + t.1 • q.1) := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    have hqp : inner ℝ (T q.1) p.1 = inner ℝ (T p.1) q.1 := by
      rw [hT q.1 p.1, real_inner_comm]
    have e : inner ℝ (T ((1 - t.1) • p.1 + t.1 • q.1)) ((1 - t.1) • p.1 + t.1 • q.1)
        = (1 - t.1)^2 * inner ℝ (T p.1) p.1 + 2 * (t.1 * (1 - t.1)) * inner ℝ (T p.1) q.1
          + t.1^2 * inner ℝ (T q.1) q.1 := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hqp]
      ring
    rw [e]
    have h2 : 0 ≤ 2 * (t.1 * (1 - t.1)) * inner ℝ (T p.1) q.1 := by
      have : 0 ≤ 1 - t.1 := by linarith
      positivity
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; simpa using hp
    · have : 0 < t.1^2 * inner ℝ (T q.1) q.1 := by positivity
      have : 0 ≤ (1 - t.1)^2 * inner ℝ (T p.1) p.1 := by positivity
      linarith
  have hne : ∀ t : unitInterval, ((1 - t.1) • p.1 + t.1 • q.1) ≠ 0 := by
    intro t h
    have := key t
    rw [h] at this
    simp at this
  have hnn : ∀ t : unitInterval, ‖(1 - t.1) • p.1 + t.1 • q.1‖ ≠ 0 :=
    fun t => norm_ne_zero_iff.2 (hne t)
  let F : unitInterval → S2 := fun t =>
    ⟨‖(1 - t.1) • p.1 + t.1 • q.1‖⁻¹ • ((1 - t.1) • p.1 + t.1 • q.1), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hnn t)]⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    have h1 : Continuous fun t : unitInterval => ‖(1 - t.1) • p.1 + t.1 • q.1‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) hnn
    have h2 : Continuous fun t : unitInterval => (1 - t.1) • p.1 + t.1 • q.1 := by fun_prop
    exact h1.smul h2
  have hp1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hq1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  have F0 : F 0 = p := by ext1; simp [F, hp1]
  have F1 : F 1 = q := by ext1; simp [F, hq1]
  have hsub : Set.range F ⊆ {x : S2 | 0 < inner ℝ (T x.1) x.1} := by
    rintro _ ⟨t, rfl⟩
    have h1 := key t
    have h2 := hnn t
    simp only [Set.mem_ofPred_eq, F, map_smul, real_inner_smul_left, real_inner_smul_right]
    positivity
  exact (isPreconnected_range hF).subset_connectedComponentIn ⟨0, F0⟩ hsub ⟨1, F1⟩

lemma core (T : E3 →ₗ[ℝ] E3) (hT : T.IsSymmetric) (htr : LinearMap.trace ℝ E3 T = 0) (p : S2)
    (hp : 0 < inner ℝ (T p.1) p.1) :
    ∃ v : E3, ‖v‖ = 1 ∧ ∀ y : E3, ‖y - (1/2 : ℝ) • v‖ < 1/100 →
      ∃ q : S2, q ∈ connectedComponentIn {x : S2 | 0 < inner ℝ (T x.1) x.1} p ∧
        0 < ‖y‖ ∧ ‖y‖ < 1 ∧ y = ‖y‖ • q.1 := by
  have hn : Module.finrank ℝ E3 = 3 := by simp
  let b := hT.eigenvectorBasis hn
  let l := hT.eigenvalues hn
  have hb : ∀ i, T (b i) = l i • b i := fun i => hT.apply_eigenvectorBasis hn i
  have hsum : ∑ i, l i = 0 := by
    have := hT.trace_eq_sum_eigenvalues hn
    rw [htr] at this
    simpa using this.symm
  have hcoord : ∀ x y : E3, inner ℝ (T x) y = ∑ i, l i * (inner ℝ (b i) x * inner ℝ (b i) y) := by
    intro x y
    rw [← b.sum_inner_mul_inner (T x) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT x (b i), hb, real_inner_smul_right, real_inner_comm]
    ring
  have hnorm : ∀ x : E3, ‖x‖^2 = ∑ i, (inner ℝ (b i) x)^2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]; ring
  obtain ⟨k, hk⟩ := Finite.exists_max l
  have hp1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hm : 0 < l k := by
    have h1 : inner ℝ (T p.1) p.1 ≤ l k * ‖p.1‖^2 := by
      rw [hcoord, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [hk i, sq_nonneg (inner ℝ (b i) p.1)]
    rw [hp1] at h1
    linarith
  have hlow : ∀ j, -2 * l k ≤ l j := by
    intro j
    rw [Fin.sum_univ_three] at hsum
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    fin_cases j <;> simp <;> linarith
  have hlb : ∀ y : E3, 3 * l k * (inner ℝ (b k) y)^2 - 2 * l k * ‖y‖^2 ≤ inner ℝ (T y) y := by
    intro y
    have h1 : 3 * l k * (inner ℝ (b k) y)^2 ≤ ∑ i, (l i + 2 * l k) * (inner ℝ (b i) y)^2 := by
      have := Finset.single_le_sum (f := fun i => (l i + 2 * l k) * (inner ℝ (b i) y)^2)
        (fun i _ => mul_nonneg (by linarith [hlow i]) (sq_nonneg _)) (Finset.mem_univ k)
      linarith
    have h2 : ∑ i, (l i + 2 * l k) * (inner ℝ (b i) y)^2
        = inner ℝ (T y) y + 2 * l k * ‖y‖^2 := by
      rw [hcoord, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  -- choose the sign of the top eigenvector
  obtain ⟨v, hv1, hTv, hvp, hvk⟩ : ∃ v : E3, ‖v‖ = 1 ∧ T v = l k • v ∧ 0 ≤ inner ℝ v p.1 ∧
      (∀ y, (inner ℝ (b k) y)^2 = (inner ℝ v y)^2) := by
    rcases le_total 0 (inner ℝ (b k) p.1) with h | h
    · exact ⟨b k, b.norm_eq_one k, hb k, h, fun _ => rfl⟩
    · refine ⟨-b k, by rw [norm_neg]; exact b.norm_eq_one k, by rw [map_neg, hb, smul_neg],
        by rw [inner_neg_left]; linarith, fun y => by rw [inner_neg_left]; ring⟩
  refine ⟨v, hv1, fun y hy => ?_⟩
  let v' : S2 := ⟨v, mem_sphere_zero_iff_norm.2 hv1⟩
  have hvv : inner ℝ v v = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hv1]; norm_num
  have hin : 49/100 ≤ inner ℝ v y := by
    have h1 := abs_le.1 (abs_real_inner_le_norm v (y - (1/2 : ℝ) • v))
    rw [inner_sub_right, real_inner_smul_right, hvv, hv1] at h1
    linarith [h1.1]
  have hyu : ‖y‖ ≤ 51/100 := by
    have h1 := norm_add_le (y - (1/2 : ℝ) • v) ((1/2 : ℝ) • v)
    rw [sub_add_cancel, norm_smul, hv1] at h1
    norm_num at h1
    linarith
  have hyl : 0 < ‖y‖ := by
    have := real_inner_le_norm v y
    rw [hv1] at this
    linarith
  have hQy : 0 < inner ℝ (T y) y := by
    have h1 := hlb y
    rw [hvk] at h1
    have h2 : (49/100)^2 ≤ (inner ℝ v y)^2 := by gcongr
    have h3 : ‖y‖^2 ≤ (51/100)^2 := by gcongr
    nlinarith
  let q : S2 := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyl.ne']⟩
  have hv0 : 0 < inner ℝ (T v'.1) v'.1 := by
    simp only [v', hTv, real_inner_smul_left, hvv]; linarith
  have c1 : v' ∈ connectedComponentIn {x : S2 | 0 < inner ℝ (T x.1) x.1} p := by
    apply joined T hT p v' hp hv0
    simp only [v']
    rw [hT, hTv, real_inner_smul_right, real_inner_comm]
    positivity
  have c2 : q ∈ connectedComponentIn {x : S2 | 0 < inner ℝ (T x.1) x.1} v' := by
    apply joined T hT v' q hv0
    · simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
      positivity
    · simp only [q, v', hTv, real_inner_smul_left, real_inner_smul_right]
      have : 0 ≤ inner ℝ v y := by linarith
      positivity
  refine ⟨q, ?_, hyl, by linarith, ?_⟩
  · rw [connectedComponentIn_eq c1]; exact c2
  · simp only [q]
    rw [smul_smul, mul_inv_cancel₀ hyl.ne', one_smul]

/-- The diagonal operator with entries 1, 2, 3. -/
noncomputable def D : E3 →ₗ[ℝ] E3 := Matrix.toEuclideanLin (Matrix.diagonal ![1, 2, 3])

lemma D_symm : D.IsSymmetric := by
  unfold D
  rw [Matrix.isSymmetric_toEuclideanLin_iff]
  exact Matrix.isHermitian_diagonal _

lemma D_quad (x : E3) : inner ℝ (D x) x = x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 := by
  simp [D, PiLp.inner_apply, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  ring

/-- The counterexample. -/
noncomputable def u (x : S2) : ℝ := x.1 0 ^ 2 + 2 * x.1 1 ^ 2 + 3 * x.1 2 ^ 2

lemma u_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u := by
  have h : ContDiff ℝ ∞ (fun x : E3 => x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2) := by fun_prop
  exact h.contMDiff.comp (contMDiff_coe_sphere (n := 2) (E := E3))

lemma u_large : LargeComponents u := by
  have hball : 0 < (volume (Metric.ball (0 : E3) (1/100))) := Metric.measure_ball_pos _ _ (by norm_num)
  have hfin : volume (Metric.ball (0 : E3) (1/100)) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(volume (Metric.ball (0 : E3) (1/100))).toReal, ENNReal.toReal_pos hball.ne' hfin, ?_⟩
  intro R p hp
  rw [ENNReal.ofReal_toReal hfin]
  let e := R.1.toLinearEquiv
  let T : E3 →ₗ[ℝ] E3 := D - e.symm.conj D
  have hTa : ∀ x, T x = D x - R.1.symm (D (R.1 x)) := by
    intro x
    simp [T, e, LinearEquiv.conj_apply]
  have hadj : ∀ x y : E3, inner ℝ (R.1.symm x) y = inner ℝ x (R.1 y) := by
    intro x y
    rw [← R.1.inner_map_map (R.1.symm x) y, R.1.apply_symm_apply]
  have hT : T.IsSymmetric := by
    intro x y
    rw [hTa, hTa, inner_sub_left, inner_sub_right, hadj, D_symm x y, D_symm (R.1 x) (R.1 y),
      real_inner_comm (R.1.symm _) x, hadj, real_inner_comm (R.1 x)]
  have htr : LinearMap.trace ℝ E3 T = 0 := by
    simp only [T, map_sub, LinearMap.trace_conj', sub_self]
  have hQ : ∀ x : S2, inner ℝ (T x.1) x.1 = u x - u (rot R x) := by
    intro x
    rw [hTa, inner_sub_left, hadj, D_quad, D_quad]
    rfl
  have hset : {y : S2 | u y > u (rot R y)} = {x : S2 | 0 < inner ℝ (T x.1) x.1} := by
    ext x
    simp only [Set.mem_ofPred_eq, hQ, sub_pos, gt_iff_lt]
  rw [hset] at hp ⊢
  obtain ⟨v, -, hv⟩ := core T hT htr p hp
  set K := connectedComponentIn {x : S2 | 0 < inner ℝ (T x.1) x.1} p with hK
  have hKo : IsOpen K := by
    have : LocallyConnectedSpace S2 := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
    apply IsOpen.connectedComponentIn
    have : Continuous T := T.continuous_of_finiteDimensional
    exact isOpen_lt continuous_const (by fun_prop)
  unfold area
  rw [Measure.toSphere_apply' _ hKo.measurableSet]
  have hle : volume (Metric.ball (0 : E3) (1/100)) ≤ volume (Set.Ioo (0:ℝ) 1 • ((↑) '' K : Set E3)) := by
    rw [← Measure.addHaar_ball_center volume ((1/2 : ℝ) • v)]
    apply measure_mono
    intro y hy
    rw [mem_ball_iff_norm] at hy
    obtain ⟨q, hq, h0, h1, h2⟩ := hv y hy
    rw [h2]
    exact Set.smul_mem_smul ⟨h0, h1⟩ ⟨q, hq, rfl⟩
  refine hle.trans ?_
  apply le_mul_of_one_le_left zero_le
  simp

/-- The quarter turn about `a`. -/
def M (a : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a 0 * a 0, a 0 * a 1 - a 2, a 0 * a 2 + a 1;
     a 1 * a 0 + a 2, a 1 * a 1, a 1 * a 2 - a 0;
     a 2 * a 0 - a 1, a 2 * a 1 + a 0, a 2 * a 2]

lemma exists_rot (a : E3) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    ∃ R : SO3, ∀ x, R.1 x = Matrix.toEuclideanLin (M a) x := by
  let L : E3 →ₗᵢ[ℝ] E3 := ⟨Matrix.toEuclideanLin (M a), by
    intro x
    have : ‖Matrix.toEuclideanLin (M a) x‖^2 = ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [M, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
      linear_combination ((a 0 * x 0 + a 1 * x 1 + a 2 * x 2)^2 + x 0^2 + x 1^2 + x 2^2) * ha
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this⟩
  let R : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)
  refine ⟨⟨R, ?_⟩, fun x => rfl⟩
  have : (R.toLinearEquiv : E3 →ₗ[ℝ] E3) = Matrix.toEuclideanLin (M a) := by ext x; rfl
  rw [this, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_fin_three]
  simp [M]
  linear_combination (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + 1) * ha

lemma u_not : ¬ AxiallySymmetric u := by
  rintro ⟨a, h⟩
  have ha : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have := mem_sphere_zero_iff_norm.1 a.2
    have h2 := EuclideanSpace.real_norm_sq_eq a.1
    rw [this, Fin.sum_univ_three] at h2
    linarith
  obtain ⟨R, hR⟩ := exists_rot a.1 ha
  have hfix : rot R a = a := by
    ext i
    simp only [rot, hR]
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination a.1 0 * ha
    · linear_combination a.1 1 * ha
    · linear_combination a.1 2 * ha
  have h1 := h R hfix ⟨EuclideanSpace.single 0 1, by simp⟩
  have h3 := h R hfix ⟨EuclideanSpace.single 2 1, by simp⟩
  simp [u, rot, hR, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h3
  generalize a.1 0 = p at *
  generalize a.1 1 = q at *
  generalize a.1 2 = r at *
  have e : 2 * (p * r + q)^2 + (q * r - p)^2 = 0 := by
    linear_combination 3 * (r^2 + 1) * ha - h3
  have e1 : p * r + q = 0 := by nlinarith [sq_nonneg (p * r + q), sq_nonneg (q * r - p)]
  have e2 : q * r - p = 0 := by nlinarith [sq_nonneg (p * r + q), sq_nonneg (q * r - p)]
  have e3 : p * (1 + r^2) = 0 := by linear_combination r * e1 - e2
  have hp : p = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · nlinarith [sq_nonneg r]
  subst hp
  have hq : q = 0 := by linarith
  subst hq
  nlinarith

end OMA.P_mo_181824_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181824_c2.main) := fun h =>
  OMA.P_mo_181824_c2.u_not
    (h _ OMA.P_mo_181824_c2.u_smooth OMA.P_mo_181824_c2.u_large)
