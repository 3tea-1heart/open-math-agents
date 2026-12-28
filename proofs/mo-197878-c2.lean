import OMAStatements.S_mo_197878_c2
import Mathlib

namespace OMA.P_mo_197878_c2

open scoped RealInnerProductSpace
open OMA.S_mo_197878_c2

variable {d m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}

lemma mem_centers (ha : ∀ i, ‖a i‖ = 1) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ centers (polytope a b) r ↔ ∀ i, ⟪a i, x⟫ + r ≤ b i := by
  constructor
  · rintro ⟨_, h⟩ i
    have h1 : x + r • a i ∈ Metric.closedBall x r := by
      simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, ha i, abs_of_nonneg hr]
    have h2 := h h1 i
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ha i] at h2
    linarith
  · intro h
    refine ⟨fun i => by linarith [h i], fun y hy i => ?_⟩
    have h1 : ⟪a i, y - x⟫ ≤ ‖a i‖ * ‖y - x‖ := real_inner_le_norm _ _
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [ha i, inner_sub_right] at h1
    linarith [h i]

lemma closed_poly : IsClosed (polytope a b) := by
  have : polytope a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by ext; simp [polytope]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)

lemma convex_poly : Convex ℝ (polytope a b) := by
  intro x hx y hy s t hs ht hst i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx i) hs
  have h2 := mul_le_mul_of_nonneg_left (hy i) ht
  have h3 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
  linarith

lemma extreme_zero {v z : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Set.extremePoints ℝ (polytope a b))
    (hz : ∀ i, ⟪a i, v⟫ = b i → ⟪a i, z⟫ = 0) : z = 0 := by
  have key : ∀ i, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ⟪a i, v + t • z⟫ ≤ b i ∧ ⟪a i, v - t • z⟫ ≤ b i := by
    intro i
    by_cases h : ⟪a i, v⟫ = b i
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [inner_add_right, inner_sub_right, inner_smul_right, hz i h]
      simp [h]
    · have hlt : ⟪a i, v⟫ < b i := lt_of_le_of_ne (hv.1 i) h
      have c1 : Continuous fun t : ℝ => ⟪a i, v + t • z⟫ := by fun_prop
      have c2 : Continuous fun t : ℝ => ⟪a i, v - t • z⟫ := by fun_prop
      have e1 : ∀ᶠ t : ℝ in nhds 0, ⟪a i, v + t • z⟫ < b i :=
        c1.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      have e2 : ∀ᶠ t : ℝ in nhds 0, ⟪a i, v - t • z⟫ < b i :=
        c2.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds]
        with t h1 h2 using ⟨h1.le, h2.le⟩
  obtain ⟨t, ht, htpos⟩ := ((Filter.eventually_all.2 key).and self_mem_nhdsWithin).exists
  have hmem := (mem_extremePoints.1 hv).2 (v + t • z) (fun i => (ht i).1) (v - t • z)
    (fun i => (ht i).2) ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
  have h3 : t • z = 0 := by simpa using hmem.1
  exact (smul_eq_zero.1 h3).resolve_left (ne_of_gt htpos)

lemma finite_ext : (Set.extremePoints ℝ (polytope a b)).Finite := by
  refine Set.Finite.of_finite_image (f := fun v => {i | ⟪a i, v⟫ = b i}) (Set.toFinite _) ?_
  intro v hv v' _ h
  have : v' - v = 0 := extreme_zero hv fun i hi => by
    have h2 : i ∈ {i | ⟪a i, v'⟫ = b i} := by
      have h3 : i ∈ {i | ⟪a i, v⟫ = b i} := hi
      simpa only [← h] using h3
    have h2' : ⟪a i, v'⟫ = b i := h2
    rw [inner_sub_right, h2', hi, sub_self]
  exact (sub_eq_zero.1 this).symm

lemma active_nonempty (hd : 0 < d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (polytope a b)) : ∃ i, ⟪a i, v⟫ = b i := by
  by_contra h
  push Not at h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
  exact hz (extreme_zero hv fun i hi => absurd hi (h i))

/-- The distance to a convex set is at most its largest value at the vertices. -/
lemma le_vertex (hK : IsCompact (polytope a b)) (ha : ∀ i, ‖a i‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hne : (centers (polytope a b) r).Nonempty) {M : ℝ}
    (hM : ∀ v ∈ Set.extremePoints ℝ (polytope a b),
      Metric.infDist v (centers (polytope a b) r) ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polytope a b) :
    Metric.infDist x (centers (polytope a b) r) ≤ M := by
  set Kr := centers (polytope a b) r with hKr
  have hcl : IsClosed Kr := by
    have : Kr = polytope a (fun i => b i - r) := by
      ext y
      rw [hKr, mem_centers ha hr]
      exact forall_congr' fun i => by constructor <;> intro h <;> linarith
    rw [this]; exact closed_poly
  have hconv : Convex ℝ Kr := by
    have : Kr = polytope a (fun i => b i - r) := by
      ext y
      rw [hKr, mem_centers ha hr]
      exact forall_congr' fun i => by constructor <;> intro h <;> linarith
    rw [this]; exact convex_poly
  have hsub : Convex ℝ {y | Metric.infDist y Kr ≤ M} := by
    intro y hy z hz s t hs ht hst
    obtain ⟨p, hp, hp'⟩ := hcl.exists_infDist_eq_dist hne y
    obtain ⟨q, hq, hq'⟩ := hcl.exists_infDist_eq_dist hne z
    have hy' : dist y p ≤ M := hp' ▸ hy
    have hz' : dist z q ≤ M := hq' ▸ hz
    refine (Metric.infDist_le_dist_of_mem (hconv hp hq hs ht hst)).trans ?_
    rw [dist_eq_norm] at hy' hz' ⊢
    have e : s • y + t • z - (s • p + t • q) = s • (y - p) + t • (z - q) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have h1 := mul_le_mul_of_nonneg_left hy' hs
    have h2 := mul_le_mul_of_nonneg_left hz' ht
    have h3 : s * M + t * M = M := by rw [← add_mul, hst, one_mul]
    linarith
  have hsc : IsClosed {y | Metric.infDist y Kr ≤ M} :=
    isClosed_le (Metric.continuous_infDist_pt _) continuous_const
  rw [← closure_convexHull_extremePoints hK convex_poly] at hx
  exact closure_minimal (convexHull_min (fun v hv => hM v hv) hsub) hsc hx

lemma bdd_img (hK : IsCompact (polytope a b)) (r : ℝ) :
    BddAbove ((fun x => Metric.infDist x (centers (polytope a b) r)) '' polytope a b) :=
  (hK.image (Metric.continuous_infDist_pt _)).bddAbove

lemma le_farthest (hK : IsCompact (polytope a b)) (r : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ polytope a b) :
    Metric.infDist x (centers (polytope a b) r) ≤ farthest (polytope a b) r :=
  le_csSup (bdd_img hK r) ⟨x, hx, rfl⟩

lemma inner_sum (w : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪∑ i, w i • a i, z⟫ = ∑ i, w i * ⟪a i, z⟫ := by
  rw [_root_.sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]

lemma weak (ha : ∀ i, ‖a i‖ = 1) {r : ℝ} (hr : 0 ≤ r) {v y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ centers (polytope a b) r) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    r - ∑ i, w i * (b i - ⟪a i, v⟫) ≤ ‖∑ i, w i • a i‖ * dist v y := by
  have h2 : ⟪∑ i, w i • a i, v - y⟫ ≤ ‖∑ i, w i • a i‖ * ‖v - y‖ := real_inner_le_norm _ _
  rw [← dist_eq_norm] at h2
  refine le_trans ?_ h2
  rw [inner_sum]
  have h3 : r = ∑ i, w i * r := by rw [← Finset.sum_mul, h1, one_mul]
  rw [sub_le_iff_le_add, ← Finset.sum_add_distrib]
  conv_lhs => rw [h3]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [inner_sub_right]
  linarith [(mem_centers ha hr y).1 hy i]

lemma strong (ha : ∀ i, ‖a i‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hne : (centers (polytope a b) r).Nonempty) {v : EuclideanSpace ℝ (Fin d)} {D : ℝ}
    (hD0 : 0 ≤ D) (hD : D < Metric.infDist v (centers (polytope a b) r)) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • a i ≠ 0 ∧
      D < (r - ∑ i, w i * (b i - ⟪a i, v⟫)) / ‖∑ i, w i • a i‖ := by
  by_contra hcon
  push Not at hcon
  have hF : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      r - D * ‖∑ i, w i • a i‖ ≤ ∑ i, w i * (b i - ⟪a i, v⟫) := by
    intro w hw h1
    by_cases h0 : ∑ i, w i • a i = 0
    · obtain ⟨y, hy⟩ := hne
      have := weak (v := v) ha hr hy hw h1
      rw [h0, norm_zero, zero_mul] at this
      rw [h0, norm_zero, mul_zero]
      linarith
    · have := hcon w hw h1 h0
      rw [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      linarith
  let P : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧
    ∑ i, w i = 1 ∧ p = (∑ i, w i • a i, ∑ i, w i * (b i - ⟪a i, v⟫))}
  let H : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | p.2 < r - D * ‖p.1‖}
  have hPc : Convex ℝ P := by
    rintro _ ⟨w, hw, h1, rfl⟩ _ ⟨w', hw', h1', rfl⟩ s t hs ht hst
    refine ⟨fun i => s * w i + t * w' i, fun i =>
      add_nonneg (mul_nonneg hs (hw i)) (mul_nonneg ht (hw' i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1']; linarith
    · ext1
      · simp only [Prod.fst_add, Prod.smul_fst, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by module
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hHo : IsOpen H := isOpen_lt (by fun_prop) (by fun_prop)
  have hHc : Convex ℝ H := by
    intro p hp q hq s t hs ht hst
    have hp' : p.2 < r - D * ‖p.1‖ := hp
    have hq' : q.2 < r - D * ‖q.1‖ := hq
    change s * p.2 + t * q.2 < r - D * ‖s • p.1 + t • q.1‖
    have h1 : ‖s • p.1 + t • q.1‖ ≤ s * ‖p.1‖ + t * ‖q.1‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have h2 := mul_le_mul_of_nonneg_left h1 hD0
    have h3 : s * p.2 + t * q.2 < s * (r - D * ‖p.1‖) + t * (r - D * ‖q.1‖) := by
      rcases hs.eq_or_lt with h | h
      · have : t = 1 := by linarith
        subst this; rw [← h]; linarith
      · have := mul_lt_mul_of_pos_left hp' h
        have := mul_le_mul_of_nonneg_left hq'.le ht
        linarith
    have h4 : s * (r - D * ‖p.1‖) + t * (r - D * ‖q.1‖) =
        r - D * (s * ‖p.1‖ + t * ‖q.1‖) := by linear_combination r * hst
    linarith
  have hdis : Disjoint H P := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨w, hw, h1, rfl⟩
    exact absurd hp (not_lt.2 (hF w hw h1))
  obtain ⟨f, u, hfu, huf⟩ := geometric_hahn_banach_open hHc hHo hPc hdis
  let z := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (f.comp (ContinuousLinearMap.inl ℝ _ ℝ))
  let τ := f (0, 1)
  have hf : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ), f (x, s) = ⟪z, x⟫ + τ * s := by
    intro x s
    have h1 : ⟪z, x⟫ = f (x, 0) := by
      simp [z, InnerProductSpace.toDual_symm_apply]
    have h2 : ((x, s) : EuclideanSpace ℝ (Fin d) × ℝ) = (x, 0) + s • (0, 1) := by simp
    rw [h2, map_add, map_smul, h1, smul_eq_mul, mul_comm]
  have hlow : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ), s < r - D * ‖x‖ →
      ⟪z, x⟫ + τ * s < u := fun x s h => by
    rw [← hf]; exact hfu _ h
  have hup : ∀ i, u ≤ ⟪z, a i⟫ + τ * (b i - ⟪a i, v⟫) := fun i => by
    rw [← hf]
    refine huf _ ⟨Pi.single i 1, fun j => ?_, by simp, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · simp [Pi.single_apply, ite_smul]
  have hm : Nonempty (Fin m) := by
    by_contra h
    have := not_nonempty_iff.1 h
    have : centers (polytope a b) r = Set.univ :=
      Set.eq_univ_of_forall fun x => (mem_centers ha hr x).2 fun i => isEmptyElim i
    rw [this, Metric.infDist_zero_of_mem (Set.mem_univ v)] at hD
    linarith
  have hτ0 : 0 ≤ τ := by
    by_contra h
    push Not at h
    have h1 := hlow 0 (min (r - 1) (u / τ)) (by simp)
    rw [inner_zero_right, zero_add] at h1
    have h2 : τ * (u / τ) ≤ τ * min (r - 1) (u / τ) :=
      mul_le_mul_of_nonpos_left (min_le_right _ _) h.le
    rw [mul_div_cancel₀ _ h.ne] at h2
    linarith
  -- scaling in the direction of `z`
  have hzD : ∀ t : ℝ, 0 ≤ t → t * ‖z‖ ^ 2 + τ * (r - D * (t * ‖z‖)) ≤ u := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hlow (t • z) (r - D * ‖t • z‖ - ε / (τ + 1)) (by
      have : 0 < ε / (τ + 1) := by positivity
      linarith)
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht] at h1
    have h2 : τ * (ε / (τ + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hzn : ‖z‖ ≤ τ * D := by
    by_contra h
    push Not at h
    have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (mul_nonneg hτ0 hD0) h
    have hp : 0 < ‖z‖ * (‖z‖ - τ * D) := mul_pos hz0 (by linarith)
    have h1 := hzD ((|u - τ * r| + 1) / (‖z‖ * (‖z‖ - τ * D))) (by positivity)
    have h2 : (|u - τ * r| + 1) / (‖z‖ * (‖z‖ - τ * D)) * (‖z‖ * (‖z‖ - τ * D)) =
      |u - τ * r| + 1 := div_mul_cancel₀ _ hp.ne'
    have h3 := le_abs_self (u - τ * r)
    nlinarith
  have hu : τ * r ≤ u := by simpa using hzD 0 le_rfl
  have hτ : 0 < τ := by
    rcases hτ0.eq_or_lt with h | h
    · exfalso
      rw [← h, zero_mul] at hzn
      have hz : z = 0 := norm_le_zero_iff.1 hzn
      have h1 := hlow 0 (r - 1) (by simp)
      obtain ⟨i⟩ := hm
      have h2 := hup i
      rw [← h, hz] at h1 h2
      simp at h1 h2
      linarith
    · exact h
  have hy : v - τ⁻¹ • z ∈ centers (polytope a b) r := by
    rw [mem_centers ha hr]
    intro i
    have h1 := hu.trans (hup i)
    rw [inner_sub_right, inner_smul_right, real_inner_comm]
    have h2 : τ⁻¹ * (τ * r) ≤ τ⁻¹ * (⟪z, a i⟫ + τ * (b i - ⟪a i, v⟫)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [mul_add, inv_mul_cancel_left₀ hτ.ne', inv_mul_cancel_left₀ hτ.ne'] at h2
    rw [real_inner_comm] at h2 ⊢
    first
      | linarith
      | (rw [real_inner_comm (a i) z] at *; linarith)
  have h1 := Metric.infDist_le_dist_of_mem (x := v) hy
  have h2 : dist v (v - τ⁻¹ • z) ≤ D := by
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [inv_mul_le_iff₀ hτ]; exact hzn
  linarith

/-- For small radii the distance from a vertex is linear in the radius. -/
lemma small (hd : 0 < d) (ha : ∀ i, ‖a i‖ = 1)
    (hint : (interior (polytope a b)).Nonempty) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (polytope a b)) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 ≤ r → r ≤ r₀ → (centers (polytope a b) r).Nonempty ∧
      Metric.infDist v (centers (polytope a b) r) =
        1 / Metric.infDist 0 (convexHull ℝ (a '' {i | ⟪a i, v⟫ = b i})) * r := by
  set A := convexHull ℝ (a '' {i | ⟪a i, v⟫ = b i}) with hA
  have hAc : IsCompact A := (Set.toFinite _).isCompact_convexHull ℝ
  obtain ⟨i₀, hi₀⟩ := active_nonempty hd hv
  have hAne : A.Nonempty := ⟨a i₀, subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩⟩
  obtain ⟨w, hwA, hw⟩ := hAc.exists_infDist_eq_dist hAne 0
  rw [dist_zero_left] at hw
  -- linear inequalities on active normals pass to the hull
  have hull : ∀ (z : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      (∀ i, ⟪a i, v⟫ = b i → ⟪a i, z⟫ ≤ t) → ∀ x ∈ A, ⟪x, z⟫ ≤ t := by
    intro z t h x hx
    have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ⟪x, z⟫ ≤ t} := by
      intro x hx y hy s s' hs hs' hss
      have hx' : ⟪x, z⟫ ≤ t := hx
      have hy' : ⟪y, z⟫ ≤ t := hy
      change ⟪s • x + s' • y, z⟫ ≤ t
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left hx' hs
      have h2 := mul_le_mul_of_nonneg_left hy' hs'
      have h3 : s * t + s' * t = t := by rw [← add_mul, hss, one_mul]
      linarith
    refine convexHull_min ?_ hc hx
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  have hw0 : 0 < ‖w‖ := by
    obtain ⟨c, hc⟩ := hint
    obtain ⟨R, hR, hcR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hc)
    have hc' : c ∈ centers (polytope a b) R := ⟨interior_subset hc, hcR⟩
    have h1 := hull (c - v) (-R) (fun i hi => by
      rw [inner_sub_right, hi]; linarith [(mem_centers ha hR.le c).1 hc' i]) w hwA
    rw [norm_pos_iff]
    rintro rfl
    rw [inner_zero_left] at h1
    linarith
  -- the minimal point satisfies the variational inequality
  have hmin : ∀ x ∈ A, ‖w‖ ^ 2 ≤ ⟪x, w⟫ := by
    have h1 : ‖(0 : EuclideanSpace ℝ (Fin d)) - w‖ = ⨅ x : A, ‖(0 : EuclideanSpace ℝ (Fin d)) - x‖ := by
      rw [zero_sub, norm_neg, ← hw, Metric.infDist_eq_iInf]
      simp only [dist_eq_norm]
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hwA).1 h1
    intro x hx
    have h3 := h2 x hx
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h3
    rw [real_inner_comm]
    linarith
  -- a uniform gap for the inactive constraints
  have hgap : ∃ δ > 0, ∀ i, ⟪a i, v⟫ ≠ b i → δ ≤ b i - ⟪a i, v⟫ := by
    have : ∀ i, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ⟪a i, v⟫ ≠ b i → δ ≤ b i - ⟪a i, v⟫ := by
      intro i
      by_cases h : ⟪a i, v⟫ = b i
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · have : 0 < b i - ⟪a i, v⟫ := sub_pos.2 (lt_of_le_of_ne (hv.1 i) h)
        filter_upwards [(eventually_lt_nhds this).filter_mono nhdsWithin_le_nhds] with t ht _
          using ht.le
    obtain ⟨δ, h, hδ⟩ := ((Filter.eventually_all.2 this).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  obtain ⟨δ, hδ, hgap⟩ := hgap
  refine ⟨δ / (1 / ‖w‖ + 1), by positivity, fun r hr hrr => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hrr
  rw [hw]
  have hn : ‖(r / ‖w‖ ^ 2) • w‖ = 1 / ‖w‖ * r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hy : v - (r / ‖w‖ ^ 2) • w ∈ centers (polytope a b) r := by
    rw [mem_centers ha hr]
    intro i
    by_cases h : ⟪a i, v⟫ = b i
    · rw [inner_sub_right, h, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left (hmin (a i) (subset_convexHull ℝ _ ⟨i, h, rfl⟩))
        (show 0 ≤ r / ‖w‖ ^ 2 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h1
      linarith
    · have h1 := hgap i h
      have h2 : ⟪a i, -((r / ‖w‖ ^ 2) • w)⟫ ≤ ‖a i‖ * ‖-((r / ‖w‖ ^ 2) • w)‖ :=
        real_inner_le_norm _ _
      rw [ha i, one_mul, norm_neg, hn, inner_neg_right] at h2
      rw [inner_sub_right]
      linarith
  have hne : (centers (polytope a b) r).Nonempty := ⟨_, hy⟩
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · refine (Metric.infDist_le_dist_of_mem hy).trans ?_
    rw [dist_eq_norm, sub_sub_cancel, hn]
  · rw [Metric.le_infDist hne]
    intro y hy
    have h1 := hull (y - v) (-r) (fun i hi => by
      rw [inner_sub_right, hi]; linarith [(mem_centers ha hr y).1 hy i]) w hwA
    have h2 : ⟪w, v - y⟫ ≤ ‖w‖ * ‖v - y‖ := real_inner_le_norm _ _
    rw [← neg_sub y v, inner_neg_right, neg_sub] at h2
    rw [dist_eq_norm, one_div, inv_mul_le_iff₀ hw0]
    linarith

end OMA.P_mo_197878_c2

open OMA.S_mo_197878_c2 OMA.P_mo_197878_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_197878_c2.main := by
  intro d m a b hd ha hbd hint
  have hK : IsCompact (polytope a b) := Metric.isCompact_of_isClosed_isBounded closed_poly hbd
  have hKne : (polytope a b).Nonempty := hint.mono interior_subset
  have hext : (Set.extremePoints ℝ (polytope a b)).Nonempty := hK.extremePoints_nonempty hKne
  have hfle : ∀ (r M : ℝ), 0 ≤ r → (centers (polytope a b) r).Nonempty →
      (∀ v ∈ Set.extremePoints ℝ (polytope a b),
        Metric.infDist v (centers (polytope a b) r) ≤ M) → farthest (polytope a b) r ≤ M := by
    intro r M hr hne h
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_vertex hK ha hr hne h hx
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hne
    constructor
    · rintro _ ⟨v, hv, w, hw, h1, h0, rfl⟩
      refine le_trans ?_ (le_farthest hK r hv.1)
      rw [Metric.le_infDist hne]
      intro y hy
      rw [div_le_iff₀ (norm_pos_iff.2 h0), mul_comm]
      exact weak ha hr hy hw h1
    · intro M hM
      refine hfle r M hr hne fun v hv => ?_
      by_contra hlt
      push Not at hlt
      have hM0 : 0 ≤ M := by
        obtain ⟨i, hi⟩ := active_nonempty hd hv
        have hs : ∑ j, (Pi.single i 1 : Fin m → ℝ) j • a j = a i := by
          simp [Pi.single_apply, ite_smul]
        refine hr.trans (hM ⟨v, hv, Pi.single i 1, fun j => ?_, by simp, ?_, ?_⟩)
        · by_cases h : j = i
          · subst h; simp
          · simp [h]
        · rw [hs, ← norm_pos_iff, ha i]; exact one_pos
        · rw [hs, ha i]; simp [Pi.single_apply, hi]
      obtain ⟨w, hw, h1, h0, hlt'⟩ := strong ha hr hne hM0 hlt
      exact absurd (hM ⟨v, hv, w, hw, h1, h0, rfl⟩) (not_le.2 hlt')
  · have hfin : (Set.extremePoints ℝ (polytope a b)).Finite := finite_ext
    obtain ⟨v₀, hv₀, hmax⟩ := Set.exists_max_image _
      (fun v => 1 / Metric.infDist 0 (convexHull ℝ (a '' {i | inner ℝ (a i) v = b i}))) hfin hext
    refine ⟨_, ⟨⟨v₀, hv₀, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hmax v hv
    choose! ρ hρ hρ' using fun v hv => small (a := a) (b := b) (v := v) hd ha hint hv
    obtain ⟨v₁, hv₁, hmin⟩ := Set.exists_min_image _ ρ hfin hext
    refine ⟨ρ v₁, hρ v₁ hv₁, fun r hr hrr => ?_⟩
    have h0 := hρ' v₀ hv₀ r hr (hrr.trans (hmin v₀ hv₀))
    refine ⟨h0.1, le_antisymm ?_ ?_⟩
    · refine hfle r _ hr h0.1 fun v hv => ?_
      rw [(hρ' v hv r hr (hrr.trans (hmin v hv))).2]
      exact mul_le_mul_of_nonneg_right (hmax v hv) hr
    · rw [← h0.2]
      exact le_farthest hK r hv₀.1
  · intro c R hR hc r hr hrR
    have hcK : c ∈ centers (polytope a b) R := ⟨hc (Metric.mem_closedBall_self hR.le), hc⟩
    have hcR := (mem_centers ha hR.le c).1 hcK
    have hq0 : 0 ≤ r / R := by positivity
    have hq1 : r / R ≤ 1 := (div_le_one hR).2 hrR
    have hq : r / R * R = r := div_mul_cancel₀ _ hR.ne'
    have hy : ∀ x ∈ polytope a b, x + (r / R) • (c - x) ∈ centers (polytope a b) r := by
      intro x hx
      rw [mem_centers ha hr]
      intro i
      rw [inner_add_right, inner_smul_right, inner_sub_right]
      nlinarith [mul_le_mul_of_nonneg_left (hcR i) hq0,
        mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.2 hq1)]
    refine ⟨⟨_, hy c hcK.1⟩, csSup_le (hKne.image _) ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (Metric.infDist_le_dist_of_mem (hy x hx)).trans ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hq0,
      ← dist_eq_norm]
    have h1 := mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbd hcK.1 hx) hq0
    calc r / R * dist c x ≤ r / R * Metric.diam (polytope a b) := h1
      _ = Metric.diam (polytope a b) / R * r := by ring
