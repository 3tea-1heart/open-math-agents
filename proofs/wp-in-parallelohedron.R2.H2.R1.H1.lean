import OMAReductions.R_wp_in_parallelohedron_R2_H2_R1

-- Step wp-in-parallelohedron.R2.H2.R1.H1: hypothesis H1 of reduction wp-in-parallelohedron.R2.H2.R1
-- Credit: @Inous2018

open MeasureTheory Set Filter Topology
open scoped Pointwise

private def halfAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (A B : Set E) : Set E :=
  { z | ∃ x ∈ A, ∃ y ∈ B, z = (2⁻¹ : ℝ) • (x + y) }

private def IsNice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) : Prop :=
  A.Nonempty ∧ IsOpen A ∧ Bornology.IsBounded A ∧ Convex ℝ A

private def slice {n : ℕ} (A : Set (Fin (n + 1) → ℝ)) (s : ℝ) : Set (Fin n → ℝ) :=
  { y | Fin.cons s y ∈ A }

private noncomputable def sliceVol {n : ℕ} (A : Set (Fin (n + 1) → ℝ)) (s : ℝ) : ℝ :=
  (volume (slice A s)).toReal

private def proj0 {n : ℕ} (A : Set (Fin (n + 1) → ℝ)) : Set ℝ :=
  (fun x : Fin (n + 1) → ℝ => x 0) '' A

-- ============================================================================
-- Block A: Lattice packing & difference-body volume squeeze
-- ============================================================================

private lemma parallelohedron_closure_and_nice {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : OMA.S_wp_in_parallelohedron.IsParallelohedron P) :
    IsClosed P ∧ closure (interior P) = P ∧ IsNice (interior P) ∧
      volume (interior P) = volume P := by
  rcases hP with ⟨⟨S, rfl⟩, hU_ne, _, _, _⟩
  have hcomp : IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    S.finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := hcomp.isClosed
  have hbdd : Bornology.IsBounded (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    hcomp.isBounded
  have hconv : Convex ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    convex_convexHull ℝ _
  have hcl : closure (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hU_ne, hclosed.closure_eq]
  have hnice : IsNice (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :=
    ⟨hU_ne, isOpen_interior, hbdd.subset interior_subset, hconv.interior⟩
  have hvol : volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) =
      volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hfront : volume (frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) = 0 :=
      hconv.addHaar_frontier volume
    refine le_antisymm (measure_mono interior_subset) ?_
    calc volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
        = volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∪
            frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :=
              congrArg volume (hclosed.closure_eq.symm.trans (closure_eq_interior_union_frontier _))
      _ ≤ volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) +
            volume (frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :=
              measure_union_le _ _
      _ = volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := by
              rw [hfront, add_zero]
  exact ⟨hclosed, hcl, hnice, hvol⟩

private lemma parallelohedron_halfAvg_volume_le {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : OMA.S_wp_in_parallelohedron.IsParallelohedron P) :
    volume (halfAvg (interior P) ((fun x => -x) '' interior P)) ≤ volume (interior P) := by
  obtain ⟨_, _, hU_nice, hvol_eq⟩ := parallelohedron_closure_and_nice hP
  rcases hP with ⟨_, _, b, hcover, hdisj⟩
  set U : Set (EuclideanSpace ℝ (Fin d)) := interior P
  set W : Set (EuclideanSpace ℝ (Fin d)) := halfAvg U ((fun x => -x) '' U)
  have hU_open : IsOpen U := hU_nice.2.1
  have hU_conv : Convex ℝ U := hU_nice.2.2.2
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    rintro z ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    refine ⟨r / 2, half_pos hr, fun w hw => ?_⟩
    have hx' : x + (2 : ℝ) • (w - (2⁻¹ : ℝ) • (x + -y)) ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hdist : ‖w - (2⁻¹ : ℝ) • (x + -y)‖ < r / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      linarith only [hdist]
    refine ⟨x + (2 : ℝ) • (w - (2⁻¹ : ℝ) • (x + -y)), hx', -y, ⟨y, hy, rfl⟩, ?_⟩
    module
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable L := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  let F := ZSpan.fundamentalDomain b
  have hf : IsAddFundamentalDomain L F volume := ZSpan.isAddFundamentalDomain' b volume
  have hW_le_F : volume W ≤ volume F := by
    refine hf.measure_le_of_pairwise_disjoint hW_open.nullMeasurableSet
      (Pairwise.aedisjoint fun g₁ g₂ hne => ?_)
    dsimp [Function.onFun]
    refine (Disjoint.inf_left _ ?_).inf_right _
    rw [Set.disjoint_left]
    rintro z ⟨w₁, ⟨x₁, hx₁, _, ⟨y₁, hy₁, rfl⟩, rfl⟩, hz₁⟩
      ⟨w₂, ⟨x₂, hx₂, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, hz₂⟩
    have hv1 : (g₁ : EuclideanSpace ℝ (Fin d)) ∈ OMA.S_wp_in_parallelohedron.lattice b := g₁.2
    have hv2 : (g₂ : EuclideanSpace ℝ (Fin d)) ∈ OMA.S_wp_in_parallelohedron.lattice b := g₂.2
    have hne' : (g₁ : EuclideanSpace ℝ (Fin d)) ≠ (g₂ : EuclideanSpace ℝ (Fin d)) :=
      fun h => hne (Subtype.ext h)
    have h1 : (2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • y₂ ∈ U :=
      hU_conv hx₁ hy₂ (by norm_num) (by norm_num) (by norm_num)
    have h2 : (2⁻¹ : ℝ) • x₂ + (2⁻¹ : ℝ) • y₁ ∈ U :=
      hU_conv hx₂ hy₁ (by norm_num) (by norm_num) (by norm_num)
    have heq : (g₁ : EuclideanSpace ℝ (Fin d)) + ((2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • y₂) =
        (g₂ : EuclideanSpace ℝ (Fin d)) + ((2⁻¹ : ℝ) • x₂ + (2⁻¹ : ℝ) • y₁) := by
      have hz : (g₁ : EuclideanSpace ℝ (Fin d)) + (2⁻¹ : ℝ) • (x₁ + -y₁) =
          (g₂ : EuclideanSpace ℝ (Fin d)) + (2⁻¹ : ℝ) • (x₂ + -y₂) :=
        hz₁.trans hz₂.symm
      calc (g₁ : EuclideanSpace ℝ (Fin d)) + ((2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • y₂)
          = (g₁ : EuclideanSpace ℝ (Fin d)) + (2⁻¹ : ℝ) • (x₁ + -y₁) +
              (2⁻¹ : ℝ) • (y₁ + y₂) := by module
        _ = (g₂ : EuclideanSpace ℝ (Fin d)) + (2⁻¹ : ℝ) • (x₂ + -y₂) +
              (2⁻¹ : ℝ) • (y₁ + y₂) := by rw [hz]
        _ = (g₂ : EuclideanSpace ℝ (Fin d)) + ((2⁻¹ : ℝ) • x₂ + (2⁻¹ : ℝ) • y₁) := by module
    exact Set.disjoint_left.mp (hdisj _ hv1 _ hv2 hne')
      ⟨_, h1, rfl⟩ ⟨_, h2, heq.symm⟩
  have hF_le_P : volume F ≤ volume P := by
    have hsub : F ⊆ ⋃ g : L, (g +ᵥ P) ∩ F := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := hcover x
      refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ⟨x - v, hxv, ?_⟩, hx⟩
      change v + (x - v) = x
      abel
    calc volume F ≤ volume (⋃ g : L, (g +ᵥ P) ∩ F) := measure_mono hsub
      _ ≤ ∑' g : L, volume ((g +ᵥ P) ∩ F) := measure_iUnion_le _
      _ = volume P := (hf.measure_eq_tsum P).symm
  exact hW_le_F.trans (hF_le_P.trans hvol_eq.symm.le)

-- ============================================================================
-- Block B: Polynomial-Holder, 1D classification, and telescoping shift lemma
-- ============================================================================

private lemma bernoulli_poly_nonneg {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    0 ≤ t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * t + (m : ℝ) ∧
      (t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * t + (m : ℝ) = 0 → t = 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
      have hsq : t ^ (1 + 1) - ((1 + 1 : ℕ) : ℝ) * t + ((1 : ℕ) : ℝ) = (t - 1) ^ 2 := by
        push_cast
        ring
      refine ⟨by rw [hsq]; positivity, fun h => ?_⟩
      rw [hsq] at h
      have h0 : t - 1 = 0 := sq_eq_zero_iff.mp h
      linarith only [h0]
  | succ m hm ih =>
      have hid :
          t ^ (m + 1 + 1) - ((m + 1 + 1 : ℕ) : ℝ) * t + ((m + 1 : ℕ) : ℝ) =
            t * (t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * t + (m : ℝ)) +
              ((m + 1 : ℕ) : ℝ) * (t - 1) ^ 2 := by
        push_cast
        ring
      have h1 : 0 ≤ t * (t ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * t + (m : ℝ)) :=
        mul_nonneg ht.le ih.1
      have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (t - 1) ^ 2 := by positivity
      refine ⟨by linarith only [hid, h1, h2], fun h0 => ?_⟩
      have hsq0 : ((m + 1 : ℕ) : ℝ) * (t - 1) ^ 2 = 0 := by
        linarith only [hid, h1, h2, h0]
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have htsq : (t - 1) ^ 2 = 0 := (mul_eq_zero.mp hsq0).resolve_left hmpos.ne'
      have ht1 : t - 1 = 0 := sq_eq_zero_iff.mp htsq
      linarith only [ht1]

private lemma poly_holder_decomp {n : ℕ} {x y u v s t₁ t₂ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hs_def : s = (u + v) / (x + y))
    (ht₁_def : t₁ = (u / x) / s) (ht₂_def : t₂ = (v / y) / s) :
    x * s ^ (n + 1) * (t₁ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₁ + (n : ℝ)) +
      y * s ^ (n + 1) * (t₂ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₂ + (n : ℝ)) =
      (u ^ (n + 1) / x ^ n + v ^ (n + 1) / y ^ n) - (u + v) ^ (n + 1) / (x + y) ^ n := by
  have hxy : 0 < x + y := add_pos hx hy
  have hs : 0 < s := by rw [hs_def]; exact div_pos (add_pos hu hv) hxy
  have ht1_pow : x * s ^ (n + 1) * t₁ ^ (n + 1) = u ^ (n + 1) / x ^ n := by
    rw [ht₁_def, div_pow (u / x), div_pow u x, pow_succ x]
    field_simp [hx.ne', hs.ne']
  have ht2_pow : y * s ^ (n + 1) * t₂ ^ (n + 1) = v ^ (n + 1) / y ^ n := by
    rw [ht₂_def, div_pow (v / y), div_pow v y, pow_succ y]
    field_simp [hy.ne', hs.ne']
  have ht1_lin : x * s ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * t₁) =
      ((n + 1 : ℕ) : ℝ) * u * s ^ n := by
    rw [ht₁_def, pow_succ s]
    field_simp [hx.ne', hs.ne']
  have ht2_lin : y * s ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * t₂) =
      ((n + 1 : ℕ) : ℝ) * v * s ^ n := by
    rw [ht₂_def, pow_succ s]
    field_simp [hy.ne', hs.ne']
  have hs_mul : (x + y) * s = u + v := by
    rw [hs_def]
    field_simp [hxy.ne']
  have hxs : (x + y) * s ^ (n + 1) = (u + v) * s ^ n := by
    rw [pow_succ s]
    linear_combination s ^ n * hs_mul
  have hpow : (u + v) ^ (n + 1) / (x + y) ^ n = (u + v) * s ^ n := by
    rw [hs_def, div_pow, pow_succ (u + v)]
    field_simp [hxy.ne']
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  calc
    x * s ^ (n + 1) * (t₁ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₁ + (n : ℝ)) +
        y * s ^ (n + 1) * (t₂ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₂ + (n : ℝ))
      = x * s ^ (n + 1) * t₁ ^ (n + 1) + y * s ^ (n + 1) * t₂ ^ (n + 1) -
          (x * s ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * t₁) +
            y * s ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * t₂)) +
          (n : ℝ) * ((x + y) * s ^ (n + 1)) := by ring
    _ = (u ^ (n + 1) / x ^ n + v ^ (n + 1) / y ^ n) -
          (((n + 1 : ℕ) : ℝ) * u * s ^ n + ((n + 1 : ℕ) : ℝ) * v * s ^ n) +
          (n : ℝ) * ((u + v) * s ^ n) := by
        rw [ht1_pow, ht2_pow, ht1_lin, ht2_lin, hxs]
    _ = (u ^ (n + 1) / x ^ n + v ^ (n + 1) / y ^ n) - (u + v) * s ^ n := by
        rw [hcast]
        ring
    _ = (u ^ (n + 1) / x ^ n + v ^ (n + 1) / y ^ n) - (u + v) ^ (n + 1) / (x + y) ^ n := by
        rw [hpow]

private lemma poly_holder_ineq {n : ℕ} (hn : 1 ≤ n) {x y u v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    ((u + v) / 2) ^ (n + 1) ≤
      ((x + y) / 2) ^ n * ((u ^ (n + 1) / x ^ n + v ^ (n + 1) / y ^ n) / 2) := by
  let s : ℝ := (u + v) / (x + y)
  let t₁ : ℝ := (u / x) / s
  let t₂ : ℝ := (v / y) / s
  have hxy : 0 < x + y := add_pos hx hy
  have hs : 0 < s := div_pos (add_pos hu hv) hxy
  have ht₁ : 0 < t₁ := div_pos (div_pos hu hx) hs
  have ht₂ : 0 < t₂ := div_pos (div_pos hv hy) hs
  have hb₁ : 0 ≤ x * s ^ (n + 1) * (t₁ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₁ + (n : ℝ)) :=
    mul_nonneg (by positivity) (bernoulli_poly_nonneg hn ht₁).1
  have hb₂ : 0 ≤ y * s ^ (n + 1) * (t₂ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₂ + (n : ℝ)) :=
    mul_nonneg (by positivity) (bernoulli_poly_nonneg hn ht₂).1
  have hdecomp := poly_holder_decomp (n := n) hx hy hu hv (s := s) (t₁ := t₁) (t₂ := t₂) rfl rfl rfl
  have hsum : (u + v) ^ (n + 1) / (x + y) ^ n ≤ u ^ (n + 1) / x ^ n + v ^ (n + 1) / y ^ n := by
    linarith only [hb₁, hb₂, hdecomp]
  have hid : ((u + v) / 2) ^ (n + 1) =
      ((x + y) / 2) ^ n * (((u + v) ^ (n + 1) / (x + y) ^ n) / 2) := by
    rw [div_pow, div_pow, pow_succ (2 : ℝ)]
    field_simp [hxy.ne']
  rw [hid]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity)) (by positivity)

private lemma poly_holder_eq {n : ℕ} (hn : 1 ≤ n) {x y u : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (heq : ((x + y) / 2) ^ n * ((u ^ (n + 1) / x ^ n + u ^ (n + 1) / y ^ n) / 2) =
      u ^ (n + 1)) :
    x = y := by
  let s : ℝ := (u + u) / (x + y)
  let t₁ : ℝ := (u / x) / s
  let t₂ : ℝ := (u / y) / s
  have hxy : 0 < x + y := add_pos hx hy
  have hs : 0 < s := div_pos (add_pos hu hu) hxy
  have ht₁ : 0 < t₁ := div_pos (div_pos hu hx) hs
  have ht₂ : 0 < t₂ := div_pos (div_pos hu hy) hs
  have hb₁ : 0 ≤ x * s ^ (n + 1) * (t₁ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₁ + (n : ℝ)) :=
    mul_nonneg (by positivity) (bernoulli_poly_nonneg hn ht₁).1
  have hb₂ : 0 ≤ y * s ^ (n + 1) * (t₂ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₂ + (n : ℝ)) :=
    mul_nonneg (by positivity) (bernoulli_poly_nonneg hn ht₂).1
  have hdecomp := poly_holder_decomp (n := n) hx hy hu hu (s := s) (t₁ := t₁) (t₂ := t₂) rfl rfl rfl
  have hid : ((x + y) / 2) ^ n * (((u + u) ^ (n + 1) / (x + y) ^ n) / 2) = u ^ (n + 1) := by
    have h2 : (u + u) / 2 = u := by ring
    calc
      ((x + y) / 2) ^ n * (((u + u) ^ (n + 1) / (x + y) ^ n) / 2)
        = ((u + u) / 2) ^ (n + 1) := by
          rw [div_pow, div_pow, pow_succ (2 : ℝ)]
          field_simp [hxy.ne']
      _ = u ^ (n + 1) := by rw [h2]
  have hpos : (0 : ℝ) < ((x + y) / 2) ^ n := by positivity
  have hdiv_eq : (u ^ (n + 1) / x ^ n + u ^ (n + 1) / y ^ n) / 2 =
      ((u + u) ^ (n + 1) / (x + y) ^ n) / 2 :=
    mul_left_cancel₀ hpos.ne' (heq.trans hid.symm)
  have hrhs0 : (u ^ (n + 1) / x ^ n + u ^ (n + 1) / y ^ n) -
      (u + u) ^ (n + 1) / (x + y) ^ n = 0 := by
    linarith only [hdiv_eq]
  have hterm1 : x * s ^ (n + 1) * (t₁ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₁ + (n : ℝ)) = 0 := by
    linarith only [hb₁, hb₂, hdecomp, hrhs0]
  have hxs_pos : 0 < x * s ^ (n + 1) := by positivity
  have hpoly0 : t₁ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * t₁ + (n : ℝ) = 0 :=
    (mul_eq_zero.mp hterm1).resolve_left hxs_pos.ne'
  have ht1_eq : t₁ = 1 := (bernoulli_poly_nonneg hn ht₁).2 hpoly0
  have hrat : u / x = (u + u) / (x + y) := by
    have : (u / x) / s = 1 := ht1_eq
    exact (div_eq_one_iff_eq hs.ne').mp this
  field_simp [hx.ne', hxy.ne'] at hrat
  linarith only [hrat]

private lemma open_convex_eq_Ioo {I : Set ℝ} (hI : IsNice I) :
    sInf I < sSup I ∧ I = Set.Ioo (sInf I) (sSup I) ∧
      (volume I).toReal = sSup I - sInf I := by
  rcases hI with ⟨hne, hopen, hbdd, hconv⟩
  have hba : BddAbove I := hbdd.bddAbove
  have hbb : BddBelow I := hbdd.bddBelow
  have hEq : I = Set.Ioo (sInf I) (sSup I) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hmem1 : x - ε / 2 ∈ I := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : x - ε / 2 - x = -(ε / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos (half_pos hε)]
        linarith only [hε]
      have hmem2 : x + ε / 2 ∈ I := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : x + ε / 2 - x = ε / 2 := by ring
        rw [hsub, abs_of_pos (half_pos hε)]
        linarith only [hε]
      have hinf : sInf I ≤ x - ε / 2 := csInf_le hbb hmem1
      have hsup : x + ε / 2 ≤ sSup I := le_csSup hba hmem2
      exact ⟨by linarith only [hinf, hε], by linarith only [hsup, hε]⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx1
      obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hne hx2
      exact hconv.ordConnected.out ha hb ⟨hax.le, hxb.le⟩
  have hlt : sInf I < sSup I := by
    obtain ⟨x, hx⟩ := hne
    rw [hEq] at hx
    exact hx.1.trans hx.2
  have hvol : (volume I).toReal = sSup I - sInf I := by
    calc
      (volume I).toReal = (volume (Set.Ioo (sInf I) (sSup I))).toReal :=
        congrArg (fun S => (volume S).toReal) hEq
      _ = sSup I - sInf I := by rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]
  exact ⟨hlt, hEq, hvol⟩

private lemma bm_1d {A B : Set ℝ} (hA : IsNice A) (hB : IsNice B) :
    (volume (halfAvg A B)).toReal = ((volume A).toReal + (volume B).toReal) / 2 ∧
      (volume A = volume B → ∃ c : ℝ, B = (fun x => c + x) '' A) := by
  obtain ⟨hAlt, hAeq, hAvol⟩ := open_convex_eq_Ioo hA
  obtain ⟨hBlt, hBeq, hBvol⟩ := open_convex_eq_Ioo hB
  set a₁ := sInf A
  set b₁ := sSup A
  set a₂ := sInf B
  set b₂ := sSup B
  have hhalf : halfAvg A B = Set.Ioo ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [hAeq] at hx
      rw [hBeq] at hy
      simp only [smul_eq_mul, mem_Ioo]
      exact ⟨by linarith only [hx.1, hy.1], by linarith only [hx.2, hy.2]⟩
    · rintro ⟨hz1, hz2⟩
      have hd1 : 0 < b₁ - a₁ := sub_pos.mpr hAlt
      have hd2 : 0 < b₂ - a₂ := sub_pos.mpr hBlt
      have hden : 0 < (b₁ - a₁) + (b₂ - a₂) := add_pos hd1 hd2
      let θ : ℝ := (2 * z - (a₁ + a₂)) / ((b₁ - a₁) + (b₂ - a₂))
      have hθ0 : 0 < θ := div_pos (by linarith only [hz1]) hden
      have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith only [hz2])
      refine ⟨a₁ + θ * (b₁ - a₁), ?_, a₂ + θ * (b₂ - a₂), ?_, ?_⟩
      · rw [hAeq]
        exact ⟨by nlinarith only [hθ0, hd1], by nlinarith only [hθ1, hd1]⟩
      · rw [hBeq]
        exact ⟨by nlinarith only [hθ0, hd2], by nlinarith only [hθ1, hd2]⟩
      · simp only [smul_eq_mul]
        dsimp only [θ]
        field_simp [hden.ne']
        ring
  refine ⟨?_, ?_⟩
  · rw [hhalf, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith only [hAlt, hBlt]), hAvol, hBvol]
    ring
  · intro hvol
    have hlen : b₁ - a₁ = b₂ - a₂ := by
      have htr := congrArg ENNReal.toReal hvol
      rw [hAvol, hBvol] at htr
      exact htr
    refine ⟨a₂ - a₁, ?_⟩
    rw [hAeq, hBeq]
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨y - (a₂ - a₁), ⟨by linarith only [hy1], by linarith only [hy2, hlen]⟩, by ring⟩
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨by linarith only [hx1], by linarith only [hx2, hlen]⟩

private lemma const_of_midpoint_slack {α β : ℝ} (hαβ : α < β) {γ M : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Ioo α β)) (hM : ContinuousOn M (Set.Ioo α β))
    (hineq : ∀ s₁ ∈ Set.Ioo α β, ∀ s₂ ∈ Set.Ioo α β,
      (γ s₂ - γ ((s₁ + s₂) / 2)) / 2 ≤ M ((s₁ + s₂) / 2) - (M s₁ + M s₂) / 2) :
    ∀ a ∈ Set.Ioo α β, ∀ b ∈ Set.Ioo α β, γ a = γ b := by
  have _ := hαβ
  have heq_of_lt : ∀ a ∈ Set.Ioo α β, ∀ b ∈ Set.Ioo α β, a < b → γ a = γ b := by
    intro a ha b hb hab
    let h : ℕ → ℝ := fun n => (b - a) / ((n + 2 : ℕ) : ℝ)
    let x : ℕ → ℕ → ℝ := fun n k => a + (k : ℝ) * h n
    have hmem : ∀ n k, k ≤ n + 2 → x n k ∈ Set.Ioo α β := by
      intro n k hk
      have hh : 0 < h n := div_pos (sub_pos.mpr hab) (by positivity)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkle : (k : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hk
      have hlo : a ≤ x n k := by
        dsimp only [x]
        nlinarith only [hk0, hh]
      have hhi : x n k ≤ b := by
        dsimp only [x]
        have htop : ((n + 2 : ℕ) : ℝ) * h n = b - a := by
          dsimp only [h]
          have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        have hmul : (k : ℝ) * h n ≤ ((n + 2 : ℕ) : ℝ) * h n :=
          mul_le_mul_of_nonneg_right hkle hh.le
        linarith only [htop, hmul]
      exact ⟨lt_of_lt_of_le ha.1 hlo, lt_of_le_of_lt hhi hb.2⟩
    have hx0 : ∀ n, x n 0 = a := by
      intro n
      simp only [x, Nat.cast_zero, zero_mul, add_zero]
    have hx1 : ∀ n, x n 1 = a + h n := by
      intro n
      simp only [x, Nat.cast_one, one_mul]
    have hxtop : ∀ n, x n (n + 2) = b := by
      intro n
      dsimp only [x, h]
      have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hxprev : ∀ n, x n (n + 1) = b - h n := by
      intro n
      dsimp only [x, h]
      have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      push_cast
      ring
    have hmid : ∀ n k, (x n k + x n (k + 2)) / 2 = x n (k + 1) := by
      intro n k
      dsimp only [x]
      push_cast
      ring
    have hstep1 : ∀ n, γ b - γ (a + h n) ≤
        (M (a + h n) - M a) - (M b - M (b - h n)) := by
      intro n
      have hsum := Finset.sum_le_sum (s := Finset.range (n + 1))
        (f := fun k => γ (x n (k + 2)) - γ (x n (k + 1)))
        (g := fun k => (M (x n (k + 1)) - M (x n k)) - (M (x n (k + 2)) - M (x n (k + 1))))
        (fun k hk => by
          have hk' : k < n + 1 := Finset.mem_range.mp hk
          have h1 := hineq (x n k) (hmem n k (by omega)) (x n (k + 2)) (hmem n (k + 2) (by omega))
          rw [hmid n k] at h1
          linarith only [h1])
      have hL : ∑ k ∈ Finset.range (n + 1), (γ (x n (k + 2)) - γ (x n (k + 1))) =
          γ b - γ (a + h n) := by
        have ht := Finset.sum_range_sub (fun k => γ (x n (k + 1))) (n + 1)
        simpa only [hxtop n, hx1 n] using ht
      have hR : ∑ k ∈ Finset.range (n + 1),
          ((M (x n (k + 1)) - M (x n k)) - (M (x n (k + 2)) - M (x n (k + 1)))) =
          (M (a + h n) - M a) - (M b - M (b - h n)) := by
        have ht := Finset.sum_range_sub' (fun k => M (x n (k + 1)) - M (x n k)) (n + 1)
        simpa only [hx0 n, hx1 n, hxtop n, hxprev n] using ht
      rw [hL, hR] at hsum
      exact hsum
    have hstep2 : ∀ n, γ a - γ (b - h n) ≤
        (M (a + h n) - M a) - (M b - M (b - h n)) := by
      intro n
      have hsum := Finset.sum_le_sum (s := Finset.range (n + 1))
        (f := fun k => γ (x n k) - γ (x n (k + 1)))
        (g := fun k => (M (x n (k + 1)) - M (x n k)) - (M (x n (k + 2)) - M (x n (k + 1))))
        (fun k hk => by
          have hk' : k < n + 1 := Finset.mem_range.mp hk
          have h1 := hineq (x n (k + 2)) (hmem n (k + 2) (by omega)) (x n k) (hmem n k (by omega))
          rw [add_comm (x n (k + 2)) (x n k), hmid n k] at h1
          linarith only [h1])
      have hL : ∑ k ∈ Finset.range (n + 1), (γ (x n k) - γ (x n (k + 1))) =
          γ a - γ (b - h n) := by
        have ht := Finset.sum_range_sub' (fun k => γ (x n k)) (n + 1)
        simpa only [hx0 n, hxprev n] using ht
      have hR : ∑ k ∈ Finset.range (n + 1),
          ((M (x n (k + 1)) - M (x n k)) - (M (x n (k + 2)) - M (x n (k + 1)))) =
          (M (a + h n) - M a) - (M b - M (b - h n)) := by
        have ht := Finset.sum_range_sub' (fun k => M (x n (k + 1)) - M (x n k)) (n + 1)
        simpa only [hx0 n, hx1 n, hxtop n, hxprev n] using ht
      rw [hL, hR] at hsum
      exact hsum
    have hh_lim : Tendsto h atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 2)
    have ha_lim : Tendsto (fun n => a + h n) atTop (𝓝 a) := by
      simpa only [add_zero] using tendsto_const_nhds.add hh_lim
    have hb_lim : Tendsto (fun n => b - h n) atTop (𝓝 b) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hh_lim
    have hγa : ContinuousAt γ a := hγ.continuousAt (Ioo_mem_nhds ha.1 ha.2)
    have hγb : ContinuousAt γ b := hγ.continuousAt (Ioo_mem_nhds hb.1 hb.2)
    have hMa : ContinuousAt M a := hM.continuousAt (Ioo_mem_nhds ha.1 ha.2)
    have hMb : ContinuousAt M b := hM.continuousAt (Ioo_mem_nhds hb.1 hb.2)
    have hRHS : Tendsto (fun n => (M (a + h n) - M a) - (M b - M (b - h n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => M (a + h n) - M a) atTop (𝓝 0) := by
        simpa only [sub_self, Function.comp_apply] using
          (hMa.tendsto.comp ha_lim).sub (tendsto_const_nhds (x := M a))
      have h2 : Tendsto (fun n => M b - M (b - h n)) atTop (𝓝 0) := by
        simpa only [sub_self, Function.comp_apply] using
          (tendsto_const_nhds (x := M b)).sub (hMb.tendsto.comp hb_lim)
      simpa only [sub_self] using h1.sub h2
    have hLHS1 : Tendsto (fun n => γ b - γ (a + h n)) atTop (𝓝 (γ b - γ a)) :=
      tendsto_const_nhds.sub (hγa.tendsto.comp ha_lim)
    have hLHS2 : Tendsto (fun n => γ a - γ (b - h n)) atTop (𝓝 (γ a - γ b)) :=
      tendsto_const_nhds.sub (hγb.tendsto.comp hb_lim)
    have hle1 : γ b - γ a ≤ 0 :=
      le_of_tendsto_of_tendsto hLHS1 hRHS (Eventually.of_forall hstep1)
    have hle2 : γ a - γ b ≤ 0 :=
      le_of_tendsto_of_tendsto hLHS2 hRHS (Eventually.of_forall hstep2)
    linarith only [hle1, hle2]
  intro a ha b hb
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact heq_of_lt a ha b hb hab
  · rfl
  · exact (heq_of_lt b hb a ha hba).symm

-- ============================================================================
-- Block C1: Slice geometry, Fubini, slice-volume continuity, and CDF inverse
-- ============================================================================

private lemma continuous_finCons_uncurry {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ ?_ i
  · simpa only [Fin.cons_zero] using continuous_fst
  · intro j
    simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply j).comp continuous_snd

private lemma finCons_affine {n : ℕ} {s a b : ℝ} (hab : a + b = 1) (y₁ y₂ : Fin n → ℝ) :
    Fin.cons s (a • y₁ + b • y₂) = a • Fin.cons s y₁ + b • Fin.cons s y₂ := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  · intro j
    simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma slice_subset_closedBall {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} {R : ℝ}
    (hAR : A ⊆ Metric.closedBall 0 R) (s : ℝ) :
    slice A s ⊆ Metric.closedBall (0 : Fin n → ℝ) R := by
  intro y hy
  have hcons : Fin.cons s y ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) R := hAR hy
  rw [Metric.mem_closedBall, dist_zero_right] at hcons ⊢
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hcons
  rw [pi_norm_le_iff_of_nonneg hR]
  intro j
  have hj := norm_le_pi_norm (Fin.cons s y : Fin (n + 1) → ℝ) j.succ
  simpa only [Fin.cons_succ] using le_trans hj hcons

private lemma slice_geometry {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} (hA : IsNice A) :
    IsNice (proj0 A) ∧
      (∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)),
        IsNice (slice A s) ∧ 0 < sliceVol A s) ∧
      (∀ s, s ∉ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)) → slice A s = ∅) := by
  let p0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin (n + 1))
  have hproj_nice : IsNice (proj0 A) := by
    refine ⟨hA.1.image _, isOpenMap_eval (0 : Fin (n + 1)) A hA.2.1,
      p0.lipschitz.isBounded_image hA.2.2.1, hA.2.2.2.linear_image p0.toLinearMap⟩
  obtain ⟨_, hproj_eq, _⟩ := open_convex_eq_Ioo hproj_nice
  obtain ⟨R, hAR⟩ := hA.2.2.1.subset_closedBall 0
  refine ⟨hproj_nice, ?_, ?_⟩
  · intro s hs
    have hs_mem : s ∈ proj0 A := hproj_eq.symm ▸ hs
    obtain ⟨x, hxA, hx0⟩ := hs_mem
    have hne : (slice A s).Nonempty := by
      refine ⟨Fin.tail x, ?_⟩
      show Fin.cons s (Fin.tail x) ∈ A
      rw [← hx0, Fin.cons_self_tail]
      exact hxA
    have hopen : IsOpen (slice A s) :=
      hA.2.1.preimage (continuous_finCons_uncurry.comp (continuous_const.prodMk continuous_id))
    have hbdd : Bornology.IsBounded (slice A s) :=
      Metric.isBounded_closedBall.subset (slice_subset_closedBall hAR s)
    have hconv : Convex ℝ (slice A s) := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      show Fin.cons s (a • y₁ + b • y₂) ∈ A
      rw [finCons_affine hab]
      exact hA.2.2.2 hy₁ hy₂ ha hb hab
    have hpos : 0 < sliceVol A s :=
      ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
    exact ⟨⟨hne, hopen, hbdd, hconv⟩, hpos⟩
  · intro s hs
    ext y
    simp only [slice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hy
    apply hs
    rw [← hproj_eq]
    exact ⟨Fin.cons s y, hy, rfl⟩

private lemma sliceVol_fubini_and_cont {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} (hA : IsNice A) :
    ContinuousOn (sliceVol A) (Set.Ioo (sInf (proj0 A)) (sSup (proj0 A))) ∧
      IntervalIntegrable (sliceVol A) volume (sInf (proj0 A)) (sSup (proj0 A)) ∧
      (volume A).toReal = ∫ s in (sInf (proj0 A))..(sSup (proj0 A)), sliceVol A s ∧
      ∀ s, 0 ≤ sliceVol A s := by
  obtain ⟨hproj_nice, hslice_nice, hslice_empty⟩ := slice_geometry hA
  obtain ⟨hαβ, _, _⟩ := open_convex_eq_Ioo hproj_nice
  obtain ⟨R, hAR⟩ := hA.2.2.1.subset_closedBall 0
  set α := sInf (proj0 A)
  set β := sSup (proj0 A)
  have hslice_open : ∀ s, IsOpen (slice A s) := fun s =>
    hA.2.1.preimage (continuous_finCons_uncurry.comp (continuous_const.prodMk continuous_id))
  have hslice_sub : ∀ s, slice A s ⊆ Metric.closedBall (0 : Fin n → ℝ) R :=
    slice_subset_closedBall hAR
  have hcont : ContinuousOn (sliceVol A) (Set.Ioo α β) := by
    intro s₀ hs₀
    apply ContinuousAt.continuousWithinAt
    let F : ℝ → (Fin n → ℝ) → ℝ := fun s y => (slice A s).indicator 1 y
    let bound : (Fin n → ℝ) → ℝ := (Metric.closedBall (0 : Fin n → ℝ) R).indicator 1
    have hvol_eq : ∀ s, sliceVol A s = ∫ y, F s y := fun s => by
      rw [integral_indicator_one (hslice_open s).measurableSet]
      rfl
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume :=
      Eventually.of_forall fun s => aestronglyMeasurable_const.indicator (hslice_open s).measurableSet
    have h_bound : ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂volume, ‖F s y‖ ≤ bound y := by
      refine Eventually.of_forall fun s => Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ slice A s
      · simp only [F, bound, indicator_of_mem hy, indicator_of_mem (hslice_sub s hy), Pi.one_apply,
          norm_one, le_refl]
      · simp only [F, bound, indicator_of_notMem hy, norm_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) y
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact integrableOn_const (hs := Metric.isBounded_closedBall.measure_lt_top.ne)
    have hfront : volume (frontier (slice A s₀)) = 0 :=
      (hslice_nice s₀ hs₀).1.2.2.2.addHaar_frontier volume
    have hlim : ∀ᵐ y ∂volume, Tendsto (fun s => F s y) (𝓝 s₀) (𝓝 (F s₀ y)) := by
      have hae : ∀ᵐ y ∂volume, y ∉ frontier (slice A s₀) := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using hfront
      filter_upwards [hae] with y hyf
      have hcont_s : Continuous (fun s : ℝ => (Fin.cons s y : Fin (n + 1) → ℝ)) :=
        continuous_finCons_uncurry.comp (continuous_id.prodMk continuous_const)
      by_cases hy : y ∈ slice A s₀
      · have hev : ∀ᶠ s in 𝓝 s₀, y ∈ slice A s :=
          hcont_s.continuousAt.preimage_mem_nhds (hA.2.1.mem_nhds hy)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with s hs
        simp only [F, indicator_of_mem hs, indicator_of_mem hy]
      · have hnotcl : y ∉ closure (slice A s₀) := by
          intro hcl
          apply hyf
          exact ⟨hcl, by rwa [(hslice_open s₀).interior_eq]⟩
        have hcons_notcl : Fin.cons s₀ y ∉ closure A := by
          intro hclA
          obtain ⟨y₀, hy₀⟩ := (hslice_nice s₀ hs₀).1.1
          have hy₀_int : Fin.cons s₀ y₀ ∈ interior A := by
            rwa [hA.2.1.interior_eq]
          let seq : ℕ → (Fin n → ℝ) := fun k =>
            ((k : ℝ) + 2)⁻¹ • y₀ + (1 - ((k : ℝ) + 2)⁻¹) • y
          have hseq_mem : ∀ k, seq k ∈ slice A s₀ := by
            intro k
            have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
            have hk_lt : ((k : ℝ) + 2)⁻¹ < 1 := by
              rw [inv_lt_one_iff₀]
              right
              linarith only [Nat.cast_nonneg (α := ℝ) k]
            have h1_nonneg : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := sub_nonneg.mpr hk_lt.le
            have hsum : ((k : ℝ) + 2)⁻¹ + (1 - ((k : ℝ) + 2)⁻¹) = 1 := add_sub_cancel _ _
            show Fin.cons s₀ (seq k) ∈ A
            rw [finCons_affine hsum]
            have hmem := hA.2.2.2.combo_interior_closure_mem_interior hy₀_int hclA
              hk_pos h1_nonneg hsum
            rwa [hA.2.1.interior_eq] at hmem
          have hinv_tendsto : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hseq_tendsto : Tendsto seq atTop (𝓝 y) := by
            have h1 := (hinv_tendsto.smul_const y₀).add
              (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto).smul_const y)
            simpa only [zero_smul, sub_zero, one_smul, zero_add] using h1
          exact hnotcl (mem_closure_of_tendsto hseq_tendsto (Eventually.of_forall hseq_mem))
        have hev : ∀ᶠ s in 𝓝 s₀, y ∉ slice A s := by
          have hopen_compl : IsOpen (closure A)ᶜ := isClosed_closure.isOpen_compl
          have h1 : ∀ᶠ s in 𝓝 s₀, Fin.cons s y ∈ (closure A)ᶜ :=
            hcont_s.continuousAt.preimage_mem_nhds (hopen_compl.mem_nhds hcons_notcl)
          filter_upwards [h1] with s hs hmem
          exact hs (subset_closure hmem)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with s hs
        simp only [F, indicator_of_notMem hs, indicator_of_notMem hy]
    change Tendsto (fun s => sliceVol A s) (𝓝 s₀) (𝓝 (sliceVol A s₀))
    simp_rw [hvol_eq]
    exact tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int hlim
  have hbound_le : ∀ s, ‖sliceVol A s‖ ≤ (volume (Metric.closedBall (0 : Fin n → ℝ) R)).toReal := by
    intro s
    dsimp only [sliceVol]
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono Metric.isBounded_closedBall.measure_lt_top.ne
      (measure_mono (hslice_sub s))
  have hint_Ioo : IntegrableOn (sliceVol A) (Set.Ioo α β) volume := by
    have hmeas : AEStronglyMeasurable (sliceVol A) (volume.restrict (Set.Ioo α β)) :=
      hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
    refine (integrableOn_const (C := (volume (Metric.closedBall (0 : Fin n → ℝ) R)).toReal)
      (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
    exact Eventually.of_forall hbound_le
  have hint_ivl : IntervalIntegrable (sliceVol A) volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le]
    exact hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hfubini : (volume A).toReal = ∫ s in α..β, sliceVol A s := by
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hvolA : volume A = ∫⁻ s, volume (slice A s) := by
      have hpre : volume (e.symm ⁻¹' A) = volume A :=
        he.symm.measure_preimage_emb e.symm.measurableEmbedding A
      rw [← hpre, Measure.volume_eq_prod,
        Measure.prod_apply (e.symm.measurable hA.2.1.measurableSet)]
      congr 1
      ext s
      congr 1
      ext y
      simp only [mem_preimage, slice, mem_ofPred_eq, e]
      change Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 s y ∈ A ↔ Fin.cons s y ∈ A
      rw [Fin.insertNth_zero']
    have hlint_eq : ∫⁻ s, volume (slice A s) = ∫⁻ s in Set.Ioo α β, ENNReal.ofReal (sliceVol A s) := by
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      congr 1
      ext s
      by_cases hs : s ∈ Set.Ioo α β
      · rw [indicator_of_mem hs]
        have hfin : volume (slice A s) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (hslice_sub s))
            Metric.isBounded_closedBall.measure_lt_top)
        exact (ENNReal.ofReal_toReal hfin).symm
      · rw [indicator_of_notMem hs, hslice_empty s hs, measure_empty]
    have hofReal : ENNReal.ofReal (∫ s in Set.Ioo α β, sliceVol A s) = volume A := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_Ioo
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg), ← hlint_eq, ← hvolA]
    have hnonneg : 0 ≤ ∫ s in Set.Ioo α β, sliceVol A s :=
      setIntegral_nonneg isOpen_Ioo.measurableSet fun _ _ => ENNReal.toReal_nonneg
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo, ← hofReal,
      ENNReal.toReal_ofReal hnonneg]
  exact ⟨hcont, hint_ivl, hfubini, fun _ => ENNReal.toReal_nonneg⟩

private lemma exists_cdf_inv {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} (hA : IsNice A) :
    ∃ σ : ℝ → ℝ,
      ContinuousOn σ (Set.Icc 0 1) ∧
      σ 0 = sInf (proj0 A) ∧
      σ 1 = sSup (proj0 A) ∧
      StrictMonoOn σ (Set.Icc 0 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, σ u ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A))) ∧
      (∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)), ∃ u ∈ Set.Ioo (0 : ℝ) 1, σ u = s) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasStrictDerivAt σ ((volume A).toReal / sliceVol A (σ u)) u) := by
  obtain ⟨hproj_nice, hslice_nice, _⟩ := slice_geometry hA
  obtain ⟨hαβ, _, _⟩ := open_convex_eq_Ioo hproj_nice
  obtain ⟨hcont_sv, hint_sv, hfubini, _⟩ := sliceVol_fubini_and_cont hA
  set α := sInf (proj0 A)
  set β := sSup (proj0 A)
  set V := (volume A).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (hA.2.1.measure_pos volume hA.1).ne' hA.2.2.1.measure_lt_top.ne
  let F : ℝ → ℝ := fun s => (∫ r in α..s, sliceVol A r) / V
  have hF_α : F α = 0 := by
    simp only [F, intervalIntegral.integral_same, zero_div]
  have hF_β : F β = 1 := by
    simp only [F, ← hfubini, div_self hV_pos.ne']
  have hF_cont : ContinuousOn F (Set.Icc α β) := by
    have hprim : ContinuousOn (fun s => ∫ r in α..s, sliceVol A r) (Set.uIcc α β) :=
      intervalIntegral.continuousOn_primitive_interval' hint_sv left_mem_uIcc
    rw [Set.uIcc_of_le hαβ.le] at hprim
    exact hprim.div_const V
  have hF_mono : StrictMonoOn F (Set.Icc α β) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hInt1 : IntervalIntegrable (sliceVol A) volume α s₁ :=
      hint_sv.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (Set.mem_uIcc_of_le hs₁.1 hs₁.2))
    have hInt12 : IntervalIntegrable (sliceVol A) volume s₁ s₂ :=
      hint_sv.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hs₁.1 hs₁.2)
        (Set.mem_uIcc_of_le hs₂.1 hs₂.2))
    have hsplit : (∫ r in α..s₁, sliceVol A r) + (∫ r in s₁..s₂, sliceVol A r) =
        ∫ r in α..s₂, sliceVol A r :=
      intervalIntegral.integral_add_adjacent_intervals hInt1 hInt12
    have hpos_seg : 0 < ∫ r in s₁..s₂, sliceVol A r :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hInt12
        (fun r hr => (hslice_nice r ⟨lt_of_le_of_lt hs₁.1 hr.1, lt_of_lt_of_le hr.2 hs₂.2⟩).2) hlt
    show (∫ r in α..s₁, sliceVol A r) / V < (∫ r in α..s₂, sliceVol A r) / V
    refine div_lt_div_of_pos_right ?_ hV_pos
    linarith only [hsplit, hpos_seg]
  have hF_mem : ∀ s ∈ Set.Icc α β, F s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    have hmon := hF_mono.monotoneOn
    exact ⟨hF_α ▸ hmon ⟨le_refl α, hαβ.le⟩ hs hs.1,
      hF_β ▸ hmon hs ⟨hαβ.le, le_refl β⟩ hs.2⟩
  let fSub : Set.Icc α β → Set.Icc (0 : ℝ) 1 := fun x => ⟨F x.1, hF_mem x.1 x.2⟩
  have hfSub_bij : Function.Bijective fSub := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hF_mono.injOn x.2 y.2 (congrArg Subtype.val hxy))
    · intro u
      have hmem : u.1 ∈ F '' Set.Icc α β := by
        have hsub := intermediate_value_Icc hαβ.le hF_cont
        rw [hF_α, hF_β] at hsub
        exact hsub u.2
      obtain ⟨s, hs, hFs⟩ := hmem
      exact ⟨⟨s, hs⟩, Subtype.ext hFs⟩
  have hfSub_cont : Continuous fSub :=
    (continuousOn_iff_continuous_domRestrict.mp hF_cont).subtype_mk _
  let hHomeo : Set.Icc α β ≃ₜ Set.Icc (0 : ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fSub hfSub_bij) hfSub_cont
  let σ : ℝ → ℝ := fun u => (hHomeo.symm (Set.projIcc (0 : ℝ) 1 zero_le_one u)).1
  have hσ_cont : Continuous σ :=
    continuous_subtype_val.comp (hHomeo.symm.continuous.comp continuous_projIcc)
  have hσ_mem : ∀ u, σ u ∈ Set.Icc α β := fun u =>
    (hHomeo.symm (Set.projIcc (0 : ℝ) 1 zero_le_one u)).2
  have hFσ : ∀ u ∈ Set.Icc (0 : ℝ) 1, F (σ u) = u := by
    intro u hu
    have h1 : hHomeo (hHomeo.symm ⟨u, hu⟩) = ⟨u, hu⟩ := hHomeo.apply_symm_apply ⟨u, hu⟩
    have h2 : fSub (hHomeo.symm ⟨u, hu⟩) = ⟨u, hu⟩ := h1
    have h3 : (fSub (hHomeo.symm ⟨u, hu⟩)).1 = u := congrArg Subtype.val h2
    simpa only [σ, Set.projIcc_of_mem zero_le_one hu, fSub] using h3
  have hσF : ∀ s ∈ Set.Icc α β, σ (F s) = s := by
    intro s hs
    have hFs : F s ∈ Set.Icc (0 : ℝ) 1 := hF_mem s hs
    have h1 : hHomeo.symm (hHomeo ⟨s, hs⟩) = ⟨s, hs⟩ := hHomeo.symm_apply_apply ⟨s, hs⟩
    have h2 : (hHomeo.symm (fSub ⟨s, hs⟩)).1 = s := congrArg Subtype.val h1
    simpa only [σ, Set.projIcc_of_mem zero_le_one hFs, fSub] using h2
  have hσ0 : σ 0 = α := by
    rw [← hF_α]
    exact hσF α ⟨le_refl α, hαβ.le⟩
  have hσ1 : σ 1 = β := by
    rw [← hF_β]
    exact hσF β ⟨hαβ.le, le_refl β⟩
  have hσ_mono : StrictMonoOn σ (Set.Icc (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    refine lt_of_not_ge fun hle => ?_
    have hF_le : F (σ u₂) ≤ F (σ u₁) :=
      hF_mono.monotoneOn (hσ_mem u₂) (hσ_mem u₁) hle
    rw [hFσ u₂ hu₂, hFσ u₁ hu₁] at hF_le
    linarith only [hlt, hF_le]
  have hσ_Ioo : ∀ u ∈ Set.Ioo (0 : ℝ) 1, σ u ∈ Set.Ioo α β := by
    intro u hu
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    exact ⟨hσ0 ▸ hσ_mono ⟨le_refl 0, zero_le_one⟩ hu_cc hu.1,
      hσ1 ▸ hσ_mono hu_cc ⟨zero_le_one, le_refl 1⟩ hu.2⟩
  have hσ_surj : ∀ s ∈ Set.Ioo α β, ∃ u ∈ Set.Ioo (0 : ℝ) 1, σ u = s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc α β := ⟨hs.1.le, hs.2.le⟩
    refine ⟨F s, ⟨?_, ?_⟩, hσF s hs_cc⟩
    · rw [← hF_α]
      exact hF_mono ⟨le_refl α, hαβ.le⟩ hs_cc hs.1
    · rw [← hF_β]
      exact hF_mono hs_cc ⟨hαβ.le, le_refl β⟩ hs.2
  have hσ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasStrictDerivAt σ (V / sliceVol A (σ u)) u := by
    intro u hu
    have hsu : σ u ∈ Set.Ioo α β := hσ_Ioo u hu
    have hInt_su : IntervalIntegrable (sliceVol A) volume α (σ u) :=
      hint_sv.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (Set.mem_uIcc_of_le hsu.1.le hsu.2.le))
    have hmeas_su : StronglyMeasurableAtFilter (sliceVol A) (𝓝 (σ u)) volume :=
      hcont_sv.stronglyMeasurableAtFilter isOpen_Ioo (σ u) hsu
    have hcont_su : ContinuousAt (sliceVol A) (σ u) :=
      hcont_sv.continuousAt (isOpen_Ioo.mem_nhds hsu)
    have hF_deriv : HasStrictDerivAt F (sliceVol A (σ u) / V) (σ u) :=
      (intervalIntegral.integral_hasStrictDerivAt_right hInt_su hmeas_su hcont_su).div_const V
    have hsv_pos : 0 < sliceVol A (σ u) := (hslice_nice (σ u) hsu).2
    have hderiv_ne : sliceVol A (σ u) / V ≠ 0 := (div_pos hsv_pos hV_pos).ne'
    have hinv_ev : ∀ᶠ v in 𝓝 u, F (σ v) = v := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact hFσ v ⟨hv.1.le, hv.2.le⟩
    have hres := hF_deriv.of_local_left_inverse hσ_cont.continuousAt hderiv_ne hinv_ev
    rwa [inv_div] at hres
  exact ⟨σ, hσ_cont.continuousOn, hσ0, hσ1, hσ_mono, hσ_Ioo, hσ_surj, hσ_deriv⟩

-- ============================================================================
-- Block C2: Inductive Brunn-Minkowski inequality & equal-volume translation
-- ============================================================================

private lemma open_convex_eq_of_subset_volume_eq {n : ℕ}
    {U₁ U₂ : Set (Fin n → ℝ)} (h₁ : IsNice U₁) (h₂ : IsNice U₂)
    (hsub : U₁ ⊆ U₂) (hvol : volume U₁ = volume U₂) :
    U₁ = U₂ := by
  have hsub_cl : U₂ ⊆ closure U₁ := by
    intro x hx
    by_contra hxcl
    have hV_open : IsOpen (U₂ ∩ (closure U₁)ᶜ) := h₂.2.1.inter isClosed_closure.isOpen_compl
    have hV_pos : 0 < volume (U₂ ∩ (closure U₁)ᶜ) := hV_open.measure_pos volume ⟨x, hx, hxcl⟩
    have hV_sub : U₂ ∩ (closure U₁)ᶜ ⊆ U₂ \ U₁ := fun y hy =>
      ⟨hy.1, fun hy1 => hy.2 (subset_closure hy1)⟩
    have hdiff_zero : volume (U₂ \ U₁) = 0 := by
      rw [measure_sdiff hsub h₁.2.1.nullMeasurableSet h₁.2.2.1.measure_lt_top.ne, hvol, tsub_self]
    have hle : volume (U₂ ∩ (closure U₁)ᶜ) ≤ 0 := hdiff_zero ▸ measure_mono hV_sub
    exact hV_pos.not_ge hle
  have hsub_int : U₂ ⊆ interior (closure U₁) := interior_maximal hsub_cl h₂.2.1
  have hint_eq : interior (closure U₁) = U₁ := by
    rw [h₁.2.2.2.interior_closure_eq_interior_of_nonempty_interior
      (by rw [h₁.2.1.interior_eq]; exact h₁.1), h₁.2.1.interior_eq]
  exact Set.Subset.antisymm hsub (hint_eq ▸ hsub_int)

private lemma bm_fin_one :
    (∀ A B : Set (Fin 1 → ℝ), IsNice A → IsNice B →
      ((volume A).toReal ^ (1 / ((1 : ℕ) : ℝ)) + (volume B).toReal ^ (1 / ((1 : ℕ) : ℝ))) / 2 ≤
        (volume (halfAvg A B)).toReal ^ (1 / ((1 : ℕ) : ℝ))) ∧
    (∀ A B : Set (Fin 1 → ℝ), IsNice A → IsNice B →
      volume A = volume B → volume (halfAvg A B) ≤ volume A →
      ∃ c : Fin 1 → ℝ, B = (fun x => c + x) '' A) := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let em : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hvol_img : ∀ S : Set (Fin 1 → ℝ), volume (e '' S) = volume S := by
    intro S
    have hpre : e '' S = em.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : em.symm (e y) = y := by
          ext i
          fin_cases i
          rfl
        simpa [hy'] using hy
      · intro hx
        exact ⟨em.symm x, hx, rfl⟩
    rw [hpre]
    convert ((volume_preserving_funUnique (Fin 1) ℝ).symm em).measure_preimage_emb
      em.symm.measurableEmbedding S
  have hnice_img : ∀ S : Set (Fin 1 → ℝ), IsNice S → IsNice (e '' S) := by
    intro S hS
    have hpre : e '' S = e.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [e.symm_apply_apply] using hy
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    refine ⟨hS.1.image e, ?_, e.lipschitz.isBounded_image hS.2.2.1,
      hS.2.2.2.linear_image e.toLinearMap⟩
    rw [hpre]
    exact hS.2.1.preimage e.symm.continuous
  have hhalf_img : ∀ A B : Set (Fin 1 → ℝ), halfAvg (e '' A) (e '' B) = e '' halfAvg A B := by
    intro A B
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(2⁻¹ : ℝ) • (x + y), ⟨x, hx, y, hy, rfl⟩, by simp [map_smul, map_add]; ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, by simp [map_smul, map_add]; ring⟩
  constructor
  · intro A B hA hB
    have h1 := (bm_1d (hnice_img A hA) (hnice_img B hB)).1
    rw [hhalf_img, hvol_img, hvol_img, hvol_img] at h1
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    exact h1.ge
  · intro A B hA hB hvol _
    have hvol' : volume (e '' A) = volume (e '' B) := by rw [hvol_img, hvol_img, hvol]
    obtain ⟨c, hc⟩ := (bm_1d (hnice_img A hA) (hnice_img B hB)).2 hvol'
    refine ⟨fun _ => c, ?_⟩
    ext x
    constructor
    · intro hx
      have hmem : e x ∈ (fun t => c + t) '' (e '' A) := hc ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨_, ⟨y, hy, rfl⟩, hcy⟩
      refine ⟨y, hy, ?_⟩
      ext i
      fin_cases i
      exact hcy
    · rintro ⟨y, hy, rfl⟩
      have hmem : e ((fun _ => c) + y) ∈ e '' B := by
        rw [hc]
        exact ⟨e y, ⟨y, hy, rfl⟩, rfl⟩
      rcases hmem with ⟨z, hz, hze⟩
      have hzeq : (fun _ => c) + y = z := e.injective hze.symm
      dsimp only
      rwa [hzeq]

private lemma isNice_halfAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : IsNice A) (hB : IsNice B) : IsNice (halfAvg A B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hA.1 with ⟨x, hx⟩
    rcases hB.1 with ⟨y, hy⟩
    exact ⟨_, x, hx, y, hy, rfl⟩
  · rw [Metric.isOpen_iff]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hA.2.1 x hx
    refine ⟨r / 2, by positivity, ?_⟩
    intro z hz
    let x' : E := (2 : ℝ) • z - y
    have hx'_mem : x' ∈ A := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : x' - x = (2 : ℝ) • (z - (2⁻¹ : ℝ) • (x + y)) := by
        dsimp [x']
        module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      have hz' : ‖z - (2⁻¹ : ℝ) • (x + y)‖ < r / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith only [hz']
    refine ⟨x', hx'_mem, y, hy, ?_⟩
    dsimp [x']
    module
  · obtain ⟨CA, hCA⟩ := isBounded_iff_forall_norm_le.mp hA.2.2.1
    obtain ⟨CB, hCB⟩ := isBounded_iff_forall_norm_le.mp hB.2.2.1
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(2⁻¹ : ℝ) * (CA + CB), ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have h1 : ‖x + y‖ ≤ CA + CB := (norm_add_le x y).trans (add_le_add (hCA x hx) (hCB y hy))
    linarith only [h1]
  · rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hA.2.2.2 hx₁ hx₂ ha hb hab,
      a • y₁ + b • y₂, hB.2.2.2 hy₁ hy₂ ha hb hab, ?_⟩
    module

private lemma proj0_halfAvg {n : ℕ} (A B : Set (Fin (n + 1) → ℝ)) :
    proj0 (halfAvg A B) = halfAvg (proj0 A) (proj0 B) := by
  ext s
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x 0, ⟨x, hx, rfl⟩, y 0, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨(2⁻¹ : ℝ) • (x + y), ⟨x, hx, y, hy, rfl⟩, by simp⟩

private lemma halfAvg_slice_subset {n : ℕ} (A B : Set (Fin (n + 1) → ℝ)) (s t : ℝ) :
    halfAvg (slice A s) (slice B t) ⊆ slice (halfAvg A B) ((s + t) / 2) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine ⟨Fin.cons s x, hx, Fin.cons t y, hy, ?_⟩
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [div_eq_inv_mul]
  · intro j
    simp
    ring

private lemma halfAvg_Ioo {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    halfAvg (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) = Set.Ioo ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [smul_eq_mul, Set.mem_Ioo] at hx hy ⊢
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  · intro hz
    have hden : 0 < (b₁ - a₁) + (b₂ - a₂) := by linarith only [h₁, h₂]
    let t : ℝ := (2 * z - (a₁ + a₂)) / ((b₁ - a₁) + (b₂ - a₂))
    have ht0 : 0 < t := div_pos (by linarith only [hz.1]) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith only [hz.2])
    refine ⟨a₁ + t * (b₁ - a₁), ?_, a₂ + t * (b₂ - a₂), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · nlinarith only [ht0, h₁]
      · nlinarith only [ht1, h₁]
    · refine ⟨?_, ?_⟩
      · nlinarith only [ht0, h₂]
      · nlinarith only [ht1, h₂]
    · have hsum : t * ((b₁ - a₁) + (b₂ - a₂)) = 2 * z - (a₁ + a₂) :=
        div_mul_cancel₀ _ hden.ne'
      simp only [smul_eq_mul]
      linarith only [hsum]

private lemma volume_toReal_pos_of_isNice {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsNice A) :
    0 < (volume A).toReal :=
  ENNReal.toReal_pos (hA.2.1.measure_pos volume hA.1).ne' hA.2.2.1.measure_lt_top.ne

private lemma isNice_translate {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsNice U) (v : Fin n → ℝ) :
    IsNice ((fun y => v + y) '' U) := by
  refine ⟨hU.1.image _, ?_, ?_, ?_⟩
  · have hpre : (fun y => v + y) '' U = (fun y => -v + y) ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨-v + y, hy, by simp⟩
    rw [hpre]
    exact hU.2.1.preimage (continuous_const.add continuous_id)
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hU.2.2.1
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖v‖ + C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (norm_add_le v y).trans (by linarith only [hC y hy])
  · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hU.2.2.2 hy₁ hy₂ ha hb hab, ?_⟩
    have h1 : (a + b) • v = v := by rw [hab, one_smul]
    dsimp only
    calc v + (a • y₁ + b • y₂)
        = (a + b) • v + (a • y₁ + b • y₂) := by rw [h1]
      _ = a • (v + y₁) + b • (v + y₂) := by module

private lemma volume_translate {n : ℕ} (U : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    volume ((fun y => v + y) '' U) = volume U := by
  have hpre : (fun y => v + y) '' U = (fun y => -v + y) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨-v + y, hy, by simp⟩
  rw [hpre, measure_preimage_add]

private lemma halfAvg_self_translate {n : ℕ} {U : Set (Fin n → ℝ)} (hU : Convex ℝ U)
    (v : Fin n → ℝ) :
    halfAvg U ((fun y => v + y) '' U) = (fun y => (2⁻¹ : ℝ) • v + y) '' U := by
  ext z
  constructor
  · rintro ⟨y₁, hy₁, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
    refine ⟨(2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂,
      hU hy₁ hy₂ (by positivity) (by positivity) (by norm_num), ?_⟩
    module
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, v + y, ⟨y, hy, rfl⟩, ?_⟩
    module

private noncomputable def coordSup {n : ℕ} (A : Set (Fin (n + 1) → ℝ)) (i : Fin n) (s : ℝ) : ℝ :=
  sSup ((fun y : Fin n → ℝ => y i) '' slice A s)

private lemma coord_image_bddAbove {n : ℕ} {U : Set (Fin n → ℝ)} (hU : Bornology.IsBounded U)
    (i : Fin n) : BddAbove ((fun y : Fin n → ℝ => y i) '' U) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hU
  refine ⟨C, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (le_abs_self (y i)).trans ((norm_le_pi_norm y i).trans (hC y hy))

private lemma coordSup_translate {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsNice U)
    (v : Fin n → ℝ) (i : Fin n) :
    sSup ((fun y : Fin n → ℝ => y i) '' ((fun y => v + y) '' U)) =
      v i + sSup ((fun y : Fin n → ℝ => y i) '' U) := by
  have hneU : ((fun y : Fin n → ℝ => y i) '' U).Nonempty := hU.1.image _
  have hbddU : BddAbove ((fun y : Fin n → ℝ => y i) '' U) := coord_image_bddAbove hU.2.2.1 i
  have hneV : ((fun y : Fin n → ℝ => y i) '' ((fun y => v + y) '' U)).Nonempty :=
    (hU.1.image _).image _
  have hbddV : BddAbove ((fun y : Fin n → ℝ => y i) '' ((fun y => v + y) '' U)) :=
    coord_image_bddAbove (isNice_translate hU v).2.2.1 i
  apply le_antisymm
  · refine csSup_le hneV ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy_le : y i ≤ sSup ((fun y : Fin n → ℝ => y i) '' U) := le_csSup hbddU ⟨y, hy, rfl⟩
    simp only [Pi.add_apply]
    linarith only [hy_le]
  · have hle : sSup ((fun y : Fin n → ℝ => y i) '' U) ≤
        sSup ((fun y : Fin n → ℝ => y i) '' ((fun y => v + y) '' U)) - v i := by
      refine csSup_le hneU ?_
      rintro _ ⟨y, hy, rfl⟩
      have hvy : v i + y i ≤ sSup ((fun y : Fin n → ℝ => y i) '' ((fun y => v + y) '' U)) :=
        le_csSup hbddV ⟨v + y, ⟨y, hy, rfl⟩, rfl⟩
      linarith only [hvy]
    linarith only [hle]

private lemma coordSup_concaveOn {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} (hA : IsNice A) (i : Fin n) :
    ConcaveOn ℝ (Set.Ioo (sInf (proj0 A)) (sSup (proj0 A))) (coordSup A i) := by
  have hgeom := slice_geometry hA
  refine ⟨convex_Ioo _ _, ?_⟩
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith only [hab]
    rw [hb1]
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith only [hab]
    rw [ha1]
    simp
  have hsm : a * s₁ + b * s₂ ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)) :=
    convex_Ioo _ _ hs₁ hs₂ ha hb hab
  have hnice1 := (hgeom.2.1 s₁ hs₁).1
  have hnice2 := (hgeom.2.1 s₂ hs₂).1
  have hnicem := (hgeom.2.1 (a * s₁ + b * s₂) hsm).1
  have hbddm := coord_image_bddAbove hnicem.2.2.1 i
  have hstep1 : ∀ y₁ ∈ slice A s₁,
      a * y₁ i + b * coordSup A i s₂ ≤ coordSup A i (a * s₁ + b * s₂) := by
    intro y₁ hy₁
    have hle2 : coordSup A i s₂ ≤ (coordSup A i (a * s₁ + b * s₂) - a * y₁ i) / b := by
      refine csSup_le (hnice2.1.image _) ?_
      rintro _ ⟨y₂, hy₂, rfl⟩
      have hcomb : a • y₁ + b • y₂ ∈ slice A (a * s₁ + b * s₂) := by
        have hcons : Fin.cons (a * s₁ + b * s₂) (a • y₁ + b • y₂) =
            a • Fin.cons s₁ y₁ + b • Fin.cons s₂ y₂ := by
          ext k
          refine Fin.cases ?_ ?_ k <;> simp
        change Fin.cons (a * s₁ + b * s₂) (a • y₁ + b • y₂) ∈ A
        rw [hcons]
        exact hA.2.2.2 hy₁ hy₂ ha hb hab
      have hle_m : a * y₁ i + b * y₂ i ≤ coordSup A i (a * s₁ + b * s₂) := by
        have hcs : (a • y₁ + b • y₂) i ≤ coordSup A i (a * s₁ + b * s₂) :=
          le_csSup hbddm ⟨a • y₁ + b • y₂, hcomb, rfl⟩
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcs
      exact (le_div_iff₀ hb_pos).mpr (by linarith only [hle_m])
    have := (le_div_iff₀ hb_pos).mp hle2
    linarith only [this]
  have hle1 : coordSup A i s₁ ≤
      (coordSup A i (a * s₁ + b * s₂) - b * coordSup A i s₂) / a := by
    refine csSup_le (hnice1.1.image _) ?_
    rintro _ ⟨y₁, hy₁, rfl⟩
    exact (le_div_iff₀ ha_pos).mpr (by linarith only [hstep1 y₁ hy₁])
  have := (le_div_iff₀ ha_pos).mp hle1
  linarith only [this]

private lemma bm_fin_step_cdf_bounds {n : ℕ} (hn : 1 ≤ n)
    (ihIneq : ∀ A B : Set (Fin n → ℝ), IsNice A → IsNice B →
      ((volume A).toReal ^ (1 / (n : ℝ)) + (volume B).toReal ^ (1 / (n : ℝ))) / 2 ≤
        (volume (halfAvg A B)).toReal ^ (1 / (n : ℝ)))
    {A B : Set (Fin (n + 1) → ℝ)} (hA : IsNice A) (hB : IsNice B)
    {σ τ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Set.Icc 0 1))
    (hσ_mono : StrictMonoOn σ (Set.Icc 0 1))
    (hσ_mem : ∀ u ∈ Set.Ioo (0 : ℝ) 1, σ u ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)))
    (hσ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasStrictDerivAt σ ((volume A).toReal / sliceVol A (σ u)) u)
    (hτ_cont : ContinuousOn τ (Set.Icc 0 1))
    (hτ_mono : StrictMonoOn τ (Set.Icc 0 1))
    (hτ_mem : ∀ u ∈ Set.Ioo (0 : ℝ) 1, τ u ∈ Set.Ioo (sInf (proj0 B)) (sSup (proj0 B)))
    (hτ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasStrictDerivAt τ ((volume B).toReal / sliceVol B (τ u)) u) :
    let W := halfAvg A B
    let z := fun u => (σ u + τ u) / 2
    let z' := fun u => ((volume A).toReal / sliceVol A (σ u) +
      (volume B).toReal / sliceVol B (τ u)) / 2
    let I := fun u => sliceVol W (z u) * z' u
    ContinuousOn I (Set.Ioo 0 1) ∧
    (sInf (proj0 W) = (sInf (proj0 A) + sInf (proj0 B)) / 2) ∧
    (sSup (proj0 W) = (sSup (proj0 A) + sSup (proj0 B)) / 2) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (((volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))) / 2) ^ (n + 1) ≤
        ((sliceVol A (σ u) ^ (1 / (n : ℝ)) + sliceVol B (τ u) ^ (1 / (n : ℝ))) / 2) ^ n * z' u ∧
      ((sliceVol A (σ u) ^ (1 / (n : ℝ)) + sliceVol B (τ u) ^ (1 / (n : ℝ))) / 2) ^ n * z' u ≤
        I u) ∧
    (∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ < u₂ → u₂ < 1 → ∫ u in u₁..u₂, I u ≤ (volume W).toReal) := by
  intro W z z' I
  have hW : IsNice W := isNice_halfAvg hA hB
  obtain ⟨hprojA, hsliceA, _⟩ := slice_geometry hA
  obtain ⟨hprojB, hsliceB, _⟩ := slice_geometry hB
  obtain ⟨hprojW, hsliceW, _⟩ := slice_geometry hW
  obtain ⟨hA_lt, hA_Ioo, _⟩ := open_convex_eq_Ioo hprojA
  obtain ⟨hB_lt, hB_Ioo, _⟩ := open_convex_eq_Ioo hprojB
  obtain ⟨hW_lt, hW_Ioo, _⟩ := open_convex_eq_Ioo hprojW
  obtain ⟨hA_vc, _, _, _⟩ := sliceVol_fubini_and_cont hA
  obtain ⟨hB_vc, _, _, _⟩ := sliceVol_fubini_and_cont hB
  obtain ⟨hW_vc, hW_int, hW_fub, hW_nn⟩ := sliceVol_fubini_and_cont hW
  have hIoo_eq : Set.Ioo (sInf (proj0 W)) (sSup (proj0 W)) =
      Set.Ioo ((sInf (proj0 A) + sInf (proj0 B)) / 2) ((sSup (proj0 A) + sSup (proj0 B)) / 2) := by
    conv_lhs => rw [← hW_Ioo, proj0_halfAvg, hA_Ioo, hB_Ioo, halfAvg_Ioo hA_lt hB_lt]
  have hlt_mid : (sInf (proj0 A) + sInf (proj0 B)) / 2 < (sSup (proj0 A) + sSup (proj0 B)) / 2 := by
    linarith only [hA_lt, hB_lt]
  have hαW : sInf (proj0 W) = (sInf (proj0 A) + sInf (proj0 B)) / 2 := by
    have h1 := congrArg sInf hIoo_eq
    rwa [csInf_Ioo hW_lt, csInf_Ioo hlt_mid] at h1
  have hβW : sSup (proj0 W) = (sSup (proj0 A) + sSup (proj0 B)) / 2 := by
    have h1 := congrArg sSup hIoo_eq
    rwa [csSup_Ioo hW_lt, csSup_Ioo hlt_mid] at h1
  have hz_mem : ∀ u ∈ Set.Ioo (0 : ℝ) 1, z u ∈ Set.Ioo (sInf (proj0 W)) (sSup (proj0 W)) := by
    intro u hu
    have h1 := hσ_mem u hu
    have h2 := hτ_mem u hu
    rw [hαW, hβW]
    exact ⟨by dsimp [z]; linarith only [h1.1, h2.1], by dsimp [z]; linarith only [h1.2, h2.2]⟩
  have hz_cont : ContinuousOn z (Set.Ioo 0 1) :=
    ((hσ_cont.mono Set.Ioo_subset_Icc_self).add (hτ_cont.mono Set.Ioo_subset_Icc_self)).div_const 2
  have hz'_cont : ContinuousOn z' (Set.Ioo 0 1) := by
    have hA_comp : ContinuousOn (fun u => sliceVol A (σ u)) (Set.Ioo 0 1) :=
      hA_vc.comp (hσ_cont.mono Set.Ioo_subset_Icc_self) hσ_mem
    have hB_comp : ContinuousOn (fun u => sliceVol B (τ u)) (Set.Ioo 0 1) :=
      hB_vc.comp (hτ_cont.mono Set.Ioo_subset_Icc_self) hτ_mem
    exact ((continuousOn_const.div hA_comp fun u hu => (hsliceA _ (hσ_mem u hu)).2.ne').add
      (continuousOn_const.div hB_comp fun u hu => (hsliceB _ (hτ_mem u hu)).2.ne')).div_const 2
  have hI_cont : ContinuousOn I (Set.Ioo 0 1) :=
    (hW_vc.comp hz_cont hz_mem).mul hz'_cont
  have hz_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt z (z' u) u := fun u hu =>
    ((hσ_deriv u hu).hasDerivAt.add (hτ_deriv u hu).hasDerivAt).div_const 2
  refine ⟨hI_cont, hαW, hβW, ?_, ?_⟩
  · intro u hu
    have hVA : 0 < (volume A).toReal := volume_toReal_pos_of_isNice hA
    have hVB : 0 < (volume B).toReal := volume_toReal_pos_of_isNice hB
    have ha : 0 < sliceVol A (σ u) := (hsliceA _ (hσ_mem u hu)).2
    have hb : 0 < sliceVol B (τ u) := (hsliceB _ (hτ_mem u hu)).2
    let x : ℝ := sliceVol A (σ u) ^ (1 / (n : ℝ))
    let y : ℝ := sliceVol B (τ u) ^ (1 / (n : ℝ))
    let uv : ℝ := (volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))
    let vv : ℝ := (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))
    have hx : 0 < x := Real.rpow_pos_of_pos ha _
    have hy : 0 < y := Real.rpow_pos_of_pos hb _
    have huv : 0 < uv := Real.rpow_pos_of_pos hVA _
    have hvv : 0 < vv := Real.rpow_pos_of_pos hVB _
    have hn_ne : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx_pow : x ^ n = sliceVol A (σ u) := by
      dsimp [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, one_div_mul_cancel hn_ne, Real.rpow_one]
    have hy_pow : y ^ n = sliceVol B (τ u) := by
      dsimp [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, one_div_mul_cancel hn_ne, Real.rpow_one]
    have huv_pow : uv ^ (n + 1) = (volume A).toReal := by
      dsimp [uv]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hVA.le, one_div_mul_cancel hn1_ne, Real.rpow_one]
    have hvv_pow : vv ^ (n + 1) = (volume B).toReal := by
      dsimp [vv]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hVB.le, one_div_mul_cancel hn1_ne, Real.rpow_one]
    constructor
    · have hph := poly_holder_ineq hn hx hy huv hvv
      rwa [hx_pow, hy_pow, huv_pow, hvv_pow] at hph
    · have hih := ihIneq (slice A (σ u)) (slice B (τ u))
        (hsliceA _ (hσ_mem u hu)).1 (hsliceB _ (hτ_mem u hu)).1
      have hsub_sl : halfAvg (slice A (σ u)) (slice B (τ u)) ⊆ slice W (z u) :=
        halfAvg_slice_subset A B (σ u) (τ u)
      have hvol_sl : (volume (halfAvg (slice A (σ u)) (slice B (τ u)))).toReal ≤
          sliceVol W (z u) :=
        ENNReal.toReal_mono (hsliceW _ (hz_mem u hu)).1.2.2.1.measure_lt_top.ne
          (measure_mono hsub_sl)
      have hle_rpow : (x + y) / 2 ≤ sliceVol W (z u) ^ (1 / (n : ℝ)) :=
        hih.trans (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_sl (by positivity))
      have hle_pow : ((x + y) / 2) ^ n ≤ sliceVol W (z u) := by
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (x + y) / 2) hle_rpow n
        have hWpos : 0 ≤ sliceVol W (z u) := (hsliceW _ (hz_mem u hu)).2.le
        have hWrpow : (sliceVol W (z u) ^ (1 / (n : ℝ))) ^ n = sliceVol W (z u) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hWpos, one_div_mul_cancel hn_ne, Real.rpow_one]
        rwa [hWrpow] at hp
      have hz'_nn : 0 ≤ z' u := by
        dsimp [z']
        positivity
      exact mul_le_mul_of_nonneg_right hle_pow hz'_nn
  · intro u₁ u₂ hu₁ hu₁₂ hu₂
    have hsub : Set.uIcc u₁ u₂ ⊆ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hu₁₂.le]
      intro u hu
      exact ⟨by linarith only [hu₁, hu.1], by linarith only [hu₂, hu.2]⟩
    have hchg : ∫ u in u₁..u₂, I u = ∫ w in z u₁..z u₂, sliceVol W w := by
      exact intervalIntegral.integral_comp_mul_deriv'' (hz_cont.mono hsub)
        (fun u hu => (hz_deriv u (hsub (Set.Ioo_subset_Icc_self (by
          simpa [Set.uIcc_of_le hu₁₂.le, min_eq_left hu₁₂.le, max_eq_right hu₁₂.le] using hu)))).hasDerivWithinAt)
        (hz'_cont.mono hsub)
        (hW_vc.mono fun _ hw => by
          rcases hw with ⟨u, hu, rfl⟩
          exact hz_mem u (hsub hu))
    rw [hchg, hW_fub]
    have hu₁_Ioo : u₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu₁, hu₁₂.trans hu₂⟩
    have hu₂_Ioo : u₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu₁.trans hu₁₂, hu₂⟩
    have hz1_mem := hz_mem u₁ hu₁_Ioo
    have hz2_mem := hz_mem u₂ hu₂_Ioo
    have hz12 : z u₁ < z u₂ := by
      have h1 : σ u₁ < σ u₂ :=
        hσ_mono (Set.Ioo_subset_Icc_self hu₁_Ioo) (Set.Ioo_subset_Icc_self hu₂_Ioo) hu₁₂
      have h2 : τ u₁ < τ u₂ :=
        hτ_mono (Set.Ioo_subset_Icc_self hu₁_Ioo) (Set.Ioo_subset_Icc_self hu₂_Ioo) hu₁₂
      dsimp [z]
      linarith only [h1, h2]
    have hI1 : IntervalIntegrable (sliceVol W) volume (sInf (proj0 W)) (z u₁) :=
      hW_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.Ioo_subset_Icc_self hz1_mem |> Set.Icc_subset_uIcc))
    have hI2 : IntervalIntegrable (sliceVol W) volume (z u₁) (z u₂) :=
      hW_int.mono_set (Set.uIcc_subset_uIcc
        (Set.Ioo_subset_Icc_self hz1_mem |> Set.Icc_subset_uIcc)
        (Set.Ioo_subset_Icc_self hz2_mem |> Set.Icc_subset_uIcc))
    have hI3 : IntervalIntegrable (sliceVol W) volume (z u₂) (sSup (proj0 W)) :=
      hW_int.mono_set (Set.uIcc_subset_uIcc
        (Set.Ioo_subset_Icc_self hz2_mem |> Set.Icc_subset_uIcc) Set.right_mem_uIcc)
    have hI12 : IntervalIntegrable (sliceVol W) volume (sInf (proj0 W)) (z u₂) :=
      hI1.trans hI2
    have hsplit : ∫ w in sInf (proj0 W)..sSup (proj0 W), sliceVol W w =
        (∫ w in sInf (proj0 W)..z u₁, sliceVol W w) +
        (∫ w in z u₁..z u₂, sliceVol W w) +
        (∫ w in z u₂..sSup (proj0 W), sliceVol W w) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
        intervalIntegral.integral_add_adjacent_intervals hI12 hI3]
    have hnn1 : 0 ≤ ∫ w in sInf (proj0 W)..z u₁, sliceVol W w :=
      intervalIntegral.integral_nonneg hz1_mem.1.le (fun w _ => hW_nn w)
    have hnn3 : 0 ≤ ∫ w in z u₂..sSup (proj0 W), sliceVol W w :=
      intervalIntegral.integral_nonneg hz2_mem.2.le (fun w _ => hW_nn w)
    linarith only [hsplit, hnn1, hnn3]

private lemma bm_fin_step {n : ℕ} (hn : 1 ≤ n)
    (ihIneq : ∀ A B : Set (Fin n → ℝ), IsNice A → IsNice B →
      ((volume A).toReal ^ (1 / (n : ℝ)) + (volume B).toReal ^ (1 / (n : ℝ))) / 2 ≤
        (volume (halfAvg A B)).toReal ^ (1 / (n : ℝ)))
    (ihEq : ∀ A B : Set (Fin n → ℝ), IsNice A → IsNice B →
      volume A = volume B → volume (halfAvg A B) ≤ volume A →
      ∃ c : Fin n → ℝ, B = (fun x => c + x) '' A) :
    (∀ A B : Set (Fin (n + 1) → ℝ), IsNice A → IsNice B →
      ((volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))) / 2 ≤
        (volume (halfAvg A B)).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))) ∧
    (∀ A B : Set (Fin (n + 1) → ℝ), IsNice A → IsNice B →
      volume A = volume B → volume (halfAvg A B) ≤ volume A →
      ∃ c : Fin (n + 1) → ℝ, B = (fun x => c + x) '' A) := by
  constructor
  · intro A B hA hB
    obtain ⟨σ, hσ_cont, _, _, hσ_mono, hσ_mem, _, hσ_deriv⟩ := exists_cdf_inv hA
    obtain ⟨τ, hτ_cont, _, _, hτ_mono, hτ_mem, _, hτ_deriv⟩ := exists_cdf_inv hB
    obtain ⟨hI_cont, _, _, hI_low, hI_int⟩ :=
      bm_fin_step_cdf_bounds hn ihIneq hA hB hσ_cont hσ_mono hσ_mem hσ_deriv
        hτ_cont hτ_mono hτ_mem hτ_deriv
    let W := halfAvg A B
    let z := fun u => (σ u + τ u) / 2
    let z' := fun u => ((volume A).toReal / sliceVol A (σ u) +
      (volume B).toReal / sliceVol B (τ u)) / 2
    let I := fun u => sliceVol W (z u) * z' u
    let C : ℝ := (((volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
      (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))) / 2) ^ (n + 1)
    have hVA : 0 < (volume A).toReal := volume_toReal_pos_of_isNice hA
    have hVB : 0 < (volume B).toReal := volume_toReal_pos_of_isNice hB
    have hC_pos : 0 < C := by
      dsimp [C]
      have h1 : 0 < (volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hVA _
      have h2 : 0 < (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hVB _
      positivity
    have hC_le : C ≤ (volume W).toReal := by
      by_contra hlt
      have hlt' : (volume W).toReal < C := lt_of_not_ge hlt
      let ε : ℝ := min (1 / 4) ((C - (volume W).toReal) / (4 * C))
      have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (by linarith only [hlt']) (by positivity))
      have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
      have hε_le2 : ε ≤ (C - (volume W).toReal) / (4 * C) := min_le_right _ _
      have hε_lt : ε < 1 - ε := by linarith only [hε_le1]
      have hsub : Set.uIcc ε (1 - ε) ⊆ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hε_lt.le]
        intro u hu
        exact ⟨by linarith only [hε_pos, hu.1], by linarith only [hε_pos, hu.2]⟩
      have hI_int_sub : IntervalIntegrable I volume ε (1 - ε) :=
        (hI_cont.mono hsub).intervalIntegrable
      have hmono : ∫ _ in ε..(1 - ε), C ≤ ∫ u in ε..(1 - ε), I u :=
        intervalIntegral.integral_mono_on hε_lt.le intervalIntegrable_const hI_int_sub
          (fun u hu =>
            let h := hI_low u ⟨by linarith only [hε_pos, hu.1], by linarith only [hε_pos, hu.2]⟩
            h.1.trans h.2)
      have hconst : ∫ _ in ε..(1 - ε), C = (1 - 2 * ε) * C := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hup : ∫ u in ε..(1 - ε), I u ≤ (volume W).toReal :=
        hI_int ε (1 - ε) hε_pos hε_lt (by linarith only [hε_pos])
      have h4 : 4 * ε * C ≤ C - (volume W).toReal := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).mp hε_le2
        linarith only [this]
      have h2 : (volume W).toReal < (1 - 2 * ε) * C := by
        nlinarith only [h4, hε_pos, hC_pos]
      linarith only [hmono, hconst, hup, h2]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbase_nn : 0 ≤ ((volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))) / 2 := by positivity
    have hrpow := Real.rpow_le_rpow hC_pos.le hC_le (by positivity : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ))
    have hlhs : C ^ (1 / ((n + 1 : ℕ) : ℝ)) =
        ((volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
          (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))) / 2 := by
      dsimp [C]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_one_div_cancel hn1_ne, Real.rpow_one]
    rwa [hlhs] at hrpow
  · classical
    intro A B hA hB hvol hvolW
    obtain ⟨σ, hσ_cont, hσ0, hσ1, hσ_mono, hσ_mem, hσ_surj, hσ_deriv⟩ := exists_cdf_inv hA
    obtain ⟨τ, hτ_cont, hτ0, hτ1, hτ_mono, hτ_mem, _, hτ_deriv⟩ := exists_cdf_inv hB
    obtain ⟨hI_cont, hαW, hβW, hI_low, hI_int⟩ :=
      bm_fin_step_cdf_bounds hn ihIneq hA hB hσ_cont hσ_mono hσ_mem hσ_deriv
        hτ_cont hτ_mono hτ_mem hτ_deriv
    let W := halfAvg A B
    have hW : IsNice W := isNice_halfAvg hA hB
    let z := fun u => (σ u + τ u) / 2
    let z' := fun u => ((volume A).toReal / sliceVol A (σ u) +
      (volume B).toReal / sliceVol B (τ u)) / 2
    let I := fun u => sliceVol W (z u) * z' u
    let V : ℝ := (volume A).toReal
    have hV_pos : 0 < V := volume_toReal_pos_of_isNice hA
    have hVB_eq : (volume B).toReal = V := by simp [V, hvol]
    have hVW_le : (volume W).toReal ≤ V :=
      ENNReal.toReal_mono hA.2.2.1.measure_lt_top.ne hvolW
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC_eq_V : (((volume A).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (volume B).toReal ^ (1 / ((n + 1 : ℕ) : ℝ))) / 2) ^ (n + 1) = V := by
      rw [hVB_eq]
      have hhalf : (V ^ (1 / ((n + 1 : ℕ) : ℝ)) + V ^ (1 / ((n + 1 : ℕ) : ℝ))) / 2 =
          V ^ (1 / ((n + 1 : ℕ) : ℝ)) := by ring
      rw [hhalf, ← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le, one_div_mul_cancel hn1_ne,
        Real.rpow_one]
    have hI_eq_V : ∀ u ∈ Set.Ioo (0 : ℝ) 1, I u = V := by
      intro u₀ hu₀
      have hle : V ≤ I u₀ := by
        have h := hI_low u₀ hu₀
        rw [hC_eq_V] at h
        exact h.1.trans h.2
      by_contra hne
      have hlt : V < I u₀ := lt_of_le_of_ne hle (Ne.symm hne)
      let η : ℝ := (I u₀ - V) / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith only [hlt]
      have hI_at : ContinuousAt I u₀ := hI_cont.continuousAt (Ioo_mem_nhds hu₀.1 hu₀.2)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hI_at η hη_pos
      let δ : ℝ := min (min (u₀ / 2) ((1 - u₀) / 2)) (δ₁ / 2)
      have hδ_pos : 0 < δ :=
        lt_min (lt_min (by linarith only [hu₀.1]) (by linarith only [hu₀.2])) (by positivity)
      have hδ_l : δ ≤ u₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ_r : δ ≤ (1 - u₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hδ_1 : δ ≤ δ₁ / 2 := min_le_right _ _
      let ε : ℝ := min (min ((u₀ - δ) / 2) ((1 - (u₀ + δ)) / 2)) (δ * η / (2 * V))
      have hε_pos : 0 < ε :=
        lt_min (lt_min (by linarith only [hu₀.1, hδ_l]) (by linarith only [hu₀.2, hδ_r]))
          (div_pos (by positivity) (by positivity))
      have hε_l : ε ≤ (u₀ - δ) / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hε_r : ε ≤ (1 - (u₀ + δ)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hε_v : ε ≤ δ * η / (2 * V) := min_le_right _ _
      let u₁ : ℝ := ε
      let u₂ : ℝ := 1 - ε
      have hu1_lt : u₁ < u₀ - δ := by dsimp [u₁]; linarith only [hε_l, hu₀.1, hδ_l]
      have hu_mid : u₀ - δ < u₀ + δ := by linarith only [hδ_pos]
      have hu2_gt : u₀ + δ < u₂ := by dsimp [u₂]; linarith only [hε_r, hu₀.2, hδ_r]
      have hsub1 : Set.uIcc u₁ (u₀ - δ) ⊆ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hu1_lt.le]
        intro u hu
        exact ⟨by dsimp [u₁] at hu; linarith only [hε_pos, hu.1], by linarith only [hu.2, hu_mid, hu2_gt, hε_pos]⟩
      have hsub2 : Set.uIcc (u₀ - δ) (u₀ + δ) ⊆ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hu_mid.le]
        intro u hu
        exact ⟨by linarith only [hε_pos, hu1_lt, hu.1], by linarith only [hu.2, hu2_gt, hε_pos]⟩
      have hsub3 : Set.uIcc (u₀ + δ) u₂ ⊆ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hu2_gt.le]
        intro u hu
        exact ⟨by linarith only [hε_pos, hu1_lt, hu_mid, hu.1], by dsimp [u₂] at hu; linarith only [hu.2, hε_pos]⟩
      have hInt1 : IntervalIntegrable I volume u₁ (u₀ - δ) := (hI_cont.mono hsub1).intervalIntegrable
      have hInt2 : IntervalIntegrable I volume (u₀ - δ) (u₀ + δ) := (hI_cont.mono hsub2).intervalIntegrable
      have hInt3 : IntervalIntegrable I volume (u₀ + δ) u₂ := (hI_cont.mono hsub3).intervalIntegrable
      have hsplit : ∫ u in u₁..u₂, I u =
          (∫ u in u₁..(u₀ - δ), I u) + (∫ u in (u₀ - δ)..(u₀ + δ), I u) +
          (∫ u in (u₀ + δ)..u₂, I u) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2,
          intervalIntegral.integral_add_adjacent_intervals (hInt1.trans hInt2) hInt3]
      have hm1 : (u₀ - δ - u₁) * V ≤ ∫ u in u₁..(u₀ - δ), I u := by
        have := intervalIntegral.integral_mono_on hu1_lt.le intervalIntegrable_const hInt1
          (fun u hu => by
            have h := hI_low u (hsub1 (by rwa [Set.uIcc_of_le hu1_lt.le]))
            rw [hC_eq_V] at h
            exact h.1.trans h.2)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using this
      have hm2 : (2 * δ) * (V + η) ≤ ∫ u in (u₀ - δ)..(u₀ + δ), I u := by
        have := intervalIntegral.integral_mono_on hu_mid.le
          (intervalIntegrable_const (c := V + η)) hInt2
          (fun u hu => by
            have hdist : dist u u₀ < δ₁ := by
              rw [Real.dist_eq, abs_lt]
              constructor <;> linarith only [hu.1, hu.2, hδ_1, hδ_pos]
            have hI_close := hδ₁ hdist
            rw [Real.dist_eq, abs_lt] at hI_close
            dsimp [η] at hI_close ⊢
            linarith only [hI_close.1])
        have hconst : ∫ _ in (u₀ - δ)..(u₀ + δ), (V + η) = (2 * δ) * (V + η) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        linarith only [this, hconst]
      have hm3 : (u₂ - (u₀ + δ)) * V ≤ ∫ u in (u₀ + δ)..u₂, I u := by
        have := intervalIntegral.integral_mono_on hu2_gt.le intervalIntegrable_const hInt3
          (fun u hu => by
            have h := hI_low u (hsub3 (by rwa [Set.uIcc_of_le hu2_gt.le]))
            rw [hC_eq_V] at h
            exact h.1.trans h.2)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using this
      have hup : ∫ u in u₁..u₂, I u ≤ (volume W).toReal :=
        hI_int u₁ u₂ hε_pos (hu1_lt.trans (hu_mid.trans hu2_gt)) (by dsimp [u₂]; linarith only [hε_pos])
      have h2εV : 2 * ε * V ≤ δ * η := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * V)).mp hε_v
        linarith only [this]
      have hsum : (u₀ - δ - u₁) * V + (2 * δ) * (V + η) + (u₂ - (u₀ + δ)) * V =
          V + 2 * δ * η - 2 * ε * V := by
        dsimp [u₁, u₂]
        ring
      have hstrict : V < V + 2 * δ * η - 2 * ε * V := by
        nlinarith only [h2εV, hδ_pos, hη_pos]
      linarith only [hsplit, hm1, hm2, hm3, hup, hVW_le, hsum, hstrict]
    obtain ⟨hprojA, hsliceA, _⟩ := slice_geometry hA
    obtain ⟨hprojB, hsliceB, _⟩ := slice_geometry hB
    obtain ⟨hprojW, hsliceW, _⟩ := slice_geometry hW
    obtain ⟨hA_lt, hA_Ioo, _⟩ := open_convex_eq_Ioo hprojA
    obtain ⟨hB_lt, hB_Ioo, _⟩ := open_convex_eq_Ioo hprojB
    have hsliceVol_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, sliceVol A (σ u) = sliceVol B (τ u) := by
      intro u hu
      have hlow : V ≤ ((sliceVol A (σ u) ^ (1 / (n : ℝ)) +
          sliceVol B (τ u) ^ (1 / (n : ℝ))) / 2) ^ n * z' u ∧
          ((sliceVol A (σ u) ^ (1 / (n : ℝ)) +
          sliceVol B (τ u) ^ (1 / (n : ℝ))) / 2) ^ n * z' u ≤ I u := by
        simpa only [hC_eq_V] using hI_low u hu
      rw [hI_eq_V u hu] at hlow
      have heq_mid : ((sliceVol A (σ u) ^ (1 / (n : ℝ)) +
          sliceVol B (τ u) ^ (1 / (n : ℝ))) / 2) ^ n * z' u = V :=
        le_antisymm hlow.2 hlow.1
      have ha : 0 < sliceVol A (σ u) := (hsliceA _ (hσ_mem u hu)).2
      have hb : 0 < sliceVol B (τ u) := (hsliceB _ (hτ_mem u hu)).2
      let x : ℝ := sliceVol A (σ u) ^ (1 / (n : ℝ))
      let y : ℝ := sliceVol B (τ u) ^ (1 / (n : ℝ))
      let uv : ℝ := V ^ (1 / ((n + 1 : ℕ) : ℝ))
      have hn_ne : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hx_pow : x ^ n = sliceVol A (σ u) := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, one_div_mul_cancel hn_ne, Real.rpow_one]
      have hy_pow : y ^ n = sliceVol B (τ u) := by
        dsimp [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, one_div_mul_cancel hn_ne, Real.rpow_one]
      have huv_pow : uv ^ (n + 1) = V := by
        dsimp [uv]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le, one_div_mul_cancel hn1_ne, Real.rpow_one]
      have hxy : x = y := by
        apply poly_holder_eq hn (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
          (Real.rpow_pos_of_pos hV_pos _)
        rw [hx_pow, hy_pow, huv_pow]
        simpa [z', V, hVB_eq] using heq_mid
      rw [← hx_pow, ← hy_pow, hxy]
    let c₀ : ℝ := sInf (proj0 B) - sInf (proj0 A)
    have hdiff_const : ∀ u ∈ Set.Icc (0 : ℝ) 1, τ u - σ u = c₀ := by
      intro u hu
      rcases hu.1.eq_or_lt with rfl | hu_pos
      · simp [c₀, hσ0, hτ0]
      have hderiv0 : ∀ t ∈ Set.Ioo (0 : ℝ) u, HasDerivAt (fun s => τ s - σ s) 0 t := by
        intro t ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hu.2⟩
        have hsub_d := (hτ_deriv t ht01).hasDerivAt.sub (hσ_deriv t ht01).hasDerivAt
        have hzero : (volume B).toReal / sliceVol B (τ t) -
            (volume A).toReal / sliceVol A (σ t) = 0 := by
          rw [hVB_eq, hsliceVol_eq t ht01]
          simp [V]
        rwa [hzero] at hsub_d
      have hcont_sub : ContinuousOn (fun s => τ s - σ s) (Set.Icc 0 u) :=
        (hτ_cont.sub hσ_cont).mono (Set.Icc_subset_Icc_right hu.2)
      obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope (fun s => τ s - σ s) (fun _ => 0)
        hu_pos hcont_sub hderiv0
      have hnum : (τ u - σ u) - (τ 0 - σ 0) = 0 := by
        have := (div_eq_iff (sub_ne_zero.mpr hu_pos.ne')).mp ht.symm
        linarith only [this]
      have h0 : τ 0 - σ 0 = c₀ := by simp [c₀, hσ0, hτ0]
      linarith only [hnum, h0]
    have hβB : sSup (proj0 B) = sSup (proj0 A) + c₀ := by
      have h1 := hdiff_const 1 ⟨by norm_num, le_rfl⟩
      rw [hσ1, hτ1] at h1
      linarith only [h1]
    have hαB : sInf (proj0 B) = sInf (proj0 A) + c₀ := by
      dsimp [c₀]
      ring
    have hαW' : sInf (proj0 W) = sInf (proj0 A) + c₀ / 2 := by
      rw [hαW, hαB]
      ring
    have hβW' : sSup (proj0 W) = sSup (proj0 A) + c₀ / 2 := by
      rw [hβW, hβB]
      ring
    have hslice_vols : ∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)),
        volume (slice A s) = volume (slice B (s + c₀)) ∧
        volume (slice W (s + c₀ / 2)) = volume (slice A s) := by
      intro s hs
      obtain ⟨u, hu, hσu⟩ := hσ_surj s hs
      have hτu : τ u = s + c₀ := by
        have := hdiff_const u (Set.Ioo_subset_Icc_self hu)
        linarith only [this, hσu]
      have hzu : z u = s + c₀ / 2 := by
        dsimp [z]
        linarith only [hσu, hτu]
      have hAB_r : sliceVol A s = sliceVol B (s + c₀) := by
        simpa [hσu, hτu] using hsliceVol_eq u hu
      have hsB : s + c₀ ∈ Set.Ioo (sInf (proj0 B)) (sSup (proj0 B)) := by
        rw [hαB, hβB]
        exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hsW : s + c₀ / 2 ∈ Set.Ioo (sInf (proj0 W)) (sSup (proj0 W)) := by
        rw [hαW', hβW']
        exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hI_u : sliceVol W (s + c₀ / 2) * (V / sliceVol A s) = V := by
        have h := hI_eq_V u hu
        dsimp [I, z'] at h
        rw [hzu, hσu, hτu, hVB_eq, ← hAB_r] at h
        have hsimp : (V / sliceVol A s + V / sliceVol A s) / 2 = V / sliceVol A s := by ring
        rwa [hsimp] at h
      have hWA_r : sliceVol W (s + c₀ / 2) = sliceVol A s := by
        have hsA_pos : 0 < sliceVol A s := (hsliceA s hs).2
        have hmul : sliceVol W (s + c₀ / 2) * V = V * sliceVol A s := by
          have := congrArg (· * sliceVol A s) hI_u
          have hdiv : sliceVol W (s + c₀ / 2) * (V / sliceVol A s) * sliceVol A s =
              sliceVol W (s + c₀ / 2) * V := by
            rw [mul_assoc, div_mul_cancel₀ _ hsA_pos.ne']
          linarith only [this, hdiv]
        exact mul_right_cancel₀ hV_pos.ne' (by linarith only [hmul])
      have hfinA : volume (slice A s) ≠ ⊤ := (hsliceA s hs).1.2.2.1.measure_lt_top.ne
      have hfinB : volume (slice B (s + c₀)) ≠ ⊤ := (hsliceB _ hsB).1.2.2.1.measure_lt_top.ne
      have hfinW : volume (slice W (s + c₀ / 2)) ≠ ⊤ := (hsliceW _ hsW).1.2.2.1.measure_lt_top.ne
      exact ⟨(ENNReal.toReal_eq_toReal_iff' hfinA hfinB).mp hAB_r,
        (ENNReal.toReal_eq_toReal_iff' hfinW hfinA).mp hWA_r⟩
    have hex_v : ∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)),
        ∃ v : Fin n → ℝ, slice B (s + c₀) = (fun y => v + y) '' slice A s := by
      intro s hs
      have hsB : s + c₀ ∈ Set.Ioo (sInf (proj0 B)) (sSup (proj0 B)) := by
        rw [hαB, hβB]
        exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hvs := hslice_vols s hs
      have hsub_w : halfAvg (slice A s) (slice B (s + c₀)) ⊆ slice W (s + c₀ / 2) := by
        have h := halfAvg_slice_subset A B s (s + c₀)
        have hm : (s + (s + c₀)) / 2 = s + c₀ / 2 := by ring
        rwa [hm] at h
      have hvol_le_s : volume (halfAvg (slice A s) (slice B (s + c₀))) ≤ volume (slice A s) :=
        (measure_mono hsub_w).trans hvs.2.le
      exact ihEq (slice A s) (slice B (s + c₀)) (hsliceA s hs).1 (hsliceB _ hsB).1 hvs.1 hvol_le_s
    let γ : ℝ → (Fin n → ℝ) := fun s =>
      if hs : s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)) then
        Classical.choose (hex_v s hs)
      else 0
    have hγ_spec : ∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)),
        slice B (s + c₀) = (fun y => γ s + y) '' slice A s := by
      intro s hs
      dsimp [γ]
      rw [dif_pos hs]
      exact Classical.choose_spec (hex_v s hs)
    have hW_slice : ∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)),
        slice W (s + c₀ / 2) = (fun y => (2⁻¹ : ℝ) • γ s + y) '' slice A s := by
      intro s hs
      have hsW : s + c₀ / 2 ∈ Set.Ioo (sInf (proj0 W)) (sSup (proj0 W)) := by
        rw [hαW', hβW']
        exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hsub_u : (fun y => (2⁻¹ : ℝ) • γ s + y) '' slice A s ⊆ slice W (s + c₀ / 2) := by
        rw [← halfAvg_self_translate (hsliceA s hs).1.2.2.2 (γ s), ← hγ_spec s hs]
        have h := halfAvg_slice_subset A B s (s + c₀)
        have hm : (s + (s + c₀)) / 2 = s + c₀ / 2 := by ring
        rwa [hm] at h
      have hvol_u : volume ((fun y => (2⁻¹ : ℝ) • γ s + y) '' slice A s) =
          volume (slice W (s + c₀ / 2)) := by
        rw [volume_translate, (hslice_vols s hs).2]
      exact (open_convex_eq_of_subset_volume_eq (isNice_translate (hsliceA s hs).1 _)
        (hsliceW _ hsW).1 hsub_u hvol_u).symm
    have hγ_const : ∀ (i : Fin n),
        ∀ a ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)),
        ∀ b ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)), γ a i = γ b i := by
      intro i
      have hMA_cont : ContinuousOn (coordSup A i) (Set.Ioo (sInf (proj0 A)) (sSup (proj0 A))) := by
        simpa [interior_Ioo] using (coordSup_concaveOn hA i).continuousOn_interior
      have hMB_cont : ContinuousOn (fun s => coordSup B i (s + c₀))
          (Set.Ioo (sInf (proj0 A)) (sSup (proj0 A))) := by
        have hB_cont : ContinuousOn (coordSup B i) (Set.Ioo (sInf (proj0 B)) (sSup (proj0 B))) := by
          simpa [interior_Ioo] using (coordSup_concaveOn hB i).continuousOn_interior
        exact hB_cont.comp (continuousOn_id.add continuousOn_const) fun s hs => by
          rw [hαB, hβB]
          exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hγ_eq_diff : ∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)),
          γ s i = coordSup B i (s + c₀) - coordSup A i s := by
        intro s hs
        have htr : coordSup B i (s + c₀) = γ s i + coordSup A i s := by
          dsimp [coordSup]
          rw [hγ_spec s hs]
          exact coordSup_translate (hsliceA s hs).1 (γ s) i
        linarith only [htr]
      have hγ_cont : ContinuousOn (fun s => γ s i) (Set.Ioo (sInf (proj0 A)) (sSup (proj0 A))) :=
        (hMB_cont.sub hMA_cont).congr hγ_eq_diff
      refine const_of_midpoint_slack hA_lt hγ_cont hMA_cont ?_
      intro s₁ hs₁ s₂ hs₂
      let sm : ℝ := (s₁ + s₂) / 2
      have hsm : sm ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)) :=
        ⟨by dsimp [sm]; linarith only [hs₁.1, hs₂.1], by dsimp [sm]; linarith only [hs₁.2, hs₂.2]⟩
      have hbddm := coord_image_bddAbove (hsliceA sm hsm).1.2.2.1 i
      have hstep1 : ∀ y₁ ∈ slice A s₁,
          (y₁ i + γ s₂ i + coordSup A i s₂) / 2 ≤ γ sm i / 2 + coordSup A i sm := by
        intro y₁ hy₁
        have hle2 : coordSup A i s₂ ≤
            γ sm i + 2 * coordSup A i sm - y₁ i - γ s₂ i := by
          refine csSup_le ((hsliceA s₂ hs₂).1.1.image _) ?_
          rintro _ ⟨y₂, hy₂, rfl⟩
          have hmemB : γ s₂ + y₂ ∈ slice B (s₂ + c₀) := by
            rw [hγ_spec s₂ hs₂]
            exact ⟨y₂, hy₂, rfl⟩
          have hmemW : (2⁻¹ : ℝ) • (y₁ + (γ s₂ + y₂)) ∈ slice W (sm + c₀ / 2) := by
            have h := halfAvg_slice_subset A B s₁ (s₂ + c₀)
              ⟨y₁, hy₁, γ s₂ + y₂, hmemB, rfl⟩
            have hm : (s₁ + (s₂ + c₀)) / 2 = sm + c₀ / 2 := by dsimp [sm]; ring
            rwa [hm] at h
          rw [hW_slice sm hsm] at hmemW
          rcases hmemW with ⟨ym, hym, hym_eq⟩
          have hcoord := congrFun hym_eq i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
          have hym_le : ym i ≤ coordSup A i sm := le_csSup hbddm ⟨ym, hym, rfl⟩
          linarith only [hcoord, hym_le]
        linarith only [hle2]
      have hle1 : coordSup A i s₁ ≤
          γ sm i + 2 * coordSup A i sm - γ s₂ i - coordSup A i s₂ := by
        refine csSup_le ((hsliceA s₁ hs₁).1.1.image _) ?_
        rintro _ ⟨y₁, hy₁, rfl⟩
        linarith only [hstep1 y₁ hy₁]
      linarith only [hle1]
    let s₀ : ℝ := (sInf (proj0 A) + sSup (proj0 A)) / 2
    have hs₀ : s₀ ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)) :=
      ⟨by dsimp [s₀]; linarith only [hA_lt], by dsimp [s₀]; linarith only [hA_lt]⟩
    let v₀ : Fin n → ℝ := γ s₀
    have hγ_eq_v₀ : ∀ s ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)), γ s = v₀ := by
      intro s hs
      ext i
      exact hγ_const i s hs s₀ hs₀
    refine ⟨Fin.cons c₀ v₀, ?_⟩
    ext x
    constructor
    · intro hx
      have hx0B : x 0 ∈ Set.Ioo (sInf (proj0 B)) (sSup (proj0 B)) := by
        rw [← hB_Ioo]
        exact ⟨x, hx, rfl⟩
      have hx0A : x 0 - c₀ ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)) := by
        rw [hαB, hβB] at hx0B
        exact ⟨by linarith only [hx0B.1], by linarith only [hx0B.2]⟩
      have htail : Fin.tail x ∈ slice B ((x 0 - c₀) + c₀) := by
        change Fin.cons ((x 0 - c₀) + c₀) (Fin.tail x) ∈ B
        have hadd : (x 0 - c₀) + c₀ = x 0 := by ring
        rw [hadd, Fin.cons_self_tail]
        exact hx
      rw [hγ_spec (x 0 - c₀) hx0A, hγ_eq_v₀ (x 0 - c₀) hx0A] at htail
      rcases htail with ⟨y, hy, hy_eq⟩
      refine ⟨Fin.cons (x 0 - c₀) y, hy, ?_⟩
      ext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro j
        have := congrFun hy_eq j
        simpa [Fin.tail] using this
    · rintro ⟨y, hy, rfl⟩
      have hy0A : y 0 ∈ Set.Ioo (sInf (proj0 A)) (sSup (proj0 A)) := by
        rw [← hA_Ioo]
        exact ⟨y, hy, rfl⟩
      have htailA : Fin.tail y ∈ slice A (y 0) := by
        change Fin.cons (y 0) (Fin.tail y) ∈ A
        rwa [Fin.cons_self_tail]
      have htailB : v₀ + Fin.tail y ∈ slice B (y 0 + c₀) := by
        rw [hγ_spec (y 0) hy0A, hγ_eq_v₀ (y 0) hy0A]
        exact ⟨Fin.tail y, htailA, rfl⟩
      have hcons_eq : Fin.cons c₀ v₀ + y = Fin.cons (y 0 + c₀) (v₀ + Fin.tail y) := by
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [add_comm]
        · intro j
          simp [Fin.tail]
      dsimp only
      rw [hcons_eq]
      exact htailB

private lemma bm_fin : ∀ (d : ℕ), 1 ≤ d →
    (∀ A B : Set (Fin d → ℝ), IsNice A → IsNice B →
      ((volume A).toReal ^ (1 / (d : ℝ)) + (volume B).toReal ^ (1 / (d : ℝ))) / 2 ≤
        (volume (halfAvg A B)).toReal ^ (1 / (d : ℝ))) ∧
    (∀ A B : Set (Fin d → ℝ), IsNice A → IsNice B →
      volume A = volume B → volume (halfAvg A B) ≤ volume A →
      ∃ c : Fin d → ℝ, B = (fun x => c + x) '' A)
  | 0, h => absurd h (by omega)
  | 1, _ => bm_fin_one
  | n + 2, _ =>
      let ih := bm_fin (n + 1) (by omega)
      bm_fin_step (by omega) ih.1 ih.2

-- ============================================================================
-- Final Glue: OMA.solution (0 sorrys)
-- ============================================================================

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R2_H2_R1.H1 := by
  intro d P hodd hP
  have hd : 1 ≤ d := by omega
  obtain ⟨hP_closed, hcl_eq, hU_nice, _⟩ := parallelohedron_closure_and_nice hP
  have hvol_le := parallelohedron_halfAvg_volume_le hP
  let U : Set (EuclideanSpace ℝ (Fin d)) := interior P
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let U' : Set (Fin d → ℝ) := e '' U
  have he_symm_mp : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hpre : U' = e.symm ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  have hU'_nice : IsNice U' := by
    refine ⟨hU_nice.1.image e, ?_, ?_, ?_⟩
    · rw [hpre]
      exact hU_nice.2.1.preimage e.symm.continuous
    · exact e.lipschitz.isBounded_image hU_nice.2.2.1
    · exact hU_nice.2.2.2.linear_image e.toLinearMap
  have hneg_eq : (fun x : Fin d → ℝ => -x) '' U' = (fun x => -x) ⁻¹' U' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
  have hnegU'_nice : IsNice ((fun x => -x) '' U') := by
    refine ⟨hU'_nice.1.image _, ?_, ?_, ?_⟩
    · rw [hneg_eq]
      exact hU'_nice.2.1.preimage continuous_neg
    · exact (LinearIsometryEquiv.neg ℝ (E := Fin d → ℝ)).lipschitz.isBounded_image
        hU'_nice.2.2.1
    · exact hU'_nice.2.2.2.linear_image (-LinearMap.id)
  have hvol_eq : volume U' = volume ((fun x => -x) '' U') := by
    rw [hneg_eq, (Measure.measurePreserving_neg volume).measure_preimage_emb
      (Homeomorph.neg (Fin d → ℝ)).measurableEmbedding]
  have hvol_U' : volume U' = volume U := by
    rw [hpre, he_symm_mp.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding]
  have hhalf_eq : halfAvg U' ((fun x => -x) '' U') =
      e.symm ⁻¹' (halfAvg U ((fun x => -x) '' U)) := by
    ext z
    constructor
    · rintro ⟨x', ⟨x, hx, rfl⟩, y', ⟨y, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, -w, ⟨w, hw, rfl⟩, ?_⟩
      simp [e.symm_apply_apply]
    · rintro ⟨x, hx, y, ⟨w, hw, rfl⟩, hz⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, -(e w), ⟨e w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
      have hz' : z = e ((2⁻¹ : ℝ) • (x + -w)) := by
        simpa [e.apply_symm_apply] using congrArg e hz
      simpa [map_smul, map_add, map_neg] using hz'
  have hvol_half' : volume (halfAvg U' ((fun x => -x) '' U')) ≤ volume U' := by
    rw [hhalf_eq, he_symm_mp.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding, hvol_U']
    exact hvol_le
  obtain ⟨a', ha'⟩ := (bm_fin d hd).2 U' ((fun x => -x) '' U') hU'_nice hnegU'_nice
    hvol_eq hvol_half'
  let a : EuclideanSpace ℝ (Fin d) := e.symm a'
  let c : EuclideanSpace ℝ (Fin d) := -(2⁻¹ : ℝ) • a
  refine ⟨c, ?_⟩
  have hsymU : ∀ x ∈ U, c + (c - x) ∈ U := by
    intro x hx
    have hx' : e x ∈ U' := ⟨x, hx, rfl⟩
    have hmem : a' + e x ∈ (fun y => -y) '' U' := by
      rw [ha']
      exact ⟨e x, hx', rfl⟩
    rcases hmem with ⟨y', ⟨y, hy, rfl⟩, hy'⟩
    have hlin : a + x = -y := by
      apply e.injective
      simpa [a, map_add, map_neg, e.apply_symm_apply] using hy'.symm
    have hcx : c + (c - x) = y := by
      have h2c : c + c = -a := by
        simp [c]
        module
      have : c + (c - x) = (c + c) - x := by abel
      rw [this, h2c]
      have hy2 : y = -a - x := by
        have := congrArg Neg.neg hlin
        simpa [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using this.symm
      exact hy2.symm
    rw [hcx]
    exact hy
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => c + (c - x)) :=
    continuous_const.add (continuous_const.sub continuous_id)
  intro x hx
  have hxcl : x ∈ closure U := hcl_eq.symm ▸ hx
  have himg : c + (c - x) ∈ (fun y => c + (c - y)) '' closure U := ⟨x, hxcl, rfl⟩
  have hsub : (fun y => c + (c - y)) '' closure U ⊆ closure ((fun y => c + (c - y)) '' U) :=
    image_closure_subset_closure_image hcont
  have hsub2 : closure ((fun y => c + (c - y)) '' U) ⊆ P := by
    refine closure_minimal ?_ hP_closed
    rintro _ ⟨y, hy, rfl⟩
    exact interior_subset (hsymU y hy)
  exact hsub2 (hsub himg)
