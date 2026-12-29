import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2

-- Step PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H2.R1.H1.R2
-- Credit: @ordinarybob
-- H1 := ∀ n : ℕ, let Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1; ∀ (p : Y) (f : Y ≃ₜ Y), (∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f y)) → ∃ d : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y, ⇑d =ᶠ[𝓝 p] ⇑f

namespace PoincareSphereGermExt

open scoped Manifold ContDiff EuclideanGeometry RealInnerProductSpace
open Set Filter Topology Metric OpenPartialHomeomorph

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sph (n : ℕ) := Metric.sphere (0 : Eucl (n + 1)) 1

/- ### Part 1: Universal derivative bound for `Real.smoothTransition` -/

private lemma smoothTransition_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))

private lemma smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const, norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · exact (hC₀ t ⟨le_of_not_gt h0, le_of_not_gt h1⟩).trans (le_max_left _ _)

/- ### Part 2: Global Euclidean diffeomorphism criterion -/

private noncomputable def continuousLinearEquivOfNormLower {n : ℕ}
    (L : Eucl n →L[ℝ] Eucl n) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : Eucl n, c * ‖v‖ ≤ ‖L v‖) : Eucl n ≃L[ℝ] Eucl n := by
  have hinj : Function.Injective L.toLinearMap := by
    intro u v huv
    have h0 : L (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr huv
    have hle := hlow (u - v)
    rw [h0, norm_zero] at hle
    have hn : ‖u - v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u - v)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hsurj : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv

private lemma continuousLinearEquivOfNormLower_toCLM {n : ℕ}
    (L : Eucl n →L[ℝ] Eucl n) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : Eucl n, c * ‖v‖ ≤ ‖L v‖) :
    (continuousLinearEquivOfNormLower L hc hlow).toContinuousLinearMap = L := by
  ext v
  rfl

private noncomputable def diffeoOfBijectiveInvertible {n : ℕ}
    (F : Eucl n → Eucl n) (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hbij : Function.Bijective F)
    (hinv : ∀ x : Eucl n, ∃ A : Eucl n ≃L[ℝ] Eucl n, HasFDerivAt F A.toContinuousLinearMap x) :
    Eucl n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Eucl n := by
  let e : Eucl n ≃ Eucl n := Equiv.ofBijective F hbij
  have hsymm : ContDiff ℝ (∞ : WithTop ℕ∞) e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set x := e.symm y
    have hFx : F x = y := e.apply_symm_apply y
    obtain ⟨A, hA⟩ := hinv x
    have hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) F x := hF.contDiffAt
    have hne : ((∞ : WithTop ℕ∞) ≠ 0) := by simp
    have hloc : ContDiffAt ℝ (∞ : WithTop ℕ∞) (hf.localInverse hA hne) (F x) :=
      hf.to_localInverse hA hne
    have hright : ∀ᶠ z in 𝓝 (F x), F (hf.localInverse hA hne z) = z :=
      (hf.hasStrictFDerivAt' hA hne).eventually_right_inverse
    rw [hFx] at hloc hright
    apply hloc.congr_of_eventuallyEq
    filter_upwards [hright] with z hz
    apply hbij.1
    rw [hz]
    exact e.apply_symm_apply z
  exact ⟨e, contMDiff_iff_contDiff.mpr hF, contMDiff_iff_contDiff.mpr hsymm⟩

/- ### Part 3: Flattening a smooth germ at 0 to its linear part -/

private lemma norm_sq_contDiff {n : ℕ} :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Eucl n => ‖x‖ ^ 2) := by
  have h : (fun x : Eucl n => ‖x‖ ^ 2) = fun x => ⟪x, x⟫ := by
    funext x
    exact (real_inner_self_eq_norm_sq x).symm
  rw [h]
  exact contDiff_id.inner ℝ contDiff_id

private lemma hasFDerivAt_norm_sq {n : ℕ} (x : Eucl n) :
    HasFDerivAt (fun y : Eucl n => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have heq : (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x := by
    ext v
    simp [two_smul, two_mul]
  rwa [heq] at h

private lemma flatten_germ {n : ℕ} (g : Eucl n → Eucl n)
    (hg0 : g 0 = 0) (hg : ∀ᶠ x in 𝓝 (0 : Eucl n), ContDiffAt ℝ (∞ : WithTop ℕ∞) g x)
    (A : Eucl n ≃L[ℝ] Eucl n) (hA : HasFDerivAt g A.toContinuousLinearMap 0) :
    ∃ k : Eucl n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Eucl n,
      (⇑k =ᶠ[𝓝 (0 : Eucl n)] fun x => A.symm (g x)) ∧
      (∀ x : Eucl n, 1 ≤ ‖x‖ → k x = x) := by
  let φ : Eucl n → Eucl n := fun x => A.symm (g x) - x
  have hφ0 : φ 0 = 0 := by simp [φ, hg0]
  have hU₁_ev : ∀ᶠ x in 𝓝 (0 : Eucl n), ContDiffAt ℝ (∞ : WithTop ℕ∞) φ x := by
    filter_upwards [hg] with x hgx
    exact (A.symm.contDiff.contDiffAt.comp x hgx).sub contDiffAt_id
  have hφ_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) φ 0 := hU₁_ev.self_of_nhds
  have hφ_fd : HasFDerivAt φ (0 : Eucl n →L[ℝ] Eucl n) 0 := by
    have h1 : HasFDerivAt (fun x => A.symm (g x))
        (A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap) 0 :=
      A.symm.hasFDerivAt.comp 0 hA
    have h2 : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (Eucl n) := by
      ext v
      simp
    rw [h2] at h1
    simpa [φ] using h1.fun_sub (hasFDerivAt_id (0 : Eucl n))
  obtain ⟨C, hCpos, hC⟩ := smoothTransition_deriv_bound
  set η : ℝ := 1 / (4 * (1 + 4 * C))
  have hηpos : 0 < η := by positivity

  have hcont_fd : ContinuousAt (fderiv ℝ φ) 0 := by
    have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) φ 0 := hφ_cd.of_le (by simp)
    exact hcd1.continuousAt_fderiv (by simp)
  have hfd0 : fderiv ℝ φ 0 = 0 := hφ_fd.fderiv
  have hU₂_nhds : {x : Eucl n | ‖fderiv ℝ φ x‖ ≤ η} ∈ 𝓝 (0 : Eucl n) := by
    have hball : Metric.closedBall (0 : Eucl n →L[ℝ] Eucl n) η ∈ 𝓝 (fderiv ℝ φ 0) := by
      rw [hfd0]
      exact Metric.closedBall_mem_nhds 0 hηpos
    filter_upwards [hcont_fd.preimage_mem_nhds hball] with x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁_ev hU₂_nhds)
  set r : ℝ := min 1 (ρ / 2)
  have hrpos : 0 < r := lt_min zero_lt_one (half_pos hρpos)
  have hr1 : r ≤ 1 := min_le_left _ _
  have h2r : r < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρpos)
  let ψ : Eucl n → ℝ := fun x => Real.smoothTransition (2 - 2 * ‖x‖ ^ 2 / r ^ 2)
  have hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ := by
    apply smoothTransition_contDiff.comp
    exact contDiff_const.sub ((contDiff_const.mul norm_sq_contDiff).div_const _)
  have hψ_one : ∀ x : Eucl n, ‖x‖ ≤ r / 2 → ψ x = 1 := by
    intro x hx
    apply Real.smoothTransition.one_of_one_le
    have hsq : ‖x‖ ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [norm_nonneg x]
    have hdiv : 2 * ‖x‖ ^ 2 / r ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hrpos)]
      nlinarith
    linarith
  have hψ_zero : ∀ x : Eucl n, r ≤ ‖x‖ → ψ x = 0 := by
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : r ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hdiv : 2 ≤ 2 * ‖x‖ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hrpos)]
      nlinarith
    linarith
  have hψ_fd_norm : ∀ x : Eucl n, ‖x‖ ≤ r → ‖fderiv ℝ ψ x‖ ≤ 4 * C / r := by
    intro x hx
    set s : ℝ := 2 - 2 * ‖x‖ ^ 2 / r ^ 2
    have hinner : HasFDerivAt (fun y : Eucl n => 2 - 2 * ‖y‖ ^ 2 / r ^ 2)
        ((-(4 / r ^ 2)) • innerSL ℝ x) x := by
      have h1 : HasFDerivAt (fun y : Eucl n => (2 / r ^ 2) * ‖y‖ ^ 2)
          ((2 / r ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x :=
        (hasFDerivAt_norm_sq x).const_mul (2 / r ^ 2)
      have h2 : HasFDerivAt (fun y : Eucl n => 2 - (2 / r ^ 2) * ‖y‖ ^ 2)
          (0 - (2 / r ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x :=
        (hasFDerivAt_const (2 : ℝ) x).fun_sub h1
      have hfeq : (fun y : Eucl n => 2 - (2 / r ^ 2) * ‖y‖ ^ 2) =
          (fun y : Eucl n => 2 - 2 * ‖y‖ ^ 2 / r ^ 2) := by
        funext y; ring
      have hdeq : (0 - (2 / r ^ 2) • ((2 : ℝ) • innerSL ℝ x)) =
          (-(4 / r ^ 2)) • innerSL ℝ x := by
        ext v
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      rwa [hfeq, hdeq] at h2
    have houter : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) s).hasDerivAt
    have hcomp : HasFDerivAt ψ (deriv Real.smoothTransition s • ((-(4 / r ^ 2)) • innerSL ℝ x)) x := by
      simpa [ψ, Function.comp_def] using houter.comp_hasFDerivAt x hinner
    rw [hcomp.fderiv]
    calc ‖deriv Real.smoothTransition s • ((-(4 / r ^ 2)) • innerSL ℝ x)‖
        = ‖deriv Real.smoothTransition s‖ * (‖-(4 / r ^ 2)‖ * ‖innerSL ℝ x‖) := by
          rw [norm_smul, norm_smul]
      _ ≤ C * ((4 / r ^ 2) * ‖x‖) := by
          have h1 := hC s
          have h2 : ‖-(4 / r ^ 2)‖ = 4 / r ^ 2 := by
            rw [norm_neg, Real.norm_of_nonneg (by positivity)]
          have h3 : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
            rw [innerSL_apply_norm]
          rw [h2]
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
            (by positivity) hCpos.le
      _ ≤ 4 * C / r := by
          have hxr : 4 / r ^ 2 * ‖x‖ ≤ 4 / r := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hrpos) hrpos]
            nlinarith
          have hmul : C * (4 / r ^ 2 * ‖x‖) ≤ C * (4 / r) :=
            mul_le_mul_of_nonneg_left hxr hCpos.le
          calc C * (4 / r ^ 2 * ‖x‖) ≤ C * (4 / r) := hmul
            _ = 4 * C / r := by ring
  let u : Eucl n → Eucl n := fun x => ψ x • φ x
  have hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < ρ
    · have hmem : x ∈ Metric.ball (0 : Eucl n) ρ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact hψ_cd.contDiffAt.smul ((hρsub hmem).1)
    · have hopen : IsOpen {y : Eucl n | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hrx : r < ‖x‖ := lt_of_lt_of_le h2r (le_of_not_gt hx)
      apply (contDiffAt_const (c := (0 : Eucl n))).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hrx] with y hy
      simp [u, hψ_zero y hy.le]
  have hu_fd_bound : ∀ x : Eucl n, ‖fderiv ℝ u x‖ ≤ 1 / 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ r
    · have hmem_closed : ∀ y ∈ Metric.closedBall (0 : Eucl n) r, y ∈ Metric.ball (0 : Eucl n) ρ := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hy h2r
      have hφ_diff_ball : ∀ y ∈ Metric.closedBall (0 : Eucl n) r, DifferentiableAt ℝ φ y := fun y hy =>
        have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) φ y := (hρsub (hmem_closed y hy)).1
        hcd.differentiableAt (by simp)
      have hφ_norm : ‖φ x‖ ≤ η * r := by
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hφ_diff_ball
          (fun y hy => (hρsub (hmem_closed y hy)).2) (convex_closedBall 0 r)
          (Metric.mem_closedBall_self hrpos.le)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
        rw [hφ0, sub_zero, sub_zero] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_left hx hηpos.le)
      have hψ_diff : DifferentiableAt ℝ ψ x :=
        hψ_cd.differentiable (by simp) x
      have hφ_diff : DifferentiableAt ℝ φ x :=
        hφ_diff_ball x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      have hfd_u : HasFDerivAt u
          (ψ x • fderiv ℝ φ x + (fderiv ℝ ψ x).smulRight (φ x)) x :=
        hψ_diff.hasFDerivAt.fun_smul hφ_diff.hasFDerivAt
      rw [hfd_u.fderiv]
      have h1 : ‖(fderiv ℝ ψ x).smulRight (φ x)‖ ≤ (4 * C / r) * (η * r) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hψ_fd_norm x hx) hφ_norm (norm_nonneg _) (by positivity)
      have h2 : ‖ψ x • fderiv ℝ φ x‖ ≤ 1 * η := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_mul (Real.smoothTransition.le_one _)
          (hρsub (hmem_closed x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))).2
          (norm_nonneg _) zero_le_one
      have hcancel : (4 * C / r) * (η * r) = 4 * C * η := by
        field_simp [hrpos.ne']
      have hsum : 4 * C * η + 1 * η = 1 / 4 := by
        dsimp only [η]
        field_simp [show (1 + 4 * C : ℝ) ≠ 0 by positivity]
        ring
      calc ‖ψ x • fderiv ℝ φ x + (fderiv ℝ ψ x).smulRight (φ x)‖
          ≤ ‖ψ x • fderiv ℝ φ x‖ + ‖(fderiv ℝ ψ x).smulRight (φ x)‖ := norm_add_le _ _
        _ ≤ 1 * η + (4 * C / r) * (η * r) := add_le_add h2 h1
        _ = 1 / 4 := by rw [hcancel]; linarith
        _ ≤ 1 / 2 := by norm_num
    · have hopen : IsOpen {y : Eucl n | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hrx : r < ‖x‖ := lt_of_not_ge hx
      have hev : u =ᶠ[𝓝 x] fun _ => (0 : Eucl n) := by
        filter_upwards [hopen.mem_nhds hrx] with y hy
        simp [u, hψ_zero y hy.le]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  have hu_lip : LipschitzWith (1 / 2 : NNReal) u := by
    have hudiff : Differentiable ℝ u := hu_cd.differentiable (by simp)
    apply lipschitzWith_of_nnnorm_fderiv_le hudiff
    intro x
    exact_mod_cast hu_fd_bound x
  let F : Eucl n → Eucl n := fun x => x + u x
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := contDiff_id.add hu_cd
  have hF_bij : Function.Bijective F := by
    constructor
    · intro x y hxy
      have hsub : x - y = -(u x - u y) := by
        have h1 : (x - y) + (u x - u y) = 0 := by
          have : x + u x = y + u y := hxy
          rw [sub_add_sub_comm, sub_eq_zero]
          exact this
        exact eq_neg_of_add_eq_zero_left h1
      have hlip : ‖u x - u y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
        have := hu_lip.dist_le_mul x y
        simpa [dist_eq_norm] using this
      have hnorm : ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
        calc ‖x - y‖ = ‖-(u x - u y)‖ := congrArg norm hsub
          _ = ‖u x - u y‖ := norm_neg _
          _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := hlip
      have h0 : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    · intro y
      let T : Eucl n → Eucl n := fun x => y - u x
      have hT : ContractingWith (1 / 2 : NNReal) T := by
        refine ⟨by norm_num, ?_⟩
        intro x₁ x₂
        have h1 := hu_lip x₂ x₁
        rw [edist_comm x₂ x₁] at h1
        simpa [T, edist_eq_enorm_sub, sub_sub_sub_cancel_left] using h1
      refine ⟨hT.fixedPoint T, ?_⟩
      have hfix : y - u (hT.fixedPoint T) = hT.fixedPoint T := hT.fixedPoint_isFixedPt
      change hT.fixedPoint T + u (hT.fixedPoint T) = y
      calc hT.fixedPoint T + u (hT.fixedPoint T)
          = (y - u (hT.fixedPoint T)) + u (hT.fixedPoint T) :=
            congrArg (· + u (hT.fixedPoint T)) hfix.symm
        _ = y := sub_add_cancel _ _
  have hF_inv : ∀ x : Eucl n, ∃ B : Eucl n ≃L[ℝ] Eucl n, HasFDerivAt F B.toContinuousLinearMap x := by
    intro x
    have hu_diff : DifferentiableAt ℝ u x :=
      hu_cd.differentiable (by simp) x
    set L : Eucl n →L[ℝ] Eucl n := ContinuousLinearMap.id ℝ (Eucl n) + fderiv ℝ u x
    have hL : HasFDerivAt F L x := (hasFDerivAt_id x).add hu_diff.hasFDerivAt
    have hlow : ∀ v : Eucl n, (1 / 2 : ℝ) * ‖v‖ ≤ ‖L v‖ := by
      intro v
      have h1 : ‖fderiv ℝ u x v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hu_fd_bound x) (norm_nonneg v))
      have h2 : ‖v‖ - ‖fderiv ℝ u x v‖ ≤ ‖v + fderiv ℝ u x v‖ := by
        have := norm_sub_norm_le v (-(fderiv ℝ u x v))
        simpa [sub_neg_eq_add, norm_neg] using this
      change (1 / 2 : ℝ) * ‖v‖ ≤ ‖v + fderiv ℝ u x v‖
      linarith
    refine ⟨continuousLinearEquivOfNormLower L (by norm_num) hlow, ?_⟩
    rw [continuousLinearEquivOfNormLower_toCLM]
    exact hL
  refine ⟨diffeoOfBijectiveInvertible F hF_cd hF_bij hF_inv, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Eucl n) (half_pos hrpos)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    change x + ψ x • (A.symm (g x) - x) = A.symm (g x)
    rw [hψ_one x hx.le, one_smul]
    abel
  · intro x hx
    change x + ψ x • φ x = x
    rw [hψ_zero x (hr1.trans hx), zero_smul, add_zero]

/- ### Part 4: Polar decomposition and radial interpolation to an orthogonal map -/

private lemma polar_decomposition {n : ℕ} (A : Eucl n ≃L[ℝ] Eucl n) :
    ∃ (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (P : Eucl n →L[ℝ] Eucl n) (c : ℝ),
      0 < c ∧
      (∀ x : Eucl n, A x = O (P x)) ∧
      (∀ x : Eucl n, c * ‖x‖ ^ 2 ≤ ⟪P x, x⟫) := by
  let T : Eucl n →ₗ[ℝ] Eucl n := LinearMap.adjoint A.toLinearMap ∘ₗ A.toLinearMap
  have hTsym : T.IsSymmetric := by
    intro x y
    change ⟪LinearMap.adjoint A.toLinearMap (A x), y⟫ = ⟪x, LinearMap.adjoint A.toLinearMap (A y)⟫
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    rfl
  have hfin : Module.finrank ℝ (Eucl n) = n := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin n) ℝ (Eucl n) := hTsym.eigenvectorBasis hfin
  let μ : Fin n → ℝ := hTsym.eigenvalues hfin
  have hμ_pos : ∀ i : Fin n, 0 < μ i := by
    intro i
    have hnorm1 : ‖e i‖ = 1 := e.orthonormal.1 i
    have hne : e i ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hAne : A (e i) ≠ 0 := fun h0 => hne (A.injective (h0.trans (map_zero A).symm))
    have hinner : ⟪T (e i), e i⟫ = ‖A (e i)‖ ^ 2 := by
      change ⟪LinearMap.adjoint A.toLinearMap (A (e i)), e i⟫ = _
      rw [LinearMap.adjoint_inner_left]
      exact real_inner_self_eq_norm_sq (A (e i))
    have heig : T (e i) = μ i • e i := hTsym.apply_eigenvectorBasis hfin i
    rw [heig, inner_smul_left, real_inner_self_eq_norm_sq, hnorm1] at hinner
    simp only [conj_trivial, one_pow, mul_one] at hinner
    rw [hinner]
    exact sq_pos_of_pos (norm_pos_iff.mpr hAne)
  let Plin : Eucl n →ₗ[ℝ] Eucl n :=
    { toFun := fun x => e.repr.symm (WithLp.toLp 2 (fun i => Real.sqrt (μ i) * e.repr x i))
      map_add' := fun x y => by
        apply e.repr.injective
        ext i
        simp [mul_add]
      map_smul' := fun r x => by
        apply e.repr.injective
        ext i
        simp [mul_left_comm] }
  let P : Eucl n →L[ℝ] Eucl n := Plin.toContinuousLinearMap
  have hP_repr : ∀ (x : Eucl n) (i : Fin n), e.repr (P x) i = Real.sqrt (μ i) * e.repr x i := by
    intro x i
    change e.repr (e.repr.symm (WithLp.toLp 2 (fun j => Real.sqrt (μ j) * e.repr x j))) i = _
    simp
  have hP_norm_eq : ∀ x : Eucl n, ‖P x‖ = ‖A x‖ := by
    intro x
    have h1 : ‖P x‖ ^ 2 = ∑ i : Fin n, μ i * (e.repr x i) ^ 2 := by
      rw [← e.repr.norm_map (P x), EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      change ‖e.repr (P x) i‖ ^ 2 = μ i * (e.repr x i) ^ 2
      rw [hP_repr, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμ_pos i).le]
    have h2 : ‖A x‖ ^ 2 = ∑ i : Fin n, μ i * (e.repr x i) ^ 2 := by
      have hAT : ‖A x‖ ^ 2 = ⟪T x, x⟫ := by
        change ‖A x‖ ^ 2 = ⟪LinearMap.adjoint A.toLinearMap (A x), x⟫
        rw [LinearMap.adjoint_inner_left]
        exact (real_inner_self_eq_norm_sq (A x)).symm
      rw [hAT, ← e.repr.inner_map_map (T x) x, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      apply Finset.sum_congr rfl
      intro i _
      have hTe : e.repr (T x) i = μ i * e.repr x i := by
        simpa [e, μ] using hTsym.eigenvectorBasis_apply_self_apply hfin x i
      change e.repr x i * e.repr (T x) i = μ i * e.repr x i ^ 2
      rw [hTe]
      ring
    have hsq : ‖P x‖ ^ 2 = ‖A x‖ ^ 2 := h1.trans h2.symm
    nlinarith [norm_nonneg (P x), norm_nonneg (A x)]
  have hP_inj : Function.Injective P.toLinearMap := by
    intro x y hxy
    have h0 : ‖P (x - y)‖ = 0 := by
      have : P (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
      rw [this, norm_zero]
    rw [hP_norm_eq, norm_eq_zero, map_sub, sub_eq_zero] at h0
    exact A.injective h0
  have hP_surj : Function.Surjective P.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hP_inj
  let Pequiv : Eucl n ≃ₗ[ℝ] Eucl n := LinearEquiv.ofBijective P.toLinearMap ⟨hP_inj, hP_surj⟩
  let Olin : Eucl n ≃ₗ[ℝ] Eucl n := Pequiv.symm.trans A.toLinearEquiv
  let O : Eucl n ≃ₗᵢ[ℝ] Eucl n :=
    { toLinearEquiv := Olin
      norm_map' := fun y => by
        change ‖A (Pequiv.symm y)‖ = ‖y‖
        rw [← hP_norm_eq]
        exact congrArg norm (Pequiv.apply_symm_apply y) }
  have hAO : ∀ x : Eucl n, A x = O (P x) := by
    intro x
    change A x = A (Pequiv.symm (Pequiv x))
    rw [Pequiv.symm_apply_apply]
  have hpos : ∃ c : ℝ, 0 < c ∧ ∀ x : Eucl n, c * ‖x‖ ^ 2 ≤ ⟪P x, x⟫ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, zero_lt_one, fun x => ?_⟩
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      set c : ℝ := Finset.univ.inf' hne (fun i => Real.sqrt (μ i))
      have hc : 0 < c := by
        rw [Finset.lt_inf'_iff]
        intro i _
        exact Real.sqrt_pos.mpr (hμ_pos i)
      refine ⟨c, hc, fun x => ?_⟩
      have hinner : ⟪P x, x⟫ = ∑ i : Fin n, Real.sqrt (μ i) * (e.repr x i) ^ 2 := by
        rw [← e.repr.inner_map_map (P x) x, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        apply Finset.sum_congr rfl
        intro i _
        rw [hP_repr]
        ring
      have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, (e.repr x i) ^ 2 := by
        rw [← e.repr.norm_map x, EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.norm_eq_abs, sq_abs]
      rw [hinner, hnorm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hci : c ≤ Real.sqrt (μ i) := Finset.inf'_le _ (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)
  obtain ⟨c, hc, hP_pos⟩ := hpos
  exact ⟨O, P, c, hc, hAO, hP_pos⟩

private lemma deform_posdef_to_id {n : ℕ} (P : Eucl n →L[ℝ] Eucl n)
    {c : ℝ} (hc : 0 < c) (hP : ∀ v : Eucl n, c * ‖v‖ ^ 2 ≤ ⟪P v, v⟫) :
    ∃ (R : ℝ) (h : Eucl n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Eucl n),
      1 ≤ R ∧
      (∀ x : Eucl n, ‖x‖ ≤ 1 → h x = P x) ∧
      (∀ x : Eucl n, R ≤ ‖x‖ → h x = x) := by
  obtain ⟨C, hCpos, hC⟩ := smoothTransition_deriv_bound
  set c₀ : ℝ := min c 1
  have hc₀ : 0 < c₀ := lt_min hc zero_lt_one
  set M : ℝ := ‖ContinuousLinearMap.id ℝ (Eucl n) - P‖
  set L : ℝ := max 1 (4 * C * (M + 1) / c₀)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let χ : Eucl n → ℝ := fun x =>
    Real.smoothTransition ((Real.log (‖x‖ ^ 2 + 1) - Real.log 2) / L)
  have hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ := by
    apply smoothTransition_contDiff.comp
    apply ContDiff.div_const
    apply ContDiff.sub _ contDiff_const
    exact (norm_sq_contDiff.add contDiff_const).log (fun x => by positivity)
  have hχ_zero : ∀ x : Eucl n, ‖x‖ ≤ 1 → χ x = 0 := by
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hLpos.le
    have h1 : ‖x‖ ^ 2 + 1 ≤ 2 := by nlinarith [norm_nonneg x]
    have h2 : Real.log (‖x‖ ^ 2 + 1) ≤ Real.log 2 := Real.log_le_log (by positivity) h1
    linarith
  set R : ℝ := Real.sqrt (2 * Real.exp L)
  have hR1 : 1 ≤ R := by
    have hexp : 1 ≤ Real.exp L := Real.one_le_exp hLpos.le
    have h2 : (1 : ℝ) ≤ 2 * Real.exp L := by linarith
    exact Real.one_le_sqrt.mpr h2
  have hχ_one : ∀ x : Eucl n, R ≤ ‖x‖ → χ x = 1 := by
    intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hLpos, one_mul]
    have hsq : 2 * Real.exp L ≤ ‖x‖ ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hx
      rw [Real.mul_self_sqrt (by positivity), ← sq] at this
      exact this
    have hlog : Real.log (2 * Real.exp L) ≤ Real.log (‖x‖ ^ 2 + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp] at hlog
    linarith
  have hχ_fd_bound : ∀ x : Eucl n, ‖fderiv ℝ χ x‖ * ‖x‖ ≤ 2 * C / L := by
    intro x
    set s : ℝ := (Real.log (‖x‖ ^ 2 + 1) - Real.log 2) / L
    have hden_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
    have hinner : HasFDerivAt (fun y : Eucl n => (Real.log (‖y‖ ^ 2 + 1) - Real.log 2) / L)
        ((2 / (L * (‖x‖ ^ 2 + 1))) • innerSL ℝ x) x := by
      have h1 : HasFDerivAt (fun y : Eucl n => ‖y‖ ^ 2 + 1) ((2 : ℝ) • innerSL ℝ x) x := by
        simpa using (hasFDerivAt_norm_sq x).fun_add (hasFDerivAt_const (1 : ℝ) x)
      have h2 : HasFDerivAt (fun y : Eucl n => Real.log (‖y‖ ^ 2 + 1))
          ((‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hden_pos.ne').comp_hasFDerivAt x h1
      have h3 : HasFDerivAt (fun y : Eucl n => L⁻¹ * (Real.log (‖y‖ ^ 2 + 1) - Real.log 2))
          (L⁻¹ • (((‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) - 0)) x :=
        (h2.fun_sub (hasFDerivAt_const (Real.log 2) x)).const_mul L⁻¹
      have hfeq : (fun y : Eucl n => L⁻¹ * (Real.log (‖y‖ ^ 2 + 1) - Real.log 2)) =
          (fun y : Eucl n => (Real.log (‖y‖ ^ 2 + 1) - Real.log 2) / L) := by
        funext y; rw [div_eq_inv_mul]
      have hdeq : L⁻¹ • (((‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) - 0) =
          (2 / (L * (‖x‖ ^ 2 + 1))) • innerSL ℝ x := by
        ext v
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        field_simp [hLpos.ne', hden_pos.ne']
        ring
      rwa [hfeq, hdeq] at h3
    have houter : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) s).hasDerivAt
    have hcomp : HasFDerivAt χ
        (deriv Real.smoothTransition s • ((2 / (L * (‖x‖ ^ 2 + 1))) • innerSL ℝ x)) x := by
      simpa [χ, Function.comp_def] using houter.comp_hasFDerivAt x hinner
    rw [hcomp.fderiv]
    have hfrac : 2 / (L * (‖x‖ ^ 2 + 1)) * ‖x‖ * ‖x‖ ≤ 2 / L := by
      have hle : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + 1 := by linarith
      have : 2 / (L * (‖x‖ ^ 2 + 1)) * ‖x‖ * ‖x‖ = (2 / L) * (‖x‖ ^ 2 / (‖x‖ ^ 2 + 1)) := by
        field_simp [hLpos.ne', hden_pos.ne']
      rw [this]
      have hratio : ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) ≤ 1 := (div_le_one hden_pos).mpr hle
      nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hLpos.le]
    calc ‖deriv Real.smoothTransition s • ((2 / (L * (‖x‖ ^ 2 + 1))) • innerSL ℝ x)‖ * ‖x‖
        = ‖deriv Real.smoothTransition s‖ * (‖2 / (L * (‖x‖ ^ 2 + 1))‖ * ‖innerSL ℝ x‖ * ‖x‖) := by
          rw [norm_smul, norm_smul]
          ring
      _ ≤ C * (2 / (L * (‖x‖ ^ 2 + 1)) * ‖x‖ * ‖x‖) := by
          have hnn : 0 ≤ 2 / (L * (‖x‖ ^ 2 + 1)) := by positivity
          rw [Real.norm_of_nonneg hnn, innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_right (hC s) (by positivity)
      _ ≤ C * (2 / L) := mul_le_mul_of_nonneg_left hfrac hCpos.le
      _ = 2 * C / L := by ring
  let F : Eucl n → Eucl n := fun x => P x + χ x • (x - P x)
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F :=
    P.contDiff.add (hχ_cd.smul (contDiff_id.sub P.contDiff))
  have hF_coercive : ∀ (x v : Eucl n), (c₀ / 2) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ F x v, v⟫ := by
    intro x v
    have hχ_diff : DifferentiableAt ℝ χ x :=
      hχ_cd.differentiable (by simp) x
    have hsub_fd : HasFDerivAt (fun y : Eucl n => y - P y)
        (ContinuousLinearMap.id ℝ (Eucl n) - P) x :=
      (hasFDerivAt_id x).fun_sub P.hasFDerivAt
    have hF_fd : HasFDerivAt F
        (P + (χ x • (ContinuousLinearMap.id ℝ (Eucl n) - P) +
          (fderiv ℝ χ x).smulRight (x - P x))) x :=
      P.hasFDerivAt.fun_add (hχ_diff.hasFDerivAt.fun_smul hsub_fd)
    rw [hF_fd.fderiv]
    set t := χ x
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
    have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
    have hmain : c₀ * ‖v‖ ^ 2 ≤ ⟪(1 - t) • P v + t • v, v⟫ := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have h1 : (1 - t) * (c₀ * ‖v‖ ^ 2) ≤ (1 - t) * ⟪P v, v⟫ :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)) (hP v))
          (by linarith)
      have h2 : t * (c₀ * ‖v‖ ^ 2) ≤ t * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [min_le_right c 1, sq_nonneg ‖v‖]) ht0
      linarith
    have hrem_norm : ‖(fderiv ℝ χ x v) • (x - P x)‖ ≤ (c₀ / 2) * ‖v‖ := by
      have h1 : ‖fderiv ℝ χ x v‖ ≤ ‖fderiv ℝ χ x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      have h2 : ‖x - P x‖ ≤ M * ‖x‖ := by
        simpa [M] using ContinuousLinearMap.le_opNorm (ContinuousLinearMap.id ℝ (Eucl n) - P) x
      have h3 : (2 * C / L) * M ≤ c₀ / 2 := by
        have hLge : 4 * C * (M + 1) / c₀ ≤ L := le_max_right _ _
        have hMnn : 0 ≤ M := norm_nonneg _
        rw [div_le_iff₀ hc₀] at hLge
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      calc ‖(fderiv ℝ χ x v) • (x - P x)‖
          = ‖fderiv ℝ χ x v‖ * ‖x - P x‖ := norm_smul _ _
        _ ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * (M * ‖x‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (‖fderiv ℝ χ x‖ * ‖x‖) * M * ‖v‖ := by ring
        _ ≤ (2 * C / L) * M * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hχ_fd_bound x) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ (c₀ / 2) * ‖v‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have hrem_inner : -(c₀ / 2 * ‖v‖ ^ 2) ≤ ⟪(fderiv ℝ χ x v) • (x - P x), v⟫ := by
      have hcs : |⟪(fderiv ℝ χ x v) • (x - P x), v⟫| ≤
          ‖(fderiv ℝ χ x v) • (x - P x)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have hle : ‖(fderiv ℝ χ x v) • (x - P x)‖ * ‖v‖ ≤ (c₀ / 2) * ‖v‖ ^ 2 := by
        calc ‖(fderiv ℝ χ x v) • (x - P x)‖ * ‖v‖
            ≤ ((c₀ / 2) * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hrem_norm (norm_nonneg _)
          _ = (c₀ / 2) * ‖v‖ ^ 2 := by ring
      linarith [(abs_le.mp (hcs.trans hle)).1]
    have hsplit : (P + (χ x • (ContinuousLinearMap.id ℝ (Eucl n) - P) +
        (fderiv ℝ χ x).smulRight (x - P x))) v =
        ((1 - t) • P v + t • v) + (fderiv ℝ χ x v) • (x - P x) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, sub_smul, one_smul, smul_sub, t]
      abel
    rw [hsplit, inner_add_left]
    linarith
  have hF_inv : ∀ x : Eucl n, ∃ B : Eucl n ≃L[ℝ] Eucl n, HasFDerivAt F B.toContinuousLinearMap x := by
    intro x
    have hdiff : DifferentiableAt ℝ F x :=
      hF_cd.differentiable (by simp) x
    have hlow : ∀ v : Eucl n, (c₀ / 2) * ‖v‖ ≤ ‖fderiv ℝ F x v‖ := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have h1 := hF_coercive x v
        have h2 : ⟪fderiv ℝ F x v, v⟫ ≤ ‖fderiv ℝ F x v‖ * ‖v‖ := real_inner_le_norm _ _
        nlinarith
    refine ⟨continuousLinearEquivOfNormLower (fderiv ℝ F x) (half_pos hc₀) hlow, ?_⟩
    rw [continuousLinearEquivOfNormLower_toCLM]
    exact hdiff.hasFDerivAt
  have hF_dist : ∀ a b : Eucl n, (c₀ / 2) * ‖b - a‖ ≤ ‖F b - F a‖ := by
    intro a b
    let γ : ℝ → Eucl n := fun s => a + s • (b - a)
    let ψs : ℝ → ℝ := fun s => ⟪F (γ s), b - a⟫ - (c₀ / 2) * ‖b - a‖ ^ 2 * s
    have hψs_deriv : ∀ s : ℝ, HasDerivAt ψs
        (⟪fderiv ℝ F (γ s) (b - a), b - a⟫ - (c₀ / 2) * ‖b - a‖ ^ 2) s := by
      intro s
      have hγ : HasDerivAt γ (b - a) s := by
        simpa [γ] using (hasDerivAt_const s a).fun_add ((hasDerivAt_id s).smul_const (b - a))
      have hFγ : HasDerivAt (fun t => F (γ t)) (fderiv ℝ F (γ s) (b - a)) s :=
        (hF_cd.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
      have h1 : HasDerivAt (fun t => ⟪F (γ t), b - a⟫) (⟪fderiv ℝ F (γ s) (b - a), b - a⟫) s := by
        simpa using hFγ.inner ℝ (hasDerivAt_const s (b - a))
      have h2 : HasDerivAt (fun t => (c₀ / 2) * ‖b - a‖ ^ 2 * t) ((c₀ / 2) * ‖b - a‖ ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul ((c₀ / 2) * ‖b - a‖ ^ 2)
      exact h1.sub h2
    have hmono : Monotone ψs := by
      apply monotone_of_deriv_nonneg (fun s => (hψs_deriv s).differentiableAt)
      intro s
      rw [(hψs_deriv s).deriv]
      linarith [hF_coercive (γ s) (b - a)]
    have h01 := hmono (show (0 : ℝ) ≤ 1 by norm_num)
    simp only [ψs, γ, zero_smul, add_zero, one_smul, add_sub_cancel, mul_zero, sub_zero, mul_one] at h01
    have hinner : (c₀ / 2) * ‖b - a‖ ^ 2 ≤ ⟪F b - F a, b - a⟫ := by
      rw [inner_sub_left]
      linarith
    have hcs : ⟪F b - F a, b - a⟫ ≤ ‖F b - F a‖ * ‖b - a‖ := real_inner_le_norm _ _
    by_cases hba : b - a = 0
    · simp [hba]
    · have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hba
      nlinarith
  have hF_bij : Function.Bijective F := by
    constructor
    · intro a b hab
      have hle := hF_dist a b
      rw [hab, sub_self, norm_zero] at hle
      have h0 : ‖b - a‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (b - a)]) (norm_nonneg _)
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    · have hopen : IsOpen (Set.range F) := by
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨x, rfl⟩
        obtain ⟨B, hB⟩ := hF_inv x
        have hstrict := (hF_cd.contDiffAt (x := x)).hasStrictFDerivAt' hB (by simp)
        have hmem : F x ∈ (hstrict.toOpenPartialHomeomorph F).target :=
          hstrict.image_mem_toOpenPartialHomeomorph_target
        have hnhds : (hstrict.toOpenPartialHomeomorph F).target ∈ 𝓝 (F x) :=
          (hstrict.toOpenPartialHomeomorph F).open_target.mem_nhds hmem
        apply Filter.mem_of_superset hnhds
        intro y hy
        refine ⟨(hstrict.toOpenPartialHomeomorph F).symm y, ?_⟩
        exact (hstrict.toOpenPartialHomeomorph F).right_inv hy
      have hclosed : IsClosed (Set.range F) := by
        rw [← isSeqClosed_iff_isClosed]
        intro u z hu hlim
        choose x hx using hu
        have hcauchy_u : CauchySeq u := hlim.cauchySeq
        have hcauchy_x : CauchySeq x := by
          rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
          intro ε hε
          obtain ⟨N, hN⟩ := hcauchy_u ((c₀ / 2) * ε) (mul_pos (half_pos hc₀) hε)
          refine ⟨N, fun i hi j hj => ?_⟩
          have h1 := hN i hi j hj
          rw [dist_eq_norm, ← hx i, ← hx j] at h1
          have h2 := hF_dist (x j) (x i)
          rw [dist_eq_norm]
          nlinarith
        obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy_x
        have hFx₀ : Tendsto (fun k => F (x k)) atTop (𝓝 (F x₀)) :=
          (hF_cd.continuous.tendsto x₀).comp hx₀
        have hFx_eq : (fun k => F (x k)) = u := funext hx
        rw [hFx_eq] at hFx₀
        exact ⟨x₀, tendsto_nhds_unique hFx₀ hlim⟩
      have hrange : Set.range F = Set.univ :=
        (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.range_nonempty F).ne_empty
      intro y
      have : y ∈ Set.range F := hrange ▸ Set.mem_univ y
      exact this
  refine ⟨R, diffeoOfBijectiveInvertible F hF_cd hF_bij hF_inv, hR1, ?_, ?_⟩
  · intro x hx
    change P x + χ x • (x - P x) = P x
    rw [hχ_zero x hx, zero_smul, add_zero]
  · intro x hx
    change P x + χ x • (x - P x) = x
    rw [hχ_one x hx, one_smul]
    abel

/- ### Part 5: Sphere linear isometries, Householder reflection, and stereographic conjugation -/

private noncomputable def sphereIsometryDiffeo {n : ℕ} (U : Eucl (n + 1) ≃ₗᵢ[ℝ] Eucl (n + 1)) :
    Sph n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Sph n := by
  have : Fact (Module.finrank ℝ (Eucl (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hmem : ∀ (V : Eucl (n + 1) ≃ₗᵢ[ℝ] Eucl (n + 1)) (x : Sph n), V (x : Eucl (n + 1)) ∈ Sph n := by
    intro V x
    simp [V.norm_map, norm_eq_of_mem_sphere]
  let e : Sph n ≃ Sph n :=
    { toFun := fun x => ⟨U (x : Eucl (n + 1)), hmem U x⟩
      invFun := fun x => ⟨U.symm (x : Eucl (n + 1)), hmem U.symm x⟩
      left_inv := fun x => Subtype.ext (U.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (U.apply_symm_apply _) }
  have hcmd : ∀ (V : Eucl (n + 1) ≃ₗᵢ[ℝ] Eucl (n + 1)),
      ContMDiff (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞)
        (fun x : Sph n => (⟨V (x : Eucl (n + 1)), hmem V x⟩ : Sph n)) := by
    intro V
    have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, Eucl (n + 1)) (∞ : WithTop ℕ∞)
        (fun x : Sph n => V (x : Eucl (n + 1))) :=
      (V.toContinuousLinearEquiv.contDiff.contMDiff).comp (contMDiff_coe_sphere (n := n))
    exact h1.codRestrict_sphere (hmem V)
  exact ⟨e, hcmd U, hcmd U.symm⟩

private lemma exists_sphere_isometry_map {n : ℕ} (p q : Sph n) :
    ∃ U : Eucl (n + 1) ≃ₗᵢ[ℝ] Eucl (n + 1), U (q : Eucl (n + 1)) = (p : Eucl (n + 1)) := by
  by_cases hpq : p = q
  · subst hpq
    exact ⟨LinearIsometryEquiv.refl ℝ _, rfl⟩
  · set v : Eucl (n + 1) := (p : Eucl (n + 1)) - (q : Eucl (n + 1))
    have hv : v ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hpq)
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    let Rlin : Eucl (n + 1) →ₗ[ℝ] Eucl (n + 1) :=
      { toFun := fun x => x - ((2 / ‖v‖ ^ 2) * ⟪x, v⟫) • v
        map_add' := fun x y => by
          rw [inner_add_left, mul_add, add_smul]
          abel
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, inner_smul_left, conj_trivial, smul_sub, smul_smul]
          congr 2
          ring }
    have hinv : Function.Involutive Rlin := by
      intro x
      change (x - ((2 / ‖v‖ ^ 2) * ⟪x, v⟫) • v) -
        ((2 / ‖v‖ ^ 2) * ⟪x - ((2 / ‖v‖ ^ 2) * ⟪x, v⟫) • v, v⟫) • v = x
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have hcoeff : (2 / ‖v‖ ^ 2) * (⟪x, v⟫ - (2 / ‖v‖ ^ 2) * ⟪x, v⟫ * ‖v‖ ^ 2) =
          -((2 / ‖v‖ ^ 2) * ⟪x, v⟫) := by
        field_simp [hv2]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x : Eucl (n + 1), ‖Rlin x‖ = ‖x‖ := by
      intro x
      have hsq : ‖Rlin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change ⟪x - ((2 / ‖v‖ ^ 2) * ⟪x, v⟫) • v, x - ((2 / ‖v‖ ^ 2) * ⟪x, v⟫) • v⟫ = ⟪x, x⟫
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, conj_trivial]
        rw [real_inner_comm v x]
        field_simp [hv2]
        ring
      nlinarith [norm_nonneg (Rlin x), norm_nonneg x]
    let U : Eucl (n + 1) ≃ₗᵢ[ℝ] Eucl (n + 1) :=
      { toLinearEquiv := LinearEquiv.ofInvolutive Rlin hinv
        norm_map' := hnorm }
    refine ⟨U, ?_⟩
    have hp1 : ‖(p : Eucl (n + 1))‖ = 1 := norm_eq_of_mem_sphere p
    have hq1 : ‖(q : Eucl (n + 1))‖ = 1 := norm_eq_of_mem_sphere q
    have hvsq : ‖v‖ ^ 2 = 2 - 2 * ⟪(q : Eucl (n + 1)), (p : Eucl (n + 1))⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [v]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp1, hq1,
        real_inner_comm (p : Eucl (n + 1)) (q : Eucl (n + 1))]
      ring
    have hqv : ⟪(q : Eucl (n + 1)), v⟫ = ⟪(q : Eucl (n + 1)), (p : Eucl (n + 1))⟫ - 1 := by
      dsimp only [v]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hq1]
      ring
    have hcoeff : (2 / ‖v‖ ^ 2) * ⟪(q : Eucl (n + 1)), v⟫ = -1 := by
      rw [hqv]
      have : 2 * (⟪(q : Eucl (n + 1)), (p : Eucl (n + 1))⟫ - 1) = -(‖v‖ ^ 2) := by linarith
      field_simp [hv2]
      linarith
    change (q : Eucl (n + 1)) - ((2 / ‖v‖ ^ 2) * ⟪(q : Eucl (n + 1)), v⟫) • v = (p : Eucl (n + 1))
    rw [hcoeff, neg_one_smul, sub_neg_eq_add]
    dsimp only [v]
    abel

private lemma orthogonalProjection_span_eq_sub {n : ℕ} (v : Sph n) (x : Eucl (n + 1)) :
    (((ℝ ∙ (v : Eucl (n + 1)))ᗮ.orthogonalProjectionOnto x : (ℝ ∙ (v : Eucl (n + 1)))ᗮ) : Eucl (n + 1)) =
      x - ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) := by
  set w : Eucl (n + 1) := x - ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1))
  have hw : w ∈ (ℝ ∙ (v : Eucl (n + 1)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    simp
  have hspan : ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) ∈ (ℝ ∙ (v : Eucl (n + 1))) :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hsplit : x = ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) + w := by
    dsimp only [w]
    abel
  have h1 : (ℝ ∙ (v : Eucl (n + 1)))ᗮ.orthogonalProjectionOnto
      (⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1))) = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    rwa [Submodule.orthogonal_orthogonal]
  have h2 : (ℝ ∙ (v : Eucl (n + 1)))ᗮ.orthogonalProjectionOnto w = ⟨w, hw⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩
  conv_lhs => rw [hsplit]
  rw [map_add, h1, h2, zero_add]

private lemma extend_orthogonal_stereographic {n : ℕ}
    [Fact (Module.finrank ℝ (Eucl (n + 1)) = n + 1)]
    (v : Sph n) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) :
    ∃ (U : Eucl (n + 1) ≃ₗᵢ[ℝ] Eucl (n + 1)),
      U (v : Eucl (n + 1)) = (v : Eucl (n + 1)) ∧
      ∀ y : Sph n,
        stereographic' n v (sphereIsometryDiffeo U y) = O (stereographic' n v y) := by
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)
  let O_perp : (ℝ ∙ (v : Eucl (n + 1)))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (v : Eucl (n + 1)))ᗮ :=
    b.repr.trans (O.trans b.repr.symm)
  let π := (ℝ ∙ (v : Eucl (n + 1)))ᗮ.orthogonalProjectionOnto
  let build (Q : (ℝ ∙ (v : Eucl (n + 1)))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (v : Eucl (n + 1)))ᗮ) :
      Eucl (n + 1) →ₗ[ℝ] Eucl (n + 1) :=
    { toFun := fun x => ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) + (Q (π x) : Eucl (n + 1))
      map_add' := fun x y => by
        rw [inner_add_right, add_smul, map_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun r x => by
        simp [inner_smul_right, smul_add, smul_smul] }
  have hinner_build : ∀ Q x, ⟪(v : Eucl (n + 1)), build Q x⟫ = ⟪(v : Eucl (n + 1)), x⟫ := by
    intro Q x
    change ⟪(v : Eucl (n + 1)), ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) + (Q (π x) : Eucl (n + 1))⟫ = _
    have horth : ⟪(v : Eucl (n + 1)), (Q (π x) : Eucl (n + 1))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Q (π x)).2
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, horth]
    ring
  have hπ_build : ∀ Q x, π (build Q x) = Q (π x) := by
    intro Q x
    apply Subtype.ext
    rw [orthogonalProjection_span_eq_sub, hinner_build]
    change ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) + (Q (π x) : Eucl (n + 1)) -
      ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) = (Q (π x) : Eucl (n + 1))
    abel
  have hleft : ∀ x, build O_perp.symm (build O_perp x) = x := by
    intro x
    change ⟪(v : Eucl (n + 1)), build O_perp x⟫ • (v : Eucl (n + 1)) +
      (O_perp.symm (π (build O_perp x)) : Eucl (n + 1)) = x
    rw [hinner_build, hπ_build, O_perp.symm_apply_apply, orthogonalProjection_span_eq_sub]
    abel
  have hright : ∀ x, build O_perp (build O_perp.symm x) = x := by
    intro x
    change ⟪(v : Eucl (n + 1)), build O_perp.symm x⟫ • (v : Eucl (n + 1)) +
      (O_perp (π (build O_perp.symm x)) : Eucl (n + 1)) = x
    rw [hinner_build, hπ_build, O_perp.apply_symm_apply, orthogonalProjection_span_eq_sub]
    abel
  have hnorm : ∀ x, ‖build O_perp x‖ = ‖x‖ := by
    intro x
    have hsq : ‖build O_perp x‖ ^ 2 = ‖x‖ ^ 2 := by
      have horth1 : ⟪(v : Eucl (n + 1)), (O_perp (π x) : Eucl (n + 1))⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (O_perp (π x)).2
      have horth2 : ⟪(v : Eucl (n + 1)), (π x : Eucl (n + 1))⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (π x).2
      have hdecomp : x = ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) + (π x : Eucl (n + 1)) := by
        rw [orthogonalProjection_span_eq_sub]
        abel
      have hlhs : ‖build O_perp x‖ ^ 2 = ⟪(v : Eucl (n + 1)), x⟫ ^ 2 + ‖O_perp (π x)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) + (O_perp (π x) : Eucl (n + 1)),
          ⟪(v : Eucl (n + 1)), x⟫ • (v : Eucl (n + 1)) + (O_perp (π x) : Eucl (n + 1))⟫ = _
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, conj_trivial, Submodule.coe_norm]
        rw [real_inner_comm (v : Eucl (n + 1)) (O_perp (π x) : Eucl (n + 1)), horth1]
        ring
      have hrhs : ‖x‖ ^ 2 = ⟪(v : Eucl (n + 1)), x⟫ ^ 2 + ‖π x‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, conj_trivial, Submodule.coe_norm]
        rw [real_inner_comm (v : Eucl (n + 1)) (π x : Eucl (n + 1)), horth2]
        ring
      rw [hlhs, hrhs, O_perp.norm_map]
    nlinarith [norm_nonneg (build O_perp x), norm_nonneg x]
  let U : Eucl (n + 1) ≃ₗᵢ[ℝ] Eucl (n + 1) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (build O_perp) (build O_perp.symm)
        (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := hnorm }
  refine ⟨U, ?_, ?_⟩
  · have hπv : π (v : Eucl (n + 1)) = 0 := by
      apply Subtype.ext
      rw [orthogonalProjection_span_eq_sub, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      simp
    change ⟪(v : Eucl (n + 1)), (v : Eucl (n + 1))⟫ • (v : Eucl (n + 1)) +
      (O_perp (π (v : Eucl (n + 1))) : Eucl (n + 1)) = (v : Eucl (n + 1))
    rw [hπv, map_zero, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    simp
  · intro y
    have hst : stereographic (norm_eq_of_mem_sphere v) (sphereIsometryDiffeo U y) =
        O_perp (stereographic (norm_eq_of_mem_sphere v) y) := by
      simp only [stereographic_apply]
      change (2 / (1 - ⟪(v : Eucl (n + 1)), build O_perp (y : Eucl (n + 1))⟫)) •
        π (build O_perp (y : Eucl (n + 1))) =
        O_perp ((2 / (1 - ⟪(v : Eucl (n + 1)), (y : Eucl (n + 1))⟫)) • π (y : Eucl (n + 1)))
      rw [hinner_build, hπ_build, map_smul]
    change b.repr (stereographic (norm_eq_of_mem_sphere v) (sphereIsometryDiffeo U y)) =
      O (b.repr (stereographic (norm_eq_of_mem_sphere v) y))
    rw [hst]
    change b.repr (b.repr.symm (O (b.repr (stereographic (norm_eq_of_mem_sphere v) y)))) = _
    rw [b.repr.apply_symm_apply]

/- ### Part 6: Glue global Euclidean diffeomorphism onto the sphere -/

private lemma glue_to_sphere {n : ℕ}
    [Fact (Module.finrank ℝ (Eucl (n + 1)) = n + 1)]
    (p : Sph n)
    (H : Eucl n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Eucl n) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (R : ℝ)
    (hH_out : ∀ x : Eucl n, R ≤ ‖x‖ → H x = O x) :
    ∃ d : Sph n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Sph n,
      ∀ y : Sph n, y ≠ -p → d y = (stereographic' n (-p)).symm (H (stereographic' n (-p) y)) := by
  set s := stereographic' n (-p)
  have hs_atlas : s ∈ atlas (Eucl n) (Sph n) := ⟨-p, rfl⟩
  have hs_src : s.source = {-p}ᶜ := stereographic'_source (-p)
  have hs_tgt : s.target = Set.univ := stereographic'_target (-p)
  obtain ⟨U, hUv, hUst⟩ := extend_orthogonal_stereographic (-p) O
  let dU : Sph n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Sph n := sphereIsometryDiffeo U
  have hdU_fix : dU (-p) = -p := Subtype.ext hUv
  have hdU_symm_fix : dU.symm (-p) = -p := dU.symm_apply_eq.mpr hdU_fix.symm
  have hHsymm_out : ∀ x : Eucl n, R ≤ ‖x‖ → H.symm x = O.symm x := by
    intro x hx
    apply H.injective
    change H (H.symm x) = H (O.symm x)
    rw [H.apply_symm_apply, hH_out (O.symm x) (by rwa [O.symm.norm_map]), O.apply_symm_apply]
  let toF : Sph n → Sph n := fun y => if y = -p then -p else s.symm (H (s y))
  let invF : Sph n → Sph n := fun y => if y = -p then -p else s.symm (H.symm (s y))
  have hsymm_ne : ∀ x : Eucl n, s.symm x ≠ -p := by
    intro x
    have hm : s.symm x ∈ s.source := s.map_target (by rw [hs_tgt]; trivial)
    rw [hs_src] at hm
    exact hm
  have hleft : Function.LeftInverse invF toF := by
    intro y
    by_cases hy : y = -p
    · simp [toF, invF, hy]
    · have hne : s.symm (H (s y)) ≠ -p := hsymm_ne _
      simp only [toF, invF, if_neg hy, if_neg hne]
      rw [s.right_inv (by rw [hs_tgt]; trivial), H.symm_apply_apply,
        s.left_inv (by rw [hs_src]; exact hy)]
  have hright : Function.RightInverse invF toF := by
    intro y
    by_cases hy : y = -p
    · simp [toF, invF, hy]
    · have hne : s.symm (H.symm (s y)) ≠ -p := hsymm_ne _
      simp only [toF, invF, if_neg hy, if_neg hne]
      rw [s.right_inv (by rw [hs_tgt]; trivial), H.apply_symm_apply,
        s.left_inv (by rw [hs_src]; exact hy)]
  have hto_eq_U : ∀ᶠ y in 𝓝 (-p), toF y = dU y := by
    have hK_closed : IsClosed (s.symm '' Metric.closedBall (0 : Eucl n) R) :=
      (isCompact_closedBall (0 : Eucl n) R).image_of_continuousOn
        (s.symm.continuousOn.mono (by change Metric.closedBall (0 : Eucl n) R ⊆ s.target; rw [hs_tgt]; exact subset_univ _)) |>.isClosed
    have hnotmem : -p ∉ s.symm '' Metric.closedBall (0 : Eucl n) R := by
      rintro ⟨x, _, hx⟩
      exact hsymm_ne x hx
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hnotmem] with y hy
    by_cases hyp : y = -p
    · simp [toF, hyp, hdU_fix]
    · simp only [toF, if_neg hyp]
      have hgt : R < ‖s y‖ := by
        by_contra hle
        push Not at hle
        exact hy ⟨s y, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
          s.left_inv (by rw [hs_src]; exact hyp)⟩
      have hUst' : s (dU y) = O (s y) := hUst y
      rw [hH_out (s y) hgt.le, ← hUst']
      have hdUy_ne : dU y ≠ -p := fun h => hyp (dU.injective (h.trans hdU_fix.symm))
      exact s.left_inv (by rw [hs_src]; exact hdUy_ne)
  have hinv_eq_U : ∀ᶠ y in 𝓝 (-p), invF y = dU.symm y := by
    have hK_closed : IsClosed (s.symm '' Metric.closedBall (0 : Eucl n) R) :=
      (isCompact_closedBall (0 : Eucl n) R).image_of_continuousOn
        (s.symm.continuousOn.mono (by change Metric.closedBall (0 : Eucl n) R ⊆ s.target; rw [hs_tgt]; exact subset_univ _)) |>.isClosed
    have hnotmem : -p ∉ s.symm '' Metric.closedBall (0 : Eucl n) R := by
      rintro ⟨x, _, hx⟩
      exact hsymm_ne x hx
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hnotmem] with y hy
    by_cases hyp : y = -p
    · simp [invF, hyp, hdU_symm_fix]
    · simp only [invF, if_neg hyp]
      have hgt : R < ‖s y‖ := by
        by_contra hle
        push Not at hle
        exact hy ⟨s y, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
          s.left_inv (by rw [hs_src]; exact hyp)⟩
      rw [hHsymm_out (s y) hgt.le]
      have hUst_symm : s (dU.symm y) = O.symm (s y) := by
        apply O.injective
        have hUst' : s (dU (dU.symm y)) = O (s (dU.symm y)) := hUst (dU.symm y)
        rw [← hUst', dU.apply_symm_apply, O.apply_symm_apply]
      rw [← hUst_symm]
      have hdUy_ne : dU.symm y ≠ -p := fun h => hyp (dU.symm.injective (h.trans hdU_symm_fix.symm))
      exact s.left_inv (by rw [hs_src]; exact hdUy_ne)
  have hto_cmd : ContMDiff (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) toF := by
    intro y
    by_cases hy : y = -p
    · subst hy
      exact (dU.contMDiff (-p)).congr_of_eventuallyEq hto_eq_U
    · have hsrc : y ∈ s.source := by rw [hs_src]; exact hy
      have hcomp : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) (fun z => s.symm (H (s z))) y :=
        (OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodInv
          hs_atlas (by rw [hs_tgt]; trivial)).comp y
          ((H.contMDiff (s y)).comp y
            (OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodAt
              hs_atlas hsrc))
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [s.open_source.mem_nhds hsrc] with z hz
      have hzne : z ≠ -p := by rwa [hs_src] at hz
      simp [toF, hzne]
  have hinv_cmd : ContMDiff (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) invF := by
    intro y
    by_cases hy : y = -p
    · subst hy
      exact (dU.symm.contMDiff (-p)).congr_of_eventuallyEq hinv_eq_U
    · have hsrc : y ∈ s.source := by rw [hs_src]; exact hy
      have hcomp : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) (fun z => s.symm (H.symm (s z))) y :=
        (OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodInv
          hs_atlas (by rw [hs_tgt]; trivial)).comp y
          ((H.symm.contMDiff (s y)).comp y
            (OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodAt
              hs_atlas hsrc))
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [s.open_source.mem_nhds hsrc] with z hz
      have hzne : z ≠ -p := by rwa [hs_src] at hz
      simp [invF, hzne]
  refine ⟨⟨⟨toF, invF, hleft, hright⟩, hto_cmd, hinv_cmd⟩, fun y hy => ?_⟩
  change (if y = -p then -p else s.symm (H (s y))) = s.symm (H (s y))
  rw [if_neg hy]

/- ### Part 7: Main extension theorem for a fixed basepoint `f p = p` -/

private lemma extend_fixed {n : ℕ} (p : Sph n) (f : Sph n ≃ₜ Sph n) (hfp : f p = p)
    (hf : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f y ∧
      ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f.symm (f y)) :
    ∃ d : Sph n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Sph n, ⇑d =ᶠ[𝓝 p] ⇑f := by
  have : Fact (Module.finrank ℝ (Eucl (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set s := stereographic' n (-p)
  have hs_atlas : s ∈ atlas (Eucl n) (Sph n) := ⟨-p, rfl⟩
  have hs_src : s.source = {-p}ᶜ := stereographic'_source (-p)
  have hs_tgt : s.target = Set.univ := stereographic'_target (-p)
  have hp_ne : p ≠ -p := (ne_neg_of_mem_unit_sphere ℝ p)
  have hp_src : p ∈ s.source := by rw [hs_src]; exact hp_ne
  have hsp : s p = 0 := by
    change (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
      (ne_zero_of_mem_unit_sphere (-p))).repr
      (stereographic (norm_eq_of_mem_sphere (-p)) p) = 0
    have hst0 := stereographic_apply_neg (-p)
    simp only [neg_neg] at hst0
    rw [hst0, map_zero]
  have hs0 : s.symm 0 = p := by
    rw [← hsp, s.left_inv hp_src]
  let g : Eucl n → Eucl n := fun x => s (f (s.symm x))
  let g_inv : Eucl n → Eucl n := fun x => s (f.symm (s.symm x))
  have hg0 : g 0 = 0 := by simp [g, hs0, hfp, hsp]
  have hginv0 : g_inv 0 = 0 := by
    have hfs : f.symm p = p := f.symm_apply_eq.mpr hfp.symm
    simp [g_inv, hs0, hfs, hsp]
  have hf_at : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f p := hf.self_of_nhds.1
  have hfinv_at : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f.symm p := by
    simpa [hfp] using hf.self_of_nhds.2
  have hg_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) g 0 := by
    apply contMDiffAt_iff_contDiffAt.mp
    have h1 := OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodInv
      hs_atlas (y := (0 : Eucl n)) (by rw [hs_tgt]; trivial)
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f (s.symm 0) := by rwa [hs0]
    have h3 : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) s (f (s.symm 0)) := by
      rw [hs0, hfp]
      exact OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodAt
        hs_atlas hp_src
    exact h3.comp 0 (h2.comp 0 h1)
  have hginv_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) g_inv 0 := by
    apply contMDiffAt_iff_contDiffAt.mp
    have h1 := OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodInv
      hs_atlas (y := (0 : Eucl n)) (by rw [hs_tgt]; trivial)
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f.symm (s.symm 0) := by rwa [hs0]
    have h3 : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) s (f.symm (s.symm 0)) := by
      rw [hs0, f.symm_apply_eq.mpr hfp.symm]
      exact OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodAt
        hs_atlas hp_src
    exact h3.comp 0 (h2.comp 0 h1)
  have hcomp_lr : (g_inv ∘ g) =ᶠ[𝓝 (0 : Eucl n)] id := by
    have hcont_s : ContinuousAt (fun x : Eucl n => f (s.symm x)) 0 := by
      have h1 : ContinuousAt s.symm 0 := s.symm.continuousAt (by change (0 : Eucl n) ∈ s.target; rw [hs_tgt]; trivial)
      have h2 : ContinuousAt f (s.symm 0) := f.continuous.continuousAt
      exact h2.comp h1
    have hnhds : {x : Eucl n | f (s.symm x) ∈ s.source} ∈ 𝓝 (0 : Eucl n) :=
      hcont_s.preimage_mem_nhds (by rw [hs0, hfp]; exact s.open_source.mem_nhds hp_src)
    filter_upwards [hnhds] with x hx
    change s (f.symm (s.symm (s (f (s.symm x))))) = x
    rw [s.left_inv hx, f.symm_apply_apply, s.right_inv (by rw [hs_tgt]; trivial)]
  have hcomp_rl : (g ∘ g_inv) =ᶠ[𝓝 (0 : Eucl n)] id := by
    have hcont_s : ContinuousAt (fun x : Eucl n => f.symm (s.symm x)) 0 := by
      have h1 : ContinuousAt s.symm 0 := s.symm.continuousAt (by change (0 : Eucl n) ∈ s.target; rw [hs_tgt]; trivial)
      have h2 : ContinuousAt f.symm (s.symm 0) := f.symm.continuous.continuousAt
      exact h2.comp h1
    have hnhds : {x : Eucl n | f.symm (s.symm x) ∈ s.source} ∈ 𝓝 (0 : Eucl n) :=
      hcont_s.preimage_mem_nhds
        (by rw [hs0, f.symm_apply_eq.mpr hfp.symm]; exact s.open_source.mem_nhds hp_src)
    filter_upwards [hnhds] with x hx
    change s (f (s.symm (s (f.symm (s.symm x))))) = x
    rw [s.left_inv hx, f.apply_symm_apply, s.right_inv (by rw [hs_tgt]; trivial)]
  have hg_diff : DifferentiableAt ℝ g 0 :=
    hg_cd.differentiableAt (by simp)
  have hginv_diff : DifferentiableAt ℝ g_inv 0 :=
    hginv_cd.differentiableAt (by simp)
  have hlr_fd : (fderiv ℝ g_inv 0).comp (fderiv ℝ g 0) = ContinuousLinearMap.id ℝ (Eucl n) := by
    have h1 : HasFDerivAt (g_inv ∘ g) ((fderiv ℝ g_inv 0).comp (fderiv ℝ g 0)) 0 := by
      have hgi : HasFDerivAt g_inv (fderiv ℝ g_inv 0) (g 0) := by
        rw [hg0]; exact hginv_diff.hasFDerivAt
      exact hgi.comp 0 hg_diff.hasFDerivAt
    have h2 : HasFDerivAt (g_inv ∘ g) (ContinuousLinearMap.id ℝ (Eucl n)) 0 :=
      (hasFDerivAt_id (0 : Eucl n)).congr_of_eventuallyEq hcomp_lr
    exact h1.unique h2
  have hrl_fd : (fderiv ℝ g 0).comp (fderiv ℝ g_inv 0) = ContinuousLinearMap.id ℝ (Eucl n) := by
    have h1 : HasFDerivAt (g ∘ g_inv) ((fderiv ℝ g 0).comp (fderiv ℝ g_inv 0)) 0 := by
      have hg' : HasFDerivAt g (fderiv ℝ g 0) (g_inv 0) := by
        rw [hginv0]; exact hg_diff.hasFDerivAt
      exact hg'.comp 0 hginv_diff.hasFDerivAt
    have h2 : HasFDerivAt (g ∘ g_inv) (ContinuousLinearMap.id ℝ (Eucl n)) 0 :=
      (hasFDerivAt_id (0 : Eucl n)).congr_of_eventuallyEq hcomp_rl
    exact h1.unique h2
  let A : Eucl n ≃L[ℝ] Eucl n :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ g 0) (fderiv ℝ g_inv 0)
      (fun x => by simpa using congrArg (fun L => L x) hlr_fd)
      (fun x => by simpa using congrArg (fun L => L x) hrl_fd)
  have hA : HasFDerivAt g A.toContinuousLinearMap 0 := hg_diff.hasFDerivAt
  have hg_ev : ∀ᶠ x in 𝓝 (0 : Eucl n), ContDiffAt ℝ (∞ : WithTop ℕ∞) g x := by
    have hs_symm_cont : ContinuousAt s.symm 0 :=
      s.symm.continuousAt (by change (0 : Eucl n) ∈ s.target; rw [hs_tgt]; trivial)
    have hf_ev_x : ∀ᶠ x in 𝓝 (0 : Eucl n), ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f (s.symm x) := by
      have h1 : ∀ᶠ y in 𝓝 (s.symm 0), ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f y := by
        rw [hs0]; filter_upwards [hf] with y hy using hy.1
      exact hs_symm_cont.eventually h1
    have hcont_fs : ContinuousAt (fun x : Eucl n => f (s.symm x)) 0 :=
      (f.continuous.continuousAt).comp hs_symm_cont
    have hfs_src : ∀ᶠ x in 𝓝 (0 : Eucl n), f (s.symm x) ∈ s.source :=
      hcont_fs.preimage_mem_nhds (by rw [hs0, hfp]; exact s.open_source.mem_nhds hp_src)
    filter_upwards [hf_ev_x, hfs_src] with x hfx hsrcx
    apply contMDiffAt_iff_contDiffAt.mp
    have h1 := OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodInv
      hs_atlas (y := x) (by rw [hs_tgt]; trivial)
    have h3 := OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.goodAt
      hs_atlas hsrcx
    exact h3.comp x (hfx.comp x h1)
  obtain ⟨k, hk_near, hk_out⟩ := flatten_germ g hg0 hg_ev A hA
  obtain ⟨O, P, c, hc, hAO, hP_pos⟩ := polar_decomposition A
  obtain ⟨R, hP_dif, hR1, hP_in, hP_out⟩ := deform_posdef_to_id P hc hP_pos
  let Odif : Eucl n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Eucl n :=
    ⟨O.toEquiv, contMDiff_iff_contDiff.mpr O.toContinuousLinearEquiv.contDiff,
      contMDiff_iff_contDiff.mpr O.symm.toContinuousLinearEquiv.contDiff⟩
  let H : Eucl n ≃ₘ⟮𝓡 n, 𝓡 n⟯ Eucl n := (k.trans hP_dif).trans Odif
  have hH_out : ∀ x : Eucl n, R ≤ ‖x‖ → H x = O x := by
    intro x hx
    change O (hP_dif (k x)) = O x
    rw [hk_out x (hR1.trans hx), hP_out x hx]
  obtain ⟨d, hd_eq⟩ := glue_to_sphere p H O R hH_out
  refine ⟨d, ?_⟩
  have hH_near : ⇑H =ᶠ[𝓝 (0 : Eucl n)] g := by
    have hk0 : k 0 = 0 := by
      have h0 := hk_near.self_of_nhds
      change k 0 = A.symm (g 0) at h0
      rw [h0, hg0, map_zero]
    have hk_in : ∀ᶠ x in 𝓝 (0 : Eucl n), ‖k x‖ ≤ 1 := by
      have hcont : ContinuousAt k 0 := k.continuous.continuousAt
      have hball : Metric.closedBall (0 : Eucl n) 1 ∈ 𝓝 (k 0) := by
        rw [hk0]
        exact Metric.closedBall_mem_nhds 0 zero_lt_one
      filter_upwards [hcont.preimage_mem_nhds hball] with x hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    filter_upwards [hk_near, hk_in] with x hkx hknorm
    change O (hP_dif (k x)) = g x
    rw [hP_in (k x) hknorm, ← hAO, hkx, A.apply_symm_apply]
  have hs_cont : ContinuousAt s p := s.continuousAt hp_src
  have hf_src : {y : Sph n | f y ∈ s.source} ∈ 𝓝 p :=
    f.continuous.continuousAt.preimage_mem_nhds (by rw [hfp]; exact s.open_source.mem_nhds hp_src)
  have hs_near : ∀ᶠ y in 𝓝 p, H (s y) = g (s y) := by
    have h0 : s p = 0 := hsp
    have := hs_cont.eventually (by rwa [h0] : ∀ᶠ x in 𝓝 (s p), H x = g x)
    exact this
  filter_upwards [s.open_source.mem_nhds hp_src, hf_src, hs_near] with y hys hyf hHsy
  have hyne : y ≠ -p := by rwa [hs_src] at hys
  rw [hd_eq y hyne, hHsy]
  change s.symm (s (f (s.symm (s y)))) = f y
  rw [s.left_inv hys, s.left_inv hyf]

end PoincareSphereGermExt

open scoped Manifold ContDiff Topology in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.H1 := by
  intro n
  dsimp only
  intro p f hf
  obtain ⟨U, hUq⟩ := PoincareSphereGermExt.exists_sphere_isometry_map p (f p)
  let dU := PoincareSphereGermExt.sphereIsometryDiffeo U
  let f' : PoincareSphereGermExt.Sph n ≃ₜ PoincareSphereGermExt.Sph n :=
    f.trans dU.toHomeomorph
  have hf'p : f' p = p := Subtype.ext hUq
  have hf'_sm : ∀ᶠ y in 𝓝 p,
      ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f' y ∧
      ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f'.symm (f' y) := by
    filter_upwards [hf] with y hy
    constructor
    · exact (dU.contMDiff (f y)).comp y hy.1
    · change ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) (fun z => f.symm (dU.symm z)) (dU (f y))
      have h1 : ContMDiffAt (𝓡 n) (𝓡 n) (∞ : WithTop ℕ∞) f.symm (dU.symm (dU (f y))) := by
        rw [dU.symm_apply_apply]
        exact hy.2
      exact h1.comp (dU (f y)) (dU.symm.contMDiff (dU (f y)))
  obtain ⟨d', hd'⟩ := PoincareSphereGermExt.extend_fixed p f' hf'p hf'_sm
  refine ⟨d'.trans dU.symm, ?_⟩
  filter_upwards [hd'] with y hy
  change dU.symm (d' y) = f y
  change d' y = dU (f y) at hy
  rw [hy, dU.symm_apply_apply]
