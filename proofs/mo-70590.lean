import OMAStatements.S_mo_70590
import Mathlib

/-!
Density of C^2 metrics whose conformal Laplacian has trivial kernel on C^2(M).

Idea. Test the equation near a point q against dilates of a compactly supported function whose Laplacian
telescopes (built from the harmonic function x_i x_j |x|^(-n-2)). For a C^2 solution u with u(q) != 0 all partial
sums stay bounded, so the same holds for the principal part of the scalar curvature. A C^2-small lacunary
perturbation of the metric at q makes these sums diverge, hence u(q) = 0. Doing this along a dense sequence,
chart by chart, forces every C^2 kernel element to vanish.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace OMA.P_mo_70590
open OMA.S_mo_70590

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def lap {n : ℕ} (f : E n → ℝ) (x : E n) : ℝ := ∑ k, partialDir k (partialDir k f) x

lemma pd_congr {n : ℕ} {f g : E n → ℝ} {x : E n} (h : f =ᶠ[𝓝 x] g) (k : Fin n) :
    partialDir k f x = partialDir k g x := by
  unfold partialDir; rw [h.fderiv_eq]

lemma pd_congr_ev {n : ℕ} {f g : E n → ℝ} {x : E n} (h : f =ᶠ[𝓝 x] g) (k : Fin n) :
    partialDir k f =ᶠ[𝓝 x] partialDir k g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using pd_congr hy k

lemma pd_mul {n : ℕ} {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    partialDir k (fun y => f y * g y) x = partialDir k f x * g x + f x * partialDir k g x := by
  unfold partialDir; rw [fderiv_fun_mul hf hg]; simp; ring

lemma pd_add {n : ℕ} {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    partialDir k (fun y => f y + g y) x = partialDir k f x + partialDir k g x := by
  unfold partialDir; rw [fderiv_fun_add hf hg]; simp

lemma pd_sub {n : ℕ} {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    partialDir k (fun y => f y - g y) x = partialDir k f x - partialDir k g x := by
  unfold partialDir; rw [fderiv_fun_sub hf hg]; simp

lemma pd_const_mul {n : ℕ} (c : ℝ) (f : E n → ℝ) (x : E n) (k : Fin n) :
    partialDir k (fun y => c * f y) x = c * partialDir k f x := by
  unfold partialDir
  rw [show (fun y => c * f y) = c • f from rfl, fderiv_const_smul_field]; simp

lemma pd_coord {n : ℕ} (i k : Fin n) (x : E n) :
    partialDir k (fun y : E n => y i) x = if i = k then 1 else 0 := by
  unfold partialDir
  have : HasFDerivAt (fun y : E n => y i) (EuclideanSpace.proj i : E n →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt
  rw [this.fderiv]; simp

lemma pd_smul {n : ℕ} (c : ℝ) (f : E n → ℝ) (x : E n) (k : Fin n) :
    partialDir k (fun y => f (c • y)) x = c * partialDir k f (c • x) := by
  unfold partialDir; rw [fderiv_comp_smul]; simp

lemma pd2_smul {n : ℕ} (c : ℝ) (f : E n → ℝ) (x : E n) (k l : Fin n) :
    partialDir k (partialDir l (fun y => f (c • y))) x = c ^ 2 * partialDir k (partialDir l f) (c • x) := by
  have : partialDir l (fun y => f (c • y)) = fun x => c * partialDir l f (c • x) := by
    ext y; exact pd_smul c f y l
  rw [this, pd_const_mul, pd_smul]; ring

lemma pd_contDiffAt {n : ℕ} {f : E n → ℝ} {x : E n} {m p : WithTop ℕ∞} (hf : ContDiffAt ℝ p f x)
    (h : m + 1 ≤ p) (k : Fin n) : ContDiffAt ℝ m (partialDir k f) x := by
  unfold partialDir
  exact (hf.fderiv_right h).clm_apply contDiffAt_const

lemma pd_contDiff {n : ℕ} {f : E n → ℝ} {m p : WithTop ℕ∞} (hf : ContDiff ℝ p f)
    (h : m + 1 ≤ p) (k : Fin n) : ContDiff ℝ m (partialDir k f) :=
  contDiff_iff_contDiffAt.2 fun x => pd_contDiffAt hf.contDiffAt h k

lemma pd_rpow {n : ℕ} (b : ℝ) (k : Fin n) {x : E n} (hx : x ≠ 0) :
    partialDir k (fun y : E n => (‖y‖ ^ 2) ^ b) x = 2 * b * x k * (‖x‖ ^ 2) ^ (b - 1) := by
  unfold partialDir
  have h0 : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := b) (Or.inl h0)
  rw [h.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

lemma sm_rpow {n : ℕ} (b : ℝ) {x : E n} (hx : x ≠ 0) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun y : E n => (‖y‖ ^ 2) ^ b) x := by
  have h0 : ‖x‖ ^ 2 ≠ 0 := by positivity
  exact (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne h0

lemma sm_coord {n : ℕ} (i : Fin n) (x : E n) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun y : E n => y i) x :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.contDiffAt

noncomputable def KK {n : ℕ} (i j : Fin n) (x : E n) : ℝ :=
  x i * x j * (‖x‖ ^ 2) ^ (-((n : ℝ) + 2) / 2)

lemma KK_sm {n : ℕ} (i j : Fin n) {x : E n} (hx : x ≠ 0) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (KK i j) x :=
  ((sm_coord i x).mul (sm_coord j x)).mul (sm_rpow _ hx)

lemma pd_KK {n : ℕ} (i j k : Fin n) {x : E n} (hx : x ≠ 0) :
    partialDir k (KK i j) x =
      ((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) * (‖x‖ ^ 2) ^ (-((n : ℝ) + 2) / 2)
      + x i * x j * (2 * (-((n : ℝ) + 2) / 2) * x k * (‖x‖ ^ 2) ^ (-((n : ℝ) + 2) / 2 - 1)) := by
  unfold KK
  have h1 : DifferentiableAt ℝ (fun y : E n => y i) x := (sm_coord i x (m := 1)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y : E n => y j) x := (sm_coord j x (m := 1)).differentiableAt (by simp)
  rw [pd_mul (h1.fun_mul h2) ((sm_rpow _ hx (m := 1)).differentiableAt (by simp)), pd_mul h1 h2,
    pd_coord, pd_coord, pd_rpow _ _ hx]
  ring

lemma pd2_KK {n : ℕ} (i j k l : Fin n) {x : E n} (hx : x ≠ 0) (b : ℝ) (hb : b = -((n : ℝ) + 2) / 2) :
    partialDir l (partialDir k (KK i j)) x =
      ((if i = k then 1 else 0) * (if j = l then 1 else 0) + (if j = k then 1 else 0) * (if i = l then 1 else 0)) * (‖x‖ ^ 2) ^ b
      + ((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) * (2 * b * x l * (‖x‖ ^ 2) ^ (b - 1))
      + (((if i = l then 1 else 0) * x j + (if j = l then 1 else 0) * x i) * (2 * b * x k)
        + x i * x j * (2 * b * (if k = l then 1 else 0))) * (‖x‖ ^ 2) ^ (b - 1)
      + x i * x j * (2 * b * x k) * (2 * (b - 1) * x l * (‖x‖ ^ 2) ^ (b - 1 - 1)) := by
  have hev : partialDir k (KK i j) =ᶠ[𝓝 x] fun x =>
      ((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) * (‖x‖ ^ 2) ^ b
      + (x i * x j) * (2 * b * x k) * (‖x‖ ^ 2) ^ (b - 1) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [pd_KK i j k hy, hb]; ring
  rw [pd_congr hev]
  have d : ∀ i : Fin n, DifferentiableAt ℝ (fun y : E n => y i) x := fun i =>
    (sm_coord i x (m := 1)).differentiableAt (by simp)
  have r : ∀ b : ℝ, DifferentiableAt ℝ (fun y : E n => (‖y‖ ^ 2) ^ b) x := fun b =>
    (sm_rpow b hx (m := 1)).differentiableAt (by simp)
  have d1 : DifferentiableAt ℝ (fun x : E n => ((if i = k then (1:ℝ) else 0) * x j + (if j = k then 1 else 0) * x i)) x :=
    ((d j).const_mul _).add ((d i).const_mul _)
  have d2 : DifferentiableAt ℝ (fun x : E n => (x i * x j)) x := (d i).mul (d j)
  have d3 : DifferentiableAt ℝ (fun x : E n => (2 * b * x k)) x := (d k).const_mul _
  rw [pd_add (d1.fun_mul (r b)) ((d2.fun_mul d3).fun_mul (r (b-1))), pd_mul d1 (r b), pd_mul (d2.fun_mul d3) (r (b-1)),
    pd_mul d2 d3, pd_mul (d i) (d j), pd_add ((d j).const_mul _) ((d i).const_mul _),
    pd_const_mul, pd_const_mul, pd_const_mul, pd_coord, pd_coord, pd_coord, pd_rpow _ _ hx, pd_rpow _ _ hx]
  ring

lemma lap_KK {n : ℕ} (i j : Fin n) (hij : i ≠ j) {x : E n} (hx : x ≠ 0) : lap (KK i j) x = 0 := by
  unfold lap
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -((n : ℝ) + 2) / 2 := ⟨_, rfl⟩
  have h0 : 0 < ‖x‖ ^ 2 := by positivity
  have hs : (‖x‖ ^ 2) ^ (b - 1) = ‖x‖ ^ 2 * (‖x‖ ^ 2) ^ (b - 1 - 1) := by
    rw [Real.rpow_sub_one h0.ne' (b - 1)]; field_simp
  have hn : ‖x‖ ^ 2 = ∑ k, x k * x k := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  have e : ∀ k, ((if i = k then (1:ℝ) else 0) * (if j = k then 1 else 0) + (if j = k then 1 else 0) * (if i = k then 1 else 0)) * (‖x‖ ^ 2) ^ b
      + ((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) * (2 * b * x k * (‖x‖ ^ 2) ^ (b - 1))
      + (((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) * (2 * b * x k)
        + x i * x j * (2 * b * (if k = k then 1 else 0))) * (‖x‖ ^ 2) ^ (b - 1)
      + x i * x j * (2 * b * x k) * (2 * (b - 1) * x k * (‖x‖ ^ 2) ^ (b - 1 - 1))
      = (if i = k then 4 * b * x i * x j * (‖x‖ ^ 2) ^ (b - 1) else 0) + (if j = k then 4 * b * x i * x j * (‖x‖ ^ 2) ^ (b - 1) else 0)
       + x i * x j * 2 * b * (‖x‖ ^ 2) ^ (b - 1) + (x k * x k) * (x i * x j * (2 * b) * (2 * (b - 1)) * (‖x‖ ^ 2) ^ (b - 1 - 1)) := by
    intro k
    by_cases h1 : i = k
    · subst h1; simp [hij.symm]; ring
    · by_cases h2 : j = k
      · subst h2; simp [h1]; ring
      · simp [h1, h2]; ring
  rw [Finset.sum_congr rfl (fun k _ => (pd2_KK i j k k hx b hb).trans (e k))]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul (s := Finset.univ) (f := fun k => x k * x k), ← hn]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hs]
  have : (n : ℝ) = -2 * b - 2 := by rw [hb]; ring
  rw [this]; ring

lemma KK_smul {n : ℕ} (i j : Fin n) (x : E n) : KK i j ((2:ℝ) • x) = (2 ^ n)⁻¹ * KK i j x := by
  unfold KK
  rw [norm_smul, mul_pow, Real.mul_rpow (by positivity) (by positivity)]
  have : ((‖(2:ℝ)‖) ^ 2) ^ (-((n : ℝ) + 2) / 2) = (2 ^ n)⁻¹ * 4⁻¹ := by
    rw [Real.norm_of_nonneg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2:ℕ):ℝ) * (-((n : ℝ) + 2) / 2) = -((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, pow_add, mul_inv]
    norm_num
  rw [this]; simp; ring

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

lemma pd_hcs {n : ℕ} {f : E n → ℝ} (hf : HasCompactSupport f) (k : Fin n) :
    HasCompactSupport (partialDir k f) := by
  have := hf.fderiv (𝕜 := ℝ)
  exact this.comp_left (g := fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) (by simp)

lemma ibp {n : ℕ} {f g : E n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (k : Fin n) :
    ∫ x, partialDir k f x * g x = - ∫ x, f x * partialDir k g x := by
  have h1 : Continuous (partialDir k f) := (pd_contDiff (m := 0) hf (by simp) k).continuous
  have h2 : Continuous (partialDir k g) := (pd_contDiff (m := 0) hg (by simp) k).continuous
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure (E n)))
    (f := f) (g := g) (v := EuclideanSpace.single k 1)
    ((h1.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul h2).integrable_of_hasCompactSupport (pd_hcs hc k).mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  unfold partialDir
  linarith

lemma ibp2 {n : ℕ} {f g : E n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (k l : Fin n) :
    ∫ x, partialDir k (partialDir l f) x * g x = ∫ x, f x * partialDir l (partialDir k g) x := by
  rw [ibp (pd_contDiff hf (by norm_num [one_add_one_eq_two]) l) (hg.of_le (by norm_num)) hc,
    ibp (hf.of_le (by norm_num)) (pd_contDiff hg (by norm_num [one_add_one_eq_two]) k) (pd_hcs hc k), neg_neg]

lemma lap_ibp {n : ℕ} {f g : E n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    ∫ x, lap f x * g x = ∫ x, f x * lap g x := by
  have c2 : ∀ {f : E n → ℝ} (_ : ContDiff ℝ 2 f) (k l : Fin n), Continuous (partialDir k (partialDir l f)) :=
    fun hf k l => (pd_contDiff (m := 0) (pd_contDiff (m := 1) hf (by norm_num [one_add_one_eq_two]) l) (by simp) k).continuous
  unfold lap
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => ibp2 hf hg hc k k
  · intro k _
    exact (hf.continuous.mul (c2 hg k k)).integrable_of_hasCompactSupport (pd_hcs (pd_hcs hc k) k).mul_left
  · intro k _
    exact ((c2 hf k k).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left

lemma lap_congr {n : ℕ} {f g : E n → ℝ} {x : E n} (h : f =ᶠ[𝓝 x] g) : lap f x = lap g x := by
  unfold lap
  exact Finset.sum_congr rfl fun k _ => pd_congr (pd_congr_ev h k) k

lemma lap_contDiff {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) := by
  unfold lap
  exact ContDiff.sum fun k _ => pd_contDiff (m := ∞) (p := ∞) (pd_contDiff (m := ∞) (p := ∞) hf (by simp) k) (by simp) k

theorem testfn {n : ℕ} (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ (φ G η : E n → ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ContDiff ℝ ∞ η ∧ (∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100) ∧
      (∀ y, φ y ≠ 0 → 6/10 ≤ ‖y‖ ∧ ‖y‖ ≤ 18/10) ∧
      (∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)) ∧
      0 < ∫ y, partialDir i (partialDir j η) y * φ y := by
  let χ : ContDiffBump (0 : E n) := ⟨12/10, 18/10, by norm_num, by norm_num⟩
  let F : E n → ℝ := fun x => KK i j x * (1 - χ x)
  have hχ1 : ∀ x : E n, ‖x‖ ≤ 12/10 → χ x = 1 := fun x hx => χ.one_of_mem_closedBall (by simpa using hx)
  have hχ0 : ∀ x : E n, 18/10 ≤ ‖x‖ → χ x = 0 := fun x hx => χ.zero_of_le_dist (by simpa using hx)
  have F0 : ∀ x : E n, ‖x‖ ≤ 12/10 → F x = 0 := fun x hx => by simp [F, hχ1 x hx]
  have F1 : ∀ x : E n, 18/10 ≤ ‖x‖ → F x = KK i j x := fun x hx => by simp [F, hχ0 x hx]
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · have : F =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < 1 by norm_num)] with y hy
        rw [hx] at hy
        exact F0 y (by have : ‖y‖ < 1 := by simpa using hy
                       linarith)
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact (KK_sm i j hx).mul (contDiffAt_const.sub χ.contDiffAt)
  let φ : E n → ℝ := fun x => 2 ^ n * F ((2:ℝ) • x) - F x
  have nsm : ∀ x : E n, ‖(2:ℝ) • x‖ = 2 * ‖x‖ := fun x => by rw [norm_smul]; norm_num
  have hF2 : ContDiff ℝ ∞ (fun x : E n => F ((2:ℝ) • x)) := hF.comp (contDiff_const_smul _)
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul hF2).sub hF
  have φs : ∀ y, φ y ≠ 0 → 6/10 ≤ ‖y‖ ∧ ‖y‖ ≤ 18/10 := by
    intro y hy
    constructor
    · by_contra h
      push Not at h
      exact hy (by simp only [φ]; rw [F0 y (by linarith), F0 _ (by rw [nsm]; linarith)]; simp)
    · by_contra h
      push Not at h
      apply hy
      simp only [φ]
      rw [F1 y (by linarith), F1 _ (by rw [nsm]; linarith), KK_smul]
      field_simp; ring
  have φK : ∀ y : E n, 9/10 ≤ ‖y‖ → ‖y‖ ≤ 12/10 → φ y = KK i j y := by
    intro y h1 h2
    simp only [φ]
    rw [F0 y h2, F1 _ (by rw [nsm]; linarith), KK_smul]
    field_simp; ring
  have φcs : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (18/10))
    intro y hy; simpa using (φs y hy).2
  let G : E n → ℝ := fun x => - lap F x
  have hG : ContDiff ℝ ∞ G := (lap_contDiff hF).neg
  have Gcs : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (18/10))
    intro y hy
    by_contra h
    have h' : 18/10 < ‖y‖ := by simpa using h
    apply hy
    have : F =ᶠ[𝓝 y] KK i j := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h'] with z hz using F1 z (le_of_lt hz)
    have hy0 : y ≠ 0 := by rintro rfl; norm_num at h'
    simp only [G]; rw [lap_congr this, lap_KK i j hij hy0, neg_zero]
  have lapφ : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y) := by
    intro y
    have d : ∀ {f : E n → ℝ}, ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x := fun h x => h.differentiable (by simp) x
    have p : ∀ {f : E n → ℝ}, ContDiff ℝ ∞ f → ∀ k, ContDiff ℝ ∞ (partialDir k f) := fun h k => pd_contDiff h (by simp) k
    have e : ∀ k, partialDir k (partialDir k φ) y =
        2 ^ (n+2) * partialDir k (partialDir k F) ((2:ℝ) • y) - partialDir k (partialDir k F) y := by
      intro k
      have e1 : partialDir k φ = fun x => 2 ^ n * partialDir k (fun x => F ((2:ℝ) • x)) x - partialDir k F x := by
        ext x
        rw [show φ = fun x => 2 ^ n * F ((2:ℝ) • x) - F x from rfl,
          pd_sub ((d hF2 x).const_mul _) (d hF x), pd_const_mul]
      rw [e1, pd_sub ((d (p hF2 k) y).const_mul _) (d (p hF k) y), pd_const_mul, pd2_smul]
      ring
    unfold lap at *
    simp only [G, lap, e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  -- the bump
  let e : E n := EuclideanSpace.single l 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := by intro h; rw [h] at he; simp at he
  have hval : partialDir j (partialDir i (KK i j)) e = 1 := by
    rw [pd2_KK i j i j he0 _ rfl]
    simp [e, hij, hij.symm, hil, hjl]
  have hct : ContinuousAt (partialDir j (partialDir i (KK i j))) e :=
    (pd_contDiffAt (m := 0) (pd_contDiffAt (m := 1) (KK_sm i j he0 (m := 2))
      (by norm_num [one_add_one_eq_two]) i) (by simp) j).continuousAt
  have hpos : ∀ᶠ y in 𝓝 e, 0 < partialDir j (partialDir i (KK i j)) y :=
    hct.eventually (lt_mem_nhds (by rw [hval]; norm_num))
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  let r' := min r (1/20)
  have hr' : 0 < r' := lt_min hr (by norm_num)
  let η : ContDiffBump e := ⟨r'/2, r', by linarith, by linarith⟩
  have hηn : ∀ y, η y ≠ 0 → y ∈ Metric.ball e r' := by
    intro y hy
    have : y ∈ Function.support η := hy
    rwa [η.support_eq] at this
  have hηs : ∀ y : E n, y ∈ Metric.ball e r' → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100 := by
    intro y hy
    have h1 : ‖y - e‖ < 1/20 := by
      have := Metric.mem_ball.1 hy
      rw [dist_eq_norm] at this
      exact this.trans_le (min_le_right _ _)
    have h2 := norm_sub_norm_le y e
    have h3 := norm_sub_norm_le e y
    rw [norm_sub_rev] at h3
    rw [he] at h2 h3
    constructor <;> linarith
  refine ⟨φ, G, η, hφ, φcs, hG, Gcs, η.contDiff, fun y hy => hηs y (hηn y hy), φs, lapφ, ?_⟩
  rw [ibp2 η.contDiff (by exact_mod_cast contDiff_infty.1 hφ 2) φcs]
  have hloc : ∀ y ∈ Metric.ball e r', partialDir j (partialDir i φ) y = partialDir j (partialDir i (KK i j)) y := by
    intro y hy
    apply pd_congr (pd_congr_ev _ i)
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    obtain ⟨a, b⟩ := hηs z hz
    exact φK z (by linarith) (by linarith)
  have hcont : Continuous (fun x => η x * partialDir j (partialDir i φ) x) :=
    η.continuous.mul (pd_contDiff (m := ∞) (pd_contDiff (m := ∞) hφ (by simp) i) (by simp) j).continuous
  apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e) (η.hasCompactSupport.mul_right)
  · intro y
    by_cases hy : η y = 0
    · simp [hy]
    · have hb := hηn y hy
      simp only [Pi.zero_apply]
      rw [hloc y hb]
      exact mul_nonneg η.nonneg (hrp y (Metric.ball_subset_ball (min_le_left _ _) hb)).le
  · rw [hloc e (Metric.mem_ball_self hr'), hval, η.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    norm_num

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

def PB (a : ℕ → ℝ) : Prop := ∃ C, ∀ N, |∑ m ∈ Finset.range N, a m| ≤ C

lemma PB.add {a b : ℕ → ℝ} (ha : PB a) (hb : PB b) : PB (fun m => a m + b m) := by
  obtain ⟨C, hC⟩ := ha; obtain ⟨D, hD⟩ := hb
  refine ⟨C + D, fun N => ?_⟩
  rw [Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (hC N) (hD N))

lemma PB.smul {a : ℕ → ℝ} (ha : PB a) (c : ℝ) : PB (fun m => c * a m) := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨|c| * C, fun N => ?_⟩
  rw [← Finset.mul_sum, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC N) (abs_nonneg _)

lemma PB.sub {a b : ℕ → ℝ} (ha : PB a) (hb : PB b) : PB (fun m => a m - b m) := by
  have := ha.add (hb.smul (-1)); simpa [sub_eq_add_neg] using this

lemma PB_of_ev_geom {a : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ m in atTop, |a m| ≤ C * (1/2)^m) : PB a := by
  have hs : Summable a := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun m => C * (1/2:ℝ)^m) ?_ (by simpa using h)
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  refine ⟨∑' m, |a m|, fun N => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hs.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)

lemma PB.congr {a b : ℕ → ℝ} (ha : PB a) (h : ∀ᶠ m in atTop, a m = b m) : PB b := by
  have : PB (fun m => b m - a m) := PB_of_ev_geom (C := 0) (by filter_upwards [h] with m hm; simp [hm])
  simpa using this.add ha

def CN {n : ℕ} (q : E n) (f : E n → ℝ) : Prop := ∀ᶠ x in 𝓝 q, ContinuousAt f x

def SS {n : ℕ} (q : E n) (f : E n → ℝ) : Prop :=
  CN q f ∧ ∃ c, (fun x => f x - c) =O[𝓝 q] (fun x => x - q)

noncomputable def am {n : ℕ} (φ f : E n → ℝ) (m : ℕ) : ℝ := ∫ y, f ((1/2 : ℝ) ^ m • y) * φ y

lemma cont_mul_of {n : ℕ} {f φ : E n → ℝ} (hφ : Continuous φ) (h : ∀ y ∈ tsupport φ, ContinuousAt f y) :
    Continuous (fun y => f y * φ y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport φ
  · exact (h y hy).mul hφ.continuousAt
  · have : (fun y => f y * φ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
    exact continuousAt_const.congr this.symm

/-- anything true near zero is true at all points of the scaled support, eventually -/
lemma ev_scale {n : ℕ} {φ : E n → ℝ} (hc : HasCompactSupport φ) {P : E n → Prop} (h : ∀ᶠ x in 𝓝 (0 : E n), P x) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ tsupport φ, P ((1/2 : ℝ) ^ m • y) := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff_ball.1 h
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have h1 : Tendsto (fun m : ℕ => (1/2 : ℝ) ^ m * (|R| + 1)) atTop (𝓝 (0 * (|R| + 1))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hr)] with m hm y hy
  apply hP
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ hm
  have := hR y hy
  gcongr
  linarith [le_abs_self R]

lemma cont_scale {n : ℕ} {φ f : E n → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hf : CN 0 f) :
    ∀ᶠ m : ℕ in atTop, Integrable (fun y => f ((1/2 : ℝ) ^ m • y) * φ y) := by
  filter_upwards [ev_scale hc hf] with m hm
  refine (cont_mul_of hφ fun y hy => ?_).integrable_of_hasCompactSupport hc.mul_left
  exact ContinuousAt.comp (g := f) (f := fun y => (1/2 : ℝ) ^ m • y) (hm y hy) (continuous_const_smul _).continuousAt

lemma am_congr {n : ℕ} {φ f g : E n → ℝ} (hc : HasCompactSupport φ) (h : f =ᶠ[𝓝 0] g) :
    ∀ᶠ m in atTop, am φ f m = am φ g m := by
  filter_upwards [ev_scale hc h] with m hm
  unfold am
  congr 1; ext y
  by_cases hy : y ∈ tsupport φ
  · rw [hm y hy]
  · simp [image_eq_zero_of_notMem_tsupport hy]

lemma am_add {n : ℕ} {φ f g : E n → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hf : CN 0 f) (hg : CN 0 g) :
    ∀ᶠ m in atTop, am φ (fun x => f x + g x) m = am φ f m + am φ g m := by
  filter_upwards [cont_scale hφ hc hf, cont_scale hφ hc hg] with m h1 h2
  unfold am
  rw [← integral_add h1 h2]
  congr 1; ext y; ring

lemma am_smul {n : ℕ} {φ f : E n → ℝ} (c : ℝ) (m : ℕ) : am φ (fun x => c * f x) m = c * am φ f m := by
  unfold am
  rw [← integral_const_mul]
  congr 1; ext y; ring

lemma PB_SS {n : ℕ} {φ f : E n → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (h0 : ∫ y, φ y = 0)
    (hf : SS 0 f) : PB (am φ f) := by
  obtain ⟨hcn, c, hO⟩ := hf
  obtain ⟨C, hC⟩ := hO.bound
  have hi : Integrable (fun y => C * (‖y‖ * |φ y|)) :=
    ((continuous_norm.mul hφ.abs).integrable_of_hasCompactSupport (hc.norm.mul_left)).const_mul _
  apply PB_of_ev_geom (C := ∫ y, C * (‖y‖ * |φ y|))
  filter_upwards [cont_scale hφ hc hcn, ev_scale hc hC] with m h1 h2
  have : am φ f m = ∫ y, (f ((1/2 : ℝ) ^ m • y) - c) * φ y := by
    unfold am
    have : (fun y => (f ((1/2 : ℝ) ^ m • y) - c) * φ y) = fun y => f ((1/2 : ℝ) ^ m • y) * φ y - c * φ y := by
      ext y; ring
    rw [this, integral_sub h1 ((hφ.integrable_of_hasCompactSupport hc).const_mul c), integral_const_mul, h0]
    simp
  rw [this, ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards with y
  by_cases hy : y ∈ tsupport φ
  · have := h2 y hy
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (show (0:ℝ) ≤ (1/2)^m by positivity)] at this
    rw [norm_mul, Real.norm_eq_abs (φ y)]
    calc _ ≤ C * ((1/2)^m * ‖y‖) * |φ y| := by gcongr
      _ = _ := by ring
  · simp [image_eq_zero_of_notMem_tsupport hy]

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

lemma lap_smul {n : ℕ} (c : ℝ) (f : E n → ℝ) (x : E n) :
    lap (fun y => f (c • y)) x = c ^ 2 * lap f (c • x) := by
  unfold lap; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => pd2_smul c f x k k

noncomputable def bet {n : ℕ} (G w : E n → ℝ) (m : ℕ) : ℝ := 4 ^ m * ∫ y, w ((1/2 : ℝ) ^ m • y) * G y

lemma half_sq (m : ℕ) : (4:ℝ) ^ m * ((1/2 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num

lemma tele {n : ℕ} {φ G w : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hl : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)) (hw : ContDiff ℝ 2 w) (m : ℕ) :
    am φ (lap w) m = bet G w m - bet G w (m + 1) := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have hwc : ContDiff ℝ 2 (fun y : E n => w ((1/2 : ℝ) ^ m • y)) := hw.comp (contDiff_const_smul _)
  have e1 : am φ (lap w) m = 4 ^ m * ∫ y, lap (fun y => w ((1/2 : ℝ) ^ m • y)) y * φ y := by
    unfold am; rw [← integral_const_mul]
    congr 1; ext y
    rw [lap_smul, ← mul_assoc, ← mul_assoc, half_sq, one_mul]
  have i1 : Integrable (fun y : E n => w ((1/2 : ℝ) ^ m • y) * G y) :=
    (hwc.continuous.mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left
  have hG2c : HasCompactSupport (fun y : E n => G ((2:ℝ) • y)) := hGc.comp_smul (by norm_num)
  have i2 : Integrable (fun y : E n => w ((1/2 : ℝ) ^ m • y) * G ((2:ℝ) • y)) :=
    (hwc.continuous.mul (hG.continuous.comp (continuous_const_smul _))).integrable_of_hasCompactSupport hG2c.mul_left
  have e2 : ∫ y : E n, w ((1/2 : ℝ) ^ m • y) * G ((2:ℝ) • y) = (2 ^ n)⁻¹ * ∫ y, w ((1/2 : ℝ) ^ (m+1) • y) * G y := by
    have := Measure.integral_comp_smul (volume : Measure (E n)) (fun z => w ((1/2 : ℝ) ^ (m+1) • z) * G z) (2:ℝ)
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
    rw [abs_of_pos (by positivity)] at this
    rw [← this]
    congr 1; ext y
    rw [smul_smul, show (1/2 : ℝ) ^ (m+1) * 2 = (1/2)^m by rw [pow_succ]; ring]
  rw [e1, lap_ibp hwc hφ2 hc]
  have e3 : ∫ y, w ((1/2 : ℝ) ^ m • y) * lap φ y = (∫ y, w ((1/2 : ℝ) ^ m • y) * G y)
      - 2 ^ (n+2) * ∫ y : E n, w ((1/2 : ℝ) ^ m • y) * G ((2:ℝ) • y) := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    congr 1; ext y; rw [hl]; ring
  rw [e3, e2]; unfold bet
  have : (2:ℝ)^n ≠ 0 := by positivity
  field_simp; ring

lemma pd_clm {n : ℕ} (l : E n →L[ℝ] ℝ) (k : Fin n) (x : E n) : partialDir k l x = l (EuclideanSpace.single k 1) := by
  unfold partialDir; rw [l.fderiv]

lemma pd_const {n : ℕ} (c : ℝ) (k : Fin n) (x : E n) : partialDir k (fun _ => c) x = 0 := by
  unfold partialDir; simp

lemma mom0 {n : ℕ} {φ G : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hl : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)) : ∫ y, G y = 0 := by
  have h := tele hφ hc hG hGc hl (contDiff_const (c := (1:ℝ))) 0
  have h0 : lap (fun _ : E n => (1:ℝ)) = fun _ => 0 := by
    ext x; unfold lap
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show partialDir k (fun _ : E n => (1:ℝ)) = fun _ => 0 from funext (pd_const 1 k), pd_const]
  simp [am, bet, h0] at h
  linarith

lemma mom1 {n : ℕ} {φ G : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hl : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)) (l : E n →L[ℝ] ℝ) : ∫ y, l y * G y = 0 := by
  have h := tele hφ hc hG hGc hl (w := l) l.contDiff 0
  have h0 : lap (l : E n → ℝ) = fun _ => 0 := by
    ext x; unfold lap
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show partialDir k (l : E n → ℝ) = fun _ => _ from funext (pd_clm l k), pd_const]
  simp only [am, bet, h0, map_smul, smul_eq_mul, zero_mul, integral_zero, mul_assoc, integral_const_mul] at h
  norm_num at h
  linarith

lemma mom2 {n : ℕ} (i : Fin n) {φ G : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hl : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)) : ∫ y, φ y = 0 := by
  have hcd : ContDiff ℝ 2 (fun y : E n => y i * y i) := contDiff_iff_contDiffAt.2 fun x => (sm_coord i x).mul (sm_coord i x)
  have h := tele hφ hc hG hGc hl hcd 0
  have d : ∀ x, DifferentiableAt ℝ (fun y : E n => y i) x := fun x => (sm_coord i x (m := 1)).differentiableAt (by simp)
  have h0 : lap (fun y : E n => y i * y i) = fun _ => 2 := by
    ext x; unfold lap
    have : ∀ k, partialDir k (partialDir k (fun y : E n => y i * y i)) x = if i = k then 2 else 0 := by
      intro k
      rw [show partialDir k (fun y : E n => y i * y i) = fun x => (2 * if i = k then 1 else 0) * x i from ?_, pd_const_mul, pd_coord]
      · split_ifs <;> norm_num
      · ext x; rw [pd_mul (d x) (d x), pd_coord]; ring
    simp [this]
  have e : ∫ y : E n, (1/2 * y i) * (1/2 * y i) * G y = 1/4 * ∫ y : E n, y i * y i * G y := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  simp only [am, bet, h0, integral_const_mul, zero_add, pow_zero, pow_one, PiLp.smul_apply, smul_eq_mul, one_mul, e] at h
  linarith

lemma taylor2 {n : ℕ} {v : E n → ℝ} (hv : ContDiff ℝ 2 v) :
    ∃ C, ∀ᶠ x in 𝓝 (0 : E n), |v x - v 0 - fderiv ℝ v 0 x| ≤ C * ‖x‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num [one_add_one_eq_two])
  have hO := ((h1.differentiable (by simp)) 0).isBigO_sub
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hC
  refine ⟨C, Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun x hx => ?_⟩⟩
  have hd := hv.differentiable (by simp)
  have hx' : ‖x‖ < r := by simpa using hx
  have hC0 : 0 ≤ C * ‖x‖ := by
    have := hb x hx; rw [sub_zero] at this; exact (norm_nonneg _).trans this
  have key := (convex_closedBall (0 : E n) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => v x - fderiv ℝ v 0 x) (f' := fun y => fderiv ℝ v y - fderiv ℝ v 0) (C := C * ‖x‖)
    (x := 0) (y := x)
    (fun y _ => ((hd y).hasFDerivAt.sub (fderiv ℝ v 0).hasFDerivAt).hasFDerivWithinAt)
    (fun y hy => by
      have hy' : ‖y‖ ≤ ‖x‖ := by simpa using hy
      have := hb y (by simpa using hy'.trans_lt hx')
      rw [sub_zero] at this
      by_cases hC : 0 ≤ C
      · exact this.trans (by gcongr)
      · have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
        have hy0 : y = 0 := by rw [this] at hy'; simpa using hy'
        rw [hy0]; simpa using hC0)
    (by simp) (by simp)
  simp only [map_zero, sub_zero, Real.norm_eq_abs] at key
  calc _ = |v x - (fderiv ℝ v 0) x - v 0| := by congr 1; ring
    _ ≤ _ := key
    _ = _ := by ring

lemma PB_lap {n : ℕ} {φ G v : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hl : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)) (hv : ContDiff ℝ 2 v) :
    PB (am φ (lap v)) := by
  obtain ⟨C, hC⟩ := taylor2 hv
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hi : Integrable (fun y : E n => C * (‖y‖^2 * |G y|)) :=
    (((continuous_norm.pow 2).mul hG.continuous.abs).integrable_of_hasCompactSupport (hGc.norm.mul_left)).const_mul _
  have hb : ∀ᶠ m in atTop, |bet G v m| ≤ ∫ y, C * (‖y‖^2 * |G y|) := by
    filter_upwards [ev_scale hGc hC] with m hm
    have i1 : Integrable (fun y : E n => v ((1/2 : ℝ) ^ m • y) * G y) :=
      ((hv.continuous.comp (continuous_const_smul _)).mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left
    have i3 : Integrable (fun y : E n => fderiv ℝ v 0 y * G y) :=
      ((fderiv ℝ v 0).continuous.mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left
    have : bet G v m = ∫ y, 4 ^ m * ((v ((1/2 : ℝ) ^ m • y) - v 0 - fderiv ℝ v 0 ((1/2 : ℝ) ^ m • y)) * G y) := by
      unfold bet
      rw [integral_const_mul]; congr 1
      have : (fun y => (v ((1/2 : ℝ) ^ m • y) - v 0 - fderiv ℝ v 0 ((1/2 : ℝ) ^ m • y)) * G y) =
        fun y => (v ((1/2 : ℝ) ^ m • y) * G y - v 0 * G y) - (1/2 : ℝ) ^ m * (fderiv ℝ v 0 y * G y) := by
        ext y; rw [map_smul, smul_eq_mul]; ring
      have I1 : Integrable (fun y : E n => v ((1/2 : ℝ) ^ m • y) * G y - v 0 * G y) := i1.sub (hGi.const_mul _)
      rw [this, integral_sub I1 (i3.const_mul _), integral_sub i1 (hGi.const_mul _),
        integral_const_mul, integral_const_mul, mom0 hφ hc hG hGc hl, mom1 hφ hc hG hGc hl]
      ring
    rw [this, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hi
    filter_upwards with y
    by_cases hy : y ∈ tsupport G
    · have := hm y hy
      rw [norm_smul, Real.norm_of_nonneg (show (0:ℝ) ≤ (1/2)^m by positivity)] at this
      rw [norm_mul, norm_mul, Real.norm_eq_abs (G y), Real.norm_eq_abs (_ - _), Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 4 ^ m * ((C * ((1/2)^m * ‖y‖)^2) * |G y|) := by gcongr
        _ = (4 ^ m * ((1/2)^m)^2) * (C * (‖y‖^2 * |G y|)) := by ring
        _ = _ := by rw [half_sq, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hbb : ∃ D, ∀ m, |bet G v m| ≤ D := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 hb
    refine ⟨max (∫ y, C * (‖y‖^2 * |G y|)) (∑ m ∈ Finset.range M, |bet G v m|), fun m => ?_⟩
    by_cases h : M ≤ m
    · exact (hM m h).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f := fun m => |bet G v m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (not_le.1 h))).trans (le_max_right _ _)
  obtain ⟨D, hD⟩ := hbb
  refine ⟨D + D, fun N => ?_⟩
  rw [Finset.sum_congr rfl fun m _ => tele hφ hc hG hGc hl hv m, Finset.sum_range_sub' ]
  exact (abs_sub _ _).trans (add_le_add (hD 0) (hD N))

lemma ext_C2 {n : ℕ} {v : E n → ℝ} (hv : ContDiffAt ℝ 2 v 0) : ∃ w, ContDiff ℝ 2 w ∧ w =ᶠ[𝓝 0] v := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hv.eventually (by simp))
  let χ : ContDiffBump (0 : E n) := ⟨r/4, r/2, by linarith, by linarith⟩
  refine ⟨fun x => χ x * v x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E n) r
    · exact χ.contDiffAt.mul (hb x hx)
    · have : (fun x => χ x * v x) =ᶠ[𝓝 x] fun _ => 0 := by
        have hx' : x ∉ tsupport χ := by
          rw [χ.tsupport_eq]; intro h
          have h1 : ‖x‖ ≤ r/2 := by simpa using h
          have h2 : r ≤ ‖x‖ := by simpa using hx
          linarith
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]

lemma PB_lap' {n : ℕ} {φ G v : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hl : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)) (hv : ContDiffAt ℝ 2 v 0) :
    PB (am φ (lap v)) := by
  obtain ⟨w, hw, hwv⟩ := ext_C2 hv
  exact (PB_lap hφ hc hG hGc hl hw).congr (am_congr hc (by
    filter_upwards [hwv.eventuallyEq_nhds] with x hx using lap_congr hx))

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

section
variable {n : ℕ} {q : E n}

lemma CN_of_C1 {m : WithTop ℕ∞} {f : E n → ℝ} (h : ContDiffAt ℝ m f q) (hm : m ≠ ∞) : CN q f :=
  (h.eventually hm).mono fun _ hx => hx.continuousAt

lemma CN.add {f g : E n → ℝ} (hf : CN q f) (hg : CN q g) : CN q (fun x => f x + g x) := by
  filter_upwards [hf, hg] with x a b using a.add b
lemma CN.sub {f g : E n → ℝ} (hf : CN q f) (hg : CN q g) : CN q (fun x => f x - g x) := by
  filter_upwards [hf, hg] with x a b using a.sub b
lemma CN.mul {f g : E n → ℝ} (hf : CN q f) (hg : CN q g) : CN q (fun x => f x * g x) := by
  filter_upwards [hf, hg] with x a b using a.mul b
lemma CN.cmul {f : E n → ℝ} (c : ℝ) (hf : CN q f) : CN q (fun x => c * f x) := by
  filter_upwards [hf] with x a using a.const_mul c
lemma CN.sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} (hf : ∀ i, CN q (f i)) : CN q (fun x => ∑ i ∈ s, f i x) := by
  have : ∀ᶠ x in 𝓝 q, ∀ i ∈ s, ContinuousAt (f i) x := (Finset.eventually_all s).2 fun i _ => hf i
  filter_upwards [this] with x hx
  exact tendsto_finsetSum _ hx
lemma CN.congr {f g : E n → ℝ} (hf : CN q f) (h : f =ᶠ[𝓝 q] g) : CN q g := by
  filter_upwards [hf, h.eventuallyEq_nhds] with x a b using a.congr b

lemma SS.congr {f g : E n → ℝ} (hf : SS q f) (h : f =ᶠ[𝓝 q] g) : SS q g := by
  obtain ⟨a, c, b⟩ := hf
  refine ⟨a.congr h, c, b.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h] with x hx; rw [hx]

lemma SS_of_C1 {m : WithTop ℕ∞} {f : E n → ℝ} (h : ContDiffAt ℝ m f q) (hm : 1 ≤ m) : SS q f := by
  have h1 : ContDiffAt ℝ 1 f q := h.of_le hm
  exact ⟨CN_of_C1 h1 (by simp), f q, (h1.differentiableAt (by simp)).isBigO_sub⟩

lemma SS.add {f g : E n → ℝ} (hf : SS q f) (hg : SS q g) : SS q (fun x => f x + g x) := by
  obtain ⟨a, c, b⟩ := hf; obtain ⟨a', c', b'⟩ := hg
  exact ⟨a.add a', c + c', (b.add b').congr_left fun x => by ring⟩
lemma SS.cmul {f : E n → ℝ} (r : ℝ) (hf : SS q f) : SS q (fun x => r * f x) := by
  obtain ⟨a, c, b⟩ := hf
  exact ⟨a.cmul r, r * c, (b.const_mul_left r).congr_left fun x => by ring⟩
lemma SS.sub {f g : E n → ℝ} (hf : SS q f) (hg : SS q g) : SS q (fun x => f x - g x) :=
  (hf.add (hg.cmul (-1))).congr (Eventually.of_forall fun x => by ring)
lemma SS_zero : SS q (fun _ => 0) := SS_of_C1 (m := 1) contDiffAt_const le_rfl
lemma SS.sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} (hf : ∀ i, SS q (f i)) : SS q (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SS_zero
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (hf a).add ih

lemma CN_bdd {F : E n → ℝ} (hF : CN q F) : F =O[𝓝 q] (fun _ => (1:ℝ)) :=
  (hF.self_of_nhds.tendsto).isBigO_one ℝ

lemma SS_freeze {m : WithTop ℕ∞} {a F : E n → ℝ} (ha : ContDiffAt ℝ m a q) (hm : 1 ≤ m) (hF : CN q F) :
    SS q (fun x => a x * F x - a q * F x) := by
  have h1 : ContDiffAt ℝ 1 a q := ha.of_le hm
  refine ⟨((CN_of_C1 h1 (by simp)).mul hF).sub (hF.cmul _), 0, ?_⟩
  have h2 : (fun x => (a x - a q) * F x) =O[𝓝 q] fun x => ‖x - q‖ := by
    refine (((h1.differentiableAt (by simp)).isBigO_sub).norm_right.mul (CN_bdd hF)).congr_right fun x => by ring
  exact (h2.congr_left fun x => by ring).of_norm_right

lemma det_C {m : WithTop ℕ∞} {M : E n → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, ContDiffAt ℝ m (fun x => M x i j) q) :
    ContDiffAt ℝ m (fun x => (M x).det) q := by
  simp_rw [Matrix.det_apply]
  refine ContDiffAt.sum fun s _ => ?_
  exact (contDiffAt_prod fun i _ => h _ _).const_smul _

lemma inv_C {m : WithTop ℕ∞} {M : E n → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, ContDiffAt ℝ m (fun x => M x i j) q)
    (hd : (M q).det ≠ 0) (i j : Fin n) : ContDiffAt ℝ m (fun x => (M x)⁻¹ i j) q := by
  have e : (fun x => (M x)⁻¹ i j) = fun x => ((M x).det)⁻¹ * (M x).adjugate i j := by
    ext x; rw [Matrix.inv_def]; simp
  rw [e]
  refine ((det_C h).inv hd).mul ?_
  simp_rw [Matrix.adjugate_apply]
  refine det_C fun a b => ?_
  by_cases hab : a = j
  · subst hab; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hab]; exact h a b

/-- principal part of the Ricci tensor with frozen inverse metric `B` -/
noncomputable def R2 (B : Matrix (Fin n) (Fin n) ℝ) (g : E n → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (x : E n) : ℝ :=
  (∑ k, ∑ m, (1/2 * B k m) * (partialDir k (partialDir i (fun y => g y j m)) x
      + partialDir k (partialDir j (fun y => g y i m)) x - partialDir k (partialDir m (fun y => g y i j)) x))
  - ∑ k, ∑ m, (1/2 * B k m) * (partialDir j (partialDir i (fun y => g y k m)) x
      + partialDir j (partialDir k (fun y => g y i m)) x - partialDir j (partialDir m (fun y => g y i k)) x)

noncomputable def PP (B : Matrix (Fin n) (Fin n) ℝ) (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) : ℝ :=
  ∑ i, ∑ j, B i j * R2 B g i j x

noncomputable def DB (B : Matrix (Fin n) (Fin n) ℝ) (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, ∑ j, B i j * partialDir i (partialDir j u) x

lemma pd1 {f : E n → ℝ} (h : ContDiffAt ℝ 2 f q) (k : Fin n) : ContDiffAt ℝ 1 (partialDir k f) q :=
  pd_contDiffAt h (by norm_num [one_add_one_eq_two]) k
lemma pd2C {f : E n → ℝ} (h : ContDiffAt ℝ 2 f q) (k l : Fin n) : CN q (partialDir k (partialDir l f)) :=
  CN_of_C1 (pd_contDiffAt (m := 0) (pd1 h l) (by simp) k) (by simp)

variable {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q) (hd : (g q).det ≠ 0)
include hg hd

lemma chr_C (c i j : Fin n) : ContDiffAt ℝ 1 (fun x => christoffel g x c i j) q := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun m _ => ?_)
  exact ((inv_C hg hd c m).of_le (by norm_num)).mul (((pd1 (hg j m) i).add (pd1 (hg i m) j)).sub (pd1 (hg i j) m))

lemma chr_pd (c i j k : Fin n) : SS q (fun x => partialDir k (fun y => christoffel g y c i j) x -
    ∑ m, (1/2 * (g q)⁻¹ c m) * (partialDir k (partialDir i (fun y => g y j m)) x
      + partialDir k (partialDir j (fun y => g y i m)) x - partialDir k (partialDir m (fun y => g y i j)) x)) := by
  have hi := fun m => inv_C hg hd c m
  let A : Fin n → E n → ℝ := fun m x => partialDir i (fun y => g y j m) x + partialDir j (fun y => g y i m) x - partialDir m (fun y => g y i j) x
  let D : Fin n → E n → ℝ := fun m x => partialDir k (partialDir i (fun y => g y j m)) x
      + partialDir k (partialDir j (fun y => g y i m)) x - partialDir k (partialDir m (fun y => g y i j)) x
  have hA : ∀ m, ContDiffAt ℝ 1 (A m) q := fun m => ((pd1 (hg j m) i).add (pd1 (hg i m) j)).sub (pd1 (hg i j) m)
  have hD : ∀ m, CN q (D m) := fun m => ((pd2C (hg j m) k i).add (pd2C (hg i m) k j)).sub (pd2C (hg i j) k m)
  have ev : ∀ᶠ x in 𝓝 q, partialDir k (fun y => christoffel g y c i j) x =
      ∑ m, (1/2 * (partialDir k (fun y => (g y)⁻¹ c m) x * A m x) + 1/2 * ((g x)⁻¹ c m * D m x)) := by
    have e1 : ∀ᶠ x in 𝓝 q, ∀ m, ContDiffAt ℝ 2 (fun y => (g y)⁻¹ c m) x := eventually_all.2 fun m => (hi m).eventually (by simp)
    have e2 : ∀ᶠ x in 𝓝 q, ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x :=
      eventually_all.2 fun a => eventually_all.2 fun b => (hg a b).eventually (by simp)
    filter_upwards [e1, e2] with x h1 h2
    have dd : ∀ a b l, DifferentiableAt ℝ (partialDir l (fun y => g y a b)) x := fun a b l => (pd1 (h2 a b) l).differentiableAt (by simp)
    have di : ∀ m, DifferentiableAt ℝ (fun y => (g y)⁻¹ c m) x := fun m => (h1 m).differentiableAt (by simp)
    have dA : ∀ m, DifferentiableAt ℝ (A m) x := fun m => ((dd j m i).add (dd i m j)).sub (dd i j m)
    unfold christoffel
    rw [pd_const_mul]
    have : partialDir k (fun y => ∑ m, (g y)⁻¹ c m * A m y) x = ∑ m, partialDir k (fun y => (g y)⁻¹ c m * A m y) x := by
      unfold partialDir
      rw [fderiv_fun_sum fun m _ => (di m).fun_mul (dA m)]
      simp
    change 1/2 * partialDir k (fun y => ∑ m, (g y)⁻¹ c m * A m y) x = _
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pd_mul (di m) (dA m)]
    have : partialDir k (A m) x = D m x := by
      simp only [A, D]
      rw [pd_sub ((dd j m i).fun_add (dd i m j)) (dd i j m), pd_add (dd j m i) (dd i m j)]
    rw [this]; ring
  have key : SS q (fun x => ∑ m, (1/2 * (partialDir k (fun y => (g y)⁻¹ c m) x * A m x) +
      1/2 * ((g x)⁻¹ c m * D m x - (g q)⁻¹ c m * D m x))) := by
    refine SS.sum _ fun m => ?_
    exact ((SS_of_C1 ((pd1 (hi m) k).mul (hA m)) le_rfl).cmul _).add ((SS_freeze (hi m) (by norm_num) (hD m)).cmul _)
  refine key.congr ?_
  filter_upwards [ev] with x hx
  rw [hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [D]; ring

lemma ric_SS (i j : Fin n) : SS q (fun x => ricci g x i j - R2 (g q)⁻¹ g i j x) := by
  have hc := fun a b c => chr_C hg hd a b c
  have h1 := SS.sum Finset.univ fun k => chr_pd hg hd k i j k
  have h2 := SS.sum Finset.univ fun k => chr_pd hg hd k i k j
  have h3 : SS q (fun x => ∑ k : Fin n, ∑ l : Fin n, christoffel g x k k l * christoffel g x l i j) :=
    SS.sum _ fun k => SS.sum _ fun l => SS_of_C1 ((hc k k l).mul (hc l i j)) le_rfl
  have h4 : SS q (fun x => ∑ k : Fin n, ∑ l : Fin n, christoffel g x k j l * christoffel g x l i k) :=
    SS.sum _ fun k => SS.sum _ fun l => SS_of_C1 ((hc k j l).mul (hc l i k)) le_rfl
  refine (((h1.sub h2).add h3).sub h4).congr (Eventually.of_forall fun x => ?_)
  simp only [ricci, R2, Finset.sum_sub_distrib]
  ring

lemma R2_CN (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : CN q (R2 B g i j) := by
  unfold R2
  refine CN.sub (CN.sum _ fun k => CN.sum _ fun m => ?_) (CN.sum _ fun k => CN.sum _ fun m => ?_)
  · exact (((pd2C (hg j m) k i).add (pd2C (hg i m) k j)).sub (pd2C (hg i j) k m)).cmul _
  · exact (((pd2C (hg k m) j i).add (pd2C (hg i m) j k)).sub (pd2C (hg i k) j m)).cmul _

lemma scal_SS : SS q (fun x => scalarCurv g x - PP (g q)⁻¹ g x) := by
  have hr : ∀ i j, CN q (fun x => ricci g x i j) := fun i j =>
    ((ric_SS hg hd i j).1.add (R2_CN hg hd (g q)⁻¹ i j)).congr (Eventually.of_forall fun x => by ring)
  have := SS.sum Finset.univ fun i => SS.sum Finset.univ fun j =>
    (SS_freeze (inv_C hg hd i j) (by norm_num) (hr i j)).add ((ric_SS hg hd i j).cmul ((g q)⁻¹ i j))
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [scalarCurv, PP, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma lb_SS {u : E n → ℝ} (hu : ContDiffAt ℝ 2 u q) : SS q (fun x => laplaceBeltrami g u x - DB (g q)⁻¹ u x) := by
  have h1 : ∀ i j, SS q (fun x => ((g x)⁻¹ i j * partialDir i (partialDir j u) x - (g q)⁻¹ i j * partialDir i (partialDir j u) x)
      + (-1) * ((g x)⁻¹ i j * ∑ k, christoffel g x k i j * partialDir k u x)) := by
    intro i j
    refine (SS_freeze (inv_C hg hd i j) (by norm_num) (pd2C hu i j)).add (SS.cmul _ (SS_of_C1 (m := 1) ?_ le_rfl))
    exact ((inv_C hg hd i j).of_le (by norm_num)).mul (ContDiffAt.sum fun k _ => (chr_C hg hd k i j).mul (pd1 hu k))
  refine (SS.sum Finset.univ fun i => SS.sum Finset.univ fun j => h1 i j).congr (Eventually.of_forall fun x => ?_)
  simp only [laplaceBeltrami, DB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- a `C²` solution that does not vanish at `q` turns the principal part of the curvature into a frozen Laplacian -/
lemma sol_SS (hn : 2 < n) {u : E n → ℝ} (hu : ContDiffAt ℝ 2 u q) (hq : u q ≠ 0)
    (he : ∀ᶠ x in 𝓝 q, conformalLaplace g u x = 0) :
    ∃ r : ℝ, SS q (fun x => PP (g q)⁻¹ g x - r * DB (g q)⁻¹ u x) := by
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  let c : ℝ := ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1))
  have hc : c ≠ 0 := by
    apply div_ne_zero <;> [linarith; apply mul_ne_zero <;> linarith]
  have hR : CN q (scalarCurv g) := by
    have : CN q (PP (g q)⁻¹ g) := CN.sum _ fun i => CN.sum _ fun j => (R2_CN hg hd _ i j).cmul _
    exact ((scal_SS hg hd).1.add this).congr (Eventually.of_forall fun x => by ring)
  have h1 := SS_freeze hu (by norm_num) hR
  have h2 := lb_SS hg hd hu
  have h3 := scal_SS hg hd
  refine ⟨(c * u q)⁻¹, ?_⟩
  refine (((h2.cmul (c * u q)⁻¹).sub (h1.cmul (u q)⁻¹)).sub h3).congr ?_
  filter_upwards [he] with x hx
  have : laplaceBeltrami g u x = c * scalarCurv g x * u x := by
    unfold conformalLaplace at hx; simp only [c]; linarith
  rw [this]
  field_simp
  ring

end

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

open scoped MatrixOrder in
lemma exists_LL {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, L * L.transpose = B := by
  refine ⟨CFC.sqrt B, ?_⟩
  have h : star (CFC.sqrt B) = CFC.sqrt B := (CFC.sqrt_nonneg B).isSelfAdjoint
  have h' : (CFC.sqrt B).transpose = CFC.sqrt B := by
    ext i j
    have := congrFun (congrFun h i) j
    simpa [Matrix.star_apply] using this
  rw [h']
  exact CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg

noncomputable def aff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q z : E n) : E n :=
  q + Matrix.toEuclideanCLM (𝕜 := ℝ) L z

lemma aff_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q z : E n) (i : Fin n) :
    aff L q z i = q i + ∑ j, L i j * z j := by
  unfold aff
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

lemma aff_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q : E n) : aff L q 0 = q := by simp [aff]

lemma aff_hasFDerivAt {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q z : E n) :
    HasFDerivAt (aff L q) (Matrix.toEuclideanCLM (𝕜 := ℝ) L) z :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) L).hasFDerivAt.const_add q

lemma aff_contDiff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q : E n) {m : WithTop ℕ∞} : ContDiff ℝ m (aff L q) :=
  contDiff_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) L).contDiff

lemma aff_tendsto {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q : E n) : Tendsto (aff L q) (𝓝 0) (𝓝 q) := by
  have := (aff_contDiff L q (m := 0)).continuous.tendsto 0
  rwa [aff_zero] at this

lemma pd_aff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q z : E n) {f : E n → ℝ}
    (hf : DifferentiableAt ℝ f (aff L q z)) (a : Fin n) :
    partialDir a (fun z => f (aff L q z)) z = ∑ i, L i a * partialDir i f (aff L q z) := by
  unfold partialDir
  have h := hf.hasFDerivAt.comp z (aff_hasFDerivAt L q z)
  have h' : fderiv ℝ (fun z => f (aff L q z)) z = _ := h.fderiv
  rw [h']
  have e : Matrix.toEuclideanCLM (𝕜 := ℝ) L (EuclideanSpace.single a 1) = ∑ i, L i a • EuclideanSpace.single i (1:ℝ) := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply, e, map_sum]
  simp

lemma pd_sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} {x : E n} (h : ∀ i, DifferentiableAt ℝ (f i) x) (k : Fin n) :
    partialDir k (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDir k (f i) x := by
  unfold partialDir
  rw [fderiv_fun_sum fun i _ => h i]; simp

lemma pd2_aff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q z : E n) {f : E n → ℝ}
    (hf : ContDiffAt ℝ 2 f (aff L q z)) (a b : Fin n) :
    partialDir a (partialDir b (fun z => f (aff L q z))) z
      = ∑ i, ∑ j, L i a * L j b * partialDir i (partialDir j f) (aff L q z) := by
  have ev : partialDir b (fun z => f (aff L q z)) =ᶠ[𝓝 z] fun z => ∑ j, L j b * partialDir j f (aff L q z) := by
    have := ((aff_contDiff L q (m := 0)).continuous.tendsto z).eventually (hf.eventually (by simp))
    filter_upwards [this] with w hw
    exact pd_aff L q w (hw.differentiableAt (by simp)) b
  rw [pd_congr ev]
  have d : ∀ j, DifferentiableAt ℝ (partialDir j f) (aff L q z) := fun j => (pd1 hf j).differentiableAt (by simp)
  have d' : ∀ j, DifferentiableAt ℝ (fun z => partialDir j f (aff L q z)) z := fun j =>
    (d j).comp z (aff_hasFDerivAt L q z).differentiableAt
  rw [pd_sum _ (fun j => (d' j).const_mul _)]
  simp_rw [pd_const_mul, pd_aff L q z (d _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma lap_aff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q z : E n) {f : E n → ℝ}
    (hf : ContDiffAt ℝ 2 f (aff L q z)) : lap (fun z => f (aff L q z)) z = DB (L * L.transpose) f (aff L q z) := by
  unfold lap DB
  simp_rw [pd2_aff L q z hf, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma CN_aff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q : E n) {f : E n → ℝ} (h : CN q f) :
    CN 0 (fun z => f (aff L q z)) := by
  filter_upwards [(aff_tendsto L q).eventually h] with z hz
  exact ContinuousAt.comp (g := f) hz (aff_contDiff L q (m := 0)).continuous.continuousAt

lemma SS_aff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (q : E n) {f : E n → ℝ} (h : SS q f) :
    SS 0 (fun z => f (aff L q z)) := by
  obtain ⟨a, c, b⟩ := h
  refine ⟨CN_aff L q a, c, (b.comp_tendsto (aff_tendsto L q)).trans ?_⟩
  have : (fun z : E n => aff L q z - q) = fun z => Matrix.toEuclideanCLM (𝕜 := ℝ) L z := by ext z; simp [aff]
  simp only [Function.comp_def, sub_zero]
  rw [this]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) L).isBigO_id _

lemma pd_comm {n : ℕ} {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDir i (partialDir j f) x = partialDir j (partialDir i f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])).differentiableAt (by simp)
  have e : ∀ i j, partialDir i (partialDir j f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    unfold partialDir
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-- the data of the test functions -/
structure TD (n : ℕ) where
  i : Fin n
  j : Fin n
  hij : i ≠ j
  φ : E n → ℝ
  G : E n → ℝ
  η : E n → ℝ
  hφ : ContDiff ℝ ∞ φ
  hc : HasCompactSupport φ
  hG : ContDiff ℝ ∞ G
  hGc : HasCompactSupport G
  hη : ContDiff ℝ ∞ η
  hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100
  hφs : ∀ y, φ y ≠ 0 → 6/10 ≤ ‖y‖ ∧ ‖y‖ ≤ 18/10
  hl : ∀ y, lap φ y = G y - 2 ^ (n + 2) * G ((2 : ℝ) • y)
  hp : 0 < ∫ y, partialDir i (partialDir j η) y * φ y

lemma exists_TD {n : ℕ} (hn : 2 < n) : Nonempty (TD n) := by
  have h1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨φ, G, η, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := testfn (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩
    h1 (by simp) (by simp)
  exact ⟨⟨_, _, h1, φ, G, η, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩⟩

def Bad {n : ℕ} (T : TD n) (q : E n) (g : E n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ L : Matrix (Fin n) (Fin n) ℝ, L * L.transpose = (g q)⁻¹ ∧ ¬ PB (am T.φ (fun z => PP (g q)⁻¹ g (aff L q z)))

lemma PP_CN {n : ℕ} {q : E n} {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q)
    (hd : (g q).det ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) : CN q (PP B g) :=
  CN.sum _ fun i => CN.sum _ fun j => (R2_CN hg hd _ i j).cmul _

lemma bad_vanish {n : ℕ} (hn : 2 < n) (T : TD n) {q : E n} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q) (hd : (g q).det ≠ 0) (hb : Bad T q g)
    {u : E n → ℝ} (hu : ContDiffAt ℝ 2 u q) (he : ∀ᶠ x in 𝓝 q, conformalLaplace g u x = 0) : u q = 0 := by
  by_contra hq
  obtain ⟨L, hL, hb⟩ := hb
  apply hb
  obtain ⟨r, hr⟩ := sol_SS hg hd hn hu hq he
  have h0 : ∫ y, T.φ y = 0 := mom2 T.i T.hφ T.hc T.hG T.hGc T.hl
  have a1 := PB_SS T.hφ.continuous T.hc h0 (SS_aff L q hr)
  have hv : ContDiffAt ℝ 2 (fun z => u (aff L q z)) 0 := by
    refine ContDiffAt.comp (g := u) (0 : E n) ?_ (aff_contDiff L q).contDiffAt
    rw [aff_zero]; exact hu
  have a2 := (PB_lap' T.hφ T.hc T.hG T.hGc T.hl hv).smul r
  have ev : (fun z => PP (g q)⁻¹ g (aff L q z)) =ᶠ[𝓝 0]
      fun z => (PP (g q)⁻¹ g (aff L q z) - r * DB (g q)⁻¹ u (aff L q z)) + r * lap (fun z => u (aff L q z)) z := by
    filter_upwards [(aff_tendsto L q).eventually (hu.eventually (by simp))] with z hz
    rw [lap_aff L q z hz, hL]; ring
  refine (a1.add a2).congr ?_
  have cl : CN 0 (fun z => r * lap (fun z => u (aff L q z)) z) := by
    refine CN.cmul r (CN.sum _ fun k => pd2C hv k k)
  filter_upwards [am_congr T.hc ev, am_add T.hφ.continuous T.hc (SS_aff L q hr).1 cl] with m h1 h2
  rw [h1, h2, am_smul]

lemma R2_add {n : ℕ} {q : E n} {g e : E n → Matrix (Fin n) (Fin n) ℝ} (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q)
    (he : ∀ i j, ContDiffAt ℝ 2 (fun x => e x i j) q) (B : Matrix (Fin n) (Fin n) ℝ) :
    PP B (fun x => g x + e x) q = PP B g q + PP B e q := by
  have p : ∀ a b k l, partialDir k (partialDir l (fun y => (g y + e y) a b)) q =
      partialDir k (partialDir l (fun y => g y a b)) q + partialDir k (partialDir l (fun y => e y a b)) q := by
    intro a b k l
    have ev : partialDir l (fun y => (g y + e y) a b) =ᶠ[𝓝 q] fun y => partialDir l (fun y => g y a b) y + partialDir l (fun y => e y a b) y := by
      filter_upwards [(hg a b).eventually (by simp), (he a b).eventually (by simp)] with x h1 h2
      exact pd_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) l
    rw [pd_congr ev, pd_add ((pd1 (hg a b) l).differentiableAt (by simp)) ((pd1 (he a b) l).differentiableAt (by simp))]
  unfold PP R2
  simp_rw [p]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add]; congr 1
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  all_goals
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring

lemma PP_add_ev {n : ℕ} {q : E n} {g e : E n → Matrix (Fin n) (Fin n) ℝ} (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q)
    (he : ∀ i j, ContDiffAt ℝ 2 (fun x => e x i j) q) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ x in 𝓝 q, PP B (fun x => g x + e x) x = PP B g x + PP B e x := by
  have e1 : ∀ᶠ x in 𝓝 q, ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x :=
      eventually_all.2 fun a => eventually_all.2 fun b => (hg a b).eventually (by simp)
  have e2 : ∀ᶠ x in 𝓝 q, ∀ a b, ContDiffAt ℝ 2 (fun y => e y a b) x :=
      eventually_all.2 fun a => eventually_all.2 fun b => (he a b).eventually (by simp)
  filter_upwards [e1, e2] with x h1 h2 using R2_add h1 h2 B

/-- a perturbation whose second derivatives are `O(|x - q|)` does not destroy badness -/
lemma bad_add {n : ℕ} (T : TD n) {q : E n} {g e : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q) (hd : (g q).det ≠ 0)
    (he : ∀ i j, ContDiffAt ℝ 2 (fun x => e x i j) q) (he0 : e q = 0)
    (hO : ∀ a b k l, partialDir k (partialDir l (fun x => e x a b)) =O[𝓝 q] (fun x => x - q))
    (hb : Bad T q g) : Bad T q (fun x => g x + e x) := by
  obtain ⟨L, hL, hb⟩ := hb
  have hq : (fun x => g x + e x) q = g q := by simp [he0]
  refine ⟨L, by rw [hq]; exact hL, fun h => hb ?_⟩
  rw [hq] at h
  have hS : ∀ a b k l, SS q (partialDir k (partialDir l (fun x => e x a b))) := fun a b k l =>
    ⟨pd2C (he a b) k l, 0, (hO a b k l).congr_left fun x => by ring⟩
  have hP : SS q (PP (g q)⁻¹ e) := by
    unfold PP R2
    refine SS.sum _ fun i => SS.sum _ fun j => SS.cmul _ (SS.sub (SS.sum _ fun k => SS.sum _ fun m => ?_) (SS.sum _ fun k => SS.sum _ fun m => ?_))
    · exact (((hS _ _ _ _).add (hS _ _ _ _)).sub (hS _ _ _ _)).cmul _
    · exact (((hS _ _ _ _).add (hS _ _ _ _)).sub (hS _ _ _ _)).cmul _
  have h0 : ∫ y, T.φ y = 0 := mom2 T.i T.hφ T.hc T.hG T.hGc T.hl
  have a1 := PB_SS T.hφ.continuous T.hc h0 (SS_aff L q hP)
  refine (h.sub a1).congr ?_
  have ev := (aff_tendsto L q).eventually (PP_add_ev hg he (g q)⁻¹)
  filter_upwards [am_congr T.hc ev, am_add T.hφ.continuous T.hc (CN_aff L q (PP_CN hg hd _)) (SS_aff L q hP).1] with m h1 h2
  rw [h1, h2]; ring

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

noncomputable def pc {n : ℕ} (b : ℕ → ℝ) (η : E n → ℝ) (m : ℕ) (z : E n) : ℝ :=
  b m * (1/4) ^ m * η ((2:ℝ) ^ m • z)

noncomputable def lac {n : ℕ} (b : ℕ → ℝ) (η : E n → ℝ) (z : E n) : ℝ := ∑' m, pc b η m z

section
variable {n : ℕ} {b : ℕ → ℝ} {η : E n → ℝ}

lemma lac_near (hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100) {z : E n} {m : ℕ}
    (h1 : 6/10 ≤ 2 ^ m * ‖z‖) (h2 : m = 0 ∨ 2 ^ m * ‖z‖ ≤ 18/10) : lac b η =ᶠ[𝓝 z] pc b η m := by
  have hz : 0 < ‖z‖ := by
    by_contra h
    have : ‖z‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this] at h1; norm_num at h1
  have c1 : ∀ᶠ w in 𝓝 z, 9/10 * ‖z‖ < ‖w‖ := (continuous_norm.tendsto z).eventually (lt_mem_nhds (by linarith))
  have c2 : ∀ᶠ w in 𝓝 z, ‖w‖ < 105/100 * ‖z‖ := (continuous_norm.tendsto z).eventually (gt_mem_nhds (by linarith))
  filter_upwards [c1, c2] with w w1 w2
  unfold lac
  refine tsum_eq_single m fun l hl => ?_
  unfold pc
  have : η ((2:ℝ) ^ l • w) = 0 := by
    by_contra h
    obtain ⟨a1, a2⟩ := hs _ h
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at a1 a2
    rcases lt_or_gt_of_ne hl with h | h
    · rcases h2 with h2 | h2
      · omega
      · have : (2:ℝ) ^ (l+1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
        rw [pow_succ] at this
        have p : (0:ℝ) < 2 ^ l := by positivity
        have q1 : 2 ^ l * ‖z‖ ≤ 9/10 := by nlinarith
        have q2 : 2 ^ l * ‖w‖ ≤ 105/100 * (2 ^ l * ‖z‖) := by nlinarith
        linarith
    · have : (2:ℝ) ^ (m+1) ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      have p : (0:ℝ) < 2 ^ l := by positivity
      have q1 : 12/10 ≤ 2 ^ l * ‖z‖ := by nlinarith
      have q2 : 9/10 * (2 ^ l * ‖z‖) ≤ 2 ^ l * ‖w‖ := by nlinarith
      linarith
  rw [this, mul_zero]

lemma lac_scale {z : E n} (hz : z ≠ 0) : ∃ m : ℕ, 6/10 ≤ 2 ^ m * ‖z‖ ∧ (m = 0 ∨ 2 ^ m * ‖z‖ ≤ 18/10) ∧ (1/2:ℝ) ^ m ≤ 2 * ‖z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  by_cases h : ‖z‖ ≤ 14/10
  · obtain ⟨m, h1, h2⟩ := exists_nat_pow_near (x := 14/10 / ‖z‖) (y := (2:ℝ)) (by rw [le_div_iff₀ hz']; linarith) (by norm_num)
    rw [le_div_iff₀ hz'] at h1
    rw [div_lt_iff₀ hz', pow_succ] at h2
    refine ⟨m, by linarith, Or.inr (by linarith), ?_⟩
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  · push Not at h
    exact ⟨0, by simp; linarith, Or.inl rfl, by simp; linarith⟩

lemma lac_zero (hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100) : lac b η 0 = 0 := by
  unfold lac
  rw [show (fun m => pc b η m 0) = fun _ => 0 from ?_, tsum_zero]
  ext m; unfold pc
  have : η 0 = 0 := by
    by_contra h; have := (hs _ h).1; norm_num at this
  simp [this]

lemma lac_supp (hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100) {z : E n} (h : lac b η z ≠ 0) :
    ∃ m, b m ≠ 0 ∧ 2 ^ m * ‖z‖ < 105/100 := by
  by_contra hc
  push Not at hc
  apply h
  unfold lac
  rw [show (fun m => pc b η m z) = fun _ => 0 from ?_, tsum_zero]
  ext m; unfold pc
  by_cases hb : b m = 0
  · simp [hb]
  · have : η ((2:ℝ) ^ m • z) = 0 := by
      by_contra h
      have := (hs _ h).2
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this
      linarith [hc m hb]
    simp [this]

lemma pc_smooth (hη : ContDiff ℝ ∞ η) (m : ℕ) : ContDiff ℝ ∞ (pc b η m) :=
  contDiff_const.mul (hη.comp (contDiff_const_smul _))

lemma sc_bound {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : V → F} {C : ℝ} (hC : ∀ z, ‖fderiv ℝ k z‖ ≤ C) (c r : ℝ) (z : V) :
    ‖fderiv ℝ (fun z => c • k (r • z)) z‖ ≤ |c * r| * C := by
  have e : fderiv ℝ (fun z => c • k (r • z)) z = (c * r) • fderiv ℝ k (r • z) := by
    rw [show (fun z => c • k (r • z)) = c • fun z => k (r • z) from rfl, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_smul, smul_smul]
  rw [e, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

lemma pc_d1 (m : ℕ) (z : E n) : fderiv ℝ (pc b η m) z = (b m * (1/2) ^ m) • fderiv ℝ η ((2:ℝ) ^ m • z) := by
  rw [show pc b η m = (b m * (1/4) ^ m) • fun z => η ((2:ℝ) ^ m • z) from rfl, fderiv_const_smul_field,
    Pi.smul_apply, fderiv_comp_smul, smul_smul]
  congr 1
  rw [mul_assoc, ← mul_pow]; norm_num

lemma hcs_of (hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100) : HasCompactSupport η := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) (105/100))
  intro y hy; simpa using (hs y hy).2.le

lemma C1_zero {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (f0 : f 0 = 0) (sm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (h0 : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → ‖f z‖ ≤ ε * ‖z‖)
    (h1 : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → ‖fderiv ℝ f z‖ ≤ ε) : fderiv ℝ f 0 = 0 ∧ ContDiff ℝ 1 f := by
  have F0 : HasFDerivAt f (0 : V →L[ℝ] F) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [h0 c hc] with z hz
    by_cases h : z = 0
    · simp [h]
    · simpa [f0] using hz h
  have d0 : fderiv ℝ f 0 = 0 := F0.fderiv
  have sm1 : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ (fderiv ℝ f) z := fun z hz => (sm z hz).fderiv_right (by simp)
  refine ⟨d0, contDiff_one_iff_fderiv.2 ⟨fun z => ?_, continuous_iff_continuousAt.2 fun z => ?_⟩⟩
  · by_cases h : z = 0
    · rw [h]; exact F0.differentiableAt
    · exact (sm z h).differentiableAt (by simp)
  · by_cases h : z = 0
    · subst h
      have : Tendsto (fderiv ℝ f) (𝓝 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [h1 (ε/2) (by positivity)] with w hw
        rw [dist_zero_right, norm_norm]
        by_cases h' : w = 0
        · rw [h', d0, norm_zero]; exact hε
        · exact (hw h').trans_lt (by linarith)
      rw [ContinuousAt, d0]; exact this
    · exact (sm1 z h).continuousAt

lemma C2_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} (f0 : f 0 = 0)
    (sm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (h0 : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → ‖f z‖ ≤ ε * ‖z‖)
    (h1 : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → ‖fderiv ℝ f z‖ ≤ ε * ‖z‖)
    (h2 : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ε) : ContDiff ℝ 2 f := by
  have h1' : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → ‖fderiv ℝ f z‖ ≤ ε := by
    intro ε hε
    have ht : ∀ᶠ z in 𝓝 (0 : V), ‖z‖ < 1 := tendsto_norm_zero.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1 ε hε, ht] with z a b c
    exact (a c).trans (mul_le_of_le_one_right hε.le b.le)
  obtain ⟨d0, c1⟩ := C1_zero f0 sm h0 h1'
  obtain ⟨_, c2⟩ := C1_zero (f := fderiv ℝ f) d0 (fun z hz => (sm z hz).fderiv_right (by simp)) h1 h2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨c1.differentiable (by simp), by simp, c2⟩

lemma fd_bdd {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : V → F} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) : ∃ C, 0 < C ∧ ∀ z, ‖fderiv ℝ k z‖ ≤ C := by
  have s1 : ContDiff ℝ ∞ (fderiv ℝ k) := hk.fderiv_right (by simp)
  obtain ⟨C, h⟩ := s1.continuous.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  exact ⟨|C| + 1, by positivity, fun z => (h z).trans (by linarith [le_abs_self C])⟩

lemma lac_C2 (hη : ContDiff ℝ ∞ η) (hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100)
    (hb : Tendsto b atTop (𝓝 0)) : ContDiff ℝ 2 (lac b η) := by
  have hcs := hcs_of hs
  obtain ⟨C0, h0⟩ := hη.continuous.bounded_above_of_compact_support hcs
  obtain ⟨C1, hC1, h1⟩ := fd_bdd hη hcs
  obtain ⟨C2, hC2, h2⟩ := fd_bdd (k := fderiv ℝ η) (hη.fderiv_right (by simp)) (hcs.fderiv (𝕜 := ℝ))
  have near : ∀ z : E n, z ≠ 0 → ∃ m : ℕ, lac b η =ᶠ[𝓝 z] pc b η m ∧ (1/2:ℝ) ^ m ≤ 2 * ‖z‖ := fun z hz => by
    obtain ⟨m, a1, a2, a3⟩ := lac_scale hz
    exact ⟨m, lac_near hs a1 a2, a3⟩
  have small : ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : E n), ∀ m : ℕ, (1/2:ℝ) ^ m ≤ 2 * ‖z‖ → |b m| ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 (by simpa using hb.abs)).2 ε hε)
    have : ∀ᶠ z in 𝓝 (0 : E n), ‖z‖ < (1/2:ℝ) ^ M / 2 := tendsto_norm_zero.eventually (gt_mem_nhds (by positivity))
    filter_upwards [this] with z hz m hm
    apply (hM m _).le
    by_contra h
    push Not at h
    have := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) h.le
    linarith
  have tiny : ∀ᶠ z in 𝓝 (0 : E n), ‖z‖ < 1/2 := tendsto_norm_zero.eventually (gt_mem_nhds (by norm_num))
  have hC0 : 0 ≤ C0 := (norm_nonneg _).trans (h0 0)
  refine C2_zero (lac_zero hs) (fun z hz => ?_) (fun ε hε => ?_) (fun ε hε => ?_) (fun ε hε => ?_)
  · obtain ⟨m, e, _⟩ := near z hz
    exact (pc_smooth hη m).contDiffAt.congr_of_eventuallyEq e
  · filter_upwards [small (ε / (2 * (C0 + 1))) (by positivity), tiny] with z hz ht h
    obtain ⟨m, e, hm⟩ := near z h
    have hp : (0:ℝ) ≤ (1/2)^m := by positivity
    have e1 : ‖lac b η z‖ = |b m| * ((1/2)^m * (1/2)^m) * ‖η ((2:ℝ) ^ m • z)‖ := by
      rw [e.eq_of_nhds]; unfold pc
      rw [norm_mul, norm_mul, Real.norm_eq_abs (b m), Real.norm_of_nonneg (show (0:ℝ) ≤ (1/4)^m by positivity), ← mul_pow]
      norm_num
    have g1 := hz m hm
    have g2 : ‖η ((2:ℝ) ^ m • z)‖ ≤ C0 + 1 := (h0 _).trans (by linarith)
    have g3 : (1/2:ℝ)^m * (1/2)^m ≤ (2 * ‖z‖) * 1 := mul_le_mul hm (by linarith) hp (by positivity)
    rw [e1]
    calc |b m| * ((1/2)^m * (1/2)^m) * ‖η ((2:ℝ) ^ m • z)‖ ≤ (ε / (2 * (C0 + 1))) * ((2 * ‖z‖) * 1) * (C0 + 1) :=
          mul_le_mul (mul_le_mul g1 g3 (by positivity) (by positivity)) g2 (norm_nonneg _) (by positivity)
      _ = ε * ‖z‖ := by field_simp
  · filter_upwards [small (ε / (2 * C1)) (by positivity)] with z hz h
    obtain ⟨m, e, hm⟩ := near z h
    have hp : (0:ℝ) ≤ (1/2)^m := by positivity
    have g1 := hz m hm
    have g2 := sc_bound h1 (b m * (1/4)^m) (2^m) z
    rw [e.fderiv_eq]
    refine le_trans g2 ?_
    have e3 : |b m * (1/4)^m * 2^m| = |b m| * (1/2)^m := by
      rw [mul_assoc, ← mul_pow, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (1/4*2)^m by positivity)]; norm_num
    rw [e3]
    calc |b m| * (1/2)^m * C1 ≤ (ε / (2 * C1)) * (2 * ‖z‖) * C1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul g1 hm hp (by positivity)) hC1.le
      _ = ε * ‖z‖ := by field_simp
  · filter_upwards [small (ε / C2) (by positivity)] with z hz h
    obtain ⟨m, e, hm⟩ := near z h
    have g1 := hz m hm
    have g2 := sc_bound (k := fderiv ℝ η) h2 (b m * (1/2)^m) (2^m) z
    rw [e.fderiv.fderiv_eq, show fderiv ℝ (pc b η m) = fun z => (b m * (1/2) ^ m) • fderiv ℝ η ((2:ℝ) ^ m • z) from funext (pc_d1 m)]
    refine le_trans g2 ?_
    have e3 : |b m * (1/2)^m * 2^m| = |b m| := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [e3]
    calc |b m| * C2 ≤ (ε / C2) * C2 := mul_le_mul_of_nonneg_right g1 hC2.le
      _ = ε := by field_simp

lemma lac_pd2 (hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100) (i j : Fin n) (m : ℕ) {y : E n}
    (h1 : 6/10 ≤ ‖y‖) (h2 : ‖y‖ ≤ 18/10) :
    partialDir i (partialDir j (lac b η)) ((1/2:ℝ) ^ m • y) = b m * partialDir i (partialDir j η) y := by
  have p : (2:ℝ) ^ m * (1/2) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hn : 2 ^ m * ‖(1/2:ℝ) ^ m • y‖ = ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, p, one_mul]
  have e := lac_near (b := b) hs (z := (1/2:ℝ) ^ m • y) (m := m) (by rw [hn]; exact h1) (Or.inr (by rw [hn]; exact h2))
  rw [pd_congr (pd_congr_ev e j) i]
  have : partialDir j (pc b η m) = fun x => (b m * (1/4) ^ m) * partialDir j (fun z => η ((2:ℝ) ^ m • z)) x := by
    ext x; exact pd_const_mul _ _ _ _
  rw [this, pd_const_mul, pd2_smul, smul_smul, p, one_smul, mul_assoc (b m), ← mul_assoc ((1/4:ℝ)^m)]
  rw [show (1/4:ℝ)^m * (2^m)^2 = 1 by rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num, one_mul]

lemma lac_am (hs : ∀ y, η y ≠ 0 → 95/100 < ‖y‖ ∧ ‖y‖ < 105/100) {φ : E n → ℝ}
    (hφ : ∀ y, φ y ≠ 0 → 6/10 ≤ ‖y‖ ∧ ‖y‖ ≤ 18/10) (i j : Fin n) (m : ℕ) :
    am φ (partialDir i (partialDir j (lac b η))) m = b m * ∫ y, partialDir i (partialDir j η) y * φ y := by
  unfold am
  rw [← integral_const_mul]
  congr 1; ext y
  by_cases h : φ y = 0
  · simp [h]
  · rw [lac_pd2 hs i j m (hφ y h).1 (hφ y h).2]; ring

end

lemma not_PB_harm {c : ℝ} (hc : 0 < c) (M : ℕ) : ¬ PB (fun m => (if m < M then 0 else 1 / ((m:ℝ) + 1)) * c) := by
  intro h
  have h2 : PB (fun m : ℕ => 1 / ((m:ℝ) + 1)) := by
    refine (h.smul c⁻¹).congr ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    rw [if_neg (by omega)]; field_simp
  obtain ⟨C, hC⟩ := h2
  have := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (this.eventually (eventually_gt_atTop C)).exists
  exact absurd ((le_abs_self _).trans (hC N)) (not_le.2 hN)

lemma harm_tendsto (M : ℕ) : Tendsto (fun m : ℕ => if m < M then (0:ℝ) else 1 / ((m:ℝ) + 1)) atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop M] with m hm
  rw [if_neg (by omega)]

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

noncomputable def S4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, ∑ m, f i j k m

lemma tr_alg {n : ℕ} (B M Θ : Matrix (Fin n) (Fin n) ℝ) (hB : ∀ a b, B a b = B b a) (h0 : ∑ i, ∑ j, B i j * M i j = 0) :
    ∑ i, ∑ j, B i j * ((∑ k, ∑ m, (1/2 * B k m) * (Θ k i * M j m + Θ k j * M i m - Θ k m * M i j))
      - ∑ k, ∑ m, (1/2 * B k m) * (Θ j i * M k m + Θ j k * M i m - Θ j m * M i k))
    = Matrix.trace (B * M * B * Θ) := by
  have sij : ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ, S4 f = S4 (fun i j k m => f j i k m) := fun f => Finset.sum_comm
  have skm : ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ, S4 f = S4 (fun i j k m => f i j m k) := fun f =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have e1 : Matrix.trace (B * M * B * Θ) = S4 (fun i j k m => B i j * B k m * (Θ k i * M j m)) := by
    simp only [S4, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB k m]; ring
  have e2 : S4 (fun i j k m => B i j * B k m * (Θ k j * M i m)) = S4 (fun i j k m => B i j * B k m * (Θ k i * M j m)) := by
    rw [sij]; unfold S4
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hB j i]
  have e3 : S4 (fun i j k m => B i j * B k m * (Θ k m * M i j)) = 0 := by
    have : S4 (fun i j k m => B i j * B k m * (Θ k m * M i j)) = (∑ i, ∑ j, B i j * M i j) * ∑ k, ∑ m, B k m * Θ k m := by
      unfold S4
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    rw [this, h0, zero_mul]
  have e4 : S4 (fun i j k m => B i j * B k m * (Θ j i * M k m)) = 0 := by
    unfold S4
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : ∑ k, ∑ m, B i j * B k m * (Θ j i * M k m) = (B i j * Θ j i) * ∑ k, ∑ m, B k m * M k m := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    rw [this, h0, mul_zero]
  have e5 : S4 (fun i j k m => B i j * B k m * (Θ j k * M i m)) = S4 (fun i j k m => B i j * B k m * (Θ j m * M i k)) := by
    rw [skm]; unfold S4
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [hB m k]
  have main : ∑ i, ∑ j, B i j * ((∑ k, ∑ m, (1/2 * B k m) * (Θ k i * M j m + Θ k j * M i m - Θ k m * M i j))
      - ∑ k, ∑ m, (1/2 * B k m) * (Θ j i * M k m + Θ j k * M i m - Θ j m * M i k)) =
      1/2 * S4 (fun i j k m => B i j * B k m * (Θ k i * M j m)) + 1/2 * S4 (fun i j k m => B i j * B k m * (Θ k j * M i m))
      - 1/2 * S4 (fun i j k m => B i j * B k m * (Θ k m * M i j)) - 1/2 * S4 (fun i j k m => B i j * B k m * (Θ j i * M k m))
      - 1/2 * S4 (fun i j k m => B i j * B k m * (Θ j k * M i m)) + 1/2 * S4 (fun i j k m => B i j * B k m * (Θ j m * M i k)) := by
    unfold S4
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  rw [main, e1, e2, e3, e4, e5]; ring

noncomputable def EE {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j 1 + Matrix.single j i 1

lemma EE_symm {n : ℕ} (i j : Fin n) : (EE i j).transpose = EE i j := by
  unfold EE; rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]

lemma PP_model {n : ℕ} {i j : Fin n} (hij : i ≠ j) (L S : Matrix (Fin n) (Fin n) ℝ) (hSL : S * L = 1) (q z : E n)
    {θ : E n → ℝ} (hθ : ContDiffAt ℝ 2 θ (aff L q z)) :
    PP (L * L.transpose) (fun x => θ x • (S.transpose * EE i j * S)) (aff L q z) =
      partialDir i (partialDir j (fun z => θ (aff L q z))) z + partialDir j (partialDir i (fun z => θ (aff L q z))) z := by
  set M := S.transpose * EE i j * S with hM
  set B := L * L.transpose with hB
  let Θ : Matrix (Fin n) (Fin n) ℝ := fun k l => partialDir k (partialDir l θ) (aff L q z)
  have hLS : L.transpose * S.transpose = 1 := by rw [← Matrix.transpose_mul, hSL, Matrix.transpose_one]
  have hBs : ∀ a b, B a b = B b a := by
    intro a b
    have : B.transpose = B := by rw [hB, Matrix.transpose_mul, Matrix.transpose_transpose]
    conv_lhs => rw [← this]
    rfl
  have hMs : ∀ a b, M a b = M b a := by
    intro a b
    have : M.transpose = M := by
      rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, EE_symm, Matrix.mul_assoc]
    conv_lhs => rw [← this]
    rfl
  have hBM : B * M = L * (EE i j * S) := by
    rw [hB, hM]
    calc L * L.transpose * (S.transpose * EE i j * S) = L * (L.transpose * S.transpose) * (EE i j * S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLS, Matrix.mul_one]
  have hSL' : ∀ X : Matrix (Fin n) (Fin n) ℝ, S * (L * X) = X := fun X => by rw [← Matrix.mul_assoc, hSL, Matrix.one_mul]
  have h0 : ∑ a, ∑ b, B a b * M a b = 0 := by
    have : ∑ a, ∑ b, B a b * M a b = Matrix.trace (B * M) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hMs a b]
    rw [this, hBM, Matrix.trace_mul_comm, Matrix.mul_assoc, hSL, Matrix.mul_one]
    unfold EE
    simp [Matrix.trace_add, Matrix.trace_single_eq_of_ne, hij, hij.symm]
  have h1 : PP B (fun x => θ x • M) (aff L q z) = Matrix.trace (B * M * B * Θ) := by
    rw [← tr_alg B M Θ hBs h0]
    have p : ∀ a b k l, partialDir k (partialDir l (fun y => (θ y • M) a b)) (aff L q z) = Θ k l * M a b := by
      intro a b k l
      have e : (fun y => (θ y • M) a b) = fun y => M a b * θ y := by ext y; simp [mul_comm]
      have e' : partialDir l (fun y => M a b * θ y) = fun y => M a b * partialDir l θ y := by ext y; exact pd_const_mul _ _ _ _
      rw [e, e', pd_const_mul, mul_comm]
    unfold PP R2
    simp_rw [p]
  have h2 : Matrix.trace (B * M * B * Θ) = Matrix.trace (EE i j * (L.transpose * Θ * L)) := by
    rw [hBM, hB]
    calc Matrix.trace (L * (EE i j * S) * (L * L.transpose) * Θ) = Matrix.trace (L * (EE i j * (S * (L * (L.transpose * Θ))))) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (L * (EE i j * (L.transpose * Θ))) := by rw [hSL']
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hN : ∀ a b, partialDir a (partialDir b (fun z => θ (aff L q z))) z = (L.transpose * Θ * L) a b := by
    intro a b
    rw [pd2_aff L q z hθ]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by simp only [Θ]; ring
  rw [h1, h2, hN, hN]
  unfold EE
  rw [Matrix.add_mul, Matrix.trace_add, add_comm]
  congr 1 <;> simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

lemma bdd_jets {n : ℕ} {h : E n → Matrix (Fin n) (Fin n) ℝ} (hh : ∀ a b, ContDiff ℝ 2 (fun x => h x a b)) {q : E n} {r : ℝ}
    (hz : ∀ x, x ∉ Metric.ball q r → h x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, k ≤ 2 → ∀ a b x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ C := by
  have : ∀ k : ℕ, ∀ a b, ∃ C, 0 ≤ C ∧ (k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ C) := by
    intro k a b
    by_cases hk : k ≤ 2
    · have hc : HasCompactSupport (fun x => h x a b) := by
        apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q r)
        intro x hx
        by_contra h'
        exact hx (by simp only; rw [hz x (fun h'' => h' (Metric.ball_subset_closedBall h''))]; rfl)
      obtain ⟨C, hC⟩ := ((hh a b).continuous_iteratedFDeriv (m := k) (by exact_mod_cast hk)).bounded_above_of_compact_support (hc.iteratedFDeriv k)
      exact ⟨C, (norm_nonneg _).trans (hC q), fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C hC0 hC using this
  refine ⟨∑ k ∈ Finset.range 3, ∑ a, ∑ b, C k a b, Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC0 k a b, ?_⟩
  intro k hk a b x
  refine (hC k a b hk x).trans ?_
  refine (Finset.single_le_sum (f := fun b => C k a b) (fun b _ => hC0 k a b) (Finset.mem_univ b)).trans ?_
  refine (Finset.single_le_sum (f := fun a => ∑ b, C k a b) (fun a _ => Finset.sum_nonneg fun b _ => hC0 k a b) (Finset.mem_univ a)).trans ?_
  exact Finset.single_le_sum (f := fun k => ∑ a, ∑ b, C k a b) (fun k _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC0 k a b)
    (Finset.mem_range.2 (by omega))

lemma create {n : ℕ} (T : TD n) {q : E n} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) q) (hd : (g q).PosDef) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ h : E n → Matrix (Fin n) (Fin n) ℝ, (∀ a b, ContDiff ℝ 2 (fun x => h x a b)) ∧ (∀ x a b, h x a b = h x b a) ∧
      (∀ x, x ∉ Metric.ball q r → h x = 0) ∧ h q = 0 ∧
      (∀ k : ℕ, k ≤ 2 → ∀ a b x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ δ) ∧ Bad T q (fun x => g x + h x) := by
  by_cases hb : Bad T q g
  · refine ⟨fun _ => 0, fun a b => contDiff_const, fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun k _ a b x => ?_, by simpa using hb⟩
    have : (fun x : E n => (0 : Matrix (Fin n) (Fin n) ℝ) a b) = 0 := rfl
    rw [this, show (0 : E n → ℝ) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; simpa using hδ.le
  have hdet : (g q).det ≠ 0 := hd.det_pos.ne'
  obtain ⟨L, hL⟩ := exists_LL hd.inv
  have hLd : IsUnit L.det := by
    have h1 : (L * L.transpose).det ≠ 0 := by rw [hL]; exact hd.inv.det_pos.ne'
    rw [Matrix.det_mul] at h1
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul h1)
  have hSL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul _ hLd
  have hLS : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv _ hLd
  let S := L⁻¹
  let TT := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  have c1 : ∀ x, TT S (TT L x) = x := fun x => by
    have : TT S * TT L = 1 := by rw [← map_mul, hSL, map_one]
    exact congrArg (fun F : E n →L[ℝ] E n => F x) this
  have c2 : ∀ x, TT L (TT S x) = x := fun x => by
    have : TT L * TT S = 1 := by rw [← map_mul, hLS, map_one]
    exact congrArg (fun F : E n →L[ℝ] E n => F x) this
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, (‖TT L‖ + 1) * 2 * (1/2:ℝ) ^ M0 < r := by
    have : Tendsto (fun m : ℕ => (‖TT L‖ + 1) * 2 * (1/2:ℝ) ^ m) atTop (𝓝 ((‖TT L‖ + 1) * 2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hr)).exists
  let b : ℕ → ℝ := fun m => if m < M0 then 0 else 1 / ((m:ℝ) + 1)
  have lC : ContDiff ℝ 2 (lac b T.η) := lac_C2 T.hη T.hs (harm_tendsto M0)
  let θ : E n → ℝ := fun x => lac b T.η (TT S (x - q))
  have hθ : ContDiff ℝ 2 θ := lC.comp ((TT S).contDiff.comp (contDiff_id.sub contDiff_const))
  have hθL : ∀ z, θ (aff L q z) = lac b T.η z := fun z => by simp only [θ, aff, add_sub_cancel_left]; rw [c1]
  have θs : ∀ x, x ∉ Metric.ball q r → θ x = 0 := by
    intro x hx
    by_contra h
    obtain ⟨m, hm, h2⟩ := lac_supp T.hs h
    have hm' : M0 ≤ m := by by_contra h'; exact hm (by simp only [b]; rw [if_pos (by omega)])
    apply hx
    rw [Metric.mem_ball, dist_eq_norm]
    have p : (2:ℝ) ^ m * (1/2) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hp : (0:ℝ) < (1/2)^m := by positivity
    have h3 : ‖TT S (x - q)‖ ≤ 2 * (1/2:ℝ)^m := by nlinarith [norm_nonneg (TT S (x - q))]
    have h4 : (1/2:ℝ)^m ≤ (1/2)^M0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm'
    calc ‖x - q‖ = ‖TT L (TT S (x - q))‖ := by rw [c2]
      _ ≤ ‖TT L‖ * ‖TT S (x - q)‖ := (TT L).le_opNorm _
      _ ≤ (‖TT L‖ + 1) * (2 * (1/2:ℝ)^M0) := by
          gcongr
          · linarith
          · linarith
      _ = (‖TT L‖ + 1) * 2 * (1/2:ℝ) ^ M0 := by ring
      _ < r := hM0
  have θ0 : θ q = 0 := by simp only [θ, sub_self, map_zero]; exact lac_zero T.hs
  let M := S.transpose * EE T.i T.j * S
  have hMs : ∀ a b, M a b = M b a := by
    intro a b
    have : M.transpose = M := by
      simp only [M]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, EE_symm, Matrix.mul_assoc]
    conv_lhs => rw [← this]
    rfl
  have hh0 : ∀ a b, ContDiff ℝ 2 (fun x => (θ x • M) a b) := fun a b => hθ.mul contDiff_const
  obtain ⟨C, hC0, hC⟩ := bdd_jets (h := fun x => θ x • M) hh0 (q := q) (r := r) (fun x hx => by rw [θs x hx, zero_smul])
  let s : ℝ := δ / (C + 1)
  have hs : 0 < s := by positivity
  let h : E n → Matrix (Fin n) (Fin n) ℝ := fun x => (s * θ x) • M
  have hhC : ∀ a b, ContDiff ℝ 2 (fun x => h x a b) := fun a b => (contDiff_const.mul hθ).mul contDiff_const
  refine ⟨h, hhC, fun x a b => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [h, Matrix.smul_apply]; rw [hMs]
  · simp only [h]; rw [θs x hx, mul_zero, zero_smul]
  · simp only [h]; rw [θ0, mul_zero, zero_smul]
  · intro k hk a b x
    have : (fun x => h x a b) = s • fun x => (θ x • M) a b := by ext y; simp [h, mul_assoc]
    rw [this, iteratedFDeriv_const_smul_apply ((hh0 a b).contDiffAt.of_le (by exact_mod_cast hk)), norm_smul, Real.norm_of_nonneg hs.le]
    calc s * _ ≤ s * (C + 1) := by gcongr; exact (hC k hk a b x).trans (by linarith)
      _ = δ := by simp only [s]; field_simp
  · have hq0 : (fun x => g x + h x) q = g q := by simp [h, θ0]
    refine ⟨L, by rw [hq0]; exact hL, fun hPB => hb ?_⟩
    refine absurd hPB ?_
    rw [hq0]
    intro hPB
    have hnb : PB (am T.φ (fun z => PP (g q)⁻¹ g (aff L q z))) := by
      by_contra hcon; exact hb ⟨L, hL, hcon⟩
    have hhA : ∀ i j, ContDiffAt ℝ 2 (fun x => h x i j) q := fun a b => (hhC a b).contDiffAt
    have model : ∀ z, PP (g q)⁻¹ h (aff L q z) = 2 * s * partialDir T.i (partialDir T.j (lac b T.η)) z := by
      intro z
      rw [← hL]
      have := PP_model T.hij L S hSL q z (θ := fun x => s * θ x) (contDiff_const.mul hθ).contDiffAt
      rw [this]
      have e : (fun z => s * θ (aff L q z)) = fun z => s * lac b T.η z := by ext z; rw [hθL]
      have e' : ∀ l, partialDir l (fun z => s * lac b T.η z) = fun z => s * partialDir l (lac b T.η) z := fun l => by
        ext z; exact pd_const_mul _ _ _ _
      rw [e, e', e', pd_const_mul, pd_const_mul, pd_comm lC.contDiffAt T.j T.i]; ring
    have ev := (aff_tendsto L q).eventually (PP_add_ev hg hhA (g q)⁻¹)
    have h1 : PB (am T.φ (fun z => PP (g q)⁻¹ h (aff L q z))) := by
      refine (hPB.sub hnb).congr ?_
      have cq : CN 0 (fun z => PP (g q)⁻¹ h (aff L q z)) := by
        refine CN.congr (CN.cmul (2 * s) (pd2C lC.contDiffAt T.i T.j)) (Eventually.of_forall fun z => ?_)
        exact (model z).symm
      filter_upwards [am_congr T.hc ev, am_add T.hφ.continuous T.hc (CN_aff L q (PP_CN hg hdet _)) cq] with m h1 h2
      rw [h1, h2]; ring
    have h2 : PB (fun m => (if m < M0 then 0 else 1 / ((m:ℝ) + 1)) * ∫ y, partialDir T.i (partialDir T.j T.η) y * T.φ y) := by
      refine (h1.smul (2 * s)⁻¹).congr (Eventually.of_forall fun m => ?_)
      rw [show (fun z => PP (g q)⁻¹ h (aff L q z)) = fun z => (2 * s) * partialDir T.i (partialDir T.j (lac b T.η)) z from funext model,
        am_smul, lac_am T.hs T.hφs]
      have : 2 * s ≠ 0 := by positivity
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    exact not_PB_harm T.hp M0 h2

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

lemma pd2_le {n : ℕ} {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (k l : Fin n) :
    |partialDir k (partialDir l f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])).differentiableAt (by simp)
  have e : partialDir k (partialDir l f) x = iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single k 1, EuclideanSpace.single l 1] := by
    rw [iteratedFDeriv_two_apply]
    unfold partialDir
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [e, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans ?_
  simp [Fin.prod_univ_two]

lemma pd1_le {n : ℕ} {f : E n → ℝ} {x : E n} (k : Fin n) :
    |partialDir k f x| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  have e : partialDir k f x = iteratedFDeriv ℝ 1 f x (fun _ => EuclideanSpace.single k 1) := by
    rw [iteratedFDeriv_one_apply]; rfl
  rw [e, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 1 f x).le_opNorm _).trans ?_
  simp

lemma pd_stab {n : ℕ} {g : E n → Matrix (Fin n) (Fin n) ℝ} {K : Set (E n)} (hK : IsCompact K)
    (hg : ∀ a b, ContinuousOn (fun x => g x a b) K) (hp : ∀ x ∈ K, (g x).PosDef) :
    ∃ e > 0, ∀ x ∈ K, ∀ H : Matrix (Fin n) (Fin n) ℝ, (∀ a b, H a b = H b a) → (∀ a b, |H a b| ≤ e) → (g x + H).PosDef := by
  let F : E n × (Fin n → ℝ) → ℝ := fun p => ∑ a, ∑ b, p.2 a * g p.1 a b * p.2 b
  have hF : ContinuousOn F (K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1) := by
    refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact ((continuous_apply a).comp continuous_snd).continuousOn
    · exact (hg a b).comp continuousOn_fst fun p hp => hp.1
    · exact ((continuous_apply b).comp continuous_snd).continuousOn
  have eF : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), star v ⬝ᵥ M.mulVec v = ∑ a, ∑ b, v a * M a b * v b := by
    intro M v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hpos : ∀ p ∈ K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1, 0 < F p := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have := (hp x hx).dotProduct_mulVec_pos hv0
    rwa [eF] at this
  obtain ⟨m, hm, hmF⟩ : ∃ m > 0, ∀ p ∈ K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1, m ≤ F p := by
    rcases (K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by rw [he]; simp⟩
    · obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn hne hF
      exact ⟨F p, hpos p hp, fun q hq => hmin hq⟩
  refine ⟨m / (2 * ((n:ℝ) * n + 1)), by positivity, fun x hx H hs hH => ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · refine Matrix.IsHermitian.add (hp x hx).1 ?_
    ext a b; simp [hs a b]
  · rw [eF]
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    let w := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by simp only [w]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hvw : ∀ a, v a = ‖v‖ * w a := fun a => by simp only [w, Pi.smul_apply, smul_eq_mul]; field_simp
    have h1 : m ≤ ∑ a, ∑ b, w a * g x a b * w b := hmF (x, w) ⟨hx, by simpa using hw⟩
    have h2 : |∑ a, ∑ b, w a * H a b * w b| ≤ m / 2 := by
      have wa : ∀ a, |w a| ≤ 1 := fun a => by rw [← hw]; exact norm_le_pi_norm w a
      calc |∑ a, ∑ b, w a * H a b * w b| ≤ ∑ a, ∑ b, |w a * H a b * w b| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a : Fin n, ∑ b : Fin n, m / (2 * ((n:ℝ) * n + 1)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            calc |w a| * |H a b| * |w b| ≤ 1 * (m / (2 * ((n:ℝ) * n + 1))) * 1 := by
                  gcongr
                  · exact wa a
                  · exact hH a b
                  · exact wa b
              _ = _ := by ring
        _ = ((n:ℝ) * n) * (m / (2 * ((n:ℝ) * n + 1))) := by simp; ring
        _ ≤ m / 2 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [mul_self_nonneg (n:ℝ)]
    have e : ∑ a, ∑ b, v a * (g x + H) a b * v b = ‖v‖ ^ 2 * ((∑ a, ∑ b, w a * g x a b * w b) + ∑ a, ∑ b, w a * H a b * w b) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvw a, hvw b, Matrix.add_apply]; ring
    rw [e]
    have := (abs_le.1 h2).1
    apply mul_pos (by positivity); linarith

/-- series of `C²` functions with geometric control of the jets up to order two -/
lemma jets_tsum {n : ℕ} {h : ℕ → E n → ℝ} (hC : ∀ j, ContDiff ℝ 2 (h j)) {e : ℕ → ℝ} (he : Summable e)
    (hb : ∀ j, ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (h j) x‖ ≤ e j) :
    ContDiff ℝ 2 (fun x => ∑' j, h j x) ∧ (∀ x, Summable fun j => h j x) ∧
    ∀ k : ℕ, k ≤ 2 → ∀ x, ∀ v : ℕ → ℝ, Summable v → (∀ j, ‖iteratedFDeriv ℝ k (h j) x‖ ≤ v j) →
      ‖iteratedFDeriv ℝ k (fun x => ∑' j, h j x) x‖ ≤ ∑' j, v j := by
  have hC' : ∀ j, ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (h j) := fun j => by exact_mod_cast hC j
  have hb' : ∀ (k : ℕ) (i : ℕ) (x : E n), (k : ℕ∞) ≤ 2 → ‖iteratedFDeriv ℝ k (h i) x‖ ≤ (fun _ => e) k i :=
    fun k i x hk => hb i k (by exact_mod_cast hk) x
  refine ⟨by exact_mod_cast contDiff_tsum hC' (fun _ _ => he) hb', fun x => ?_, fun k hk x v hv hvb => ?_⟩
  · refine Summable.of_norm_bounded he fun j => ?_
    have := hb j 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero] at this
  · rw [iteratedFDeriv_tsum hC' (fun _ _ => he) hb' (by exact_mod_cast hk)]
    exact tsum_of_norm_bounded hv.hasSum hvb

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

/-- admissible partial sums -/
structure KK' {n : ℕ} (V : Set (E n)) (e : ℝ) (H : E n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  c : ∀ a b, ContDiff ℝ 2 (fun x => H x a b)
  s : ∀ x a b, H x a b = H x b a
  z : ∀ x, x ∉ V → H x = 0
  b : ∀ x a b, |H x a b| ≤ e

structure Step {n : ℕ} (T : TD n) (g : E n → Matrix (Fin n) (Fin n) ℝ) (V : Set (E n)) (q : ℕ → E n) (j : ℕ) (d : ℝ)
    (H h : E n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  c : ∀ a b, ContDiff ℝ 2 (fun x => h x a b)
  s : ∀ x a b, h x a b = h x b a
  z : ∀ x, x ∉ V → h x = 0
  b : ∀ k : ℕ, k ≤ 2 → ∀ a b x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ d
  o : ∀ i < j, h (q i) = 0 ∧ ∀ a b x, ‖iteratedFDeriv ℝ 2 (fun x => h x a b) x‖ ≤ d * ‖x - q i‖
  bad : (∀ i < j, q i ≠ q j) → h (q j) = 0 ∧ Bad T (q j) (fun x => (g x + H x) + h x)

lemma exists_step {n : ℕ} (T : TD n) {g : E n → Matrix (Fin n) (Fin n) ℝ} {V : Set (E n)} (hV : IsOpen V)
    (hg : ∀ x ∈ V, ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) x) {e : ℝ}
    (hpd : ∀ x ∈ V, ∀ H : Matrix (Fin n) (Fin n) ℝ, (∀ a b, H a b = H b a) → (∀ a b, |H a b| ≤ e) → (g x + H).PosDef)
    (q : ℕ → E n) (hq : ∀ j, q j ∈ V) (j : ℕ) {d : ℝ} (hd : 0 < d) (H : E n → Matrix (Fin n) (Fin n) ℝ) (hH : KK' V e H) :
    ∃ h, Step T g V q j d H h := by
  by_cases hne : ∀ i < j, q i ≠ q j
  · obtain ⟨r0, hr0, hrV⟩ := Metric.isOpen_iff.1 hV (q j) (hq j)
    obtain ⟨r1, hr1, hr1d⟩ : ∃ r1 > 0, ∀ i < j, 2 * r1 ≤ dist (q i) (q j) := by
      have : ∀ m, (∀ i < m, q i ≠ q j) → ∃ r1 > 0, ∀ i < m, 2 * r1 ≤ dist (q i) (q j) := by
        intro m
        induction m with
        | zero => exact fun _ => ⟨1, one_pos, by simp⟩
        | succ m ih =>
          intro h
          obtain ⟨r, hr, hr'⟩ := ih fun i hi => h i (by omega)
          have hp : 0 < dist (q m) (q j) := dist_pos.2 (h m (by omega))
          refine ⟨min r (dist (q m) (q j) / 2), lt_min hr (by positivity), fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
          · have := hr' i h1
            have := min_le_left r (dist (q m) (q j) / 2)
            linarith
          · subst h1
            have := min_le_right r (dist (q i) (q j) / 2)
            linarith
      exact this j hne
    let r := min r0 r1
    have hr : 0 < r := lt_min hr0 hr1
    have hgH : ∀ a b, ContDiffAt ℝ 2 (fun x => (g x + H x) a b) (q j) := fun a b => (hg _ (hq j) a b).add (hH.c a b).contDiffAt
    obtain ⟨h, a1, a2, a3, a4, a5, a6⟩ := create T hgH (hpd _ (hq j) _ (hH.s _) (hH.b _)) hr (δ := d * min 1 r) (by positivity)
    have a5' : ∀ k : ℕ, k ≤ 2 → ∀ a b x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ d := fun k hk a b x =>
      (a5 k hk a b x).trans (mul_le_of_le_one_right hd.le (min_le_left _ _))
    refine ⟨h, a1, a2, fun x hx => a3 x fun hx' => hx (hrV (Metric.ball_subset_ball (min_le_left _ _) hx')), a5', ?_, fun _ => ⟨a4, a6⟩⟩
    intro i hi
    have hfar : ∀ x ∈ Metric.closedBall (q j) r, r ≤ ‖x - q i‖ := by
      intro x hx
      have h1 := hr1d i hi
      have h2 : dist x (q j) ≤ r := hx
      have h3 : r ≤ r1 := min_le_right _ _
      have h4 := dist_triangle_left (q i) (q j) x
      rw [← dist_eq_norm]
      linarith
    refine ⟨a3 _ fun hx => ?_, fun a b x => ?_⟩
    · have := hfar _ (Metric.ball_subset_closedBall hx)
      simp at this; linarith
    · by_cases hx : x ∈ Metric.closedBall (q j) r
      · refine (a5 2 le_rfl a b x).trans ?_
        gcongr
        exact (min_le_right _ _).trans (hfar x hx)
      · have : (fun x => h x a b) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
          rw [a3 y fun h => hy (Metric.ball_subset_closedBall h)]; rfl
        rw [this.iteratedFDeriv ℝ 2 |>.eq_of_nhds]
        have : iteratedFDeriv ℝ 2 (fun _ : E n => (0:ℝ)) x = 0 := by
          have := congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E n) (F := ℝ) (n := 2)) x
          simpa using this
        rw [this, norm_zero]; positivity
  · have hz : ∀ k : ℕ, ∀ a b x, iteratedFDeriv ℝ k (fun x : E n => (0 : Matrix (Fin n) (Fin n) ℝ) a b) x = 0 := by
      intro k a b x
      have := congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E n) (F := ℝ) (n := k)) x
      simpa using this
    refine ⟨fun _ => 0, fun a b => contDiff_const, fun _ _ _ => rfl, fun _ _ => rfl, fun k _ a b x => ?_, fun i _ => ⟨rfl, fun a b x => ?_⟩, fun h => absurd h hne⟩
    · rw [hz, norm_zero]; exact hd.le
    · rw [hz, norm_zero]; positivity

theorem stage {n : ℕ} (hn : 2 < n) {V : Set (E n)} (hV : IsOpen V) (hVc : IsCompact (closure V))
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : ∀ x ∈ closure V, ∀ a b, ContDiffAt ℝ 2 (fun x => g x a b) x)
    (hp : ∀ x ∈ closure V, (g x).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E n → Matrix (Fin n) (Fin n) ℝ, (∀ a b, ContDiff ℝ 2 (fun x => h x a b)) ∧ (∀ x a b, h x a b = h x b a) ∧
      (∀ x, x ∉ V → h x = 0) ∧ (∀ k : ℕ, k ≤ 2 → ∀ a b x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ ε) ∧
      (∀ x ∈ closure V, (g x + h x).PosDef) ∧
      ∀ u : E n → ℝ, ContDiffOn ℝ 2 u V → (∀ x ∈ V, conformalLaplace (fun x => g x + h x) u x = 0) → ∀ x ∈ V, u x = 0 := by
  obtain ⟨T⟩ := exists_TD hn
  obtain ⟨e0, he0, hpd⟩ := pd_stab hVc (fun a b x hx => (hg x hx a b).continuousAt.continuousWithinAt) hp
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · subst hVe
    refine ⟨fun _ => 0, fun a b => contDiff_const, fun _ _ _ => rfl, fun _ _ => rfl, fun k _ a b x => ?_, by simp, by simp⟩
    have := congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E n) (F := ℝ) (n := k)) x
    have h2 : iteratedFDeriv ℝ k (fun x : E n => (0 : Matrix (Fin n) (Fin n) ℝ) a b) x = 0 := by simpa using this
    rw [h2, norm_zero]; exact hε.le
  have : Nonempty V := hVne.to_subtype
  obtain ⟨q', hq'⟩ := TopologicalSpace.exists_dense_seq V
  let q : ℕ → E n := fun j => q' j
  have hq : ∀ j, q j ∈ V := fun j => (q' j).2
  let e := min ε e0
  have he : 0 < e := lt_min hε he0
  let d : ℕ → ℝ := fun j => e * (1/2) ^ (j+1)
  have hd : ∀ j, 0 < d j := fun j => by positivity
  have hcl : V ⊆ closure V := subset_closure
  have ex : ∀ j H, ∃ h, KK' V e H → Step T g V q j (d j) H h := by
    intro j H
    by_cases hH : KK' V e H
    · obtain ⟨h, hh⟩ := exists_step T hV (fun x hx => hg x (hcl hx))
        (fun x hx H hs hb => hpd x (hcl hx) H hs fun a b => (hb a b).trans (min_le_right _ _)) q hq j (hd j) H hH
      exact ⟨h, fun _ => hh⟩
    · exact ⟨0, fun h => absurd h hH⟩
  choose F hF using ex
  let Hs : ℕ → E n → Matrix (Fin n) (Fin n) ℝ := fun j => Nat.rec (fun _ => 0) (fun j H => fun x => H x + F j H x) j
  let hh : ℕ → E n → Matrix (Fin n) (Fin n) ℝ := fun j => F j (Hs j)
  have Hs0 : Hs 0 = fun _ => 0 := rfl
  have HsS : ∀ j, Hs (j+1) = fun x => Hs j x + hh j x := fun j => rfl
  have inv : ∀ j, KK' V (e * (1 - (1/2)^j)) (Hs j) := by
    intro j
    induction j with
    | zero => exact ⟨fun a b => contDiff_const, fun _ _ _ => rfl, fun _ _ => rfl, fun x a b => by rw [Hs0]; simp⟩
    | succ j ih =>
      have ih' : KK' V e (Hs j) := ⟨ih.c, ih.s, ih.z, fun x a b => (ih.b x a b).trans (by
        have : (0:ℝ) < (1/2)^j := by positivity
        nlinarith)⟩
      have st : Step T g V q j (d j) (Hs j) (hh j) := hF j (Hs j) ih'
      refine ⟨fun a b => (ih.c a b).add (st.c a b), fun x a b => ?_, fun x hx => ?_, fun x a b => ?_⟩
      · rw [HsS]; simp only [Matrix.add_apply]; rw [ih.s, st.s]
      · rw [HsS]; simp only; rw [ih.z x hx, st.z x hx, add_zero]
      · rw [HsS]; simp only [Matrix.add_apply]
        have h1 := ih.b x a b
        have h2 := st.b 0 (by norm_num) a b x
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h2
        refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
        simp only [d]; rw [pow_succ]; ring
  have st : ∀ j, Step T g V q j (d j) (Hs j) (hh j) := fun j => hF j (Hs j) ⟨(inv j).c, (inv j).s, (inv j).z, fun x a b => ((inv j).b x a b).trans (by
        have : (0:ℝ) < (1/2)^j := by positivity
        nlinarith)⟩
  have hds : HasSum d e := by
    have := (hasSum_geometric_two' e)
    have hfe : d = fun n => e / 2 / 2 ^ n := by
      ext j; simp only [d]; rw [one_div, inv_pow, pow_succ]; field_simp
    rw [hfe]; exact this
  have J := fun a b => jets_tsum (h := fun j x => hh j x a b) (fun j => (st j).c a b) hds.summable (fun j k hk x => (st j).b k hk a b x)
  let h : E n → Matrix (Fin n) (Fin n) ℝ := fun x a b => ∑' j, hh j x a b
  have hC : ∀ a b, ContDiff ℝ 2 (fun x => h x a b) := fun a b => (J a b).1
  have hbd : ∀ k : ℕ, k ≤ 2 → ∀ a b x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ e := fun k hk a b x => by
    have := (J a b).2.2 k hk x d hds.summable (fun j => (st j).b k hk a b x)
    rwa [hds.tsum_eq] at this
  have hsy : ∀ x a b, h x a b = h x b a := fun x a b => tsum_congr fun j => (st j).s x a b
  have hpos : ∀ x ∈ closure V, (g x + h x).PosDef := fun x hx => hpd x hx (h x) (hsy x) fun a b => by
    have := hbd 0 (by norm_num) a b x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (min_le_right _ _)
  refine ⟨h, hC, hsy, fun x hx => ?_, fun k hk a b x => (hbd k hk a b x).trans (min_le_left _ _), hpos, ?_⟩
  · ext a b
    change ∑' j, hh j x a b = 0
    rw [show (fun j => hh j x a b) = fun _ => 0 from funext fun j => by rw [(st j).z x hx]; rfl, tsum_zero]
  intro u hu heq
  have hu' : ∀ x ∈ V, ContDiffAt ℝ 2 u x := fun x hx => hu.contDiffAt (hV.mem_nhds hx)
  -- vanishing at first occurrences
  have key : ∀ k, (∀ i < k, q i ≠ q k) → u (q k) = 0 := by
    intro k hk
    have hbad := ((st k).bad hk).2
    have hz := ((st k).bad hk).1
    let t : E n → Matrix (Fin n) (Fin n) ℝ := fun x a b => ∑' j, hh (j + (k+1)) x a b
    have hds' : Summable fun j => d (j + (k+1)) := (summable_nat_add_iff (k+1)).2 hds.summable
    have J' := fun a b => jets_tsum (h := fun j x => hh (j + (k+1)) x a b) (fun j => (st _).c a b) hds' (fun j k hk x => (st _).b k hk a b x)
    have hsum : ∀ N x a b, ∑ j ∈ Finset.range N, hh j x a b = Hs N x a b := by
      intro N x a b
      induction N with
      | zero => simp [Hs0]
      | succ N ih => rw [Finset.sum_range_succ, ih, HsS]; rfl
    have hsplit : ∀ x, h x = (Hs k x + hh k x) + t x := by
      intro x; ext a b
      have := ((J a b).2.1 x).sum_add_tsum_nat_add (k+1)
      rw [hsum] at this
      change ∑' j, hh j x a b = _
      rw [← this, HsS]; rfl
    have t0 : t (q k) = 0 := by
      ext a b
      change ∑' j, hh (j + (k+1)) (q k) a b = 0
      rw [show (fun j => hh (j + (k+1)) (q k) a b) = fun _ => 0 from funext fun j => by rw [((st (j+(k+1))).o k (by omega)).1]; rfl, tsum_zero]
    have hgH : ∀ a b, ContDiffAt ℝ 2 (fun x => (g x + Hs k x + hh k x) a b) (q k) := fun a b =>
      ((hg _ (hcl (hq k)) a b).add ((inv k).c a b).contDiffAt).add ((st k).c a b).contDiffAt
    have hval : (g (q k) + Hs k (q k) + hh k (q k)) = g (q k) + h (q k) := by rw [hsplit, t0]; abel
    have hfun : (fun x => (g x + Hs k x + hh k x) + t x) = fun x => g x + h x := by
      ext1 x; rw [hsplit]; abel
    have hdet : (g (q k) + h (q k)).det ≠ 0 := (hpos _ (hcl (hq k))).det_pos.ne'
    have hb2 := bad_add T (g := fun x => g x + Hs k x + hh k x) (e := t) hgH (by rw [hval]; exact hdet)
      (fun a b => (J' a b).1.contDiffAt) t0 (fun a b l m => ?_) hbad
    · rw [hfun] at hb2
      refine bad_vanish hn T (fun a b => (hg _ (hcl (hq k)) a b).add (hC a b).contDiffAt) hdet hb2 (hu' _ (hq k)) ?_
      filter_upwards [hV.mem_nhds (hq k)] with x hx using heq x hx
    · refine Asymptotics.IsBigO.of_bound (∑' j, d (j + (k+1))) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      refine (pd2_le (J' a b).1.contDiffAt l m).trans ?_
      have := (J' a b).2.2 2 le_rfl x (fun j => d (j + (k+1)) * ‖x - q k‖) (hds'.mul_right _)
        (fun j => ((st (j+(k+1))).o k (by omega)).2 a b x)
      rwa [tsum_mul_right] at this
  have all : ∀ k, u (q k) = 0 := by
    intro k
    classical
    have hex : ∃ i, q i = q k := ⟨k, rfl⟩
    rw [← Nat.find_spec hex]
    apply key
    intro i hi h'
    exact Nat.find_min hex hi (h'.trans (Nat.find_spec hex))
  intro x hx
  by_contra hne
  have hO : ∀ᶠ y in 𝓝 x, u y ≠ 0 := (hu' x hx).continuousAt.eventually_ne hne
  have hO' : ∀ᶠ y : V in 𝓝 ⟨x, hx⟩, u y ≠ 0 := (continuous_subtype_val.tendsto (⟨x, hx⟩ : V)).eventually hO
  obtain ⟨U, hUs, hUo, hUx⟩ := mem_nhds_iff.1 hO'
  obtain ⟨k, hk⟩ := hq'.exists_mem_open hUo ⟨_, hUx⟩
  exact hUs hk (all k)

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

lemma jets_on {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O Q : Set (E n)} (hO : IsOpen O) (hQ : IsCompact Q)
    (hQO : Q ⊆ O) {c : E n → F} (hc : ContDiffOn ℝ ∞ c O) :
    ∃ C, 1 ≤ C ∧ ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Q, ‖iteratedFDerivWithin ℝ k c O x‖ ≤ C := by
  have : ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ x ∈ Q, ‖iteratedFDerivWithin ℝ k c O x‖ ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn ((hc.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hO.uniqueDiffOn).mono hQO)
    exact ⟨|C|, abs_nonneg _, fun x hx => (hC x hx).trans (le_abs_self _)⟩
  choose C hC0 hC using this
  refine ⟨1 + C 0 + C 1 + C 2, by linarith [hC0 0, hC0 1, hC0 2], fun k hk x hx => (hC k x hx).trans ?_⟩
  have h0 := hC0 0; have h1 := hC0 1; have h2 := hC0 2
  interval_cases k <;> linarith

lemma jets_prod {n : ℕ} {O Q : Set (E n)} (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    {τ : E n → E n} {c1 c2 : E n → ℝ} (hτ : ContDiffOn ℝ ∞ τ O) (h1 : ContDiffOn ℝ ∞ c1 O) (h2 : ContDiffOn ℝ ∞ c2 O) :
    ∃ C, 0 ≤ C ∧ ∀ (f : E n → ℝ) (δ : ℝ), ContDiff ℝ 2 f → 0 ≤ δ → (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ δ) →
      ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Q, ‖iteratedFDeriv ℝ k (fun y => c1 y * f (τ y) * c2 y) x‖ ≤ C * δ := by
  obtain ⟨D, hD1, hD⟩ := jets_on hO hQ hQO hτ
  obtain ⟨C1, hC1, hC1'⟩ := jets_on hO hQ hQO h1
  obtain ⟨C2, hC2, hC2'⟩ := jets_on hO hQ hQO h2
  refine ⟨(4 * C1 * (4 * (2 * D ^ 2))) * C2, by positivity, fun f δ hf hδ hb k hk x hx => ?_⟩
  have u := hO.uniqueDiffOn (𝕜 := ℝ)
  have hτ2 : ContDiffOn ℝ 2 τ O := by exact_mod_cast contDiffOn_infty.1 hτ 2
  have h12 : ContDiffOn ℝ 2 c1 O := by exact_mod_cast contDiffOn_infty.1 h1 2
  have h22 : ContDiffOn ℝ 2 c2 O := by exact_mod_cast contDiffOn_infty.1 h2 2
  have hfτ : ContDiffOn ℝ 2 (fun y => f (τ y)) O := hf.comp_contDiffOn hτ2
  have b1 : ∀ k : ℕ, k ≤ 2 → ‖iteratedFDerivWithin ℝ k (fun y => f (τ y)) O x‖ ≤ 2 * D ^ 2 * δ := by
    intro k hk
    have := norm_iteratedFDerivWithin_comp_le (g := f) (f := τ) (s := O) (t := univ) (n := k) (N := 2) hf.contDiffOn hτ2
      (by exact_mod_cast hk) uniqueDiffOn_univ u (mapsTo_univ _ _) (hQO hx) (C := δ) (D := D)
      (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hb i (hi.trans hk) _)
      (fun i hi hik => (hD i (hik.trans hk) x hx).trans (le_self_pow₀ hD1 (by omega)))
    refine this.trans ?_
    have e1 : (k.factorial : ℝ) ≤ 2 := by
      have : k.factorial ≤ 2 := by interval_cases k <;> simp [Nat.factorial]
      exact_mod_cast this
    have e2 : D ^ k ≤ D ^ 2 := pow_le_pow_right₀ hD1 hk
    calc (k.factorial : ℝ) * δ * D ^ k ≤ 2 * δ * D ^ 2 := by gcongr
      _ = _ := by ring
  have mulb : ∀ {f g : E n → ℝ} {A B : ℝ}, 0 ≤ A → 0 ≤ B → ContDiffOn ℝ 2 f O → ContDiffOn ℝ 2 g O →
      (∀ k : ℕ, k ≤ 2 → ‖iteratedFDerivWithin ℝ k f O x‖ ≤ A) → (∀ k : ℕ, k ≤ 2 → ‖iteratedFDerivWithin ℝ k g O x‖ ≤ B) →
      ∀ k : ℕ, k ≤ 2 → ‖iteratedFDerivWithin ℝ k (fun y => f y * g y) O x‖ ≤ 4 * A * B := by
    intro f g A B hA hB hf hg ha hb k hk
    refine (norm_iteratedFDerivWithin_mul_le hf hg u (hQO hx) (n := k) (by exact_mod_cast hk)).trans ?_
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f O x‖ * ‖iteratedFDerivWithin ℝ (k - i) g O x‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A * B := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := Finset.mem_range.1 hi
          gcongr
          · exact ha i (by omega)
          · exact hb (k - i) (by omega)
      _ = (2:ℝ) ^ k * A * B := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
          exact_mod_cast Nat.sum_range_choose k
      _ ≤ 4 * A * B := by
          have : (2:ℝ) ^ k ≤ 4 := by
            calc (2:ℝ)^k ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hk
              _ = 4 := by norm_num
          gcongr
  have b2 := mulb (by linarith) (by positivity) h12 hfτ (fun k hk => hC1' k hk x hx) b1
  have b3 := mulb (by positivity) (by linarith) (h12.mul hfτ) h22 b2 (fun k hk => hC2' k hk x hx) k hk
  rw [← iteratedFDerivWithin_of_isOpen k hO (hQO hx)]
  refine b3.trans ?_
  have : 0 ≤ C1 * D ^ 2 * C2 * δ := by positivity
  nlinarith

lemma chr_congr {n : ℕ} {g g' : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (h : g =ᶠ[𝓝 x] g') (k i j : Fin n) :
    christoffel g x k i j = christoffel g' x k i j := by
  have e : ∀ a b, (fun y => g y a b) =ᶠ[𝓝 x] fun y => g' y a b := fun a b => by
    filter_upwards [h] with y hy; rw [hy]
  unfold christoffel
  simp_rw [pd_congr (e _ _), h.eq_of_nhds]

lemma cl_congr {n : ℕ} {g g' : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (h : g =ᶠ[𝓝 x] g') (u : E n → ℝ) :
    conformalLaplace g u x = conformalLaplace g' u x := by
  have e : ∀ k i j, (fun y => christoffel g y k i j) =ᶠ[𝓝 x] fun y => christoffel g' y k i j := fun k i j => by
    filter_upwards [h.eventuallyEq_nhds] with y hy using chr_congr hy k i j
  unfold conformalLaplace laplaceBeltrami scalarCurv ricci
  simp_rw [pd_congr (e _ _ _), chr_congr h, h.eq_of_nhds]

/-- Jacobian matrix -/
noncomputable def Jac {n : ℕ} (σ : E n → E n) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun p i => fderiv ℝ σ y (EuclideanSpace.single i 1) p

lemma Jac_comp {n : ℕ} {σ ρ : E n → E n} {y : E n} (hσ : DifferentiableAt ℝ σ y) (hρ : DifferentiableAt ℝ ρ (σ y)) :
    Jac (ρ ∘ σ) y = Jac ρ (σ y) * Jac σ y := by
  ext p i
  rw [Matrix.mul_apply]
  unfold Jac
  rw [fderiv_comp y hρ hσ, ContinuousLinearMap.comp_apply]
  have e : fderiv ℝ σ y (EuclideanSpace.single i 1) = ∑ q, (fderiv ℝ σ y (EuclideanSpace.single i 1) q) • EuclideanSpace.single q (1:ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp [Finset.sum_apply, mul_comm]

lemma Jac_congr {n : ℕ} {σ ρ : E n → E n} {y : E n} (h : σ =ᶠ[𝓝 y] ρ) : Jac σ y = Jac ρ y := by
  unfold Jac; rw [h.fderiv_eq]

lemma Jac_id {n : ℕ} (y : E n) : Jac (fun x => x) y = 1 := by
  ext p i; unfold Jac; simp [Matrix.one_apply, Pi.single_apply]

lemma conj_apply {n : ℕ} (J X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (J.transpose * X * J) i j = ∑ p, ∑ q, J p i * X p q * J q j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

section
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : ClosedAtlas M n)

noncomputable def tr (b a : Fin A.k) : E n → E n := (A.charts a) ∘ (A.charts b).symm

def Ov (b a : Fin A.k) : Set (E n) := (A.charts b).target ∩ (A.charts b).symm ⁻¹' (A.charts a).source

lemma Ov_open (b a : Fin A.k) : IsOpen (Ov A b a) :=
  (A.charts b).isOpen_inter_preimage_symm (A.charts a).open_source

lemma tr_smooth (b a : Fin A.k) : ContDiffOn ℝ ∞ (tr A b a) (Ov A b a) := A.transSmooth b a

lemma tr_diff {b a : Fin A.k} {y : E n} (hy : y ∈ Ov A b a) : DifferentiableAt ℝ (tr A b a) y :=
  ((tr_smooth A b a).contDiffAt ((Ov_open A b a).mem_nhds hy)).differentiableAt (by simp)

lemma Jac_smooth (b a : Fin A.k) (p i : Fin n) : ContDiffOn ℝ ∞ (fun y => Jac (tr A b a) y p i) (Ov A b a) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (tr A b a)) (Ov A b a) := (tr_smooth A b a).fderiv_of_isOpen (Ov_open A b a) (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (tr A b a) y (EuclideanSpace.single i 1)) (Ov A b a) := h1.clm_apply contDiffOn_const
  exact (EuclideanSpace.proj p : E n →L[ℝ] ℝ).contDiff.comp_contDiffOn h2

lemma tr_mem {b a : Fin A.k} {y : E n} (hy : y ∈ Ov A b a) : tr A b a y ∈ (A.charts a).target := (A.charts a).map_source hy.2

lemma symm_tr {b a : Fin A.k} {y : E n} (hy : y ∈ Ov A b a) : (A.charts a).symm (tr A b a y) = (A.charts b).symm y :=
  (A.charts a).left_inv hy.2

lemma tr_comp {b c a : Fin A.k} {y : E n} (hy : y ∈ Ov A b c) : tr A c a (tr A b c y) = tr A b a y := by
  change (A.charts a) ((A.charts c).symm (tr A b c y)) = _
  rw [symm_tr A hy]; rfl

lemma tr_mem' {b c a : Fin A.k} {y : E n} (hy : y ∈ Ov A b c) (h : (A.charts b).symm y ∈ (A.charts a).source) :
    tr A b c y ∈ Ov A c a := ⟨tr_mem A hy, by change (A.charts c).symm _ ∈ (A.charts a).source; rw [symm_tr A hy]; exact h⟩

lemma tr_self {b : Fin A.k} {y : E n} (hy : y ∈ (A.charts b).target) : tr A b b y = y := (A.charts b).right_inv hy

lemma Jac_chain {b c a : Fin A.k} {y : E n} (hy : y ∈ Ov A b c) (h : (A.charts b).symm y ∈ (A.charts a).source) :
    Jac (tr A b a) y = Jac (tr A c a) (tr A b c y) * Jac (tr A b c) y := by
  rw [← Jac_comp (tr_diff A hy) (tr_diff A (tr_mem' A hy h))]
  apply Jac_congr
  filter_upwards [(Ov_open A b c).mem_nhds hy] with z hz using (tr_comp A hz).symm

lemma Jac_self {b : Fin A.k} {y : E n} (hy : y ∈ (A.charts b).target) : Jac (tr A b b) y = 1 := by
  rw [← Jac_id y]
  apply Jac_congr
  filter_upwards [(A.charts b).open_target.mem_nhds hy] with z hz using tr_self A hz

lemma Jac_inv {b a : Fin A.k} {y : E n} (hy : y ∈ Ov A b a) :
    Jac (tr A a b) (tr A b a y) * Jac (tr A b a) y = 1 := by
  rw [← Jac_chain A hy ((A.charts b).map_target hy.1), Jac_self A hy.1]

noncomputable def pF (a : Fin A.k) (h : E n → Matrix (Fin n) (Fin n) ℝ) (b : Fin A.k) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  (Jac (tr A b a) y).transpose * h (tr A b a y) * Jac (tr A b a) y

open Classical in
noncomputable def pert (a : Fin A.k) (h : E n → Matrix (Fin n) (Fin n) ℝ) (b : Fin A.k) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  if (A.charts b).symm y ∈ (A.charts a).source then pF A a h b y else 0

lemma pert_ev {a b : Fin A.k} (h : E n → Matrix (Fin n) (Fin n) ℝ) {y : E n} (hy : y ∈ Ov A b a) :
    pert A a h b =ᶠ[𝓝 y] pF A a h b := by
  filter_upwards [(Ov_open A b a).mem_nhds hy] with z hz
  exact if_pos hz.2

lemma pert_far {a b : Fin A.k} {W : Set M} {h : E n → Matrix (Fin n) (Fin n) ℝ}
    (hz : ∀ x, x ∉ (A.charts a) '' W → h x = 0) (hW : W ⊆ (A.charts a).source) {y : E n} (hy : y ∈ (A.charts b).target)
    (hy' : (A.charts b).symm y ∉ closure W) : pert A a h b =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen ((A.charts b).target ∩ (A.charts b).symm ⁻¹' (closure W)ᶜ) :=
    (A.charts b).isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
  filter_upwards [ho.mem_nhds ⟨hy, hy'⟩] with z hzz
  unfold pert
  split_ifs with hs
  · have : h (tr A b a z) = 0 := by
      apply hz
      rintro ⟨w, hw, he⟩
      have : w = (A.charts b).symm z := (A.charts a).injOn (hW hw) hs he
      exact hzz.2 (subset_closure (this ▸ hw))
    unfold pF; rw [this]; simp
  · rfl

lemma pert_compat {a b c : Fin A.k} (h : E n → Matrix (Fin n) (Fin n) ℝ) {y : E n} (hy : y ∈ Ov A b c) :
    pert A a h b y = (Jac (tr A b c) y).transpose * pert A a h c (tr A b c y) * Jac (tr A b c) y := by
  unfold pert
  rw [symm_tr A hy]
  split_ifs with hs
  · unfold pF
    rw [Jac_chain A hy hs, tr_comp A hy, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · simp

lemma pert_self {a : Fin A.k} (h : E n → Matrix (Fin n) (Fin n) ℝ) {y : E n} (hy : y ∈ (A.charts a).target) :
    pert A a h a y = h y := by
  unfold pert
  rw [if_pos ((A.charts a).map_target hy)]
  unfold pF
  rw [Jac_self A hy, tr_self A hy]; simp

lemma pF_apply (a b : Fin A.k) (h : E n → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (y : E n) :
    pF A a h b y i j = ∑ p, ∑ q, Jac (tr A b a) y p i * h (tr A b a y) p q * Jac (tr A b a) y q j := conj_apply _ _ _ _

lemma pF_term_C2 {a b : Fin A.k} {h : E n → Matrix (Fin n) (Fin n) ℝ} (hh : ∀ a b, ContDiff ℝ 2 (fun x => h x a b)) (i j p q : Fin n)
    {y : E n} (hy : y ∈ Ov A b a) :
    ContDiffAt ℝ 2 (fun y => Jac (tr A b a) y p i * h (tr A b a y) p q * Jac (tr A b a) y q j) y := by
  have hn := (Ov_open A b a).mem_nhds hy
  have j1 : ∀ p i, ContDiffAt ℝ 2 (fun y => Jac (tr A b a) y p i) y := fun p i => by
    exact_mod_cast contDiffAt_infty.1 ((Jac_smooth A b a p i).contDiffAt hn) 2
  have t1 : ContDiffAt ℝ 2 (tr A b a) y := by
    exact_mod_cast contDiffAt_infty.1 ((tr_smooth A b a).contDiffAt hn) 2
  exact ((j1 p i).mul (ContDiffAt.comp (g := fun x => h x p q) y (hh p q).contDiffAt t1)).mul (j1 q j)

lemma pF_C2 {a b : Fin A.k} {h : E n → Matrix (Fin n) (Fin n) ℝ} (hh : ∀ a b, ContDiff ℝ 2 (fun x => h x a b)) (i j : Fin n)
    {y : E n} (hy : y ∈ Ov A b a) : ContDiffAt ℝ 2 (fun y => pF A a h b y i j) y := by
  simp_rw [pF_apply]
  exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => pF_term_C2 A hh i j p q hy

lemma pert_C2 {a b : Fin A.k} {W : Set M} {h : E n → Matrix (Fin n) (Fin n) ℝ} (hh : ∀ a b, ContDiff ℝ 2 (fun x => h x a b))
    (hz : ∀ x, x ∉ (A.charts a) '' W → h x = 0) (hW : closure W ⊆ (A.charts a).source) {y : E n} (hy : y ∈ (A.charts b).target)
    (i j : Fin n) : ContDiffAt ℝ 2 (fun y => pert A a h b y i j) y := by
  by_cases hs : (A.charts b).symm y ∈ closure W
  · refine (pF_C2 A hh i j ⟨hy, hW hs⟩).congr_of_eventuallyEq ?_
    filter_upwards [pert_ev A h (⟨hy, hW hs⟩ : y ∈ Ov A b a)] with z hz; rw [hz]
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [pert_far A hz (subset_closure.trans hW) hy hs] with z hz; rw [hz]; rfl

lemma iter_sum_le {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} {x : E n} (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) {c : ι → ℝ} {k : ℕ} (hk : k ≤ 2)
    (h : ∀ i, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ c i) : ‖iteratedFDeriv ℝ k (fun y => ∑ i ∈ s, f i y) x‖ ≤ ∑ i ∈ s, c i := by
  classical
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  induction s using Finset.induction_on with
  | empty => simp [iteratedFDeriv_fun_zero]
  | insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, f i y) = f a + fun y => ∑ i ∈ s, f i y := by
      ext y; rw [Finset.sum_insert ha]; rfl
    rw [e, iteratedFDeriv_add_apply ((hf a).of_le hk') ((ContDiffAt.sum fun i _ => hf i).of_le hk'), Finset.sum_insert ha]
    exact (norm_add_le _ _).trans (add_le_add (h a) ih)

/-- uniform control of the transported perturbation -/
lemma big_C [T2Space M] [CompactSpace M] (a : Fin A.k) {N : Set M} (hN : IsClosed N) (hNa : N ⊆ (A.charts a).source) :
    ∃ C, 0 ≤ C ∧ ∀ (h : E n → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ), (∀ a b, ContDiff ℝ 2 (fun x => h x a b)) → 0 ≤ δ →
      (∀ k : ℕ, k ≤ 2 → ∀ a b x, ‖iteratedFDeriv ℝ k (fun x => h x a b) x‖ ≤ δ) →
      ∀ b, ∀ k : ℕ, k ≤ 2 → ∀ x ∈ (A.charts b) '' (A.compactSet b ∩ N), ∀ i j, ‖iteratedFDeriv ℝ k (fun y => pF A a h b y i j) x‖ ≤ C * δ := by
  have hQ : ∀ b, IsCompact ((A.charts b) '' (A.compactSet b ∩ N)) := fun b =>
    ((A.compactSet_compact b).inter_right hN).image_of_continuousOn
      ((A.charts b).continuousOn.mono (inter_subset_left.trans (A.compactSet_sub b)))
  have hQO : ∀ b, (A.charts b) '' (A.compactSet b ∩ N) ⊆ Ov A b a := by
    rintro b _ ⟨m, ⟨h1, h2⟩, rfl⟩
    refine ⟨(A.charts b).map_source (A.compactSet_sub b h1), ?_⟩
    change (A.charts b).symm _ ∈ (A.charts a).source
    rw [(A.charts b).left_inv (A.compactSet_sub b h1)]; exact hNa h2
  have := fun b i j p q => jets_prod (Ov_open A b a) (hQ b) (hQO b) (tr_smooth A b a) (Jac_smooth A b a p i) (Jac_smooth A b a q j)
  choose C hC0 hC using this
  have n2 : ∀ b i j, 0 ≤ ∑ p, ∑ q, C b i j p q := fun b i j => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hC0 b i j p q
  have n3 : ∀ b i, 0 ≤ ∑ j, ∑ p, ∑ q, C b i j p q := fun b i => Finset.sum_nonneg fun j _ => n2 b i j
  have n4 : ∀ b, 0 ≤ ∑ i, ∑ j, ∑ p, ∑ q, C b i j p q := fun b => Finset.sum_nonneg fun i _ => n3 b i
  refine ⟨∑ b, ∑ i, ∑ j, ∑ p, ∑ q, C b i j p q, Finset.sum_nonneg fun b _ => n4 b, fun h δ hh hδ hb b k hk x hx i j => ?_⟩
  have e : (fun y => pF A a h b y i j) = fun y => ∑ p, ∑ q, Jac (tr A b a) y p i * h (tr A b a y) p q * Jac (tr A b a) y q j :=
    funext fun y => pF_apply A a b h i j y
  rw [e]
  have h1 := iter_sum_le Finset.univ (x := x) (k := k)
    (f := fun p y => ∑ q, Jac (tr A b a) y p i * h (tr A b a y) p q * Jac (tr A b a) y q j) (c := fun p => ∑ q, C b i j p q * δ)
    (fun p => ContDiffAt.sum fun q _ => pF_term_C2 A hh i j p q (hQO b hx)) hk
    (fun p => iter_sum_le Finset.univ (fun q => pF_term_C2 A hh i j p q (hQO b hx)) hk
      (fun q => hC b i j p q _ δ (hh p q) hδ (fun k hk x => hb k hk p q x) k hk x hx))
  refine h1.trans ?_
  simp_rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hδ
  refine (Finset.single_le_sum (f := fun j => ∑ p, ∑ q, C b i j p q) (fun j _ => n2 b i j) (Finset.mem_univ j)).trans ?_
  refine (Finset.single_le_sum (f := fun i => ∑ j, ∑ p, ∑ q, C b i j p q) (fun i _ => n3 b i) (Finset.mem_univ i)).trans ?_
  exact Finset.single_le_sum (f := fun b => ∑ i, ∑ j, ∑ p, ∑ q, C b i j p q) (fun b _ => n4 b) (Finset.mem_univ b)

lemma met_conj (mg : C2Metric A) {b a : Fin A.k} {y : E n} (hy : y ∈ Ov A b a) :
    mg.g b y = (Jac (tr A b a) y).transpose * mg.g a (tr A b a y) * Jac (tr A b a) y := by
  ext i j
  rw [conj_apply]
  exact mg.compat b a y hy.1 hy.2 i j

theorem stageM [T2Space M] [CompactSpace M] (hn : 2 < n) (mg : C2Metric A) (a : Fin A.k) {W : Set M} (hWo : IsOpen W)
    (hWa : closure W ⊆ (A.charts a).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ mg' : C2Metric A, C2Close A mg' mg ε ∧
      (∀ b, ∀ y ∈ (A.charts b).target, (A.charts b).symm y ∉ closure W → mg'.g b =ᶠ[𝓝 y] mg.g b) ∧
      ∀ u : M → ℝ, IsC2Func A u → (∀ x ∈ (A.charts a).target, (A.charts a).symm x ∈ W →
        conformalLaplace (mg'.g a) (u ∘ (A.charts a).symm) x = 0) → ∀ p ∈ W, u p = 0 := by
  obtain ⟨C, hC0, hC⟩ := big_C A a (N := closure W) isClosed_closure hWa
  have hWs : W ⊆ (A.charts a).source := subset_closure.trans hWa
  let V : Set (E n) := (A.charts a) '' W
  have hVo : IsOpen V := (A.charts a).isOpen_image_of_subset_source hWo hWs
  have hKc : IsCompact ((A.charts a) '' closure W) :=
    isClosed_closure.isCompact.image_of_continuousOn ((A.charts a).continuousOn.mono hWa)
  have hVK : closure V ⊆ (A.charts a) '' closure W := closure_minimal (image_mono subset_closure) hKc.isClosed
  have hKt : (A.charts a) '' closure W ⊆ (A.charts a).target := by
    rintro _ ⟨m, hm, rfl⟩; exact (A.charts a).map_source (hWa hm)
  have hVt : closure V ⊆ (A.charts a).target := hVK.trans hKt
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hCδ : C * δ < ε := by
    have : (C + 1) * δ = ε / 2 := by simp only [δ]; field_simp
    nlinarith
  obtain ⟨h, h1, h2, h3, h4, h5, h6⟩ := stage hn hVo (hKc.of_isClosed_subset isClosed_closure hVK) (g := mg.g a)
    (fun x hx i j => (mg.c2 a i j).contDiffAt ((A.charts a).open_target.mem_nhds (hVt hx)))
    (fun x hx => mg.posDef a x (hVt hx)) hδ
  have hsm : ∀ x, (h x).transpose = h x := fun x => by ext i j; exact h2 x j i
  have posa : ∀ x ∈ (A.charts a).target, (mg.g a x + h x).PosDef := by
    intro x hx
    by_cases hx' : x ∈ closure V
    · exact h5 x hx'
    · rw [h3 x fun h => hx' (subset_closure h), add_zero]; exact mg.posDef a x hx
  let mg' : C2Metric A :=
    { g := fun b y => mg.g b y + pert A a h b y
      symm := by
        intro b y hy
        refine Matrix.IsSymm.add (mg.symm b y hy) ?_
        unfold pert
        split_ifs
        · unfold pF Matrix.IsSymm
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsm, Matrix.mul_assoc]
        · exact Matrix.isSymm_zero
      posDef := by
        intro b y hy
        by_cases hs : (A.charts b).symm y ∈ (A.charts a).source
        · have hO : y ∈ Ov A b a := ⟨hy, hs⟩
          have e : mg.g b y + pert A a h b y = (Jac (tr A b a) y).conjTranspose * (mg.g a (tr A b a y) + h (tr A b a y)) * Jac (tr A b a) y := by
            rw [met_conj A mg hO, (pert_ev A h hO).eq_of_nhds]
            unfold pF
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul]
          rw [e]
          refine (posa _ (tr_mem A hO)).conjTranspose_mul_mul_same ?_
          intro v w hvw
          have := congrArg (fun z => (Jac (tr A a b) (tr A b a y)).mulVec z) hvw
          simpa [Matrix.mulVec_mulVec, Jac_inv A hO] using this
        · have : pert A a h b y = 0 := if_neg hs
          rw [this, add_zero]; exact mg.posDef b y hy
      c2 := by
        intro b i j y hy
        exact ((mg.c2 b i j) y hy).add (pert_C2 A h1 h3 hWa hy i j).contDiffWithinAt
      compat := by
        intro b c y hy hs i j
        have hO : y ∈ Ov A b c := ⟨hy, hs⟩
        have e : mg.g b y + pert A a h b y = (Jac (tr A b c) y).transpose * (mg.g c (tr A b c y) + pert A a h c (tr A b c y)) * Jac (tr A b c) y := by
          rw [Matrix.mul_add, Matrix.add_mul, ← met_conj A mg hO, ← pert_compat A h hO]
        rw [e, conj_apply]; rfl }
  refine ⟨mg', ?_, ?_, ?_⟩
  · intro b x hx i j
    have hf : (fun y => mg'.g b y i j - mg.g b y i j) = fun y => pert A a h b y i j := by
      ext y; change (mg.g b y + pert A a h b y) i j - _ = _; rw [Matrix.add_apply]; ring
    have hf0 : mg'.g b x i j - mg.g b x i j = pert A a h b x i j := congrFun hf x
    rw [hf, hf0]
    obtain ⟨m, hm, rfl⟩ := hx
    have hms := A.compactSet_sub b hm
    have hxt : (A.charts b) m ∈ (A.charts b).target := (A.charts b).map_source hms
    by_cases hmW : m ∈ closure W
    · have hO : (A.charts b) m ∈ Ov A b a := ⟨hxt, by change (A.charts b).symm _ ∈ (A.charts a).source; rw [(A.charts b).left_inv hms]; exact hWa hmW⟩
      have ev : (fun y => pert A a h b y i j) =ᶠ[𝓝 ((A.charts b) m)] fun y => pF A a h b y i j := by
        filter_upwards [pert_ev A h hO] with z hz; rw [hz]
      have B := fun k hk => (hC h δ h1 hδ.le h4 b k hk _ ⟨m, ⟨hm, hmW⟩, rfl⟩ i j).trans_lt hCδ
      refine ⟨?_, fun p => ?_, fun p q => ?_⟩
      · have := B 0 (by norm_num)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
        rw [ev.eq_of_nhds]; exact this
      · rw [pd_congr ev]; exact (pd1_le p).trans_lt (B 1 (by norm_num))
      · rw [pd_congr (pd_congr_ev ev q) p]; exact (pd2_le (pF_C2 A h1 i j hO) p q).trans_lt (B 2 le_rfl)
    · have ev : (fun y => pert A a h b y i j) =ᶠ[𝓝 ((A.charts b) m)] fun _ => 0 := by
        filter_upwards [pert_far A h3 hWs hxt (by rw [(A.charts b).left_inv hms]; exact hmW)] with z hz; rw [hz]; rfl
      have z1 : ∀ q, partialDir q (fun _ : E n => (0:ℝ)) = fun _ => 0 := fun q => by ext y; exact pd_const 0 q y
      refine ⟨?_, fun p => ?_, fun p q => ?_⟩
      · rw [ev.eq_of_nhds, abs_zero]; exact hε
      · rw [pd_congr ev, z1, abs_zero]; exact hε
      · rw [pd_congr (pd_congr_ev ev q) p, z1, z1, abs_zero]; exact hε
  · intro b y hy hs
    filter_upwards [pert_far A h3 hWs hy hs] with z hz
    change mg.g b z + pert A a h b z = _
    rw [hz, add_zero]
  · intro u hu heq p hp
    have hVs : ∀ x ∈ V, x ∈ (A.charts a).target ∧ (A.charts a).symm x ∈ W := by
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨(A.charts a).map_source (hWs hm), by rw [(A.charts a).left_inv (hWs hm)]; exact hm⟩
    have := h6 (u ∘ (A.charts a).symm) ((hu a).mono fun x hx => (hVs x hx).1) (fun x hx => ?_) _ ⟨p, hp, rfl⟩
    · simpa [(A.charts a).left_inv (hWs hp)] using this
    · rw [← heq x (hVs x hx).1 (hVs x hx).2]
      apply cl_congr
      filter_upwards [(A.charts a).open_target.mem_nhds (hVs x hx).1] with z hz
      change _ = mg.g a z + pert A a h a z
      rw [pert_self A h hz]

end

end OMA.P_mo_70590

namespace OMA.P_mo_70590
open OMA.S_mo_70590

section
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : ClosedAtlas M n)

lemma close_refl (g : C2Metric A) {ε : ℝ} (hε : 0 < ε) : C2Close A g g ε := by
  intro a x _ i j
  have z1 : ∀ q, partialDir q (fun _ : E n => (0:ℝ)) = fun _ => 0 := fun q => by ext y; exact pd_const 0 q y
  simp only [sub_self, z1, abs_zero]
  exact ⟨hε, fun _ => hε, fun _ _ => hε⟩

lemma close_trans {g1 g2 g3 : C2Metric A} {e1 e2 : ℝ} (h1 : C2Close A g1 g2 e1) (h2 : C2Close A g2 g3 e2) :
    C2Close A g1 g3 (e1 + e2) := by
  intro a x hx i j
  obtain ⟨a0, a1, a2⟩ := h1 a x hx i j
  obtain ⟨b0, b1, b2⟩ := h2 a x hx i j
  have hxt : x ∈ (A.charts a).target := by
    obtain ⟨m, hm, rfl⟩ := hx; exact (A.charts a).map_source (A.compactSet_sub a hm)
  have c := fun g : C2Metric A => (g.c2 a i j).contDiffAt ((A.charts a).open_target.mem_nhds hxt)
  let f1 : E n → ℝ := fun y => g1.g a y i j - g2.g a y i j
  let f2 : E n → ℝ := fun y => g2.g a y i j - g3.g a y i j
  have c1 : ContDiffAt ℝ 2 f1 x := (c g1).sub (c g2)
  have c2 : ContDiffAt ℝ 2 f2 x := (c g2).sub (c g3)
  have e : (fun y => g1.g a y i j - g3.g a y i j) = fun y => f1 y + f2 y := by ext y; simp only [f1, f2]; ring
  have e0 : g1.g a x i j - g3.g a x i j = f1 x + f2 x := congrFun e x
  have ev : ∀ q, partialDir q (fun y => f1 y + f2 y) =ᶠ[𝓝 x] fun y => partialDir q f1 y + partialDir q f2 y := by
    intro q
    filter_upwards [c1.eventually (by simp), c2.eventually (by simp)] with y h1 h2
    exact pd_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) q
  rw [e, e0]
  refine ⟨(abs_add_le _ _).trans_lt (add_lt_add a0 b0), fun p => ?_, fun p q => ?_⟩
  · rw [(ev p).eq_of_nhds]; exact (abs_add_le _ _).trans_lt (add_lt_add (a1 p) (b1 p))
  · rw [pd_congr (ev q) p, pd_add ((pd1 c1 q).differentiableAt (by simp)) ((pd1 c2 q).differentiableAt (by simp))]
    exact (abs_add_le _ _).trans_lt (add_lt_add (a2 p q) (b2 p q))

lemma func_cont {u : M → ℝ} (hu : IsC2Func A u) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨b, hb⟩ := A.cover p
  have h1 : ContinuousAt (u ∘ (A.charts b).symm) ((A.charts b) p) :=
    ((hu b).contDiffAt ((A.charts b).open_target.mem_nhds ((A.charts b).map_source hb))).continuousAt
  have h2 : ContinuousAt ((u ∘ (A.charts b).symm) ∘ (A.charts b)) p := h1.comp ((A.charts b).continuousAt hb)
  refine h2.congr ?_
  filter_upwards [(A.charts b).open_source.mem_nhds hb] with z hz
  simp [(A.charts b).left_inv hz]

theorem final [T2Space M] [CompactSpace M] (hn : 2 < n) (g₀ : C2Metric A) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C2Metric A, C2Close A g g₀ ε ∧ HasTrivialKernel A g := by
  have hU : ∀ a : Fin A.k, ∃ U : Set M, IsOpen U ∧ A.compactSet a ⊆ U ∧ closure U ⊆ (A.charts a).source := fun a =>
    normal_exists_closure_subset (A.compactSet_compact a).isClosed (A.charts a).open_source (A.compactSet_sub a)
  choose U hUo hKU hUs using hU
  let R : ℕ → Set M := fun j => ⋃ b : Fin A.k, ⋃ _ : b.1 < j, U b
  let W : Fin A.k → Set M := fun a => U a \ closure (R a.1)
  have hWo : ∀ a, IsOpen (W a) := fun a => (hUo a).sdiff isClosed_closure
  have hWU : ∀ a, W a ⊆ U a := fun a => sdiff_subset
  have hWs : ∀ a, closure (W a) ⊆ (A.charts a).source := fun a => (closure_mono (hWU a)).trans (hUs a)
  have hdis : ∀ a b : Fin A.k, a.1 < b.1 → ∀ p ∈ W a, p ∉ closure (W b) := by
    intro a b hab p hp hcl
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl (U a) (hUo a) (hWU a hp)
    exact hz2.2 (subset_closure (mem_iUnion₂.2 ⟨a, hab, hz1⟩))
  let P : C2Metric A → Fin A.k → Prop := fun g a => ∀ u : M → ℝ, IsC2Func A u →
    (∀ x ∈ (A.charts a).target, (A.charts a).symm x ∈ W a → conformalLaplace (g.g a) (u ∘ (A.charts a).symm) x = 0) → ∀ p ∈ W a, u p = 0
  let e : ℝ := ε / (A.k + 1)
  have he : 0 < e := by positivity
  have main : ∀ j : ℕ, j ≤ A.k → ∃ g : C2Metric A, C2Close A g g₀ (e * (j + 1)) ∧ ∀ a : Fin A.k, a.1 < j → P g a := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨g₀, close_refl A g₀ (by positivity), fun a h => absurd h (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨g, hg1, hg2⟩ := ih (by omega)
      obtain ⟨g', h1, h2, h3⟩ := stageM A hn g ⟨j, by omega⟩ (hWo _) (hWs _) he
      refine ⟨g', ?_, fun a ha => ?_⟩
      · have := close_trans A h1 hg1
        rwa [show e + e * ((j:ℝ) + 1) = e * (((j + 1 : ℕ) : ℝ) + 1) by push_cast; ring] at this
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
        · intro u hu heq
          refine hg2 a h u hu fun x hx hxW => ?_
          rw [← heq x hx hxW]
          exact cl_congr (h2 a x hx (hdis a ⟨j, by omega⟩ h _ hxW)).symm _
        · have : a = ⟨j, by omega⟩ := Fin.ext h
          rw [this]; exact h3
  obtain ⟨g, hg1, hg2⟩ := main A.k le_rfl
  refine ⟨g, ?_, fun u hu heq => ?_⟩
  · rwa [show e * ((A.k:ℝ) + 1) = ε by simp only [e]; field_simp] at hg1
  · have hZ : IsClosed {p | u p = 0} := isClosed_eq (func_cont A hu) continuous_const
    have hR : ∀ j : ℕ, j ≤ A.k → R j ⊆ {p | u p = 0} := by
      intro j
      induction j with
      | zero => intro _ p hp; simp [R] at hp
      | succ j ih =>
        intro hj p hp
        obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 hp
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | h
        · exact ih (by omega) (mem_iUnion₂.2 ⟨b, h, hpb⟩)
        · by_cases hc : p ∈ closure (R b.1)
          · rw [h] at hc
            exact closure_minimal (ih (by omega)) hZ hc
          · exact hg2 b b.2 u hu (fun x hx _ => heq b x hx) p ⟨hpb, hc⟩
    intro p
    obtain ⟨a, ha⟩ := A.compactSet_cover p
    exact hR A.k le_rfl (mem_iUnion₂.2 ⟨a, a.2, hKU a ha⟩)

end

end OMA.P_mo_70590

theorem OMA.solution : type_of% @OMA.S_mo_70590.main := by
  intro n hn M _ _ _ _ A g₀ ε hε
  exact OMA.P_mo_70590.final A hn g₀ hε

