import OMAReductions.R_mo_346293_R2_H1_R1
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Proof of `mo-346293.R2.H1.R1.H1`

Every second-countable Hausdorff complex manifold `X` admits an open cover `C` such that
every `U ∈ C` lies in the source of a chart `e ∈ atlas (Fin d → ℂ) X` in which every overlap
`e '' (U ∩ V)` (`V ∈ C`) is real-convex.

## Proof outline
1. **Euclidean coordinate balls:** On `Fin d → ℂ`, define the Euclidean squared norm
   `euclidSq z = ∑ i, ((z i).re ^ 2 + (z i).im ^ 2)` and open Euclidean balls
   `eBall a r = {z | euclidSq (z - a) < r ^ 2}`.
2. **Convexity under `C²` transition maps:** For any `C²` local diffeomorphism `h` on
   `Fin d → ℂ` with inverse `ψ = h.symm` near `b = h a`, the pullback function
   `F(y) = euclidSq (ψ y - a)` has strictly positive second directional derivative along every
   segment in a small Euclidean ball `eBall b ρ`, hence is convex on `eBall b ρ`. Shrinking
   `r₀ > 0` so `h '' eBall a r₀ ⊆ eBall b ρ` makes `h '' eBall a r = {y ∈ eBall b ρ | F y < r ^ 2}`
   convex for every `0 < r ≤ r₀`.
3. **Exhaustion and locally finite refinement:** Using a compact exhaustion `K` of `X`, cover
   each compact annulus `A m = K m \ interior (K (m - 1))` by finitely many precompact chart
   neighborhoods `W_{m,j} ⊆ L_{m,j} ⊆ B m`, where `B m` only meets `B m'` for `|m - m'| ≤ 2`.
   Then cover each `A m` by finitely many tiny Euclidean coordinate balls `U_{m,ℓ}` that avoid
   every closed `L β` not containing their center and map convexly into every chart `e β` whose
   `L β` contains their center. For any intersecting `U, V ∈ C`, `e_U '' (U ∩ V) = (e_U '' U) ∩ (e_U '' V)`
   is the intersection of two convex sets.
-/

namespace OMA.MO346293R2H1R1H1

open TopologicalSpace Filter Metric Set
open scoped Topology Manifold ContDiff

section EuclidBall

/-- Squared Euclidean norm on `Fin d → ℂ`. -/
private def euclidSq {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ((z i).re ^ 2 + (z i).im ^ 2)

/-- Open Euclidean ball in `Fin d → ℂ`. -/
private def eBall {d : ℕ} (a : Fin d → ℂ) (r : ℝ) : Set (Fin d → ℂ) :=
  {z | euclidSq (z - a) < r ^ 2}

private lemma euclidSq_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ euclidSq z :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma euclidSq_zero {d : ℕ} : euclidSq (0 : Fin d → ℂ) = 0 := by
  simp [euclidSq]

private lemma norm_sq_coord {z : ℂ} : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma norm_sq_le_euclidSq {d : ℕ} (z : Fin d → ℂ) : ‖z‖ ^ 2 ≤ euclidSq z := by
  have hle : ‖z‖ ≤ Real.sqrt (euclidSq z) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hi : ‖z i‖ ^ 2 ≤ euclidSq z := by
      rw [norm_sq_coord]
      exact Finset.single_le_sum (f := fun j : Fin d => (z j).re ^ 2 + (z j).im ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    exact (Real.le_sqrt_of_sq_le hi)
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt (euclidSq z)) ^ 2 := by
    nlinarith [norm_nonneg z, Real.sqrt_nonneg (euclidSq z)]
  rwa [Real.sq_sqrt (euclidSq_nonneg z)] at hsq

private lemma euclidSq_le_mul_norm_sq {d : ℕ} (z : Fin d → ℂ) :
    euclidSq z ≤ (d : ℝ) * ‖z‖ ^ 2 := by
  calc euclidSq z
      = ∑ i : Fin d, ‖z i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => norm_sq_coord.symm
    _ ≤ ∑ _i : Fin d, ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
        nlinarith [norm_nonneg (z i), norm_nonneg z]
    _ = (d : ℝ) * ‖z‖ ^ 2 := by simp

private lemma continuous_euclidSq {d : ℕ} : Continuous (@euclidSq d) := by
  unfold euclidSq
  refine continuous_finsetSum _ fun i _ => ?_
  have hre : Continuous (fun z : Fin d → ℂ => (z i).re) :=
    Complex.continuous_re.comp (continuous_apply i)
  have him : Continuous (fun z : Fin d → ℂ => (z i).im) :=
    Complex.continuous_im.comp (continuous_apply i)
  exact (hre.pow 2).add (him.pow 2)

private lemma isOpen_eBall {d : ℕ} (a : Fin d → ℂ) (r : ℝ) : IsOpen (eBall a r) :=
  isOpen_Iio.preimage (continuous_euclidSq.comp (continuous_id.sub continuous_const))

private lemma mem_eBall_self {d : ℕ} (a : Fin d → ℂ) {r : ℝ} (hr : 0 < r) : a ∈ eBall a r := by
  change euclidSq (a - a) < r ^ 2
  rw [sub_self, euclidSq_zero]
  positivity

private lemma eBall_mono {d : ℕ} (a : Fin d → ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    eBall a r₁ ⊆ eBall a r₂ := by
  intro z hz
  change euclidSq (z - a) < r₁ ^ 2 at hz
  change euclidSq (z - a) < r₂ ^ 2
  nlinarith

private lemma eBall_subset_ball {d : ℕ} (a : Fin d → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    eBall a r ⊆ Metric.ball a r := by
  intro z hz
  change euclidSq (z - a) < r ^ 2 at hz
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖z - a‖ ^ 2 < r ^ 2 := lt_of_le_of_lt (norm_sq_le_euclidSq (z - a)) hz
  nlinarith [norm_nonneg (z - a)]

private lemma exists_eBall_subset_of_mem_nhds {d : ℕ} {a : Fin d → ℂ} {s : Set (Fin d → ℂ)}
    (hs : s ∈ 𝓝 a) : ∃ r > 0, eBall a r ⊆ s := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ, hδ, (eBall_subset_ball a hδ.le).trans hsub⟩

private lemma convex_eBall {d : ℕ} (a : Fin d → ℂ) (r : ℝ) : Convex ℝ (eBall a r) := by
  intro z hz w hw s t hs ht hst
  change euclidSq (z - a) < r ^ 2 at hz
  change euclidSq (w - a) < r ^ 2 at hw
  change euclidSq ((s • z + t • w) - a) < r ^ 2
  have hsub : (s • z + t • w) - a = s • (z - a) + t • (w - a) := by
    have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    linear_combination (a i) * hstC
  rw [hsub]
  have hle : euclidSq (s • (z - a) + t • (w - a)) ≤ s * euclidSq (z - a) + t * euclidSq (w - a) := by
    simp only [euclidSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have ht_eq : t = 1 - s := by linarith
    have hst_nn : 0 ≤ s * (1 - s) := by nlinarith
    have hre : (s * ((z - a) i).re + t * ((w - a) i).re) ^ 2 ≤
        s * ((z - a) i).re ^ 2 + t * ((w - a) i).re ^ 2 := by
      rw [ht_eq]
      nlinarith [mul_nonneg hst_nn (sq_nonneg (((z - a) i).re - ((w - a) i).re))]
    have him : (s * ((z - a) i).im + t * ((w - a) i).im) ^ 2 ≤
        s * ((z - a) i).im ^ 2 + t * ((w - a) i).im ^ 2 := by
      rw [ht_eq]
      nlinarith [mul_nonneg hst_nn (sq_nonneg (((z - a) i).im - ((w - a) i).im))]
    nlinarith
  have hlt : s * euclidSq (z - a) + t * euclidSq (w - a) < r ^ 2 := by
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · have hs1 : s = 1 := by linarith
        rw [hs1]; linarith
      · have h1 := mul_lt_mul_of_pos_left hz hs'
        have h2 := mul_lt_mul_of_pos_left hw ht'
        have h3 : s * r ^ 2 + t * r ^ 2 = r ^ 2 := by rw [← add_mul, hst, one_mul]
        linarith
  exact lt_of_le_of_lt hle hlt

end EuclidBall

section TransitionConvexity

/-- Sublevel sets of a convex function on a convex domain are convex. -/
private lemma convex_sublevel_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {F : E → ℝ} (hF : ConvexOn ℝ s F) (c : ℝ) :
    Convex ℝ {y ∈ s | F y < c} := by
  rintro y₁ ⟨h₁, hy₁⟩ y₂ ⟨h₂, hy₂⟩ a b ha hb hab
  refine ⟨hF.1 h₁ h₂ ha hb hab, ?_⟩
  have hconv := hF.2 h₁ h₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  have hlt : a * F y₁ + b * F y₂ < c := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        rw [ha1]; linarith
      · have h1 := mul_lt_mul_of_pos_left hy₁ ha'
        have h2 := mul_lt_mul_of_pos_left hy₂ hb'
        have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
  exact lt_of_le_of_lt hconv hlt

/-- Real basis of `Fin d → ℂ`: `inl i ↦ e_i`, `inr i ↦ i · e_i`. -/
private def realBasis {d : ℕ} : Fin d ⊕ Fin d → (Fin d → ℂ)
  | Sum.inl i => Pi.single i (1 : ℂ)
  | Sum.inr i => Pi.single i Complex.I

private def realCoord {d : ℕ} (v : Fin d → ℂ) : Fin d ⊕ Fin d → ℝ
  | Sum.inl i => (v i).re
  | Sum.inr i => (v i).im

private lemma eq_sum_realBasis {d : ℕ} (v : Fin d → ℂ) :
    v = ∑ j : Fin d ⊕ Fin d, realCoord v j • realBasis j := by
  ext i
  rw [Finset.sum_apply, Fintype.sum_sum_type]
  simp only [realCoord, realBasis, Pi.smul_apply, Complex.real_smul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact (Complex.re_add_im (v i)).symm

private lemma abs_realCoord_le_norm {d : ℕ} (v : Fin d → ℂ) (j : Fin d ⊕ Fin d) :
    |realCoord v j| ≤ ‖v‖ := by
  cases j with
  | inl i => exact (Complex.abs_re_le_norm (v i)).trans (norm_le_pi_norm v i)
  | inr i => exact (Complex.abs_im_le_norm (v i)).trans (norm_le_pi_norm v i)

private lemma bilinear_norm_le_of_basis {d : ℕ}
    (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hB : ∀ j k : Fin d ⊕ Fin d, ‖B (realBasis j) (realBasis k)‖ ≤ M₀) (v : Fin d → ℂ) :
    ‖B v v‖ ≤ ((2 * (d : ℝ)) ^ 2 + 1) * M₀ * ‖v‖ ^ 2 := by
  have h1 : B v = ∑ j : Fin d ⊕ Fin d, realCoord v j • B (realBasis j) := by
    conv_lhs => rw [eq_sum_realBasis v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul B _ _
  have hexpand : B v v = ∑ j : Fin d ⊕ Fin d, ∑ k : Fin d ⊕ Fin d,
      (realCoord v j * realCoord v k) • B (realBasis j) (realBasis k) := by
    rw [h1, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply]
    conv_lhs => arg 2; rw [eq_sum_realBasis v]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_smul]
  have hnorm_le : ‖B v v‖ ≤ ∑ _j : Fin d ⊕ Fin d, ∑ _k : Fin d ⊕ Fin d, (M₀ * ‖v‖ ^ 2) := by
    rw [hexpand]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hprod : |realCoord v j| * |realCoord v k| ≤ ‖v‖ ^ 2 := by
      have := mul_le_mul (abs_realCoord_le_norm v j) (abs_realCoord_le_norm v k)
        (abs_nonneg _) (norm_nonneg v)
      linarith [sq ‖v‖]
    calc |realCoord v j| * |realCoord v k| * ‖B (realBasis j) (realBasis k)‖
        ≤ ‖v‖ ^ 2 * M₀ := mul_le_mul hprod (hB j k) (norm_nonneg _) (sq_nonneg _)
      _ = M₀ * ‖v‖ ^ 2 := mul_comm _ _
  have hsum_val : (∑ _j : Fin d ⊕ Fin d, ∑ _k : Fin d ⊕ Fin d, (M₀ * ‖v‖ ^ 2)) =
      (2 * (d : ℝ)) ^ 2 * M₀ * ‖v‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add]
    ring
  rw [hsum_val] at hnorm_le
  nlinarith [sq_nonneg ‖v‖]

/-- For a `C²` local diffeomorphism `h` on `Fin d → ℂ`, sufficiently small Euclidean balls around
`a ∈ h.source` have convex images under `h`. -/
private lemma exists_convex_image_eBall {d : ℕ}
    (h : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)) {a : Fin d → ℂ} (ha : a ∈ h.source)
    (hφ : ContDiffOn ℝ 2 h h.source) (hψ : ContDiffOn ℝ 2 h.symm h.target) :
    ∃ r₀ > 0, eBall a r₀ ⊆ h.source ∧ ∀ r, 0 < r → r ≤ r₀ → Convex ℝ (h '' eBall a r) := by
  let b : Fin d → ℂ := h a
  have hb : b ∈ h.target := h.map_source ha
  have hφ_at : ContDiffAt ℝ 2 h a := hφ.contDiffAt (h.open_source.mem_nhds ha)
  have hψ_at : ContDiffAt ℝ 2 h.symm b := hψ.contDiffAt (h.open_target.mem_nhds hb)
  have hφ_fd : HasFDerivAt h (fderiv ℝ h a) a :=
    (hφ_at.differentiableAt (by decide)).hasFDerivAt
  have hψ_fd : HasFDerivAt h.symm (fderiv ℝ h.symm b) b :=
    (hψ_at.differentiableAt (by decide)).hasFDerivAt
  -- Chain rule: (D h a) ∘ (D h.symm b) = id
  have hcomp_id : (fderiv ℝ h a).comp (fderiv ℝ h.symm b) =
      ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    have hcomp : HasFDerivAt (h ∘ h.symm) ((fderiv ℝ h a).comp (fderiv ℝ h.symm b)) b := by
      have hφ_fd' : HasFDerivAt h (fderiv ℝ h a) (h.symm b) := by rwa [h.left_inv ha]
      exact hφ_fd'.comp b hψ_fd
    have hev : h ∘ h.symm =ᶠ[𝓝 b] id :=
      Filter.eventuallyEq_of_mem (h.open_target.mem_nhds hb) fun y hy => h.right_inv hy
    exact hcomp.unique ((hasFDerivAt_id b).congr_of_eventuallyEq hev)
  let K : ℝ := ‖fderiv ℝ h a‖ + 1
  have hK_pos : 0 < K := by positivity
  have hK_bound : ∀ v : Fin d → ℂ, ‖v‖ ≤ K * ‖fderiv ℝ h.symm b v‖ := by
    intro v
    have hv : v = (fderiv ℝ h a) (fderiv ℝ h.symm b v) := by
      have := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v) hcomp_id
      exact this.symm
    calc ‖v‖ = ‖(fderiv ℝ h a) (fderiv ℝ h.symm b v)‖ := congrArg norm hv
      _ ≤ ‖fderiv ℝ h a‖ * ‖fderiv ℝ h.symm b v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖fderiv ℝ h.symm b v‖ := by
        nlinarith [norm_nonneg (fderiv ℝ h.symm b v)]
  have hd2_apply_eq : ∀ (y : Fin d → ℂ), y ∈ h.target → ∀ (u₁ u₂ : Fin d → ℂ),
      fderiv ℝ (fun z => fderiv ℝ h.symm z u₂) y u₁ = fderiv ℝ (fderiv ℝ h.symm) y u₁ u₂ := by
    intro y hy u₁ u₂
    have hψy : ContDiffAt ℝ 2 h.symm y := hψ.contDiffAt (h.open_target.mem_nhds hy)
    have hd1y : HasFDerivAt (fderiv ℝ h.symm) (fderiv ℝ (fderiv ℝ h.symm) y) y :=
      ((hψy.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)).hasFDerivAt
    have hcomp := (ContinuousLinearMap.apply ℝ (Fin d → ℂ) u₂).hasFDerivAt.comp y hd1y
    have heq := hcomp.fderiv
    exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L u₁) heq
  let M₀ : ℝ :=
    (∑ p : (Fin d ⊕ Fin d) × (Fin d ⊕ Fin d),
      ‖fderiv ℝ (fderiv ℝ h.symm) b (realBasis p.1) (realBasis p.2)‖) + 1
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ p : (Fin d ⊕ Fin d) × (Fin d ⊕ Fin d),
        ‖fderiv ℝ (fderiv ℝ h.symm) b (realBasis p.1) (realBasis p.2)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let M : ℝ := ((2 * (d : ℝ)) ^ 2 + 1) * M₀
  have hM_pos : 0 < M := by positivity
  -- Continuity of ψ and fderiv ψ at b
  have hcont_ψ : ContinuousAt h.symm b := hψ_at.continuousAt
  have hcont_d1 : ContinuousAt (fderiv ℝ h.symm) b :=
    hψ_at.continuousAt_fderiv (by decide)
  -- Pick ρ > 0 so eBall b ρ ⊆ h.target and all three derivative/value bounds hold
  have hnhds1 : {y | ‖fderiv ℝ h.symm y - fderiv ℝ h.symm b‖ < 1 / (2 * K)} ∈ 𝓝 b := by
    have hopen : IsOpen {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) |
        ‖L - fderiv ℝ h.symm b‖ < 1 / (2 * K)} :=
      isOpen_Iio.preimage (continuous_norm.comp (continuous_id.sub continuous_const))
    exact hcont_d1.preimage_mem_nhds (hopen.mem_nhds (by simp; positivity))
  have hnhds2 : {y | ∀ j k : Fin d ⊕ Fin d,
      ‖fderiv ℝ (fun z => fderiv ℝ h.symm z (realBasis k)) y (realBasis j)‖ < M₀} ∈ 𝓝 b := by
    have heach : ∀ p : (Fin d ⊕ Fin d) × (Fin d ⊕ Fin d),
        {y | ‖fderiv ℝ (fun z => fderiv ℝ h.symm z (realBasis p.2)) y (realBasis p.1)‖ < M₀} ∈ 𝓝 b := by
      intro p
      have hc1 : ContDiffAt ℝ 1 (fun z => fderiv ℝ h.symm z (realBasis p.2)) b :=
        (hψ_at.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
      have hcont_p : ContinuousAt
          (fun y => fderiv ℝ (fun z => fderiv ℝ h.symm z (realBasis p.2)) y (realBasis p.1)) b :=
        ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (realBasis p.1)).continuous.continuousAt).comp
          (hc1.continuousAt_fderiv (by decide))
      have hlt_b : ‖fderiv ℝ (fun z => fderiv ℝ h.symm z (realBasis p.2)) b (realBasis p.1)‖ < M₀ := by
        rw [hd2_apply_eq b hb]
        have hle : ‖fderiv ℝ (fderiv ℝ h.symm) b (realBasis p.1) (realBasis p.2)‖ ≤
            ∑ q : (Fin d ⊕ Fin d) × (Fin d ⊕ Fin d),
              ‖fderiv ℝ (fderiv ℝ h.symm) b (realBasis q.1) (realBasis q.2)‖ :=
          Finset.single_le_sum (f := fun q : (Fin d ⊕ Fin d) × (Fin d ⊕ Fin d) =>
              ‖fderiv ℝ (fderiv ℝ h.symm) b (realBasis q.1) (realBasis q.2)‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
        dsimp only [M₀]
        linarith
      have hopen : IsOpen {z : Fin d → ℂ | ‖z‖ < M₀} := isOpen_Iio.preimage continuous_norm
      exact hcont_p.preimage_mem_nhds (hopen.mem_nhds hlt_b)
    have hfin : (⋂ p ∈ (Finset.univ : Finset ((Fin d ⊕ Fin d) × (Fin d ⊕ Fin d))),
        {y | ‖fderiv ℝ (fun z => fderiv ℝ h.symm z (realBasis p.2)) y (realBasis p.1)‖ < M₀}) ∈ 𝓝 b :=
      (Filter.biInter_finset_mem _).mpr fun p _ => heach p
    exact Filter.mem_of_superset hfin fun y hy j k => by
      have := Set.mem_iInter₂.mp hy (j, k) (Finset.mem_univ _)
      exact this
  have hε_pos : 0 < 1 / (8 * ((d : ℝ) + 1) * M * K ^ 2) := by positivity
  have hnhds3 : {y | ‖h.symm y - a‖ < 1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)} ∈ 𝓝 b := by
    have hba : h.symm b = a := h.left_inv ha
    have hmem : Metric.ball a (1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)) ∈ 𝓝 (h.symm b) :=
      Metric.isOpen_ball.mem_nhds (by rw [hba]; exact Metric.mem_ball_self hε_pos)
    have hset : h.symm ⁻¹' Metric.ball a (1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)) =
        {y | ‖h.symm y - a‖ < 1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)} := by
      ext y; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hset]
    exact hcont_ψ.preimage_mem_nhds hmem
  have hnhds_all : h.target ∩
      {y | ‖fderiv ℝ h.symm y - fderiv ℝ h.symm b‖ < 1 / (2 * K)} ∩
      {y | ∀ j k : Fin d ⊕ Fin d,
        ‖fderiv ℝ (fun z => fderiv ℝ h.symm z (realBasis k)) y (realBasis j)‖ < M₀} ∩
      {y | ‖h.symm y - a‖ < 1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)} ∈ 𝓝 b :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (h.open_target.mem_nhds hb) hnhds1) hnhds2) hnhds3
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_eBall_subset_of_mem_nhds hnhds_all
  -- Show F(y) = euclidSq (h.symm y - a) is ConvexOn ℝ (eBall b ρ)
  have hF_conv : ConvexOn ℝ (eBall b ρ) (fun y => euclidSq (h.symm y - a)) := by
    refine ⟨convex_eBall b ρ, ?_⟩
    intro y₀ hy₀ y₁ hy₁ s t hs ht hst
    let v : Fin d → ℂ := y₁ - y₀
    let γ : ℝ → (Fin d → ℂ) := fun u => y₀ + u • v
    let D : Set ℝ := γ ⁻¹' eBall b ρ
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hD_open : IsOpen D := (isOpen_eBall b ρ).preimage hγ_cont
    have hD_conv : Convex ℝ D := by
      intro u₁ hu₁ u₂ hu₂ p q hp hq hpq
      change γ (p • u₁ + q • u₂) ∈ eBall b ρ
      have haff : γ (p • u₁ + q • u₂) = p • γ u₁ + q • γ u₂ := by
        have hpqC : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
        ext i
        simp only [γ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_add, Complex.ofReal_mul]
        linear_combination -(y₀ i) * hpqC
      rw [haff]
      exact convex_eBall b ρ hu₁ hu₂ hp hq hpq
    have h0D : (0 : ℝ) ∈ D := by simpa [D, γ] using hy₀
    have h1D : (1 : ℝ) ∈ D := by simpa [D, γ, v] using hy₁
    let g : ℝ → ℝ := fun u => euclidSq (h.symm (γ u) - a)
    let w : ℝ → (Fin d → ℂ) := fun u => h.symm (γ u) - a
    let w' : ℝ → (Fin d → ℂ) := fun u => fderiv ℝ h.symm (γ u) v
    let w'' : ℝ → (Fin d → ℂ) := fun u => fderiv ℝ (fderiv ℝ h.symm) (γ u) v v
    let g₁ : ℝ → ℝ := fun u =>
      ∑ i : Fin d, (2 * (w u i).re * (w' u i).re + 2 * (w u i).im * (w' u i).im)
    let g₂ : ℝ → ℝ := fun u =>
      ∑ i : Fin d, (2 * (w' u i).re ^ 2 + 2 * (w u i).re * (w'' u i).re +
        2 * (w' u i).im ^ 2 + 2 * (w u i).im * (w'' u i).im)
    have hγ_deriv : ∀ u : ℝ, HasDerivAt γ v u := fun u => by
      have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) u :=
        (hasDerivAt_id u).smul_const v
      rw [one_smul] at h1
      exact h1.const_add y₀
    have hg_deriv : ∀ u ∈ D, HasDerivAt g (g₁ u) u := by
      intro u hu
      have hy_t : γ u ∈ h.target := (hρ_sub hu).1.1.1
      have hψu : ContDiffAt ℝ 2 h.symm (γ u) := hψ.contDiffAt (h.open_target.mem_nhds hy_t)
      have hw : HasDerivAt w (w' u) u :=
        ((hψu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)).sub_const a
      change HasDerivAt (fun t => ∑ i : Fin d, ((w t i).re ^ 2 + (w t i).im ^ 2)) (g₁ u) u
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hwi : HasDerivAt (fun t => w t i) (w' u i) u :=
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt u hw
      have hre : HasDerivAt (fun t => (w t i).re) (w' u i).re u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hwi
      have him : HasDerivAt (fun t => (w t i).im) (w' u i).im u :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hwi
      have hre2 := hre.mul hre
      have him2 := him.mul him
      have hsum := hre2.add him2
      have hfn : (fun t => (w t i).re ^ 2 + (w t i).im ^ 2) =
          ((fun t => (w t i).re) * fun t => (w t i).re) +
            (fun t => (w t i).im) * fun t => (w t i).im := by
        ext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
      have hd : 2 * (w u i).re * (w' u i).re + 2 * (w u i).im * (w' u i).im =
          ((w' u i).re * (w u i).re + (w u i).re * (w' u i).re) +
            ((w' u i).im * (w u i).im + (w u i).im * (w' u i).im) := by ring
      rw [hfn, hd]
      exact hsum
    have hg1_deriv : ∀ u ∈ D, HasDerivAt g₁ (g₂ u) u := by
      intro u hu
      have hy_t : γ u ∈ h.target := (hρ_sub hu).1.1.1
      have hψu : ContDiffAt ℝ 2 h.symm (γ u) := hψ.contDiffAt (h.open_target.mem_nhds hy_t)
      have hw : HasDerivAt w (w' u) u :=
        ((hψu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)).sub_const a
      have hd1u : DifferentiableAt ℝ (fderiv ℝ h.symm) (γ u) :=
        (hψu.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
      have hfd1 : HasDerivAt (fun t => fderiv ℝ h.symm (γ t))
          (fderiv ℝ (fderiv ℝ h.symm) (γ u) v) u :=
        hd1u.hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)
      have hw' : HasDerivAt w' (w'' u) u :=
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).hasFDerivAt.comp_hasDerivAt u hfd1
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hwi : HasDerivAt (fun t => w t i) (w' u i) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt.comp_hasDerivAt u hw
      have hwi' : HasDerivAt (fun t => w' t i) (w'' u i) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt.comp_hasDerivAt u hw'
      have hre : HasDerivAt (fun t => (w t i).re) (w' u i).re u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hwi
      have him : HasDerivAt (fun t => (w t i).im) (w' u i).im u :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hwi
      have hre' : HasDerivAt (fun t => (w' t i).re) (w'' u i).re u :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hwi'
      have him' : HasDerivAt (fun t => (w' t i).im) (w'' u i).im u :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hwi'
      have ht1 := (hre.const_mul 2).mul hre'
      have ht2 := (him.const_mul 2).mul him'
      have hsum := ht1.add ht2
      have hfn : (fun t => 2 * (w t i).re * (w' t i).re + 2 * (w t i).im * (w' t i).im) =
          ((fun y => 2 * (w y i).re) * fun t => (w' t i).re) +
            (fun y => 2 * (w y i).im) * fun t => (w' t i).im := by
        ext t; simp only [Pi.add_apply, Pi.mul_apply]
      have hd : 2 * (w' u i).re ^ 2 + 2 * (w u i).re * (w'' u i).re +
          2 * (w' u i).im ^ 2 + 2 * (w u i).im * (w'' u i).im =
          (2 * (w' u i).re * (w' u i).re + 2 * (w u i).re * (w'' u i).re) +
            (2 * (w' u i).im * (w' u i).im + 2 * (w u i).im * (w'' u i).im) := by ring
      rw [hfn, hd]
      exact hsum
    have hg_deriv_eq : ∀ u ∈ D, deriv g u = g₁ u := fun u hu => (hg_deriv u hu).deriv
    have hdg_deriv : ∀ u ∈ D, HasDerivAt (deriv g) (g₂ u) u := by
      intro u hu
      have hev : deriv g =ᶠ[𝓝 u] g₁ :=
        Filter.eventuallyEq_of_mem (hD_open.mem_nhds hu) hg_deriv_eq
      exact (hg1_deriv u hu).congr_of_eventuallyEq hev
    have hg2_nonneg : ∀ u ∈ D, 0 ≤ g₂ u := by
      intro u hu
      have hy_all := hρ_sub hu
      have hy_t : γ u ∈ h.target := hy_all.1.1.1
      have hd1_b : ‖fderiv ℝ h.symm (γ u) - fderiv ℝ h.symm b‖ < 1 / (2 * K) := hy_all.1.1.2
      have hd2_b : ∀ j k : Fin d ⊕ Fin d,
          ‖fderiv ℝ (fderiv ℝ h.symm) (γ u) (realBasis j) (realBasis k)‖ < M₀ := fun j k => by
        rw [← hd2_apply_eq (γ u) hy_t]
        exact hy_all.1.2 j k
      have hw_b : ‖w u‖ < 1 / (8 * ((d : ℝ) + 1) * M * K ^ 2) := hy_all.2
      -- Lower bound ‖w' u‖ ≥ (1 / (2 * K)) * ‖v‖
      have hw'_lb : (1 / (2 * K)) * ‖v‖ ≤ ‖w' u‖ := by
        have h1 : ‖v‖ / K ≤ ‖fderiv ℝ h.symm b v‖ := (div_le_iff₀ hK_pos).mpr (by
          rw [mul_comm]; exact hK_bound v)
        have hdiff : ‖fderiv ℝ h.symm b v - w' u‖ ≤ (1 / (2 * K)) * ‖v‖ := by
          have hsub : fderiv ℝ h.symm b v - w' u = -(fderiv ℝ h.symm (γ u) - fderiv ℝ h.symm b) v := by
            simp [w']
          rw [hsub, norm_neg]
          calc ‖(fderiv ℝ h.symm (γ u) - fderiv ℝ h.symm b) v‖
              ≤ ‖fderiv ℝ h.symm (γ u) - fderiv ℝ h.symm b‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (1 / (2 * K)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right hd1_b.le (norm_nonneg v)
        have htri : ‖fderiv ℝ h.symm b v‖ ≤ ‖w' u‖ + ‖fderiv ℝ h.symm b v - w' u‖ := by
          simpa [add_comm] using norm_le_norm_sub_add (fderiv ℝ h.symm b v) (w' u)
        have hdiv : ‖v‖ / K - (1 / (2 * K)) * ‖v‖ = (1 / (2 * K)) * ‖v‖ := by field_simp; ring
        linarith
      -- Lower bound 2 * euclidSq (w' u) ≥ (1 / (2 * K ^ 2)) * ‖v‖ ^ 2
      have hquad_lb : (1 / (2 * K ^ 2)) * ‖v‖ ^ 2 ≤ 2 * euclidSq (w' u) := by
        have hsq : ((1 / (2 * K)) * ‖v‖) ^ 2 ≤ ‖w' u‖ ^ 2 := by
          have hnn : 0 ≤ (1 / (2 * K)) * ‖v‖ := by positivity
          nlinarith
        have h2 := norm_sq_le_euclidSq (w' u)
        have heq : 2 * ((1 / (2 * K)) * ‖v‖) ^ 2 = (1 / (2 * K ^ 2)) * ‖v‖ ^ 2 := by
          field_simp
        linarith
      -- Upper bound ‖w'' u‖ ≤ M * ‖v‖ ^ 2 via real basis expansion
      have hw''_ub : ‖w'' u‖ ≤ M * ‖v‖ ^ 2 :=
        bilinear_norm_le_of_basis (fderiv ℝ (fderiv ℝ h.symm) (γ u)) hM₀_pos.le
          (fun j k => (hd2_b j k).le) v
      -- Bound the error sum ≥ -(4 * d * ‖w u‖ * M * ‖v‖ ^ 2)
      have herr_lb : -(4 * (d : ℝ) * ‖w u‖ * (M * ‖v‖ ^ 2)) ≤
          ∑ i : Fin d, (2 * (w u i).re * (w'' u i).re + 2 * (w u i).im * (w'' u i).im) := by
        have hterm : ∀ i : Fin d, -(4 * ‖w u‖ * (M * ‖v‖ ^ 2)) ≤
            2 * (w u i).re * (w'' u i).re + 2 * (w u i).im * (w'' u i).im := by
          intro i
          have h1 : |(w u i).re| ≤ ‖w u‖ :=
            (Complex.abs_re_le_norm (w u i)).trans (norm_le_pi_norm (w u) i)
          have h2 : |(w u i).im| ≤ ‖w u‖ :=
            (Complex.abs_im_le_norm (w u i)).trans (norm_le_pi_norm (w u) i)
          have h3 : |(w'' u i).re| ≤ M * ‖v‖ ^ 2 :=
            ((Complex.abs_re_le_norm (w'' u i)).trans (norm_le_pi_norm (w'' u) i)).trans hw''_ub
          have h4 : |(w'' u i).im| ≤ M * ‖v‖ ^ 2 :=
            ((Complex.abs_im_le_norm (w'' u i)).trans (norm_le_pi_norm (w'' u) i)).trans hw''_ub
          have hr1 : -(‖w u‖ * (M * ‖v‖ ^ 2)) ≤ (w u i).re * (w'' u i).re := by
            have habs : |(w u i).re * (w'' u i).re| ≤ ‖w u‖ * (M * ‖v‖ ^ 2) := by
              rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) (norm_nonneg _)
            exact neg_le_of_abs_le habs
          have hi1 : -(‖w u‖ * (M * ‖v‖ ^ 2)) ≤ (w u i).im * (w'' u i).im := by
            have habs : |(w u i).im * (w'' u i).im| ≤ ‖w u‖ * (M * ‖v‖ ^ 2) := by
              rw [abs_mul]; exact mul_le_mul h2 h4 (abs_nonneg _) (norm_nonneg _)
            exact neg_le_of_abs_le habs
          linarith
        calc -(4 * (d : ℝ) * ‖w u‖ * (M * ‖v‖ ^ 2))
            = ∑ _i : Fin d, -(4 * ‖w u‖ * (M * ‖v‖ ^ 2)) := by simp; ring
          _ ≤ ∑ i : Fin d, (2 * (w u i).re * (w'' u i).re + 2 * (w u i).im * (w'' u i).im) :=
              Finset.sum_le_sum fun i _ => hterm i
      have herr_small : 4 * (d : ℝ) * ‖w u‖ * (M * ‖v‖ ^ 2) ≤ (1 / (2 * K ^ 2)) * ‖v‖ ^ 2 := by
        have h1 : 4 * (d : ℝ) * ‖w u‖ * M ≤
            4 * (d : ℝ) * (1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)) * M := by
          have hnn : 0 ≤ 4 * (d : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_b.le hnn) hM_pos.le
        have h2 : 4 * (d : ℝ) * (1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)) * M ≤
            4 * ((d : ℝ) + 1) * (1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)) * M := by
          have hd_le : 4 * (d : ℝ) ≤ 4 * ((d : ℝ) + 1) := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le hε_pos.le) hM_pos.le
        have hsimp : 4 * ((d : ℝ) + 1) * (1 / (8 * ((d : ℝ) + 1) * M * K ^ 2)) * M =
            1 / (2 * K ^ 2) := by
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        have hstep : 4 * (d : ℝ) * ‖w u‖ * M ≤ 1 / (2 * K ^ 2) := hsimp ▸ h1.trans h2
        calc 4 * (d : ℝ) * ‖w u‖ * (M * ‖v‖ ^ 2)
            = (4 * (d : ℝ) * ‖w u‖ * M) * ‖v‖ ^ 2 := by ring
          _ ≤ (1 / (2 * K ^ 2)) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
      have hg2_split : g₂ u = 2 * euclidSq (w' u) +
          ∑ i : Fin d, (2 * (w u i).re * (w'' u i).re + 2 * (w u i).im * (w'' u i).im) := by
        simp only [g₂, euclidSq, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hg_conv : ConvexOn ℝ D g :=
      convexOn_of_deriv2_nonneg' hD_conv
        (fun u hu => (hg_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hdg_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          change 0 ≤ deriv (deriv g) u
          rw [(hdg_deriv u hu).deriv]
          exact hg2_nonneg u hu)
    have hstep := hg_conv.2 h0D h1D hs ht hst
    have hpt : γ (s * (0 : ℝ) + t * (1 : ℝ)) = s • y₀ + t • y₁ := by
      have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
      ext i
      simp only [γ, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
        mul_zero, zero_add, mul_one]
      linear_combination -(y₀ i) * hstC
    have hg0 : g 0 = euclidSq (h.symm y₀ - a) := by simp [g, γ]
    have hg1 : g 1 = euclidSq (h.symm y₁ - a) := by simp [g, γ, v]
    have hstep' : g (s * (0 : ℝ) + t * (1 : ℝ)) ≤ s * g 0 + t * g 1 := by
      simpa only [smul_eq_mul] using hstep
    simpa only [g, hpt, hg0, hg1, smul_eq_mul] using hstep'
  -- Choose r₀ > 0 so eBall a r₀ ⊆ h.source and h '' eBall a r₀ ⊆ eBall b ρ
  have hpre_nhds : h.source ∩ h ⁻¹' eBall b ρ ∈ 𝓝 a :=
    Filter.inter_mem (h.open_source.mem_nhds ha)
      ((h.continuousAt ha).preimage_mem_nhds ((isOpen_eBall b ρ).mem_nhds (mem_eBall_self b hρ_pos)))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := exists_eBall_subset_of_mem_nhds hpre_nhds
  refine ⟨r₀, hr₀_pos, hr₀_sub.trans inter_subset_left, fun r hr_pos hr_le => ?_⟩
  have hsub_src : eBall a r ⊆ h.source := (eBall_mono a hr_pos.le hr_le).trans (hr₀_sub.trans inter_subset_left)
  have hsub_img : h '' eBall a r ⊆ eBall b ρ := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hr₀_sub (eBall_mono a hr_pos.le hr_le hz)).2
  have himg_eq : h '' eBall a r = {y ∈ eBall b ρ | euclidSq (h.symm y - a) < r ^ 2} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hsub_img ⟨z, hz, rfl⟩, ?_⟩
      rw [h.left_inv (hsub_src hz)]
      exact hz
    · rintro ⟨hy_ball, hy_lt⟩
      have hy_t : y ∈ h.target := (hρ_sub hy_ball).1.1.1
      refine ⟨h.symm y, hy_lt, h.right_inv hy_t⟩
  rw [himg_eq]
  exact convex_sublevel_lt hF_conv (r ^ 2)

end TransitionConvexity

section ManifoldCover

/-- A second-countable locally compact T2 space is sigma-compact. -/
private lemma sigmaCompactSpace_of_locallyCompact_secondCountable
    (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] : SigmaCompactSpace X := by
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  let B' : Set (Set X) := {U ∈ B | ∃ K : Set X, IsCompact K ∧ U ⊆ K}
  have hB'_cnt : B'.Countable := hB_cnt.mono fun _ h => h.1
  have hcov : ⋃ U ∈ B', U = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUB, hxU, hUK⟩ := hB_basis.mem_nhds_iff.mp hK_nhds
    exact ⟨U, ⟨hUB, K, hK_comp, hUK⟩, hxU⟩
  by_cases hne : B'.Nonempty
  · obtain ⟨f, hf⟩ := hB'_cnt.exists_eq_range hne
    have hK_ex : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ f n ⊆ K := fun n => by
      have : f n ∈ B' := by rw [hf]; exact mem_range_self n
      exact this.2
    choose K hK_comp hK_sub using hK_ex
    refine ⟨⟨K, hK_comp, ?_⟩⟩
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ ⋃ U ∈ B', U := by rw [hcov]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨U, hUB', hxU⟩ := hx
    rw [hf] at hUB'
    obtain ⟨n, rfl⟩ := hUB'
    exact ⟨n, hK_sub n hxU⟩
  · refine ⟨⟨fun _ => ∅, fun _ => isCompact_empty, ?_⟩⟩
    ext x
    have hx : x ∈ ⋃ U ∈ B', U := by rw [hcov]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨U, hUB', _⟩ := hx
    exact (hne ⟨U, hUB'⟩).elim

/-- Transition map smoothness from `IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X`. -/
private lemma transition_contDiffOn_real {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X]
    {e e' : OpenPartialHomeomorph X (Fin d → ℂ)}
    (he : e ∈ atlas (Fin d → ℂ) X) (he' : e' ∈ atlas (Fin d → ℂ) X) :
    ContDiffOn ℝ 2 (e.symm.trans e') (e.symm.trans e').source ∧
    ContDiffOn ℝ 2 (e.symm.trans e').symm (e.symm.trans e').target := by
  have hmem : e.symm.trans e' ∈ contDiffGroupoid ∞ (𝓘(ℂ, Fin d → ℂ)) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℂ, Fin d → ℂ))) he he'
  rcases hmem with ⟨h1, h2⟩
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id_eq, range_id, inter_univ] at h1 h2
  have h2le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact ⟨(h1.restrict_scalars ℝ).of_le h2le, (h2.restrict_scalars ℝ).of_le h2le⟩

end ManifoldCover

end OMA.MO346293R2H1R1H1

theorem OMA.solution : OMA.R_mo_346293_R2_H1_R1.H1 := by
  intro d X _ _ _ _ _ _
  open TopologicalSpace Set Filter in
  open scoped Topology in
  classical
  -- Step 1: Locally compact + second-countable => compact exhaustion K
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin d → ℂ) X
  have : SigmaCompactSpace X :=
    OMA.MO346293R2H1R1H1.sigmaCompactSpace_of_locallyCompact_secondCountable X
  let K : CompactExhaustion X := CompactExhaustion.choice X
  -- Annuli A m (compact, covering X) and open safety bands B m (B m ∩ B m' = ∅ for |m - m'| ≥ 3)
  let A : ℕ → Set X := fun m => if m = 0 then K 0 else K m \ interior (K (m - 1))
  let B : ℕ → Set X := fun m => if m ≤ 1 then interior (K (m + 1)) else interior (K (m + 1)) \ K (m - 2)
  have hA_comp : ∀ m, IsCompact (A m) := fun m => by
    dsimp only [A]
    split_ifs
    · exact K.isCompact 0
    · exact (K.isCompact m).diff isOpen_interior
  have hB_open : ∀ m, IsOpen (B m) := fun m => by
    dsimp only [B]
    split_ifs
    · exact isOpen_interior
    · exact isOpen_interior.sdiff (K.isCompact (m - 2)).isClosed
  have hA_sub_B : ∀ m, A m ⊆ B m := fun m x hx => by
    dsimp only [A, B] at hx ⊢
    by_cases h0 : m = 0
    · subst h0; simp only [↓reduceIte, Nat.zero_le] at hx ⊢
      exact K.subset_interior_succ 0 hx
    · by_cases h1 : m ≤ 1
      · simp only [h0, ↓reduceIte, h1] at hx ⊢
        exact K.subset_interior_succ m hx.1
      · simp only [h0, ↓reduceIte, h1] at hx ⊢
        refine ⟨K.subset_interior_succ m hx.1, fun hkm2 => hx.2 ?_⟩
        have hlt : m - 2 < m - 1 := by omega
        exact K.subset_interior hlt hkm2
  have hA_cover : ∀ x : X, ∃ m : ℕ, x ∈ A m := fun x => by
    let m := K.find x
    refine ⟨m, ?_⟩
    dsimp only [A]
    by_cases h0 : m = 0
    · rw [if_pos h0]; exact h0 ▸ K.mem_find x
    · rw [if_neg h0]
      refine ⟨K.mem_find x, fun hint => ?_⟩
      have hmem : x ∈ K (m - 1) := interior_subset hint
      have hle : m ≤ m - 1 := K.mem_iff_find_le.mp hmem
      omega
  have hB_disj : ∀ m m', (B m ∩ B m').Nonempty → m' ≤ m + 2 ∧ m ≤ m' + 2 := by
    rintro m m' ⟨x, hxm, hxm'⟩
    have hle : ∀ a b, x ∈ B a → x ∈ B b → a ≤ b + 2 := by
      intro a b hxa hxb
      by_contra hgt
      push Not at hgt
      have ha1 : ¬ a ≤ 1 := by omega
      have hxa' : x ∈ interior (K (a + 1)) \ K (a - 2) := by simpa [B, ha1] using hxa
      have hxb' : x ∈ interior (K (b + 1)) := by
        dsimp only [B] at hxb
        split_ifs at hxb
        · exact hxb
        · exact hxb.1
      have hsub : K (b + 1) ⊆ K (a - 2) := K.subset (by omega)
      exact hxa'.2 (hsub (interior_subset hxb'))
    exact ⟨hle m' m hxm' hxm, hle m m' hxm hxm'⟩
  -- Step 2: Cover each compact annulus A m by finitely many precompact chart domains W_{m,j} ⊆ L_{m,j}
  have hshell_charts : ∀ m : ℕ,
      ∃ (S : Finset X) (e : X → OpenPartialHomeomorph X (Fin d → ℂ))
        (W L : X → Set X),
        (∀ x ∈ S, e x ∈ atlas (Fin d → ℂ) X ∧ IsOpen (W x) ∧ IsClosed (L x) ∧
          W x ⊆ L x ∧ L x ⊆ (e x).source ∧ L x ⊆ B m) ∧
        A m ⊆ ⋃ x ∈ S, W x := by
    intro m
    have hpt : ∀ x ∈ A m,
        ∃ (e : OpenPartialHomeomorph X (Fin d → ℂ)) (W L : Set X),
          e ∈ atlas (Fin d → ℂ) X ∧ IsOpen W ∧ IsClosed L ∧
          x ∈ W ∧ W ⊆ L ∧ L ⊆ e.source ∧ L ⊆ B m := by
      intro x hx
      let e := chartAt (Fin d → ℂ) x
      have he : e ∈ atlas (Fin d → ℂ) X := chart_mem_atlas (Fin d → ℂ) x
      have hx_src : x ∈ e.source := mem_chart_source (Fin d → ℂ) x
      have hx_B : x ∈ B m := hA_sub_B m hx
      -- Find δ > 0 so closedBall (e x) δ ⊆ e.target and e.symm '' closedBall (e x) δ ⊆ B m
      have hnhds_t : e.target ∩ e.symm ⁻¹' B m ∈ 𝓝 (e x) := by
        refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx_src)) ?_
        have hcont : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source hx_src)
        refine hcont.preimage_mem_nhds ((hB_open m).mem_nhds ?_)
        rwa [e.left_inv hx_src]
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds_t
      let δ : ℝ := r / 2
      have hδ_pos : 0 < δ := half_pos hr_pos
      have hcb_sub : Metric.closedBall (e x) δ ⊆ e.target ∩ e.symm ⁻¹' B m :=
        (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)).trans hr_sub
      let W : Set X := e.source ∩ e ⁻¹' Metric.ball (e x) δ
      let L : Set X := e.symm '' Metric.closedBall (e x) δ
      have hW_open : IsOpen W := e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hL_comp : IsCompact L :=
        (isCompact_closedBall (e x) δ).image_of_continuousOn
          (e.continuousOn_invFun.mono (hcb_sub.trans inter_subset_left))
      refine ⟨e, W, L, he, hW_open, hL_comp.isClosed,
        ⟨hx_src, Metric.mem_ball_self hδ_pos⟩, ?_, ?_, ?_⟩
      · intro z ⟨hz_src, hz_ball⟩
        exact ⟨e z, Metric.ball_subset_closedBall hz_ball, e.left_inv hz_src⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact e.map_target (hcb_sub hw).1
      · rintro _ ⟨w, hw, rfl⟩
        exact (hcb_sub hw).2
    choose e_pt W_pt L_pt hpt_spec using fun x : A m => hpt x.1 x.2
    -- Extract finite subcover of compact A m
    have hcov : A m ⊆ ⋃ x : A m, W_pt x := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, (hpt_spec ⟨x, hx⟩).2.2.2.1⟩
    obtain ⟨T, hT⟩ := (hA_comp m).elim_finite_subcover (fun x : A m => W_pt x)
      (fun x => (hpt_spec x).2.1) hcov
    let S : Finset X := T.image Subtype.val
    let e_fn : X → OpenPartialHomeomorph X (Fin d → ℂ) := fun x =>
      if hx : x ∈ A m then e_pt ⟨x, hx⟩ else chartAt (Fin d → ℂ) x
    let W_fn : X → Set X := fun x => if hx : x ∈ A m then W_pt ⟨x, hx⟩ else ∅
    let L_fn : X → Set X := fun x => if hx : x ∈ A m then L_pt ⟨x, hx⟩ else ∅
    refine ⟨S, e_fn, W_fn, L_fn, ?_, ?_⟩
    · intro x hxS
      obtain ⟨⟨y, hyA⟩, _, rfl⟩ := Finset.mem_image.mp hxS
      have hs := hpt_spec ⟨y, hyA⟩
      simp only [e_fn, W_fn, L_fn, dif_pos hyA]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
    · intro z hzA
      have hzT := hT hzA
      simp only [mem_iUnion] at hzT ⊢
      obtain ⟨⟨y, hyA⟩, hyT, hzW⟩ := hzT
      exact ⟨y, Finset.mem_image.mpr ⟨⟨y, hyA⟩, hyT, rfl⟩, by simpa [W_fn, dif_pos hyA] using hzW⟩
  choose S_ch e_ch W_ch L_ch hch_prop hch_cov using hshell_charts
  -- Index type of all fixed charts across all shells: Σ m, {x // x ∈ S_ch m}
  let Idx := Σ m : ℕ, {x : X // x ∈ S_ch m}
  let e_idx : Idx → OpenPartialHomeomorph X (Fin d → ℂ) := fun α => e_ch α.1 α.2.1
  let W_idx : Idx → Set X := fun α => W_ch α.1 α.2.1
  let L_idx : Idx → Set X := fun α => L_ch α.1 α.2.1
  -- Neighbor finset of shell m: all charts in shells m' ∈ [m - 2, m + 2]
  let nbhdIdx : ℕ → Finset Idx := fun m =>
    (Finset.Icc (m - 2) (m + 2)).sigma fun m' => (S_ch m').attach
  have hmem_nbhdIdx : ∀ {m : ℕ} {α : Idx}, α ∈ nbhdIdx m ↔ m - 2 ≤ α.1 ∧ α.1 ≤ m + 2 := by
    intro m ⟨m', x, hx⟩
    dsimp only [nbhdIdx]
    rw [Finset.mem_sigma, Finset.mem_Icc]
    simp
  -- Step 3: For each shell m and point y ∈ A m, construct tiny Euclidean ball U_y
  have hpoint_ball : ∀ (m : ℕ) (y : X), y ∈ A m →
      ∃ (α : Idx) (U : Opens X),
        α.1 = m ∧ y ∈ (U : Set X) ∧ (U : Set X) ⊆ L_idx α ∧
        (U : Set X) ⊆ (e_idx α).source ∧
        Convex ℝ (e_idx α '' (U : Set X)) ∧
        (∀ β ∈ nbhdIdx m, y ∉ L_idx β → Disjoint (U : Set X) (L_idx β)) ∧
        (∀ β ∈ nbhdIdx m, y ∈ L_idx β →
          (U : Set X) ⊆ (e_idx β).source ∧ Convex ℝ (e_idx β '' (U : Set X))) := by
    intro m y hyA
    have hyW := hch_cov m hyA
    simp only [mem_iUnion] at hyW
    obtain ⟨x₀, hx₀S, hyW₀⟩ := hyW
    let α : Idx := ⟨m, ⟨x₀, hx₀S⟩⟩
    have hα_prop := hch_prop m x₀ hx₀S
    have hy_src : y ∈ (e_idx α).source := hα_prop.2.2.2.2.1 (hα_prop.2.2.2.1 hyW₀)
    -- For each β ∈ nbhdIdx m, find r_β > 0 with the required local property
    have hβ_rad : ∀ β ∈ nbhdIdx m, ∃ r > 0,
        (y ∉ L_idx β → Disjoint ((e_idx α).source ∩ (e_idx α) ⁻¹' OMA.MO346293R2H1R1H1.eBall (e_idx α y) r) (L_idx β)) ∧
        (y ∈ L_idx β →
          (∀ r', 0 < r' → r' ≤ r →
            ((e_idx α).source ∩ (e_idx α) ⁻¹' OMA.MO346293R2H1R1H1.eBall (e_idx α y) r') ⊆ (e_idx β).source ∧
            Convex ℝ (e_idx β '' ((e_idx α).source ∩ (e_idx α) ⁻¹' OMA.MO346293R2H1R1H1.eBall (e_idx α y) r')))) := by
      intro β _
      have hβ_prop := hch_prop β.1 β.2.1 β.2.2
      by_cases hyL : y ∈ L_idx β
      · have hy_β : y ∈ (e_idx β).source := hβ_prop.2.2.2.2.1 hyL
        let h := (e_idx α).symm.trans (e_idx β)
        have ha_h : e_idx α y ∈ h.source := by
          simp only [h, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
            OpenPartialHomeomorph.symm_source]
          exact ⟨(e_idx α).map_source hy_src, by rwa [(e_idx α).left_inv hy_src]⟩
        obtain ⟨hφ, hψ⟩ := OMA.MO346293R2H1R1H1.transition_contDiffOn_real hα_prop.1 hβ_prop.1
        obtain ⟨r₀, hr₀_pos, hr₀_sub, hr₀_conv⟩ :=
          OMA.MO346293R2H1R1H1.exists_convex_image_eBall h ha_h hφ hψ
        refine ⟨r₀, hr₀_pos, fun hno => (hno hyL).elim, fun _ r' hr'_pos hr'_le => ?_⟩
        have hball_h : OMA.MO346293R2H1R1H1.eBall (e_idx α y) r' ⊆ h.source :=
          (OMA.MO346293R2H1R1H1.eBall_mono _ hr'_pos.le hr'_le).trans hr₀_sub
        have hsub_β : (e_idx α).source ∩ (e_idx α) ⁻¹' OMA.MO346293R2H1R1H1.eBall (e_idx α y) r' ⊆ (e_idx β).source := by
          intro z ⟨hz_src, hz_ball⟩
          have hz_h := hball_h hz_ball
          simp only [h, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hz_h
          simpa [(e_idx α).left_inv hz_src] using hz_h.2
        have himg : e_idx β '' ((e_idx α).source ∩ (e_idx α) ⁻¹' OMA.MO346293R2H1R1H1.eBall (e_idx α y) r') =
            h '' OMA.MO346293R2H1R1H1.eBall (e_idx α y) r' := by
          ext w
          constructor
          · rintro ⟨z, ⟨hz_src, hz_ball⟩, rfl⟩
            refine ⟨e_idx α z, hz_ball, ?_⟩
            simp [h, (e_idx α).left_inv hz_src]
          · rintro ⟨u, hu_ball, rfl⟩
            have hu_h := hball_h hu_ball
            simp only [h, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
              OpenPartialHomeomorph.symm_source] at hu_h
            refine ⟨(e_idx α).symm u, ⟨(e_idx α).map_target hu_h.1, ?_⟩, rfl⟩
            simpa [(e_idx α).right_inv hu_h.1] using hu_ball
        rw [himg]
        exact ⟨hsub_β, hr₀_conv r' hr'_pos hr'_le⟩
      · have hopen_c : IsOpen (L_idx β)ᶜ := hβ_prop.2.2.1.isOpen_compl
        have hnhds : (e_idx α).target ∩ (e_idx α).symm ⁻¹' (L_idx β)ᶜ ∈ 𝓝 (e_idx α y) := by
          refine Filter.inter_mem ((e_idx α).open_target.mem_nhds ((e_idx α).map_source hy_src)) ?_
          have hcont := (e_idx α).symm.continuousAt ((e_idx α).map_source hy_src)
          refine hcont.preimage_mem_nhds (hopen_c.mem_nhds ?_)
          rwa [(e_idx α).left_inv hy_src]
        obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := OMA.MO346293R2H1R1H1.exists_eBall_subset_of_mem_nhds hnhds
        refine ⟨r₀, hr₀_pos, fun _ => ?_, fun hyin => (hyL hyin).elim⟩
        rw [Set.disjoint_left]
        intro z ⟨hz_src, hz_ball⟩ hzL
        have hcomp := (hr₀_sub hz_ball).2
        simp only [mem_preimage, mem_compl_iff] at hcomp
        rw [(e_idx α).left_inv hz_src] at hcomp
        exact hcomp hzL
    -- Also find r_base > 0 so eBall (e_idx α y) r_base ⊆ e_idx α.target and preimage ⊆ W_idx α
    have hnhds_base : (e_idx α).target ∩ (e_idx α).symm ⁻¹' W_idx α ∈ 𝓝 (e_idx α y) := by
      refine Filter.inter_mem ((e_idx α).open_target.mem_nhds ((e_idx α).map_source hy_src)) ?_
      have hcont := (e_idx α).symm.continuousAt ((e_idx α).map_source hy_src)
      refine hcont.preimage_mem_nhds (hα_prop.2.1.mem_nhds ?_)
      rwa [(e_idx α).left_inv hy_src]
    obtain ⟨r_base, hr_base_pos, hr_base_sub⟩ := OMA.MO346293R2H1R1H1.exists_eBall_subset_of_mem_nhds hnhds_base
    -- Take minimum radius over r_base and all β ∈ nbhdIdx m
    choose r_fn hr_fn using fun β : {β // β ∈ nbhdIdx m} => hβ_rad β.1 β.2
    let r_set : Finset ℝ := insert r_base ((nbhdIdx m).attach.image r_fn)
    have hr_set_ne : r_set.Nonempty := Finset.insert_nonempty _ _
    let r : ℝ := r_set.min' hr_set_ne
    have hr_pos : 0 < r := by
      rw [Finset.lt_min'_iff]
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hr_base_pos
      · obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp ht'
        exact (hr_fn β).1
    have hr_le_base : r ≤ r_base := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hr_le_β : ∀ (β : Idx) (hβ : β ∈ nbhdIdx m), r ≤ r_fn ⟨β, hβ⟩ := fun β hβ =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨β, hβ⟩, Finset.mem_attach _ _, rfl⟩))
    let Uset : Set X := (e_idx α).source ∩ (e_idx α) ⁻¹' OMA.MO346293R2H1R1H1.eBall (e_idx α y) r
    have hU_open : IsOpen Uset :=
      (e_idx α).continuousOn_toFun.isOpen_inter_preimage (e_idx α).open_source
        (OMA.MO346293R2H1R1H1.isOpen_eBall _ _)
    let U : Opens X := ⟨Uset, hU_open⟩
    refine ⟨α, U, rfl, ⟨hy_src, OMA.MO346293R2H1R1H1.mem_eBall_self _ hr_pos⟩, ?_, inter_subset_left, ?_, ?_, ?_⟩
    · intro z ⟨hz_src, hz_ball⟩
      have hW : (e_idx α).symm (e_idx α z) ∈ W_idx α :=
        (hr_base_sub (OMA.MO346293R2H1R1H1.eBall_mono _ hr_pos.le hr_le_base hz_ball)).2
      rw [(e_idx α).left_inv hz_src] at hW
      exact hα_prop.2.2.2.1 hW
    · have himg : e_idx α '' Uset = OMA.MO346293R2H1R1H1.eBall (e_idx α y) r := by
        ext w
        constructor
        · rintro ⟨z, ⟨_, hz_ball⟩, rfl⟩; exact hz_ball
        · intro hw
          have hw_t : w ∈ (e_idx α).target :=
            (hr_base_sub (OMA.MO346293R2H1R1H1.eBall_mono _ hr_pos.le hr_le_base hw)).1
          refine ⟨(e_idx α).symm w, ⟨(e_idx α).map_target hw_t, ?_⟩, (e_idx α).right_inv hw_t⟩
          simpa [(e_idx α).right_inv hw_t] using hw
      change Convex ℝ (e_idx α '' Uset)
      rw [himg]
      exact OMA.MO346293R2H1R1H1.convex_eBall _ _
    · intro β hβ hyL
      have hdisj := (hr_fn ⟨β, hβ⟩).2.1 hyL
      refine hdisj.mono_left ?_
      exact inter_subset_inter_right _ (preimage_mono
        (OMA.MO346293R2H1R1H1.eBall_mono _ hr_pos.le (hr_le_β β hβ)))
    · intro β hβ hyL
      exact (hr_fn ⟨β, hβ⟩).2.2 hyL r hr_pos (hr_le_β β hβ)
  -- Step 4: Assemble C directly from the point balls {U_ball m y hy}
  choose α_b U_b hb_spec using hpoint_ball
  let C : Set (Opens X) := {U | ∃ (m : ℕ) (y : X) (hy : y ∈ A m), U = U_b m y hy}
  refine ⟨C, ?_, ?_⟩
  · apply Opens.ext
    rw [Opens.coe_sSup, Opens.coe_top]
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := hA_cover x
    exact ⟨U_b m x hm, ⟨m, x, hm, rfl⟩, (hb_spec m x hm).2.1⟩
  · rintro U ⟨m, y, hy, rfl⟩
    let α := α_b m y hy
    have hα_spec := hb_spec m y hy
    have hα_ch := hch_prop α.1 α.2.1 α.2.2
    refine ⟨e_idx α, hα_ch.1, hα_spec.2.2.2.1, ?_⟩
    rintro V ⟨m', z, hz, rfl⟩
    by_cases hne : ((U_b m y hy : Set X) ∩ (U_b m' z hz : Set X)).Nonempty
    · obtain ⟨p, hpU, hpV⟩ := hne
      have hα'_spec := hb_spec m' z hz
      have hα'_ch := hch_prop (α_b m' z hz).1 (α_b m' z hz).2.1 (α_b m' z hz).2.2
      have hpBm : p ∈ B m := hα_spec.1 ▸ hα_ch.2.2.2.2.2 (hα_spec.2.2.1 hpU)
      have hpBm' : p ∈ B m' := hα'_spec.1 ▸ hα'_ch.2.2.2.2.2 (hα'_spec.2.2.1 hpV)
      have hclose := hB_disj m m' ⟨p, hpBm, hpBm'⟩
      have hα1 : α.1 = m := hα_spec.1
      have hα_in_nbhd : α ∈ nbhdIdx m' := hmem_nbhdIdx.mpr (by omega)
      have hzL : z ∈ L_idx α := by
        by_contra hznot
        have hdisj := hα'_spec.2.2.2.2.2.1 α hα_in_nbhd hznot
        exact Set.disjoint_left.mp hdisj hpV (hα_spec.2.2.1 hpU)
      obtain ⟨hV_src, hV_conv⟩ := hα'_spec.2.2.2.2.2.2 α hα_in_nbhd hzL
      have himg_inter : e_idx α '' ((U_b m y hy : Set X) ∩ (U_b m' z hz : Set X)) =
          (e_idx α '' (U_b m y hy : Set X)) ∩ (e_idx α '' (U_b m' z hz : Set X)) := by
        ext w
        constructor
        · rintro ⟨q, ⟨hqU, hqV⟩, rfl⟩
          exact ⟨⟨q, hqU, rfl⟩, ⟨q, hqV, rfl⟩⟩
        · rintro ⟨⟨q₁, hq₁, hq₁w⟩, ⟨q₂, hq₂, hq₂w⟩⟩
          have hqeq : q₁ = q₂ :=
            (e_idx α).injOn (hα_spec.2.2.2.1 hq₁) (hV_src hq₂) (hq₁w.trans hq₂w.symm)
          exact ⟨q₁, ⟨hq₁, hqeq ▸ hq₂⟩, hq₁w⟩
      rw [himg_inter]
      exact hα_spec.2.2.2.2.1.inter hV_conv
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty]
      exact convex_empty
