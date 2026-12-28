import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2_H2_R1
import Mathlib

/-!
# Signed Jacobian balance for the field of point charges

Let `F` be the gradient of the potential. For arbitrarily large, suitably chosen `R`
and all sufficiently small `r > 0` depending on `R`, the integral of `det DF` over
`B_R ∩ F⁻¹(B_r)` is at most `(n+1) vol B_r`; adding twice the negative part gives the claim.
The signed bound is an integral form of the degree count. A radial density `g` on
the target is the divergence of `y M(|y|³)/(3|y|³)`, so `g(F) det DF` is a divergence
(null Lagrangians). Integrating against a cutoff that vanishes at the charges and far
away leaves `n+1` shell integrals. After rescaling, each one tends to the shell
integral of a single charge, which is computed in polar coordinates.

Credit: the reduction defining this step is the merged parent file, whose credit line
names its author. The norm, Coulomb-kernel and
gradient derivative lemmas are adapted from the merged proof of the sibling step
`...R3.H2.R2.H1`, which credits PR #193414.
-/

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology Gradient ContDiff

namespace MaxwellBalance
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def e (k : Fin 3) : E := EuclideanSpace.single k 1

noncomputable def pd (f : E → ℝ) (x : E) (k : Fin 3) : ℝ := fderiv ℝ f x (e k)

def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0)

theorem integral_pd_zero {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (k : Fin 3) :
    Integrable (fun x => pd u x k) ∧ ∫ x, pd u x k = 0 := by
  have h1 : Integrable (fun x => pd u x k) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L (e k)) rfl
  refine ⟨h1, ?_⟩
  have h2 : Integrable u := hu.continuous.integrable_of_hasCompactSupport hc
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure E))
    (f := fun _ => (1:ℝ)) (g := u) (v := e k) (by simp) (by simpa [pd] using h1) (by simpa using h2)
    (fun _ _ => differentiableAt_const _) (fun x _ => hu.differentiable one_ne_zero x)
  simpa [pd] using this

theorem cd_tsupport {f : E → ℝ} (h : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 f x) : ContDiff ℝ 1 f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact h x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem integral_three {f g h : E → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (f0 : ∫ x, f x = 0) (g0 : ∫ x, g x = 0) (h0 : ∫ x, h x = 0) : ∫ x, (f x + g x + h x) = 0 := by
  have h1 : Integrable fun x => f x + g x := hf.add hg
  rw [integral_add h1 hh, integral_add hf hg, f0, g0, h0]
  simp

theorem null_lagrangian {Ω : Set E} (hΩ : IsOpen Ω) {u f g : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hg : ContDiffOn ℝ 2 g Ω) :
    Integrable (fun x => det3 (pd u x) (pd f x) (pd g x)) ∧
      ∫ x, det3 (pd u x) (pd f x) (pd g x) = 0 := by
  have hpd {h : E → ℝ} (hh : ContDiffOn ℝ 2 h Ω) (k : Fin 3) :
      ContDiffOn ℝ 1 (fun x => pd h x k) Ω := by
    have := hh.fderiv_of_isOpen hΩ (m := 1) (by norm_num)
    exact this.clm_apply contDiffOn_const
  have sym {h : E → ℝ} (hh : ContDiffOn ℝ 2 h Ω) {x : E} (hx : x ∈ Ω) (i j : Fin 3) :
      pd (fun x => pd h x i) x j = pd (fun x => pd h x j) x i := by
    have hA : ContDiffAt ℝ 2 h x := hh.contDiffAt (hΩ.mem_nhds hx)
    have hd : DifferentiableAt ℝ (fderiv ℝ h) x :=
      (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hs := hA.isSymmSndFDerivAt (by simp)
    have key (i j : Fin 3) : pd (fun x => pd h x i) x j = fderiv ℝ (fderiv ℝ h) x (e j) (e i) := by
      unfold pd
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [key, key]
    exact hs _ _
  let C : Fin 3 → Fin 3 → E → ℝ := fun i j x => pd f x i * pd g x j - pd f x j * pd g x i
  have hC (i j) : ContDiffOn ℝ 1 (C i j) Ω :=
    ((hpd hf i).mul (hpd hg j)).sub ((hpd hf j).mul (hpd hg i))
  let H : Fin 3 → Fin 3 → E → ℝ := fun i j x => u x * C i j x
  have hH (i j) : ContDiff ℝ 1 (H i j) := by
    apply cd_tsupport
    intro x hx
    have hx' : x ∈ Ω := hs (tsupport_mul_subset_left hx)
    exact hu.contDiffAt.mul ((hC i j).contDiffAt (hΩ.mem_nhds hx'))
  have hHc (i j) : HasCompactSupport (H i j) := hc.mul_right
  have pt (x : E) : det3 (pd u x) (pd f x) (pd g x) =
      pd (H 1 2) x 0 + pd (H 2 0) x 1 + pd (H 0 1) x 2 := by
    by_cases hx : x ∈ tsupport u
    · have hx' := hs hx
      have df (k) : DifferentiableAt ℝ (fun x => pd f x k) x :=
        ((hpd hf k).contDiffAt (hΩ.mem_nhds hx')).differentiableAt one_ne_zero
      have dg (k) : DifferentiableAt ℝ (fun x => pd g x k) x :=
        ((hpd hg k).contDiffAt (hΩ.mem_nhds hx')).differentiableAt one_ne_zero
      have du : DifferentiableAt ℝ u x := (hu.differentiable one_ne_zero) x
      have form (i j k) : pd (H i j) x k = pd u x k * C i j x + u x *
          (pd (fun x => pd f x i) x k * pd g x j + pd f x i * pd (fun x => pd g x j) x k
           - (pd (fun x => pd f x j) x k * pd g x i + pd f x j * pd (fun x => pd g x i) x k)) := by
        have h := (du.hasFDerivAt.mul ((((df i).hasFDerivAt.mul (dg j).hasFDerivAt)).sub
          ((df j).hasFDerivAt.mul (dg i).hasFDerivAt))).fderiv
        change fderiv ℝ (H i j) x = _ at h
        simp only [C]
        rw [pd, h]
        simp [pd]
        ring
      rw [form, form, form, sym hf hx' 0 1, sym hf hx' 0 2, sym hf hx' 1 2,
        sym hg hx' 0 1, sym hg hx' 0 2, sym hg hx' 1 2]
      simp only [det3, C]
      ring
    · have z1 : pd u x = 0 := by
        funext k
        simp [pd, fderiv_of_notMem_tsupport ℝ hx]
      have z2 (i j k) : pd (H i j) x k = 0 := by
        have : x ∉ tsupport (H i j) := fun h => hx (tsupport_mul_subset_left h)
        simp [pd, fderiv_of_notMem_tsupport ℝ this]
      simp [z1, z2, det3]
  have a := integral_pd_zero (hH 1 2) (hHc 1 2) 0
  have b := integral_pd_zero (hH 2 0) (hHc 2 0) 1
  have c := integral_pd_zero (hH 0 1) (hHc 0 1) 2
  simp_rw [pt]
  refine ⟨(a.1.add b.1).add c.1, ?_⟩
  exact integral_three a.1 b.1 c.1 a.2 b.2 c.2

/-- `c · cof(D)ᵀ v`, where `D` is given by rows. -/
def om (c : Fin 3 → ℝ) (D : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  v 0 * det3 c (D 1) (D 2) + v 1 * det3 c (D 2) (D 0) + v 2 * det3 c (D 0) (D 1)

/-- rows of the Jacobian matrix -/
noncomputable def jac (F : E → E) (x : E) (i : Fin 3) (k : Fin 3) : ℝ := pd (fun y => F y i) x k

theorem balance {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E} {χ N ν : E → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hN : ContDiffOn ℝ 1 N Ω)
    (hdN : ∀ x ∈ Ω, ∀ k, pd N x k = ν x * ∑ j, F x j * jac F x j k) :
    Integrable (fun x => N x * om (pd χ x) (jac F x) (F x) +
        χ x * (3 * N x + ν x * ∑ j, F x j ^ 2) * det3 (jac F x 0) (jac F x 1) (jac F x 2)) ∧
      ∫ x, (N x * om (pd χ x) (jac F x) (F x) +
        χ x * (3 * N x + ν x * ∑ j, F x j ^ 2) * det3 (jac F x 0) (jac F x 1) (jac F x 2)) = 0 := by
  have hFi (i : Fin 3) : ContDiffOn ℝ 2 (fun x => F x i) Ω := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hF
  let u : Fin 3 → E → ℝ := fun i x => χ x * (N x * F x i)
  have hu (i) : ContDiff ℝ 1 (u i) := by
    apply cd_tsupport
    intro x hx
    have hx' : x ∈ Ω := hs (tsupport_mul_subset_left hx)
    exact hχ.contDiffAt.mul ((hN.contDiffAt (hΩ.mem_nhds hx')).mul
      (((hFi i).contDiffAt (hΩ.mem_nhds hx')).of_le (by norm_num)))
  have huc (i) : HasCompactSupport (u i) := hc.mul_right
  have hus (i) : tsupport (u i) ⊆ Ω := (tsupport_mul_subset_left).trans hs
  have a := null_lagrangian hΩ (hu 0) (huc 0) (hus 0) (hFi 1) (hFi 2)
  have b := null_lagrangian hΩ (hu 1) (huc 1) (hus 1) (hFi 2) (hFi 0)
  have c := null_lagrangian hΩ (hu 2) (huc 2) (hus 2) (hFi 0) (hFi 1)
  have pt (x : E) : N x * om (pd χ x) (jac F x) (F x) +
        χ x * (3 * N x + ν x * ∑ j, F x j ^ 2) * det3 (jac F x 0) (jac F x 1) (jac F x 2) =
      det3 (pd (u 0) x) (pd (fun y => F y 1) x) (pd (fun y => F y 2) x) +
      det3 (pd (u 1) x) (pd (fun y => F y 2) x) (pd (fun y => F y 0) x) +
      det3 (pd (u 2) x) (pd (fun y => F y 0) x) (pd (fun y => F y 1) x) := by
    by_cases hx : x ∈ tsupport χ
    · have hx' := hs hx
      have form (i k) : pd (u i) x k = pd χ x k * (N x * F x i) + χ x *
          ((ν x * ∑ j, F x j * jac F x j k) * F x i + N x * jac F x i k) := by
        rw [← hdN x hx' k]
        have h := (((hχ.differentiable one_ne_zero) x).hasFDerivAt.mul
          (((hN.contDiffAt (hΩ.mem_nhds hx')).differentiableAt one_ne_zero).hasFDerivAt.mul
          (((hFi i).contDiffAt (hΩ.mem_nhds hx')).differentiableAt two_ne_zero).hasFDerivAt)).fderiv
        change fderiv ℝ (u i) x = _ at h
        rw [pd, h]
        simp [pd, jac]
        ring
      have r (i) : pd (fun y => F y i) x = jac F x i := rfl
      simp only [r, det3, om, form, Fin.sum_univ_three]
      ring
    · have z0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have z1 : pd χ x = 0 := by
        funext k
        simp [pd, fderiv_of_notMem_tsupport ℝ hx]
      have z2 (i) : pd (u i) x = 0 := by
        have : x ∉ tsupport (u i) := fun h => hx (tsupport_mul_subset_left h)
        funext k
        simp [pd, fderiv_of_notMem_tsupport ℝ this]
      simp [z0, z1, z2, det3, om]
  simp_rw [pt]
  refine ⟨(a.1.add b.1).add c.1, ?_⟩
  exact integral_three a.1 b.1 c.1 a.2 b.2 c.2

end MaxwellBalance

namespace MaxwellBalance

/-- smooth profile: one up to 1, zero from 2 on -/
noncomputable def thr (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)

theorem thr_contDiff : ContDiff ℝ 1 thr :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const))

theorem thr_one {t : ℝ} (h : t ≤ 1) : thr t = 1 := by
  simp [thr, Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

theorem thr_zero {t : ℝ} (h : 2 ≤ t) : thr t = 0 := by
  simp [thr, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith)]

noncomputable def th (y : E) : ℝ := thr (‖y‖ ^ 2)

theorem th_contDiff : ContDiff ℝ 1 th := thr_contDiff.comp (contDiff_norm_sq ℝ)

theorem pd_th (y : E) (k : Fin 3) : pd th y k = 2 * deriv thr (‖y‖ ^ 2) * y k := by
  have h1 : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • innerSL ℝ y) y := by
    simpa using (hasFDerivAt_id y).norm_sq
  have h2 := ((thr_contDiff.differentiable one_ne_zero) (‖y‖ ^ 2)).hasDerivAt.comp_hasFDerivAt y h1
  have h3 : fderiv ℝ th y = _ := h2.fderiv
  rw [pd, h3]
  simp [e, EuclideanSpace.inner_single_right]
  ring

theorem deriv_thr_zero {t : ℝ} (h : t < 1 ∨ 2 < t) : deriv thr t = 0 := by
  rcases h with h | h
  · have : thr =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with s hs using thr_one (le_of_lt hs)
    rw [this.deriv_eq]; simp
  · have : thr =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with s hs using thr_zero (le_of_lt hs)
    rw [this.deriv_eq]; simp

/-- the shell carrying the derivative of `th` -/
def Sh : Set E := {y | 1 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ 2}

theorem Sh_compact : IsCompact Sh := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const (continuous_norm.pow 2)).inter
      (isClosed_le (continuous_norm.pow 2) continuous_const)
  · apply (isBounded_closedBall (x := (0:E)) (r := 2)).subset
    intro y hy
    rw [mem_closedBall_zero_iff]
    nlinarith [hy.2, norm_nonneg y]

theorem Sh_ne {y : E} (hy : y ∈ Sh) : y ≠ 0 := by
  rintro rfl
  have := hy.1
  norm_num at this

theorem pd_th_off {y : E} (hy : y ∉ Sh) : pd th y = 0 := by
  funext k
  rw [pd_th, deriv_thr_zero]
  · simp
  · by_contra h
    push Not at h
    exact hy ⟨h.1, h.2⟩

noncomputable def v1 : ℝ := (volume : Measure E).real (ball 0 1)

theorem radial_integral :
    ∫ y : E, 2 * deriv thr (‖y‖ ^ 2) / ‖y‖ = -(3 * v1) := by
  have h := integral_fun_norm_addHaar (volume : Measure E) (fun t : ℝ => 2 * deriv thr (t ^ 2) / t)
  rw [h]
  have d : ∀ t : ℝ, HasDerivAt (fun t => thr (t ^ 2)) (deriv thr (t ^ 2) * (2 * t)) t := by
    intro t
    have := ((thr_contDiff.differentiable one_ne_zero) (t ^ 2)).hasDerivAt.comp t (hasDerivAt_pow 2 t)
    simpa [Function.comp_def] using this
  have h2 : HasCompactSupport (fun t : ℝ => thr (t ^ 2)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2))
    intro t ht
    by_contra h
    apply ht
    apply thr_zero
    rw [mem_Icc, not_and_or] at h
    rcases h with h | h <;> push Not at h <;> nlinarith
  have h1 : ContDiff ℝ 1 (fun t : ℝ => thr (t ^ 2)) := thr_contDiff.comp (contDiff_id.pow 2)
  have h3 := h2.integral_Ioi_deriv_eq h1 0
  have h4 : ∫ y in Ioi (0:ℝ), y ^ (Module.finrank ℝ E - 1) • (2 * deriv thr (y ^ 2) / y) =
      ∫ y in Ioi (0:ℝ), deriv (fun t : ℝ => thr (t ^ 2)) y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have : t ≠ 0 := ne_of_gt ht
    simp only [(d t).deriv, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    field_simp
  rw [h4, h3, thr_one (by norm_num)]
  simp [v1]

/-- the Coulomb kernel in coordinates -/
noncomputable def Kv (y : E) (i : Fin 3) : ℝ := (‖y‖ ^ 3)⁻¹ * y i

noncomputable def DK (y : E) (i k : Fin 3) : ℝ :=
  (‖y‖ ^ 3)⁻¹ * (if i = k then 1 else 0) - 3 * (‖y‖ ^ 5)⁻¹ * (y i * y k)

noncomputable def n3 (v : Fin 3 → ℝ) : ℝ := √(∑ j, v j ^ 2) ^ 3

theorem normsq (y : E) : ∑ j, y j ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem om_model (y : E) (hy : y ≠ 0) {lam : ℝ} (hl : lam ≠ 0) :
    om (pd th y) (fun i k => lam * DK y i k) (fun i => lam * Kv y i) / n3 (fun i => lam * Kv y i) =
      lam / |lam| * (2 * deriv thr (‖y‖ ^ 2) / ‖y‖) := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hq := normsq y
  rw [Fin.sum_univ_three] at hq
  have h1 : n3 (fun i => lam * Kv y i) = |lam| ^ 3 / ‖y‖ ^ 6 := by
    have : ∑ j, (lam * Kv y j) ^ 2 = (|lam| / ‖y‖ ^ 2) ^ 2 := by
      simp only [Kv, mul_pow, ← Finset.mul_sum, normsq, div_pow, sq_abs]
      field_simp
    rw [n3, this, Real.sqrt_sq (by positivity), div_pow]
    ring
  have h2 : om (pd th y) (fun i k => lam * DK y i k) (fun i => lam * Kv y i) =
      lam ^ 3 * (2 * deriv thr (‖y‖ ^ 2)) * (‖y‖ ^ 3)⁻¹ ^ 3 * ‖y‖ ^ 2 := by
    simp only [om, det3, pd_th, DK, Kv]
    generalize deriv thr (‖y‖ ^ 2) = q
    rw [← hq]
    simp
    ring
  rw [h1, h2]
  have h3 : lam ^ 3 / |lam| ^ 3 = lam / |lam| := by
    have : lam ^ 3 = lam * |lam| ^ 2 := by rw [sq_abs]; ring
    rw [this]
    have := abs_ne_zero.mpr hl
    field_simp
  rw [← h3]
  have := abs_ne_zero.mpr hl
  field_simp

theorem det3_tendsto {ι : Type*} {l : Filter ι} {A B C : ι → Fin 3 → ℝ} {a b c : Fin 3 → ℝ}
    (hA : ∀ k, Tendsto (fun z => A z k) l (𝓝 (a k))) (hB : ∀ k, Tendsto (fun z => B z k) l (𝓝 (b k)))
    (hC : ∀ k, Tendsto (fun z => C z k) l (𝓝 (c k))) :
    Tendsto (fun z => det3 (A z) (B z) (C z)) l (𝓝 (det3 a b c)) := by
  have h (i j k : Fin 3) := (hA i).mul (((hB j).mul (hC k)).sub ((hB k).mul (hC j)))
  exact ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)

theorem unif {S : Set E} (hS : IsCompact S) {l : Filter ℝ} {p : ℝ → E → Prop}
    (h : ∀ y ∈ S, ∀ᶠ z in l ×ˢ 𝓝 y, p z.1 z.2) : ∀ᶠ t in l, ∀ y ∈ S, p t y := by
  have := hS.mem_prod_nhdsSet_of_forall (s := {z : ℝ × E | p z.1 z.2}) h
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp this
  filter_upwards [hA] with t ht y hy
  exact hAB (mk_mem_prod ht (subset_of_mem_nhdsSet hB hy))

theorem limit_shell {P : ℝ → E → Fin 3 → ℝ} {D : ℝ → E → Fin 3 → Fin 3 → ℝ} {lam : ℝ}
    (hl : lam ≠ 0)
    (hP : ∀ y ≠ 0, ∀ i, Tendsto (fun z : ℝ × E => P z.1 z.2 i) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (lam * Kv y i)))
    (hD : ∀ y ≠ 0, ∀ i k, Tendsto (fun z : ℝ × E => D z.1 z.2 i k) (𝓝[>] 0 ×ˢ 𝓝 y)
      (𝓝 (lam * DK y i k)))
    (mP : ∀ t i, Measurable fun y => P t y i) (mD : ∀ t i k, Measurable fun y => D t y i k) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Integrable fun y => om (pd th y) (D t y) (P t y) / n3 (P t y)) ∧
    Tendsto (fun t => ∫ y, om (pd th y) (D t y) (P t y) / n3 (P t y)) (𝓝[>] 0)
      (𝓝 (-(lam / |lam| * (3 * v1)))) := by
  let I : ℝ → E → ℝ := fun t y => om (pd th y) (D t y) (P t y) / n3 (P t y)
  let J : E → ℝ := fun y => lam / |lam| * (2 * deriv thr (‖y‖ ^ 2) / ‖y‖)
  have cth (k) : Continuous fun y => pd th y k := by
    simp_rw [pd_th]
    have : Continuous (deriv thr) := thr_contDiff.continuous_deriv le_rfl
    fun_prop
  have meas (t) : Measurable (I t) := by
    have mc (k) : Measurable fun y => pd th y k := (cth k).measurable
    simp only [I, om, det3, n3]
    fun_prop
  have lim : ∀ y ≠ 0, Tendsto (fun z : ℝ × E => I z.1 z.2) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (J y)) := by
    intro y hy
    have hc (k) : Tendsto (fun z : ℝ × E => pd th z.2 k) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (pd th y k)) :=
      ((cth k).tendsto y).comp tendsto_snd
    have hn : n3 (fun i => lam * Kv y i) ≠ 0 := by
      have hq := normsq y
      have h3 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have : ∑ j, (lam * Kv y j) ^ 2 = lam ^ 2 * (((‖y‖ ^ 3)⁻¹) ^ 2 * ‖y‖ ^ 2) := by
        simp only [Kv, mul_pow, ← Finset.mul_sum, normsq]
      rw [n3, this]
      positivity
    have e : J y = _ := (om_model y hy hl).symm
    rw [e]
    refine Tendsto.div ?_ ?_ hn
    · simp only [om]
      have a := hP y hy
      have b := hD y hy
      exact (((a 0).mul (det3_tendsto hc (b 1) (b 2))).add
        ((a 1).mul (det3_tendsto hc (b 2) (b 0)))).add ((a 2).mul (det3_tendsto hc (b 0) (b 1)))
    · simp only [n3]
      exact ((Real.continuous_sqrt.tendsto _).comp
        (tendsto_finsetSum _ fun j _ => (hP y hy j).pow 2)).pow 3
  have cJ : ContinuousOn J Sh := by
    have : Continuous (deriv thr) := thr_contDiff.continuous_deriv le_rfl
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro y hy
    exact norm_ne_zero_iff.mpr (Sh_ne hy)
  obtain ⟨C, hC⟩ := Sh_compact.exists_bound_of_continuousOn cJ
  have bd : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Sh, ‖I t y‖ ≤ C + 1 := by
    apply unif Sh_compact
    intro y hy
    have := (lim y (Sh_ne hy)).norm.eventually (gt_mem_nhds (show ‖J y‖ < C + 1 by linarith [hC y hy]))
    exact this.mono fun z hz => hz.le
  let b : E → ℝ := Sh.indicator fun _ => C + 1
  have ib : Integrable b := by
    refine (integrable_indicator_iff Sh_compact.isClosed.measurableSet).mpr ?_
    exact integrableOn_const (hs := Sh_compact.measure_lt_top.ne)
  have bd' : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, ‖I t y‖ ≤ b y := by
    filter_upwards [bd] with t ht y
    by_cases hy : y ∈ Sh
    · simpa [b, hy] using ht y hy
    · simp [b, hy, I, pd_th_off hy, om, det3]
  constructor
  · filter_upwards [bd'] with t ht
    exact ib.mono' (meas t).aestronglyMeasurable (Eventually.of_forall ht)
  · have : -(lam / |lam| * (3 * v1)) = ∫ y, J y := by
      simp only [J]
      rw [integral_const_mul, radial_integral]
      ring
    rw [this]
    apply tendsto_integral_filter_of_dominated_convergence b
    · exact Eventually.of_forall fun t => (meas t).aestronglyMeasurable
    · exact bd'.mono fun t ht => Eventually.of_forall ht
    · exact ib
    · have : ∀ᵐ y : E, y ≠ 0 := by simp [ae_iff]
      filter_upwards [this] with y hy
      exact (lim y hy).comp (tendsto_id.prodMk (tendsto_const_nhds))

end MaxwellBalance

namespace MaxwellBalance

variable {n : ℕ}

noncomputable def Fv (p : Fin n → ℝ) (a : Fin n → E) (x : E) (i : Fin 3) : ℝ :=
  ∑ j, p j * Kv (x - a j) i

noncomputable def Dv (p : Fin n → ℝ) (a : Fin n → E) (x : E) (i k : Fin 3) : ℝ :=
  ∑ j, p j * DK (x - a j) i k

theorem Kv_meas (i) : Measurable fun y => Kv y i := by unfold Kv; fun_prop
theorem DK_meas (i k) : Measurable fun y => DK y i k := by unfold DK; fun_prop

theorem Fv_meas (p : Fin n → ℝ) (a : Fin n → E) (i) : Measurable fun y => Fv p a y i := by
  unfold Fv
  exact Finset.measurable_sum _ fun j _ =>
    ((Kv_meas i).comp (measurable_id.sub_const (a j))).const_mul (p j)

theorem Dv_meas (p : Fin n → ℝ) (a : Fin n → E) (i k) : Measurable fun y => Dv p a y i k := by
  unfold Dv
  exact Finset.measurable_sum _ fun j _ =>
    ((DK_meas i k).comp (measurable_id.sub_const (a j))).const_mul (p j)

theorem Kv_cont {y : E} (hy : y ≠ 0) (i) : ContinuousAt (fun y => Kv y i) y := by
  have := norm_ne_zero_iff.mpr hy
  unfold Kv
  exact ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by positivity)) (by fun_prop)

theorem DK_cont {y : E} (hy : y ≠ 0) (i k) : ContinuousAt (fun y => DK y i k) y := by
  have := norm_ne_zero_iff.mpr hy
  unfold DK
  exact ((ContinuousAt.inv₀ (by fun_prop) (by positivity)).mul continuousAt_const).sub
    ((continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by positivity))).mul (by fun_prop))

theorem Kv_smul {t : ℝ} (ht : 0 < t) (y : E) (i) : t ^ 2 * Kv (t • y) i = Kv y i := by
  simp only [Kv, norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul, mul_pow, mul_inv]
  field_simp

theorem DK_smul {t : ℝ} (ht : 0 < t) (y : E) (i k) : t ^ 3 * DK (t • y) i k = DK y i k := by
  simp only [DK, norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul, mul_pow, mul_inv]
  field_simp

/-- generic limit near one charge -/
theorem near_limit {G : E → ℝ} (hG : ∀ y ≠ 0, ContinuousAt G y) {m : ℕ} (hm : m ≠ 0)
    (hs : ∀ t : ℝ, 0 < t → ∀ y, t ^ m * G (t • y) = G y)
    (p : Fin n → ℝ) {a : Fin n → E} (ha : Function.Injective a) (j : Fin n) {y : E} (hy : y ≠ 0) :
    Tendsto (fun z : ℝ × E => z.1 ^ m * ∑ i, p i * G (a j + z.1 • z.2 - a i)) (𝓝[>] 0 ×ˢ 𝓝 y)
      (𝓝 (p j * G y)) := by
  have hle : 𝓝[>] (0:ℝ) ×ˢ 𝓝 y ≤ 𝓝 ((0:ℝ), y) := by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have hpos : ∀ᶠ z : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 y, 0 < z.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  have e : p j * G y = ∑ i, if i = j then p j * G y else 0 := by simp
  rw [e]
  simp_rw [Finset.mul_sum]
  apply tendsto_finsetSum
  intro i _
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    have h1 : Tendsto (fun z : ℝ × E => p i * G z.2) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (p i * G y)) :=
      ((hG y hy).tendsto.comp tendsto_snd).const_mul _
    refine h1.congr' ?_
    filter_upwards [hpos] with z hz
    rw [← hs z.1 hz z.2, add_sub_cancel_left]
    ring
  · simp only [hij, if_false]
    have hne : a j + (0:ℝ) • y - a i ≠ 0 := by
      simpa [sub_eq_zero] using fun h => hij (ha h).symm
    have h1 : ContinuousAt (fun z : ℝ × E => z.1 ^ m * (p i * G (a j + z.1 • z.2 - a i))) ((0:ℝ), y) := by
      refine ContinuousAt.mul (by fun_prop) (continuousAt_const.mul ?_)
      exact ContinuousAt.comp (f := fun z : ℝ × E => a j + z.1 • z.2 - a i) (g := G) (hG _ hne)
        (by fun_prop)
    have h2 := h1.tendsto.mono_left hle
    simpa [hm] using h2

theorem far_limit {G : E → ℝ} (hG : ∀ y ≠ 0, ContinuousAt G y) {m : ℕ}
    (hs : ∀ t : ℝ, 0 < t → ∀ y, t ^ m * G (t • y) = G y)
    (p : Fin n → ℝ) (a : Fin n → E) {y : E} (hy : y ≠ 0) :
    Tendsto (fun z : ℝ × E => (z.1⁻¹) ^ m * ∑ i, p i * G (0 + z.1⁻¹ • z.2 - a i)) (𝓝[>] 0 ×ˢ 𝓝 y)
      (𝓝 ((∑ i, p i) * G y)) := by
  have hle : 𝓝[>] (0:ℝ) ×ˢ 𝓝 y ≤ 𝓝 ((0:ℝ), y) := by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have hpos : ∀ᶠ z : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 y, 0 < z.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply tendsto_finsetSum
  intro i _
  have h1 : ContinuousAt (fun z : ℝ × E => p i * G (z.2 - z.1 • a i)) ((0:ℝ), y) := by
    refine continuousAt_const.mul ?_
    exact ContinuousAt.comp (f := fun z : ℝ × E => z.2 - z.1 • a i) (g := G) (hG _ (by simpa using hy))
      (by fun_prop)
  have h2 := h1.tendsto.mono_left hle
  simp only [zero_smul, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hpos] with z hz
  rw [← hs z.1⁻¹ (inv_pos.mpr hz) (z.2 - z.1 • a i), smul_sub, smul_smul, inv_mul_cancel₀ hz.ne',
    one_smul, zero_add]
  ring

noncomputable def Th (c : E) (s : ℝ) (x : E) : ℝ := th (s⁻¹ • (x - c))

theorem Th_contDiff (c : E) (s : ℝ) : ContDiff ℝ 1 (Th c s) := by
  have h : ContDiff ℝ 1 fun x : E => s⁻¹ • (x - c) := by fun_prop
  exact th_contDiff.comp h

theorem pd_Th (c : E) (s : ℝ) (x : E) (k) : pd (Th c s) x k = s⁻¹ * pd th (s⁻¹ • (x - c)) k := by
  have h1 : HasFDerivAt (fun x : E => s⁻¹ • (x - c)) (s⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul s⁻¹
  have h2 := (((th_contDiff.differentiable one_ne_zero) (s⁻¹ • (x - c))).hasFDerivAt.comp x h1).fderiv
  change fderiv ℝ (Th c s) x = _ at h2
  rw [pd, h2]
  simp [pd]

/-- the integrand of one shell term -/
noncomputable def T (F : E → Fin 3 → ℝ) (D : E → Fin 3 → Fin 3 → ℝ) (c : E) (s : ℝ) (x : E) : ℝ :=
  om (pd (Th c s) x) (D x) (F x) / n3 (F x)

theorem n3_smul {t : ℝ} (ht : 0 < t) (v : Fin 3 → ℝ) : n3 (fun i => t * v i) = t ^ 3 * n3 v := by
  have : ∑ j, (t * v j) ^ 2 = t ^ 2 * ∑ j, v j ^ 2 := by simp only [mul_pow, Finset.mul_sum]
  rw [n3, n3, this, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, mul_pow]

theorem scal (F : E → Fin 3 → ℝ) (D : E → Fin 3 → Fin 3 → ℝ) (c : E) {s : ℝ} (hs : 0 < s)
    (hI : Integrable fun y => om (pd th y) (fun i k => s ^ 3 * D (c + s • y) i k)
      (fun i => s ^ 2 * F (c + s • y) i) / n3 (fun i => s ^ 2 * F (c + s • y) i)) :
    Integrable (T F D c s) ∧ ∫ x, T F D c s x =
      ∫ y, om (pd th y) (fun i k => s ^ 3 * D (c + s • y) i k)
      (fun i => s ^ 2 * F (c + s • y) i) / n3 (fun i => s ^ 2 * F (c + s • y) i) := by
  have key (y : E) : om (pd th y) (fun i k => s ^ 3 * D (c + s • y) i k)
      (fun i => s ^ 2 * F (c + s • y) i) / n3 (fun i => s ^ 2 * F (c + s • y) i) =
      s ^ 3 * T F D c s (c + s • y) := by
    have h1 (k) : pd (Th c s) (c + s • y) k = s⁻¹ * pd th y k := by
      rw [pd_Th, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [T, n3_smul (by positivity)]
    have h2 : om (pd th y) (fun i k => s ^ 3 * D (c + s • y) i k)
        (fun i => s ^ 2 * F (c + s • y) i) =
        s ^ 9 * om (pd (Th c s) (c + s • y)) (D (c + s • y)) (F (c + s • y)) := by
      simp only [om, det3, h1]
      field_simp
    rw [h2]
    by_cases hz : n3 (F (c + s • y)) = 0
    · simp [hz]
    · field_simp
  simp_rw [key] at hI ⊢
  have h3 : s ^ 3 ≠ 0 := by positivity
  have hI' : Integrable fun y => T F D c s (c + s • y) := by
    have := hI.const_mul (s ^ 3)⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ h3] using this
  have hI2 : Integrable fun y => T F D c s (c + y) :=
    (integrable_comp_smul_iff volume (fun y => T F D c s (c + y)) hs.ne').mp hI'
  have hI3 : Integrable (T F D c s) := by
    have := hI2.comp_add_left (-c)
    simpa using this
  refine ⟨hI3, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y => T F D c s (c + y)) s,
    integral_add_left_eq_self (T F D c s) c]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_pos (by positivity), ← mul_assoc, mul_inv_cancel₀ h3, one_mul]

theorem near_term (p : Fin n → ℝ) {a : Fin n → E} (ha : Function.Injective a) (j : Fin n)
    (hp : p j ≠ 0) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (T (Fv p a) (Dv p a) (a j) t)) ∧
    Tendsto (fun t => ∫ y, T (Fv p a) (Dv p a) (a j) t y) (𝓝[>] 0)
      (𝓝 (-(p j / |p j| * (3 * v1)))) := by
  have tr (t : ℝ) : Measurable fun y : E => a j + t • y := by fun_prop
  have h := limit_shell (P := fun t y i => t ^ 2 * Fv p a (a j + t • y) i)
    (D := fun t y i k => t ^ 3 * Dv p a (a j + t • y) i k) hp
    (fun y hy i => near_limit (G := fun y => Kv y i) (fun y hy => Kv_cont hy i) two_ne_zero
      (fun t ht y => Kv_smul ht y i) p ha j hy)
    (fun y hy i k => near_limit (G := fun y => DK y i k) (fun y hy => DK_cont hy i k) three_ne_zero
      (fun t ht y => DK_smul ht y i k) p ha j hy)
    (fun t i => ((Fv_meas p a i).comp (tr t)).const_mul _)
    (fun t i k => ((Dv_meas p a i k).comp (tr t)).const_mul _)
  have key : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (T (Fv p a) (Dv p a) (a j) t) ∧
      ∫ x, T (Fv p a) (Dv p a) (a j) t x = ∫ y, om (pd th y) (fun i k => t ^ 3 * Dv p a ((a j) + t • y) i k)
        (fun i => t ^ 2 * Fv p a ((a j) + t • y) i) / n3 (fun i => t ^ 2 * Fv p a ((a j) + t • y) i) := by
    filter_upwards [h.1, self_mem_nhdsWithin] with t ht hp
    exact scal (Fv p a) (Dv p a) (a j) hp ht
  exact ⟨key.mono fun t ht => ht.1, h.2.congr' (key.mono fun t ht => ht.2.symm)⟩

theorem far_term (p : Fin n → ℝ) (a : Fin n → E) (hp : ∑ j, p j ≠ 0) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (T (Fv p a) (Dv p a) 0 t⁻¹)) ∧
    Tendsto (fun t => ∫ y, T (Fv p a) (Dv p a) 0 t⁻¹ y) (𝓝[>] 0)
      (𝓝 (-((∑ j, p j) / |∑ j, p j| * (3 * v1)))) := by
  have tr (t : ℝ) : Measurable fun y : E => 0 + t⁻¹ • y := by fun_prop
  have h := limit_shell (P := fun t y i => (t⁻¹) ^ 2 * Fv p a (0 + t⁻¹ • y) i)
    (D := fun t y i k => (t⁻¹) ^ 3 * Dv p a (0 + t⁻¹ • y) i k) hp
    (fun y hy i => far_limit (G := fun y => Kv y i) (fun y hy => Kv_cont hy i)
      (fun t ht y => Kv_smul ht y i) p a hy)
    (fun y hy i k => far_limit (G := fun y => DK y i k) (fun y hy => DK_cont hy i k)
      (fun t ht y => DK_smul ht y i k) p a hy)
    (fun t i => ((Fv_meas p a i).comp (tr t)).const_mul _)
    (fun t i k => ((Dv_meas p a i k).comp (tr t)).const_mul _)
  have key : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (T (Fv p a) (Dv p a) 0 t⁻¹) ∧
      ∫ x, T (Fv p a) (Dv p a) 0 t⁻¹ x = ∫ y, om (pd th y) (fun i k => t⁻¹ ^ 3 * Dv p a (0 + t⁻¹ • y) i k)
        (fun i => t⁻¹ ^ 2 * Fv p a (0 + t⁻¹ • y) i) / n3 (fun i => t⁻¹ ^ 2 * Fv p a (0 + t⁻¹ • y) i) := by
    filter_upwards [h.1, self_mem_nhdsWithin] with t ht hp
    exact scal (Fv p a) (Dv p a) 0 (inv_pos.mpr hp) ht
  exact ⟨key.mono fun t ht => ht.1, h.2.congr' (key.mono fun t ht => ht.2.symm)⟩

/-- the limits bound the field below on the unit sphere -/
theorem sphere_low {P : ℝ → E → Fin 3 → ℝ} {lam : ℝ} (hl : lam ≠ 0)
    (hP : ∀ y ≠ 0, ∀ i, Tendsto (fun z : ℝ × E => P z.1 z.2 i) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (lam * Kv y i))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ sphere (0:E) 1, lam ^ 2 / 2 < ∑ i, P t y i ^ 2 := by
  apply unif (isCompact_sphere _ _)
  intro y hy
  have h1 : ‖y‖ = 1 := by simpa using hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at h1
  have h2 := tendsto_finsetSum Finset.univ fun i _ => (hP y hy0 i).pow 2
  have h3 : ∑ i, (lam * Kv y i) ^ 2 = lam ^ 2 := by
    simp only [Kv, mul_pow, ← Finset.mul_sum, normsq, h1]
    norm_num
  rw [h3] at h2
  exact h2.eventually (lt_mem_nhds (by have := sq_pos_of_ne_zero hl; linarith))

theorem near_low (p : Fin n → ℝ) {a : Fin n → E} (ha : Function.Injective a) (j : Fin n)
    (hp : p j ≠ 0) : ∃ δ > 0, ∀ x, 0 < ‖x - a j‖ → ‖x - a j‖ < δ → 1 ≤ ∑ i, Fv p a x i ^ 2 := by
  have h := sphere_low (P := fun t y i => t ^ 2 * Fv p a (a j + t • y) i) hp
    (fun y hy i => near_limit (G := fun y => Kv y i) (fun y hy => Kv_cont hy i) two_ne_zero
      (fun t ht y => Kv_smul ht y i) p ha j hy)
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ^ 4 < p j ^ 2 / 2 := by
    have : Tendsto (fun t : ℝ => t ^ 4) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_pow 4 (M := ℝ)).tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds (by have := sq_pos_of_ne_zero hp; positivity))
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and h2)
  refine ⟨δ, hδ, fun x h0 h1 => ?_⟩
  obtain ⟨h3, h4⟩ := hs ⟨h0, h1⟩
  have h5 := h3 (‖x - a j‖⁻¹ • (x - a j)) (by simp [norm_smul, h0.ne'])
  simp only [smul_smul, mul_inv_cancel₀ h0.ne', one_smul, add_sub_cancel, mul_pow,
    ← Finset.mul_sum] at h5
  have h6 : 0 < ‖x - a j‖ ^ 4 := by positivity
  by_contra hc
  push Not at hc
  have : (‖x - a j‖ ^ 2) ^ 2 * ∑ i, Fv p a x i ^ 2 ≤ ‖x - a j‖ ^ 4 * 1 := by
    rw [← pow_mul]; exact mul_le_mul_of_nonneg_left hc.le (by positivity)
  linarith

theorem far_low (p : Fin n → ℝ) (a : Fin n → E) (hp : ∑ j, p j ≠ 0) :
    ∃ R0 > 0, ∀ x, R0 < ‖x‖ → 0 < ∑ i, Fv p a x i ^ 2 := by
  have h := sphere_low (P := fun t y i => (t⁻¹) ^ 2 * Fv p a (0 + t⁻¹ • y) i) hp
    (fun y hy i => far_limit (G := fun y => Kv y i) (fun y hy => Kv_cont hy i)
      (fun t ht y => Kv_smul ht y i) p a hy)
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hδ' : (0:ℝ) < δ := hδ
  refine ⟨δ⁻¹, inv_pos.mpr hδ, fun x h1 => ?_⟩
  have h0 : 0 < ‖x‖ := (inv_pos.mpr hδ).trans h1
  have h3 := hs ⟨inv_pos.mpr h0, (inv_lt_comm₀ hδ' h0).mp h1⟩
  have h5 := h3 (‖x‖⁻¹ • x) (by simp [norm_smul, h0.ne'])
  simp only [inv_inv, smul_smul, mul_inv_cancel₀ h0.ne', one_smul, zero_add, mul_pow,
    ← Finset.mul_sum] at h5
  have h6 : 0 < (‖x‖ ^ 2) ^ 2 * ∑ i, Fv p a x i ^ 2 := lt_of_le_of_lt (by positivity) h5
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h6

end MaxwellBalance

namespace MaxwellBalance
section Calculus
open InnerProductSpace

variable {n : ℕ}

noncomputable def kernel (y : E) : E := (‖y‖ ^ 3)⁻¹ • y

noncomputable def force (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, q j • kernel (x - a j)

-- The norm, Coulomb-kernel and gradient calculations are adapted from the
-- merged proof of the sibling step R3.H2.R2.H1 (and through it PR #193414).
theorem normDerivative {y : E} (hy : y ≠ 0) :
    HasFDerivAt (fun z : E => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hr := norm_ne_zero_iff.mpr hy
  have hs : HasFDerivAt (fun z : E => ‖z‖^2) (2 • innerSL ℝ y) y := by
    simpa using (hasFDerivAt_id y).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hr) using 1
  · funext z
    simp [Real.sqrt_sq (norm_nonneg z)]
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

theorem kernelDerivative {y : E} (hy : y ≠ 0) :
    HasFDerivAt kernel
      ((‖y‖^3)⁻¹ • ContinuousLinearMap.id ℝ E +
        (-(3 / ‖y‖^5)) • (innerSL ℝ y).smulRight y) y := by
  have hr := norm_ne_zero_iff.mpr hy
  have hpow : HasFDerivAt (fun z : E => ‖z‖^3) ((3 * ‖y‖) • innerSL ℝ y) y := by
    convert! (normDerivative hy).pow 3 using 1
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, smul_smul]
    congr 1
    norm_num
    field_simp
  have hi := (hasDerivAt_inv (pow_ne_zero 3 hr)).comp_hasFDerivAt y hpow
  have h := hi.smul (hasFDerivAt_id y)
  change HasFDerivAt kernel
    ((‖y‖^3)⁻¹ • ContinuousLinearMap.id ℝ E +
      ((-((‖y‖^3)^2)⁻¹) • ((3 * ‖y‖) • innerSL ℝ y)).smulRight y) y at h
  have hc : -((‖y‖^3)^2)⁻¹ * (3 * ‖y‖) = -(3 / ‖y‖^5) := by
    field_simp
  rw [smul_smul, hc] at h
  convert h using 1
  ext v
  simp [smul_smul]

theorem gradient_neg_force (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} (hx : x ∉ range a) : ∇ (fun x => ∑ j, q j / dist x (a j)) x = -force q a x := by
  have hterm (j : Fin n) : HasFDerivAt (fun z => q j / dist z (a j))
      ((-q j / dist x (a j)^3) • innerSL ℝ (x - a j)) x := by
    have hn : x - a j ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨j, h.symm⟩)
    have hdist : HasFDerivAt (fun z => dist z (a j))
        ((dist x (a j))⁻¹ • innerSL ℝ (x - a j)) x := by
      simpa only [dist_eq_norm, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (normDerivative hn).comp x ((hasFDerivAt_id x).sub_const (a j))
    have hr : dist x (a j) ≠ 0 := by simpa [dist_eq_norm] using norm_ne_zero_iff.mpr hn
    convert! ((hasDerivAt_inv hr).comp_hasFDerivAt x hdist).const_mul (q j) using 1
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  have hD : fderiv ℝ (fun x => ∑ j, q j / dist x (a j)) x =
      ∑ j, (-q j / dist x (a j)^3) • innerSL ℝ (x - a j) :=
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)).fderiv
  apply (toDual ℝ E).injective
  rw [toDual_gradient]
  change fderiv ℝ (fun x => ∑ j, q j / dist x (a j)) x = innerSL ℝ (-force q a x)
  rw [hD, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [kernel, map_smul, dist_eq_norm, neg_smul, div_eq_mul_inv, smul_smul]

theorem force_apply (p : Fin n → ℝ) (a : Fin n → E) (x : E) (i) : force p a x i = Fv p a x i := by
  have h := map_sum (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i)
    (fun j => p j • kernel (x - a j)) Finset.univ
  change force p a x i = _ at h
  rw [h]
  simp [Fv, Kv, kernel]

theorem force_neg (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => -q j) a x = -force q a x := by
  simp [force, neg_smul, Finset.sum_neg_distrib]

theorem force_normsq (p : Fin n → ℝ) (a : Fin n → E) (x : E) :
    ∑ i, Fv p a x i ^ 2 = ‖force p a x‖ ^ 2 := by
  rw [← normsq]; simp_rw [force_apply]

theorem force_n3 (p : Fin n → ℝ) (a : Fin n → E) (x : E) :
    n3 (Fv p a x) = ‖force p a x‖ ^ 3 := by
  rw [n3, force_normsq, Real.sqrt_sq (norm_nonneg _)]

theorem force_contDiffOn (p : Fin n → ℝ) (a : Fin n → E) :
    ContDiffOn ℝ 2 (force p a) (range a)ᶜ := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.sum
  intro j _
  have hn : x - a j ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨j, h.symm⟩)
  have h1 : ContDiffAt ℝ 2 (fun x : E => x - a j) x := contDiffAt_id.sub contDiffAt_const
  have h2 : ContDiffAt ℝ 2 (fun x : E => (‖x - a j‖ ^ 3)⁻¹) x :=
    ((h1.norm ℝ hn).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hn))
  have h3 : ContDiffAt ℝ 2 (fun x : E => (‖x - a j‖ ^ 3)⁻¹ • (x - a j)) x := h2.smul h1
  exact h3.const_smul (p j)

theorem force_hasFDerivAt (p : Fin n → ℝ) (a : Fin n → E) {x : E} (hx : x ∉ range a) :
    DifferentiableAt ℝ (force p a) x :=
  ((force_contDiffOn p a).contDiffAt ((finite_range a).isClosed.isOpen_compl.mem_nhds hx)).differentiableAt
    two_ne_zero

theorem jac_eq_fderiv {F : E → E} {x : E} (h : DifferentiableAt ℝ F x) (i k) :
    jac F x i k = fderiv ℝ F x (e k) i := by
  have := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => F y i) x = _ at this
  rw [jac, pd, this]
  simp

theorem jac_force (p : Fin n → ℝ) (a : Fin n → E) {x : E} (hx : x ∉ range a) :
    jac (force p a) x = Dv p a x := by
  funext i k
  have hterm (j : Fin n) := (((kernelDerivative (y := x - a j)
    (sub_ne_zero.mpr (fun h => hx ⟨j, h.symm⟩))).comp x
      ((hasFDerivAt_id x).sub_const (a j))).const_smul (p j))
  have hD := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)).fderiv
  change fderiv ℝ (force p a) x = _ at hD
  rw [jac_eq_fderiv (force_hasFDerivAt p a hx), hD]
  have h := map_sum (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i)
    (fun j => (p j • (((‖x - a j‖^3)⁻¹ • ContinuousLinearMap.id ℝ E +
        (-(3 / ‖x - a j‖^5)) • (innerSL ℝ (x - a j)).smulRight (x - a j)).comp
          (ContinuousLinearMap.id ℝ E))) (e k)) Finset.univ
  simp only [_root_.sum_apply]
  refine h.trans ?_
  unfold Dv
  apply Finset.sum_congr rfl
  intro j _
  by_cases hik : i = k
  · subst hik
    simp [DK, e, EuclideanSpace.inner_single_right]
    ring
  · simp [DK, e, EuclideanSpace.inner_single_right, hik]
    left
    ring

theorem det_eq (F : E → E) {x : E} (h : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).det = det3 (jac F x 0) (jac F x 1) (jac F x 2) := by
  have h1 : (fderiv ℝ F x).det = LinearMap.det (fderiv ℝ F x : E →ₗ[ℝ] E) := rfl
  rw [h1, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have h2 (i k) : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ F x : E →ₗ[ℝ] E) i k = jac F x i k := by
    rw [jac_eq_fderiv h, LinearMap.toMatrix_apply]
    simp [e]
  simp only [h2, det3]
  ring

/-! ### the radial profile -/

noncomputable def gp (a b v : ℝ) : ℝ := max 0 (min 1 ((b - v) / (b - a)))

theorem gp_cont (a b : ℝ) : Continuous (gp a b) := by unfold gp; fun_prop
theorem gp_nonneg (a b v : ℝ) : 0 ≤ gp a b v := le_max_left _ _
theorem gp_le (a b v : ℝ) : gp a b v ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem gp_one {a b v : ℝ} (h : a < b) (hv : v ≤ a) : gp a b v = 1 := by
  have : 1 ≤ (b - v) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  simp [gp, min_eq_left this]
theorem gp_zero {a b v : ℝ} (h : a < b) (hv : b ≤ v) : gp a b v = 0 := by
  have : (b - v) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [gp, min_eq_right (this.trans zero_le_one), this]

noncomputable def Mp (a b v : ℝ) : ℝ := ∫ t in (0:ℝ)..v, gp a b t

theorem Mp_deriv (a b v : ℝ) : HasDerivAt (Mp a b) (gp a b v) v :=
  intervalIntegral.integral_hasDerivAt_right ((gp_cont a b).intervalIntegrable _ _)
    ((gp_cont a b).stronglyMeasurableAtFilter _ _) (gp_cont a b).continuousAt

theorem Mp_contDiff (a b : ℝ) : ContDiff ℝ 1 (Mp a b) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun v => (Mp_deriv a b v).differentiableAt, ?_⟩
  have : deriv (Mp a b) = gp a b := funext fun v => (Mp_deriv a b v).deriv
  rw [this]; exact gp_cont a b

theorem Mp_low {a b v : ℝ} (h : a < b) (h0 : 0 ≤ v) (hv : v ≤ a) : Mp a b v = v := by
  have : Mp a b v = ∫ t in (0:ℝ)..v, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h0] at ht
    exact gp_one h (ht.2.trans hv)
  simp [this]

theorem Mp_high {a b v : ℝ} (h : a < b) (hv : b ≤ v) : Mp a b v = Mp a b b := by
  have h1 : (∫ t in (0:ℝ)..b, gp a b t) + ∫ t in b..v, gp a b t = ∫ t in (0:ℝ)..v, gp a b t :=
    intervalIntegral.integral_add_adjacent_intervals ((gp_cont a b).intervalIntegrable _ _)
      ((gp_cont a b).intervalIntegrable _ _)
  have h2 : ∫ t in b..v, gp a b t = ∫ t in b..v, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv] at ht
    exact gp_zero h ht.1
  simp only [h2, intervalIntegral.integral_zero, add_zero] at h1
  exact h1.symm

theorem Mp_bounds {a b : ℝ} (hb : 0 ≤ b) : 0 ≤ Mp a b b ∧ Mp a b b ≤ b := by
  constructor
  · exact intervalIntegral.integral_nonneg hb fun t _ => gp_nonneg a b t
  · have := intervalIntegral.integral_mono_on (μ := volume) hb ((gp_cont a b).intervalIntegrable 0 b)
      ((continuous_const (y := (1:ℝ))).intervalIntegrable 0 b) fun t _ => gp_le a b t
    simpa [Mp] using this

theorem kap_deriv {M : ℝ → ℝ} {g s : ℝ} (hs : 0 < s) (hM : HasDerivAt M g (√s ^ 3)) :
    ∃ d, HasDerivAt (fun s => M (√s ^ 3) / (3 * √s ^ 3)) d s ∧
      3 * (M (√s ^ 3) / (3 * √s ^ 3)) + 2 * d * s = g := by
  have hr : 0 < √s := Real.sqrt_pos.mpr hs
  have h1 : HasDerivAt (fun s : ℝ => √s ^ 3) (3 * √s ^ 2 * (1 / (2 * √s))) s := by
    have h := (Real.hasDerivAt_sqrt hs.ne').pow 3
    exact h.congr_deriv (by norm_num)
  have h2 := (hM.comp s h1).div (h1.const_mul 3) (by positivity)
  refine ⟨_, h2, ?_⟩
  have h3 : s = √s ^ 2 := (Real.sq_sqrt hs.le).symm
  try simp only [Function.comp_apply]
  generalize hR : √s = R at *
  subst h3
  field_simp
  norm_num

noncomputable def kap (a b s : ℝ) : ℝ :=
  if √s ^ 3 < a then 1 / 3 else Mp a b (√s ^ 3) / (3 * √s ^ 3)

theorem kap_high {a b s : ℝ} (h : a < b) (hs : b ≤ √s ^ 3) :
    kap a b s = Mp a b b / (3 * √s ^ 3) := by
  rw [kap, if_neg (by linarith), Mp_high h hs]

theorem kap_spec {a b : ℝ} (ha : 0 < a) (h : a < b) {s : ℝ} (hs0 : 0 ≤ s) : ContDiffAt ℝ 1 (kap a b) s ∧
    3 * kap a b s + 2 * deriv (kap a b) s * s = gp a b (√s ^ 3) := by
  have hc : Continuous fun s : ℝ => √s ^ 3 := by fun_prop
  by_cases hw : √s ^ 3 < a
  · have he : kap a b =ᶠ[𝓝 s] fun _ => 1 / 3 := by
      filter_upwards [(isOpen_Iio.preimage hc).mem_nhds hw] with t ht
      exact if_pos ht
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq, he.eq_of_nhds, gp_one h hw.le]
    simp
  · have hw' : 0 < √s ^ 3 := lt_of_lt_of_le ha (not_lt.mp hw)
    have hs : 0 < s := by
      rcases hs0.eq_or_lt with h | h
      · simp [← h] at hw'
      · exact h
    have he : kap a b =ᶠ[𝓝 s] fun s => Mp a b (√s ^ 3) / (3 * √s ^ 3) := by
      filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds hw'] with t ht
      have ht' : 0 < √t ^ 3 := ht
      by_cases h3 : √t ^ 3 < a
      · have ht2 : √t ≠ 0 := by
          intro h
          simp [h] at ht'
        rw [kap, if_pos h3, Mp_low h ht'.le h3.le]
        field_simp
      · exact if_neg h3
    constructor
    · refine ContDiffAt.congr_of_eventuallyEq ?_ he
      have h1 : ContDiffAt ℝ 1 (fun s : ℝ => √s ^ 3) s := (Real.contDiffAt_sqrt hs.ne').pow 3
      exact ((Mp_contDiff a b).contDiffAt.comp s h1).div (contDiffAt_const.mul h1) (by positivity)
    · obtain ⟨d, h1, h2⟩ := kap_deriv hs (Mp_deriv a b (√s ^ 3))
      rw [he.deriv_eq, h1.deriv, he.eq_of_nhds]
      exact h2

noncomputable def kout (m s : ℝ) : ℝ := m / (3 * √s ^ 3)

theorem kout_spec (m : ℝ) {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ 1 (kout m) s ∧
    3 * kout m s + 2 * deriv (kout m) s * s = 0 := by
  constructor
  · have h1 : ContDiffAt ℝ 1 (fun s : ℝ => √s ^ 3) s := (Real.contDiffAt_sqrt hs.ne').pow 3
    have := Real.sqrt_pos.mpr hs
    exact contDiffAt_const.div (contDiffAt_const.mul h1) (by positivity)
  · obtain ⟨d, h1, h2⟩ := kap_deriv (M := fun _ => m) hs (hasDerivAt_const _ _)
    have h3 : deriv (kout m) s = d := h1.deriv
    rw [h3]; exact h2

/-- the chain rule for a function of the squared field strength -/
theorem comp_field {κ : ℝ → ℝ} {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hκ : ContDiffAt ℝ 1 κ (‖F x‖ ^ 2)) (k) :
    pd (fun y => κ (‖F y‖ ^ 2)) x k =
      (2 * deriv κ (‖F x‖ ^ 2)) * ∑ j, F x j * jac F x j k := by
  have h1 := ((hκ.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x hF.hasFDerivAt.norm_sq).fderiv
  change fderiv ℝ (fun y => κ (‖F y‖ ^ 2)) x = _ at h1
  rw [pd, h1]
  simp only [jac_eq_fderiv hF]
  have hc : ∑ j, F x j * fderiv ℝ F x (e k) j = ∑ j, fderiv ℝ F x (e k) j * F x j :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hc]
  simp [PiLp.inner_apply]
  ring

end Calculus
end MaxwellBalance

namespace MaxwellBalance

variable {n : ℕ}

theorem Th_eq (c : E) (s : ℝ) (x : E) : Th c s x = thr (‖x - c‖ ^ 2 / s ^ 2) := by
  rw [Th, th, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  congr 1
  ring

theorem Th_one {c : E} {s : ℝ} (hs : 0 < s) {x : E} (h : ‖x - c‖ ^ 2 ≤ s ^ 2) : Th c s x = 1 := by
  rw [Th_eq, thr_one]
  rw [div_le_one (by positivity)]; exact h

theorem Th_zero {c : E} {s : ℝ} (hs : 0 < s) {x : E} (h : 2 * s ^ 2 ≤ ‖x - c‖ ^ 2) :
    Th c s x = 0 := by
  rw [Th_eq, thr_zero]
  rw [le_div_iff₀ (by positivity)]; exact h

theorem pd_Th_zero {c : E} {s : ℝ} (hs : 0 < s) {x : E}
    (h : ¬ (s ^ 2 ≤ ‖x - c‖ ^ 2 ∧ ‖x - c‖ ^ 2 ≤ 2 * s ^ 2)) : pd (Th c s) x = 0 := by
  funext k
  rw [pd_Th, pd_th_off]
  · simp
  · intro h1
    apply h
    have e : ‖s⁻¹ • (x - c)‖ ^ 2 = ‖x - c‖ ^ 2 / s ^ 2 := by
      rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]; ring
    have h2 : 1 ≤ ‖x - c‖ ^ 2 / s ^ 2 ∧ ‖x - c‖ ^ 2 / s ^ 2 ≤ 2 := by
      rw [← e]; exact h1
    rwa [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul] at h2

theorem small_sq (K : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ t in 𝓝[>] (0:ℝ), K * t ^ 2 < c := by
  have h : Continuous fun t : ℝ => K * t ^ 2 := by fun_prop
  have := h.tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
  exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)

noncomputable def chi (a : Fin n → E) (t : ℝ) (x : E) : ℝ := Th 0 t⁻¹ x - ∑ j, Th (a j) t x

theorem chi_contDiff (a : Fin n → E) (t : ℝ) : ContDiff ℝ 1 (chi a t) :=
  (Th_contDiff _ _).sub (ContDiff.sum fun j _ => Th_contDiff _ _)

theorem pd_chi (a : Fin n → E) (t : ℝ) (x : E) (k) :
    pd (chi a t) x k = pd (Th 0 t⁻¹) x k - ∑ j, pd (Th (a j) t) x k := by
  have d (c s) := (((Th_contDiff c s).differentiable one_ne_zero) x).hasFDerivAt
  have h := ((d 0 t⁻¹).sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => d (a j) t)).fderiv
  change fderiv ℝ (chi a t) x = _ at h
  rw [pd, h]
  simp [pd, _root_.sum_apply]

theorem chi_compact (a : Fin n → E) {t : ℝ} (ht : 0 < t) : HasCompactSupport (chi a t) := by
  apply HasCompactSupport.intro (K := closedBall 0 (2 * t⁻¹) ∪ ⋃ j, closedBall (a j) (2 * t))
  · exact (isCompact_closedBall _ _).union (isCompact_iUnion fun j => isCompact_closedBall _ _)
  · intro x hx
    rw [mem_union, not_or, mem_iUnion, not_exists] at hx
    have key (c : E) (s : ℝ) (hs : 0 < s) (h : x ∉ closedBall c (2 * s)) : Th c s x = 0 := by
      apply Th_zero hs
      rw [mem_closedBall, dist_eq_norm, not_le] at h
      nlinarith
    simp [chi, key 0 t⁻¹ (inv_pos.mpr ht) hx.1, fun j => key (a j) t ht (hx.2 j)]

theorem om_chi (a : Fin n → E) (t : ℝ) (x : E) (D : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    om (pd (chi a t) x) D v = om (pd (Th 0 t⁻¹) x) D v - ∑ j, om (pd (Th (a j) t) x) D v := by
  have h (c : Fin 3 → ℝ) : om c D v = ∑ k, c k * om (Pi.single k 1) D v := by
    simp [om, det3, Fin.sum_univ_three]
    ring
  rw [h]
  simp_rw [h (pd (Th _ _) x), pd_chi, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mass_bound (p : Fin n → ℝ) {a : Fin n → E} (ha : Function.Injective a) (hp : ∀ j, p j ≠ 0)
    (hs : ∑ j, p j ≠ 0) {R0 R b c : ℝ} (h0 : 0 < R0) (hR : R0 < R) (hc : 0 < c) (hcb : c < b)
    (hb : b ≤ 1) (hfar : ∀ x, R0 < ‖x‖ → 0 < ∑ i, Fv p a x i ^ 2)
    (hann : ∀ x, R0 < ‖x‖ → ‖x‖ < R → b ≤ ‖force p a x‖ ^ 3) :
    ∫ x, (if ‖x‖ < R then gp c b (‖force p a x‖ ^ 3) else 0) *
      det3 (Dv p a x 0) (Dv p a x 1) (Dv p a x 2) ≤ (n + 1) * (b * v1) := by
  set F := force p a with hF
  set m := Mp c b b with hm
  have hb0 : 0 < b := hc.trans hcb
  let Ω : Set E := (range a)ᶜ
  have oΩ : IsOpen Ω := (finite_range a).isClosed.isOpen_compl
  have aeΩ : ∀ᵐ x : E, x ∈ Ω := by
    have : volume (range a) = 0 := (finite_range a).measure_zero _
    exact compl_mem_ae_iff.mpr this
  let gg : E → ℝ := fun x => if ‖x‖ < R then gp c b (‖F x‖ ^ 3) else 0
  let J : E → ℝ := fun x => det3 (Dv p a x 0) (Dv p a x 1) (Dv p a x 2)
  let κ : E → ℝ → ℝ := fun x => if ‖x‖ < R then kap c b else kout m
  let N : E → ℝ := fun x => κ x (‖F x‖ ^ 2)
  let ν : E → ℝ := fun x => 2 * deriv (κ x) (‖F x‖ ^ 2)
  have rt (x) : √(‖F x‖ ^ 2) ^ 3 = ‖F x‖ ^ 3 := by rw [Real.sqrt_sq (norm_nonneg _)]
  have hpos (x) (hx : R0 < ‖x‖) : 0 < ‖F x‖ ^ 2 := by
    rw [hF, ← force_normsq]; exact hfar x hx
  -- `N` is locally one of the two radial forms
  have loc (x : E) : N =ᶠ[𝓝 x] fun y => κ x (‖F y‖ ^ 2) := by
    by_cases hx : ‖x‖ < R
    · filter_upwards [(isOpen_Iio.preimage continuous_norm).mem_nhds hx] with y hy
      have hy' : ‖y‖ < R := hy
      simp [N, κ, hx, hy']
    · have hx' : R0 < ‖x‖ := by linarith
      filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hx'] with y hy
      have hy' : R0 < ‖y‖ := hy
      by_cases hz : ‖y‖ < R
      · simp only [N, κ, hx, hz, if_true, if_false]
        rw [kap_high hcb (by rw [rt]; exact hann y hy' hz), kout]
      · simp [N, κ, hx, hz]
  have spec (x : E) : ContDiffAt ℝ 1 (κ x) (‖F x‖ ^ 2) ∧
      3 * N x + ν x * ‖F x‖ ^ 2 = gg x := by
    by_cases hx : ‖x‖ < R
    · have := kap_spec hc hcb (sq_nonneg ‖F x‖)
      rw [rt] at this
      simpa [N, ν, κ, gg, hx] using this
    · have := kout_spec m (hpos x (by linarith))
      simpa [N, ν, κ, gg, hx] using this
  have Fd (x) (hx : x ∈ Ω) : DifferentiableAt ℝ F x := force_hasFDerivAt p a hx
  have hN : ContDiffOn ℝ 1 N Ω := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    refine ContDiffAt.congr_of_eventuallyEq ?_ (loc x)
    have h1 : ContDiffAt ℝ 1 (fun y => ‖F y‖ ^ 2) x :=
      (((force_contDiffOn p a).contDiffAt (oΩ.mem_nhds hx)).of_le (by norm_num)).norm_sq ℝ
    exact (spec x).1.comp x h1
  have hdN : ∀ x ∈ Ω, ∀ k, pd N x k = ν x * ∑ j, F x j * jac F x j k := by
    intro x hx k
    rw [pd, (loc x).fderiv_eq]
    exact comp_field (Fd x hx) (spec x).1 k
  choose δ hδ hδF using fun j => near_low p ha j (hp j)
  -- all sufficiently small scales
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∫ x, gg x * J x =
      -(m / 3) * ((∫ x, T (Fv p a) (Dv p a) 0 t⁻¹ x) - ∑ j, ∫ x, T (Fv p a) (Dv p a) (a j) t x) := by
    have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, 2 * t ^ 2 < δ j ^ 2 :=
      eventually_all.mpr fun j => small_sq 2 (by have := hδ j; positivity)
    have e2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → 2 * t ^ 2 < ‖a j - a i‖ ^ 2 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · simp [h]
      · have : 0 < ‖a j - a i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (ha e).symm)
        filter_upwards [small_sq 2 (c := ‖a j - a i‖ ^ 2) (by positivity)] with t ht _ using ht
    have e3 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, ‖a j‖ ^ 2 * t ^ 2 < 1 :=
      eventually_all.mpr fun j => small_sq _ one_pos
    have e5 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, Integrable (T (Fv p a) (Dv p a) (a j) t) :=
      eventually_all.mpr fun j => (near_term p ha j (hp j)).1
    filter_upwards [e1, e2, e3, small_sq (R ^ 2) one_pos, e5, (far_term p a hs).1,
      self_mem_nhdsWithin] with t t1 t2 t3 t4 t5 t6 t0
    have t0 : 0 < t := t0
    have ti : 0 < t⁻¹ := inv_pos.mpr t0
    have conv (r : ℝ) : r ^ 2 * t ^ 2 < 1 ↔ r ^ 2 < t⁻¹ ^ 2 := by
      have h2 : 0 < t ^ 2 := by positivity
      rw [inv_pow, ← one_div, lt_div_iff₀ h2]
    have hsupp : tsupport (chi a t) ⊆ Ω := by
      rintro x hx ⟨j, rfl⟩
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
      have c1 : ∀ᶠ y in 𝓝 (a j), ‖y - 0‖ ^ 2 < t⁻¹ ^ 2 := by
        apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        simpa using (conv _).mp (t3 j)
      have c2 : ∀ᶠ y in 𝓝 (a j), ‖y - a j‖ ^ 2 < t ^ 2 := by
        apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        simpa using pow_pos t0 2
      have c3 : ∀ᶠ y in 𝓝 (a j), ∀ i, i ≠ j → 2 * t ^ 2 < ‖y - a i‖ ^ 2 := by
        refine eventually_all.mpr fun i => ?_
        by_cases h : i = j
        · simp [h]
        · have : ∀ᶠ y in 𝓝 (a j), 2 * t ^ 2 < ‖y - a i‖ ^ 2 :=
            ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (t2 i j h)
          exact this.mono fun y hy _ => hy
      filter_upwards [c1, c2, c3] with y y1 y2 y3
      have : ∑ i, Th (a i) t y = 1 := by
        rw [Finset.sum_eq_single j]
        · exact Th_one t0 y2.le
        · intro i _ hi
          exact Th_zero t0 (y3 i hi).le
        · simp
      simp [chi, this, Th_one ti y1.le]
    have bal := balance oΩ (chi_contDiff a t) (chi_compact a t0) hsupp (force_contDiffOn p a) hN hdN
    let S : E → ℝ := fun x => m / 3 * (T (Fv p a) (Dv p a) 0 t⁻¹ x - ∑ j, T (Fv p a) (Dv p a) (a j) t x)
    have iS : Integrable S := (t6.sub (integrable_finsetSum _ fun j _ => t5 j)).const_mul _
    have eq : (fun x => N x * om (pd (chi a t) x) (jac F x) (F x) +
        chi a t x * (3 * N x + ν x * ∑ j, F x j ^ 2) * det3 (jac F x 0) (jac F x 1) (jac F x 2))
        =ᵐ[volume] fun x => S x + gg x * J x := by
      filter_upwards [aeΩ] with x hx
      have hx0 (j) : 0 < ‖x - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx ⟨j, h.symm⟩)
      have big (j) (h : ‖x - a j‖ < δ j) : b ≤ ‖F x‖ ^ 3 := by
        have h1 := hδF j x (hx0 j) h
        rw [force_normsq] at h1
        have h2 : 1 ≤ ‖F x‖ := by
          have := norm_nonneg (F x)
          nlinarith [h1]
        exact hb.trans (one_le_pow₀ h2)
      congr 1
      · -- the shell part
        have vec : (F x : Fin 3 → ℝ) = Fv p a x := funext fun i => force_apply p a x i
        have cs (c' : E) (s : ℝ) (h : pd (Th c' s) x = 0 ∨ N x = m / (3 * ‖F x‖ ^ 3)) :
            N x * om (pd (Th c' s) x) (Dv p a x) (Fv p a x) =
              m / 3 * T (Fv p a) (Dv p a) c' s x := by
          rcases h with h | h
          · simp [T, h, om, det3]
          · rw [h, T, force_n3]
            ring
        have hbig (h : b ≤ ‖F x‖ ^ 3) : N x = m / (3 * ‖F x‖ ^ 3) := by
          by_cases hz : ‖x‖ < R
          · simp only [N, κ, hz, if_true]
            rw [kap_high hcb (by rw [rt]; exact h), rt]
          · simp only [N, κ, hz, if_false]
            rw [kout, rt]
        rw [jac_force p a hx, vec, om_chi, mul_sub, Finset.mul_sum]
        simp only [S]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · apply cs
          by_cases h : t⁻¹ ^ 2 ≤ ‖x - 0‖ ^ 2
          · right
            have h1 := (conv R).mp (by linarith)
            rw [sub_zero] at h
            have h2 : ¬ ‖x‖ < R := by
              intro h3
              have := norm_nonneg x
              nlinarith
            simp only [N, κ, h2, if_false]
            rw [kout, rt]
          · left
            exact pd_Th_zero ti fun h1 => h h1.1
        · apply Finset.sum_congr rfl
          intro j _
          apply cs
          by_cases h : ‖x - a j‖ ^ 2 ≤ 2 * t ^ 2
          · right
            apply hbig
            apply big j
            have := t1 j
            have := hδ j
            nlinarith [hx0 j]
          · left
            exact pd_Th_zero t0 fun h1 => h h1.2
      · -- the volume part
        rw [normsq, (spec x).2, jac_force p a hx]
        congr 1
        by_cases hg : gg x = 0
        · simp [hg]
        have hxR : ‖x‖ < R := by
          by_contra h
          exact hg (if_neg h)
        have hw : ¬ b ≤ ‖F x‖ ^ 3 := by
          intro h
          apply hg
          simp [gg, hxR, gp_zero hcb h]
        have c1 : Th 0 t⁻¹ x = 1 := by
          apply Th_one ti
          have := (conv R).mp (by linarith)
          rw [sub_zero]
          nlinarith [norm_nonneg x]
        have c2 (j) : Th (a j) t x = 0 := by
          apply Th_zero t0
          by_contra h
          apply hw
          apply big j
          have := t1 j
          have := hδ j
          nlinarith [hx0 j]
        simp [chi, c1, c2]
    have iA := bal.1.congr eq
    have iJ : Integrable fun x => gg x * J x := by
      have := iA.sub iS
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp
    have := bal.2
    rw [integral_congr_ae eq, integral_add iS iJ, integral_const_mul,
      integral_sub t6 (integrable_finsetSum _ fun j _ => t5 j),
      integral_finsetSum _ fun j _ => t5 j] at this
    linarith
  have lim : Tendsto (fun t => -(m / 3) * ((∫ x, T (Fv p a) (Dv p a) 0 t⁻¹ x) -
      ∑ j, ∫ x, T (Fv p a) (Dv p a) (a j) t x)) (𝓝[>] (0:ℝ)) _ :=
    ((far_term p a hs).2.sub (tendsto_finsetSum _ fun j _ => (near_term p ha j (hp j)).2)).const_mul _
  have val := tendsto_nhds_unique (tendsto_const_nhds.congr' ev) lim
  change ∫ x, gg x * J x ≤ _
  rw [val]
  have v0 : 0 ≤ v1 := measureReal_nonneg
  have hmb := Mp_bounds (a := c) hb0.le
  rw [← hm] at hmb
  have sg (l : ℝ) : abs (l / abs l) ≤ 1 := by
    rw [abs_div, abs_abs]; exact div_self_le_one _
  have s0 := (abs_le.mp (sg (∑ j, p j))).2
  have s1 : ∑ j, -(p j / |p j|) ≤ n := by
    calc _ ≤ ∑ _j : Fin n, (1:ℝ) := Finset.sum_le_sum fun j _ => by
          have := (abs_le.mp (sg (p j))).1
          linarith
      _ = n := by simp
  have e : -(m / 3) * (-((∑ j, p j) / |∑ j, p j| * (3 * v1)) - ∑ j, -(p j / |p j| * (3 * v1))) =
      m * v1 * ((∑ j, p j) / |∑ j, p j| + ∑ j, -(p j / |p j|)) := by
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [e]
  calc _ ≤ m * v1 * (1 + n) := mul_le_mul_of_nonneg_left (add_le_add s0 s1) (mul_nonneg hmb.1 v0)
    _ ≤ b * v1 * (1 + n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hmb.2 v0
    _ = _ := by ring

end MaxwellBalance

namespace MaxwellBalance

variable {n : ℕ}

theorem signed_to_abs {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ) {c : ℝ} (h : ∫ x, f x ∂μ ≤ c) :
    ∫⁻ x, ENNReal.ofReal |f x| ∂μ ≤ 2 * ∫⁻ x, ENNReal.ofReal (-f x) ∂μ + ENNReal.ofReal c := by
  have fin1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤ := hf.lintegral_lt_top.ne
  have fin2 : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf] at h
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (-f x) ∂μ + ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal fin1]
    calc _ ≤ ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal + c) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_toReal fin2]
  have h2 : ∫⁻ x, ENNReal.ofReal |f x| ∂μ =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ + ∫⁻ x, ENNReal.ofReal (-f x) ∂μ := by
    rw [← lintegral_add_left' hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    apply lintegral_congr
    intro x
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (show -f x ≤ 0 by linarith), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  rw [h2, two_mul, add_right_comm, add_comm (_ + _) (∫⁻ x, ENNReal.ofReal (-f x) ∂μ), add_comm]
  gcongr

theorem Dv_cont (p : Fin n → ℝ) (a : Fin n → E) (i k) :
    ContinuousOn (fun x => Dv p a x i k) (range a)ᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro j _
  have hn : x - a j ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨j, h.symm⟩)
  exact (ContinuousAt.comp (f := fun x => x - a j) (g := fun y => DK y i k) (DK_cont hn i k)
    (by fun_prop)).const_mul (p j)

theorem gradient_balance (q : Fin n → ℝ) {a : Fin n → E} (ha : Function.Injective a)
    (hq : ∀ j, q j ≠ 0) (hs : ∑ j, q j ≠ 0) (L : ℝ) :
    ∃ R ≥ L, ∀ᶠ r : ℝ in 𝓝[>] 0,
      let F := ∇ (fun x => ∑ j, q j / dist x (a j))
      let U := ball 0 R ∩ F ⁻¹' ball 0 r
      (∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ F y).det|) ≤
        2 * (∫⁻ y in U, ENNReal.ofReal (-(fderiv ℝ F y).det)) +
        ((n+1 : ℕ) : ℝ≥0∞) * volume (ball (0 : E) r) := by
  let p : Fin n → ℝ := fun j => -q j
  have hp (j) : p j ≠ 0 := neg_ne_zero.mpr (hq j)
  have hps : ∑ j, p j ≠ 0 := by simpa [p] using hs
  let Ω : Set E := (range a)ᶜ
  have oΩ : IsOpen Ω := (finite_range a).isClosed.isOpen_compl
  have aeΩ : ∀ᵐ x : E, x ∈ Ω := by
    have : volume (range a) = 0 := (finite_range a).measure_zero _
    exact compl_mem_ae_iff.mpr this
  choose δ hδ hδF using fun j => near_low p ha j (hp j)
  obtain ⟨R1, hR1, hfar1⟩ := far_low p a hps
  obtain ⟨R2, hR2⟩ := (finite_range a).isBounded.subset_ball (0:E)
  -- outside `R0` there is no charge and no zero of the field
  let R0 := max R1 R2 + 1
  have hR01 : R1 < R0 := by have := le_max_left R1 R2; simp only [R0]; linarith
  have hR02 : R2 < R0 := by have := le_max_right R1 R2; simp only [R0]; linarith
  have hfar : ∀ x, R0 < ‖x‖ → 0 < ∑ i, Fv p a x i ^ 2 := fun x hx => hfar1 x (hR01.trans hx)
  let R := max L (R0 + 1)
  have hR : R0 < R := by have := le_max_right L (R0 + 1); simp only [R]; linarith
  refine ⟨R, le_max_left _ _, ?_⟩
  have Fc : ContinuousOn (force p a) Ω := (force_contDiffOn p a).continuousOn
  obtain ⟨η, hη, hann⟩ : ∃ η > 0, ∀ x, R0 ≤ ‖x‖ → ‖x‖ ≤ R → η ≤ ‖force p a x‖ := by
    let A : Set E := {x | R0 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
    have cA : IsCompact A := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · exact (isBounded_closedBall (x := (0:E)) (r := R)).subset fun x hx => by simpa using hx.2
    have sA : A ⊆ Ω := by
      rintro x hx hr
      have := hR2 hr
      rw [mem_ball_zero_iff] at this
      linarith [hx.1]
    have pos : ∀ x ∈ A, 0 < ‖force p a x‖ := by
      intro x hx
      have := hfar1 x (hR01.trans_le hx.1)
      rw [force_normsq] at this
      by_contra h
      have h1 : ‖force p a x‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
      simp [h1] at this
    rcases A.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
      have : x ∈ A := ⟨h1, h2⟩
      simp [h] at this
    · obtain ⟨x, hx, hm⟩ := cA.exists_isMinOn h (Fc.mono sA).norm
      exact ⟨_, pos x hx, fun y h1 h2 => hm (show y ∈ A from ⟨h1, h2⟩)⟩
  have e1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min 1 η :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min one_pos hη))
  filter_upwards [e1, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have r1 : r < 1 := hr.trans_le (min_le_left _ _)
  have r2 : r < η := hr.trans_le (min_le_right _ _)
  intro F U
  let J : E → ℝ := fun x => det3 (Dv p a x 0) (Dv p a x 1) (Dv p a x 2)
  let U0 : Set E := {x | x ∈ Ω ∧ ‖x‖ < R ∧ ‖force p a x‖ < r}
  have gradeq (x) (hx : x ∈ Ω) : F x = force p a x := by
    simp only [F, p]
    rw [gradient_neg_force q a hx, force_neg]
  have sU0 : U0 = ball 0 R ∩ (Ω ∩ force p a ⁻¹' ball 0 r) := by
    ext x
    simp only [U0, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
    tauto
  have mU0 : MeasurableSet U0 := by
    rw [sU0]
    exact measurableSet_ball.inter (Fc.isOpen_inter_preimage oΩ isOpen_ball).measurableSet
  have UU : U =ᵐ[volume] U0 := by
    filter_upwards [aeΩ] with x hx
    apply propext
    change (x ∈ U) ↔ (x ∈ U0)
    simp only [U, U0, mem_inter_iff, mem_preimage, mem_ball_zero_iff, mem_ofPred_eq, gradeq x hx]
    tauto
  have detJ (x) (hx : x ∈ Ω) : (fderiv ℝ F x).det = J x := by
    have : F =ᶠ[𝓝 x] force p a := by
      filter_upwards [oΩ.mem_nhds hx] with y hy using gradeq y hy
    rw [this.fderiv_eq, det_eq _ (force_hasFDerivAt p a hx), jac_force p a hx]
  have iJ : IntegrableOn J U0 := by
    let C : Set E := closedBall 0 R \ ⋃ j, ball (a j) (δ j)
    have cC : IsCompact C := (isCompact_closedBall _ _).diff (isOpen_iUnion fun j => isOpen_ball)
    have sC : C ⊆ Ω := by
      rintro x hx ⟨j, rfl⟩
      exact hx.2 (mem_iUnion.mpr ⟨j, mem_ball_self (hδ j)⟩)
    have cJ : ContinuousOn J Ω := by
      have d := Dv_cont p a
      have := d 0 0; have := d 0 1; have := d 0 2
      have := d 1 0; have := d 1 1; have := d 1 2
      have := d 2 0; have := d 2 1; have := d 2 2
      simp only [J, det3]
      fun_prop
    refine ((cJ.mono sC).integrableOn_compact cC).mono_set ?_
    rintro x ⟨hx, hx1, hx2⟩
    refine ⟨by simpa using hx1.le, ?_⟩
    rw [mem_iUnion]
    rintro ⟨j, hj⟩
    rw [mem_ball, dist_eq_norm] at hj
    have h1 := hδF j x (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx ⟨j, h.symm⟩)) hj
    rw [force_normsq] at h1
    have := norm_nonneg (force p a x)
    nlinarith
  set b := r ^ 3 with hb
  have b0 : 0 < b := by positivity
  have b1 : b ≤ 1 := pow_le_one₀ hr0.le r1.le
  -- the main bound, by monotone profiles
  have main : ∫ x in U0, J x ≤ (n + 1) * (b * v1) := by
    let c : ℕ → ℝ := fun k => b - b / (k + 2)
    have c0 (k : ℕ) : 0 < c k := by
      have : b / (k + 2) < b := div_lt_self b0 (by have : (0:ℝ) ≤ k := k.cast_nonneg; linarith)
      simp only [c]; linarith
    have cb (k : ℕ) : c k < b := by
      have : 0 < b / ((k:ℝ) + 2) := by positivity
      simp only [c]; linarith
    have cl : Tendsto c atTop (𝓝 b) := by
      have h1 : Tendsto (fun k : ℕ => (k:ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have := (tendsto_const_nhds (x := b)).sub ((tendsto_const_nhds (x := b)).div_atTop h1)
      simpa [c] using this
    let g : ℕ → E → ℝ := fun k x => (if ‖x‖ < R then gp (c k) b (‖force p a x‖ ^ 3) else 0) * J x
    have bound (k) : ∫ x, g k x ≤ (n + 1) * (b * v1) := by
      refine mass_bound p ha hp hps (by linarith) hR (c0 k) (cb k) b1 hfar fun x h1 h2 => ?_
      exact pow_le_pow_left₀ hr0.le (r2.le.trans (hann x h1.le h2.le)) 3
    have lim : Tendsto (fun k => ∫ x, g k x) atTop (𝓝 (∫ x, U0.indicator J x)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => ‖U0.indicator J x‖)
      · intro k
        have mF : AEStronglyMeasurable (force p a) (volume : Measure E) := by
          have h1 : volume.restrict Ω = (volume : Measure E) := Measure.restrict_eq_self_of_ae_mem aeΩ
          rw [← h1]
          exact Fc.aestronglyMeasurable oΩ.measurableSet
        have mJ : Measurable J := by
          have := Dv_meas p a
          simp only [J, det3]
          fun_prop
        have m1 : AEStronglyMeasurable (fun x => gp (c k) b (‖force p a x‖ ^ 3)) (volume : Measure E) :=
          (gp_cont _ _).comp_aestronglyMeasurable (mF.norm.pow 3)
        have m2 : AEStronglyMeasurable ((ball (0:E) R).indicator
            fun x => gp (c k) b (‖force p a x‖ ^ 3)) (volume : Measure E) :=
          m1.indicator measurableSet_ball
        refine (m2.mul mJ.aestronglyMeasurable).congr (Eventually.of_forall fun x => ?_)
        by_cases h : ‖x‖ < R <;> simp [g, h]
      · exact ((integrable_indicator_iff mU0).mpr iJ).norm
      · intro k
        filter_upwards [aeΩ] with x hx
        by_cases h : x ∈ U0
        · rw [indicator_of_mem h]
          simp only [g, h.2.1, if_true, norm_mul]
          rw [Real.norm_of_nonneg (gp_nonneg _ _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (gp_le _ _ _)
        · have : g k x = 0 := by
            by_cases h1 : ‖x‖ < R
            · have h2 : r ≤ ‖force p a x‖ := by
                by_contra h2
                exact h ⟨hx, h1, not_le.mp h2⟩
              simp [g, gp_zero (cb k) (pow_le_pow_left₀ hr0.le h2 3)]
            · simp [g, h1]
          rw [this, norm_zero]; exact norm_nonneg _
      · filter_upwards [aeΩ] with x hx
        by_cases h : x ∈ U0
        · rw [indicator_of_mem h]
          have h2 : ‖force p a x‖ ^ 3 < b := pow_lt_pow_left₀ h.2.2 (norm_nonneg _) (by norm_num)
          apply tendsto_const_nhds.congr'
          filter_upwards [cl.eventually (lt_mem_nhds h2)] with k hk
          simp [g, h.2.1, gp_one (cb k) hk.le]
        · rw [indicator_of_notMem h]
          apply tendsto_const_nhds.congr
          intro k
          by_cases h1 : ‖x‖ < R
          · have h2 : r ≤ ‖force p a x‖ := by
              by_contra h2
              exact h ⟨hx, h1, not_le.mp h2⟩
            simp [g, gp_zero (cb k) (pow_le_pow_left₀ hr0.le h2 3)]
          · simp [g, h1]
    rw [integral_indicator mU0] at lim
    exact le_of_tendsto' lim bound
  have fin := signed_to_abs iJ main
  have vol : ENNReal.ofReal ((n + 1) * (b * v1)) = ((n+1 : ℕ) : ℝ≥0∞) * volume (ball (0 : E) r) := by
    rw [ENNReal.ofReal_mul (by positivity), Measure.addHaar_ball _ _ hr0.le,
      ENNReal.ofReal_mul b0.le, v1, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    congr 1
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  rw [vol] at fin
  have rw1 (φ : ℝ → ℝ) : ∫⁻ y in U, ENNReal.ofReal (φ (fderiv ℝ F y).det) =
      ∫⁻ y in U0, ENNReal.ofReal (φ (J y)) := by
    rw [setLIntegral_congr UU]
    apply setLIntegral_congr_fun mU0
    intro x hx
    simp only [detJ x hx.1]
  have k1 := rw1 (fun t => |t|)
  have k2 := rw1 (fun t => -t)
  rw [k1, k2]
  exact fin

end MaxwellBalance

open Arxiv.«2607.27197» MeasureTheory Filter Metric in
theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2_H2_R1.H1 := by
  intro n _ q a ha hq hs
  have inj : Function.Injective (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)) :
      Fin n → EuclideanSpace ℝ (Fin 3)) := by
    intro i j h
    apply ha
    funext k
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) h
    simpa using this
  intro F L
  exact MaxwellBalance.gradient_balance (fun j => (q j : ℝ)) inj
    (fun j => by exact_mod_cast hq j) (by exact_mod_cast hs) L
