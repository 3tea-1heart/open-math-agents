import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
Step `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R2.H2.R1.H1`:
Kinetic energy dissipation `E'(t) = -2 Y(t)` and cubic enstrophy differential inequality
`Y'(t) ≤ C * Y(t)^3` for smooth 1-periodic divergence-free solutions of 3D Navier-Stokes on `[0, 1]^3`.

Proved via:
1. Periodic integration by parts on `K3 = [0, 1]^3` for `E'(t) = -2 Y(t)`, `Y(t) = ∫_K |∇v|^2 ≥ 0`,
   and `Y'(t) = -2 ∫_K ‖Δv‖^2 + 2 ∫_K ⟨Δv, (w · ∇)v⟩` where `w = v - ∫_K v` has mean zero.
2. 3D periodic Agmon inequality `|f(x)|^2 ≤ 156 * √(∫_K |∇f|^2) * √(∫_K (Δf)^2)` for smooth
   1-periodic mean-zero scalar fields `f` via `UnitAddTorus (Fin 3)` Fourier series and Parseval's
   identity (`hasSum_sq_mFourierCoeff`, `hasSum_mFourier_series_apply_of_summable`).
3. Elementary Young inequality `2 √156 D^{3/2} Y^{3/4} ≤ 2 D^2 + 6000 Y^3`.
Credit: @benfavre
-/

namespace OMA.P_NS_Periodic_Enstrophy

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology Metric UnitAddTorus
open scoped Laplacian BigOperators RealInnerProductSpace ComplexConjugate

noncomputable section

abbrev E3 := ℝ³
abbrev J := Fin 3
abbrev Freq := J → ℤ
abbrev Tor := UnitAddTorus J

def e (i : J) : E3 := EuclideanSpace.single i (1 : ℝ)

def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

def K3 : Set E3 := {z : E3 | ∀ i : J, z i ∈ Icc (0 : ℝ) 1}

lemma mk3_eta (x : E3) : mk3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma e3_eq_sum (x : E3) : x = ∑ i : J, x i • e i := by
  ext j
  change x j = ∑ i : J, x i * (EuclideanSpace.single i (1 : ℝ) j)
  fin_cases j <;> simp [Fin.sum_univ_three, PiLp.single_apply]

lemma le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

def comp (k : J) (u : E3 → E3) (x : E3) : ℝ := u x k

def pderiv (i : J) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (e i)

def pderivC (i : J) (f : E3 → ℂ) (x : E3) : ℂ := fderiv ℝ f x (e i)

def projE3 (k : J) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

@[simp] lemma projE3_apply (k : J) (x : E3) : projE3 k x = x k := rfl

lemma contDiff_comp {n : WithTop ℕ∞} {u : E3 → E3} (hu : ContDiff ℝ n u) (k : J) :
    ContDiff ℝ n (comp k u) :=
  (projE3 k).contDiff.comp hu

lemma contDiff_pderiv_infty {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : J) :
    ContDiff ℝ ∞ (pderiv i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hf.fderiv_right (by simp))

lemma contDiff_pderivC_infty {f : E3 → ℂ} (hf : ContDiff ℝ ∞ f) (i : J) :
    ContDiff ℝ ∞ (pderivC i f) :=
  (ContinuousLinearMap.apply ℝ ℂ (e i)).contDiff.comp (hf.fderiv_right (by simp))

lemma pderiv_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : J) : pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  simp only [pderiv, fderiv_fun_add hf hg, ContinuousLinearMap.coe_add', Pi.add_apply]

lemma pderiv_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : J) : pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  simp only [pderiv, fderiv_fun_sub hf hg, ContinuousLinearMap.coe_sub', Pi.sub_apply]

lemma pderiv_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : J) : pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  simp only [pderiv, fderiv_fun_mul hf hg, ContinuousLinearMap.coe_add', Pi.add_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  ring

lemma pderiv_sq {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (i : J) :
    pderiv i (fun y => f y ^ 2) x = 2 * f x * pderiv i f x := by
  have heq : (fun y => f y ^ 2) = fun y => f y * f y := by ext y; ring
  rw [heq, pderiv_mul hf hf]; ring

lemma pderiv_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {x : E3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : J) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  simp only [pderiv, fderiv_fun_sum hf, ContinuousLinearMap.coe_sum', Finset.sum_apply]

lemma pderiv_const (c : ℝ) (i : J) (x : E3) : pderiv i (fun _ : E3 => c) x = 0 := by
  simp [pderiv]

lemma hasDerivAt_line_pderiv {f : E3 → ℝ} {x : E3} {i : J} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • e i)) :
    HasDerivAt (fun s : ℝ => f (x + s • e i)) (pderiv i f (x + t • e i)) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • e i) (e i) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • e i) ((1 : ℝ) • e i) t :=
      (hasDerivAt_id t).smul_const (e i)
    simpa using h1.const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

lemma pderiv_comm {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : J) (x : E3) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have h1 : pderiv i (pderiv j f) x = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    have hfd : HasFDerivAt (pderiv j f)
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hf1.hasFDerivAt
    exact congrArg (fun L => L (e i)) hfd.fderiv
  have h2 : pderiv j (pderiv i f) x = fderiv ℝ (fderiv ℝ f) x (e j) (e i) := by
    have hfd : HasFDerivAt (pderiv i f)
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hf1.hasFDerivAt
    exact congrArg (fun L => L (e j)) hfd.fderiv
  rw [h1, h2]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (e i) (e j)

lemma pderiv_comp_eq_fderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (i k : J) :
    pderiv i (comp k u) x = (fderiv ℝ u x (e i)) k := by
  have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u x)) x :=
    (projE3 k).hasFDerivAt.comp x hu.hasFDerivAt
  simpa [pderiv, projE3] using congrArg (fun L => L (e i)) hfd.fderiv

lemma fderiv_apply_comp {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (v : E3) (k : J) :
    (fderiv ℝ u x v) k = ∑ j : J, v j * pderiv j (comp k u) x := by
  conv_lhs => rw [e3_eq_sum v]
  rw [map_sum]
  simp only [map_smul, pderiv_comp_eq_fderiv hu]
  change (∑ j : J, v j • fderiv ℝ u x (e j)) k = _
  simp [Fin.sum_univ_three]

lemma divergence_eq_sum_pderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) :
    ∇⬝ u x = ∑ j : J, pderiv j (comp j u) x := by
  unfold divergence
  let b := (EuclideanSpace.basisFun J ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hbj : b j = e j := by simp [b, e]
  have hrep : ∀ v : E3, b.repr v j = v j := fun v => by simp [b]
  rw [hbj, hrep, ContinuousLinearMap.coe_coe, pderiv_comp_eq_fderiv hu]

lemma gradient_apply_eq_pderiv {p : E3 → ℝ} {x : E3} (k : J) :
    gradient p x k = pderiv k p x := by
  have h1 : inner ℝ (gradient p x) (e k) = fderiv ℝ p x (e k) := inner_gradient_left
  have h2 : inner ℝ (gradient p x) (e k) = gradient p x k := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases k <;> simp [e]
  rw [← h2, h1]; rfl

lemma laplacian_apply_eq_sum_pderiv2 {u : E3 → E3} (hu : ContDiff ℝ 2 u) (x : E3) (k : J) :
    (Δ u x) k = ∑ j : J, pderiv j (pderiv j (comp k u)) x := by
  have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun J ℝ)
  have hval := congrFun hlap x
  rw [hval]
  change (∑ j : J, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun J ℝ j,
    EuclideanSpace.basisFun J ℝ j]) k = _
  have hsum : (∑ j : J, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun J ℝ j,
      EuclideanSpace.basisFun J ℝ j]) k =
      ∑ j : J, (iteratedFDeriv ℝ 2 u x ![e j, e j]) k := by
    simp [e, Fin.sum_univ_three]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have hcomp_eq : pderiv j (comp k u) = fun y => (projE3 k) ((fderiv ℝ u y) (e j)) := by
    ext y; exact pderiv_comp_eq_fderiv (hu.differentiable (by simp) y) j k
  rw [hcomp_eq]
  have hL : HasFDerivAt (fun y => projE3 k ((ContinuousLinearMap.apply ℝ E3 (e j)) (fderiv ℝ u y)))
      (((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).hasFDerivAt.comp x hu1.hasFDerivAt
  simpa [pderiv, projE3] using (congrArg (fun L => L (e j)) hL.fderiv).symm

-- Periodicity helpers

lemma isOnePeriodic_comp {w : E3 → E3} (hw : IsOnePeriodic w) (k : J) :
    IsOnePeriodic (comp k w) := fun x i => congrArg (fun v : E3 => v k) (hw x i)

lemma isOnePeriodic_const {α : Type*} (c : α) : IsOnePeriodic (fun _ : E3 => c) := fun _ _ => rfl

lemma isOnePeriodic_add {f g : E3 → ℝ} (hf : IsOnePeriodic f) (hg : IsOnePeriodic g) :
    IsOnePeriodic (fun x => f x + g x) := fun x i => by simp only [hf x i, hg x i]

lemma isOnePeriodic_sub {f g : E3 → ℝ} (hf : IsOnePeriodic f) (hg : IsOnePeriodic g) :
    IsOnePeriodic (fun x => f x - g x) := fun x i => by simp only [hf x i, hg x i]

lemma isOnePeriodic_mul {f g : E3 → ℝ} (hf : IsOnePeriodic f) (hg : IsOnePeriodic g) :
    IsOnePeriodic (fun x => f x * g x) := fun x i => by simp only [hf x i, hg x i]

lemma isOnePeriodic_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ}
    (hf : ∀ a ∈ s, IsOnePeriodic (f a)) :
    IsOnePeriodic (fun x => ∑ a ∈ s, f a x) := fun x i =>
  Finset.sum_congr rfl fun a ha => hf a ha x i

lemma isOnePeriodic_pderiv {f : E3 → ℝ} (hf : IsOnePeriodic f) (i : J) :
    IsOnePeriodic (pderiv i f) := fun x j => by
  have hshift : (fun y : E3 => f (y + EuclideanSpace.single j (1 : ℝ))) = f :=
    funext fun y => hf y j
  have hfd : fderiv ℝ f (x + EuclideanSpace.single j (1 : ℝ)) = fderiv ℝ f x := by
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (EuclideanSpace.single j (1 : ℝ))
    rw [hshift] at this
    exact this.symm
  simp only [pderiv, hfd]

-- Measure-preserving cube splitting and periodic IBP on K3 = [0, 1]^3

def prod3Equiv : (ℝ × (ℝ × ℝ)) ≃ᵐ E3 where
  toFun p := mk3 p.1 p.2.1 p.2.2
  invFun x := (x 0, (x 1, x 2))
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv x := mk3_eta x
  measurable_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]; intro i; fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  measurable_invFun :=
    ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 0).measurable.prodMk
      ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 1).measurable.prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2).measurable))

lemma prod3Equiv_continuous : Continuous prod3Equiv := by
  have heq : (prod3Equiv : ℝ × (ℝ × ℝ) → E3) = fun p => p.1 • e 0 + p.2.1 • e 1 + p.2.2 • e 2 := by
    ext ⟨a, b, c⟩ j; fin_cases j <;> simp [prod3Equiv, mk3, e]
  rw [heq]
  exact ((continuous_fst.smul continuous_const).add
    ((continuous_fst.comp continuous_snd).smul continuous_const)).add
    ((continuous_snd.comp continuous_snd).smul continuous_const)

lemma prod3Equiv_measurePreserving :
    MeasurePreserving prod3Equiv (volume.prod (volume.prod volume)) (volume : Measure E3) := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (volume.prod volume) (volume : Measure (Fin 2 → ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      ((volume : Measure ℝ).prod (volume.prod volume))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : J => ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (J → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : J => ℝ) 0).symm
  have h4 : MeasurePreserving (WithLp.equiv 2 (J → ℝ)).symm
      (volume : Measure (J → ℝ)) (volume : Measure E3) :=
    PiLp.volume_preserving_toLp J
  have hcomp := h4.comp (h3.comp h2)
  convert hcomp using 1
  ext ⟨a, b, c⟩ i; fin_cases i <;> rfl

lemma isCompact_K3 : IsCompact K3 := by
  have himg : K3 = prod3Equiv '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    ext x
    constructor
    · intro hx; exact ⟨(x 0, (x 1, x 2)), ⟨hx 0, hx 1, hx 2⟩, mk3_eta x⟩
    · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩
      intro i; fin_cases i <;> simpa [prod3Equiv, mk3]
  rw [himg]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image prod3Equiv_continuous

lemma volume_K3 : (volume : Measure E3) K3 = 1 := by
  have hpre : prod3Equiv ⁻¹' K3 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_preimage, K3, Set.mem_ofPred_eq, Set.mem_prod]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1', h2⟩ j; fin_cases j <;> simpa [prod3Equiv, mk3]
  rw [← prod3Equiv_measurePreserving.measure_preimage_emb prod3Equiv.measurableEmbedding K3,
    hpre, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one, mul_one]

lemma integrableOn_K3_of_continuous {f : E3 → ℝ} (hf : Continuous f) :
    IntegrableOn f K3 volume :=
  hf.continuousOn.integrableOn_compact isCompact_K3

def swap0Linear (i : J) : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun j => x (Equiv.swap (0 : J) i j))
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl

def swap0 (i : J) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (swap0Linear i) (swap0Linear i)
      (by ext x j; simp [swap0Linear])
      (by ext x j; simp [swap0Linear])
    norm_map' := fun x => by
      change ‖swap0Linear i x‖ = ‖x‖
      have hs12 : Equiv.swap (0 : J) 1 2 = 2 := by decide
      have hs21 : Equiv.swap (0 : J) 2 1 = 1 := by decide
      have hsq : ‖swap0Linear i x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        fin_cases i <;> simp [swap0Linear, Fin.sum_univ_three, hs12, hs21] <;> ring
      nlinarith [norm_nonneg (swap0Linear i x), norm_nonneg x] }

lemma swap0_e (i j : J) : swap0 i (e j) = e (Equiv.swap (0 : J) i j) := by
  ext k
  change (e j) (Equiv.swap (0 : J) i k) = (e (Equiv.swap (0 : J) i j)) k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e, Equiv.swap_apply_def]

lemma swap0_e0 (i : J) : swap0 i (e 0) = e i := by
  simpa using swap0_e i 0

lemma swap0_preimage_K3 (i : J) : (swap0 i) ⁻¹' K3 = K3 := by
  ext x
  simp only [Set.mem_preimage, K3, Set.mem_ofPred_eq]
  constructor
  · intro hx j
    have := hx (Equiv.swap (0 : J) i j)
    simpa [swap0, swap0Linear] using this
  · intro hx j
    exact hx (Equiv.swap (0 : J) i j)

lemma integral_K3_pderiv_eq_zero {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f)
    (i : J) : ∫ x in K3, pderiv i f x = 0 := by
  let g : E3 → ℝ := fun y => f (swap0 i y)
  have hg_cd : ContDiff ℝ ∞ g := hf.comp (swap0 i).contDiff
  have hg_per : IsOnePeriodic g := fun y j => by
    change f (swap0 i (y + EuclideanSpace.single j (1 : ℝ))) = f (swap0 i y)
    rw [map_add]
    have heq : swap0 i (EuclideanSpace.single j (1 : ℝ)) =
        EuclideanSpace.single (Equiv.swap (0 : J) i j) (1 : ℝ) := swap0_e i j
    rw [heq]
    exact hper (swap0 i y) (Equiv.swap (0 : J) i j)
  have hp_eq : ∀ y : E3, pderiv 0 g y = pderiv i f (swap0 i y) := fun y => by
    have hfd : HasFDerivAt g ((fderiv ℝ f (swap0 i y)).comp (swap0 i).toContinuousLinearMap) y :=
      (hf.differentiable (by simp) (swap0 i y)).hasFDerivAt.comp y
        (swap0 i).toContinuousLinearMap.hasFDerivAt
    have h := congrArg (fun L => L (e 0)) hfd.fderiv
    simpa [pderiv, swap0_e0] using h
  have h1 : ∫ x in K3, pderiv i f x = ∫ y in K3, pderiv 0 g y := by
    have hmp := (swap0 i).measurePreserving.setIntegral_preimage_emb
      (swap0 i).toHomeomorph.toMeasurableEquiv.measurableEmbedding (pderiv i f) K3
    rw [swap0_preimage_K3] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun isCompact_K3.measurableSet fun y _ => (hp_eq y).symm
  rw [h1]
  have hpre : prod3Equiv ⁻¹' K3 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_preimage, K3, Set.mem_ofPred_eq, Set.mem_prod]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1', h2⟩ j; fin_cases j <;> simpa [prod3Equiv, mk3]
  have h2 : ∫ y in K3, pderiv 0 g y =
      ∫ p in (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)),
        pderiv 0 g (prod3Equiv p) ∂(volume.prod (volume.prod volume)) := by
    rw [← hpre]
    exact (prod3Equiv_measurePreserving.setIntegral_preimage_emb
      prod3Equiv.measurableEmbedding (pderiv 0 g) K3).symm
  rw [h2, ← Measure.prod_restrict, ← Measure.prod_restrict]
  have hp0_cont : Continuous (pderiv 0 g) := (contDiff_pderiv_infty hg_cd 0).continuous
  have hint_box : Integrable (fun p : ℝ × (ℝ × ℝ) => pderiv 0 g (prod3Equiv p))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact (hp0_cont.comp prod3Equiv_continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  rw [MeasureTheory.integral_prod_symm _ hint_box]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  let h : ℝ → ℝ := fun s => g (mk3 s q.1 q.2)
  have hline : ∀ s : ℝ, mk3 s q.1 q.2 = mk3 0 q.1 q.2 + s • e 0 := fun s => by
    ext j; fin_cases j <;> simp [mk3, e]
  have hh_cd : ContDiff ℝ ∞ h := hg_cd.comp (by
    have heq : (fun s : ℝ => mk3 s q.1 q.2) = fun s => mk3 0 q.1 q.2 + s • e 0 := funext hline
    rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
  have hderiv_eq : ∀ s : ℝ, pderiv 0 g (prod3Equiv (s, q)) = deriv h s := fun s => by
    have hfd := hasDerivAt_line_pderiv (x := mk3 0 q.1 q.2) (i := 0) (t := s)
      (hg_cd.differentiable (by simp) (mk3 0 q.1 q.2 + s • e 0))
    have hcon : (fun r : ℝ => g (mk3 0 q.1 q.2 + r • e 0)) = h := by
      ext r; change g (mk3 0 q.1 q.2 + r • e 0) = g (mk3 r q.1 q.2); rw [← hline r]
    rw [hcon] at hfd
    have heq2 : prod3Equiv (s, q) = mk3 0 q.1 q.2 + s • e 0 := hline s
    rw [heq2, hfd.deriv]
  simp_rw [hderiv_eq]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun s _ => hh_cd.differentiable (by simp) s)
    ((hh_cd.continuous_deriv (by simp)).intervalIntegrable 0 1)]
  have h1eq : h 1 = h 0 := by
    change g (mk3 1 q.1 q.2) = g (mk3 0 q.1 q.2)
    have hm1 : mk3 1 q.1 q.2 = mk3 0 q.1 q.2 + EuclideanSpace.single (0 : J) (1 : ℝ) := by
      ext j; fin_cases j <;> simp [mk3]
    rw [hm1]
    exact hg_per (mk3 0 q.1 q.2) 0
  rw [h1eq, sub_self]
  rfl

lemma integral_K3_ibp {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hpf : IsOnePeriodic f) (hpg : IsOnePeriodic g) (i : J) :
    ∫ x in K3, f x * pderiv i g x = -∫ x in K3, pderiv i f x * g x := by
  have h0 : ∫ x in K3, pderiv i (fun y => f y * g y) x = 0 :=
    integral_K3_pderiv_eq_zero (hf.mul hg) (isOnePeriodic_mul hpf hpg) i
  have hpeq : ∀ x : E3, pderiv i (fun y => f y * g y) x =
      pderiv i f x * g x + f x * pderiv i g x := fun x =>
    pderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x) i
  simp_rw [hpeq] at h0
  have hint1 : IntegrableOn (fun x => pderiv i f x * g x) K3 volume :=
    integrableOn_K3_of_continuous ((contDiff_pderiv_infty hf i).continuous.mul hg.continuous)
  have hint2 : IntegrableOn (fun x => f x * pderiv i g x) K3 volume :=
    integrableOn_K3_of_continuous (hf.continuous.mul (contDiff_pderiv_infty hg i).continuous)
  rw [integral_add hint1 hint2] at h0
  linarith

-- Section 2: 3D Periodic Agmon inequality on K3 = [0, 1]^3 via UnitAddTorus Fourier series

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def wrap (x : E3) : Tor := fun i => ↑(x i)

lemma wrap_quot : IsQuotientMap wrap := by
  let p := PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)
  let f : J → ℝ → UnitAddCircle := fun _ x => ↑x
  have h (i) : Function.Surjective (f i) := QuotientAddGroup.mk_surjective
  have ho (i) : IsOpenMap (f i) := QuotientAddGroup.isOpenMap_coe
  have hc : Continuous (Pi.map f) :=
    continuous_pi fun i => ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i))
  exact ((IsOpenMap.piMap ho (Eventually.of_forall h)).comp p.isOpenMap).isQuotientMap
    (hc.comp p.continuous) ((Function.Surjective.piMap h).comp p.surjective)

lemma wrap_add (x y : E3) : wrap (x + y) = wrap x + wrap y := by
  funext i; exact AddCircle.coe_add 1 (x i) (y i)

def descend (g : E3 → ℂ) (y : Tor) : ℂ := g (wrap_quot.surjective.hasRightInverse.choose y)

lemma descend_wrap {g : E3 → ℂ} (hper : IsOnePeriodic g) (x : E3) :
    descend g (wrap x) = g x := by
  set x' : E3 := wrap_quot.surjective.hasRightInverse.choose (wrap x)
  have he : wrap x' = wrap x := wrap_quot.surjective.hasRightInverse.choose_spec (wrap x)
  have hp (i : J) : Function.Periodic g ((-x' + x) i • e i) := by
    have hi : (↑(x' i) : UnitAddCircle) = ↑(x i) := congrFun he i
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hi)
    have h1 : Function.Periodic g (e i) := fun a => hper a i
    change Function.Periodic g ((-x' i + x i) • e i)
    rw [← hm, zsmul_eq_mul, mul_one, Int.cast_smul_eq_zsmul]
    exact h1.zsmul m
  have h1 := ((hp 0).add_period (hp 1)).add_period (hp 2)
  have hh : ∑ i : J, (-x' + x) i • e i = -x' + x := (e3_eq_sum (-x' + x)).symm
  rw [Fin.sum_univ_three] at hh
  rw [hh] at h1
  simpa [descend, x'] using (h1 x').symm

lemma continuous_descend {g : E3 → ℂ} (hc : Continuous g) (hper : IsOnePeriodic g) :
    Continuous (descend g) := by
  apply wrap_quot.continuous_iff.mpr
  rw [show descend g ∘ wrap = g by exact funext (descend_wrap hper)]
  exact hc

lemma integral_tor_eq_K3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Tor → E) (hF : Continuous F) :
    ∫ y : Tor, F y = ∫ x in K3, F (wrap x) := by
  rw [UnitAddTorus.integral_preimage F (fun _ => (0 : ℝ))]
  simp only [zero_add]
  let Qoc : Set (J → ℝ) := {x : J → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
  let Qcc : Set (J → ℝ) := {x : J → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  have hvol_diff : (volume : Measure (J → ℝ)) (Qcc \ Qoc) = 0 := by
    have hsub : Qcc \ Qoc ⊆ ⋃ i : J, {x : J → ℝ | x i = 0} := by
      intro x ⟨hcc, hoc⟩
      rw [Set.mem_iUnion]
      by_contra hall
      push_neg at hall
      apply hoc
      intro i
      exact ⟨lt_of_le_of_ne (hcc i).1 (Ne.symm (hall i)), (hcc i).2⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hpi : {x : J → ℝ | x i = 0} = Set.univ.pi (fun j => if j = i then {(0 : ℝ)} else Set.univ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hx j; split_ifs with hji
        · subst hji; exact hx
        · trivial
      · intro hx; have := hx i; simpa using this
    rw [hpi, show (volume : Measure (J → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hae : (Qoc : Set (J → ℝ)) =ᵐ[volume] Qcc :=
    ae_eq_set.mpr ⟨measure_mono_null (fun x hx => absurd (fun i => Ioc_subset_Icc_self (hx.1 i)) hx.2) measure_empty, hvol_diff⟩
  rw [MeasureTheory.setIntegral_congr_set hae]
  have hmp : MeasurePreserving (WithLp.equiv 2 (J → ℝ)).symm
      (volume : Measure (J → ℝ)) (volume : Measure E3) :=
    PiLp.volume_preserving_toLp J
  have hpre : (WithLp.equiv 2 (J → ℝ)).symm ⁻¹' K3 = Qcc := by
    ext x; rfl
  rw [← hpre]
  let he : (J → ℝ) ≃ₜ E3 :=
    { toEquiv := (WithLp.equiv 2 (J → ℝ)).symm
      continuous_toFun := PiLp.continuous_toLp 2 (fun _ : J => ℝ)
      continuous_invFun := PiLp.continuous_ofLp 2 (fun _ : J => ℝ) }
  exact hmp.setIntegral_preimage_emb he.measurableEmbedding
    (fun x => F (wrap x)) K3

lemma mFourier_wrap_eq (k : Freq) (x : E3) :
    mFourier k (wrap x) = Complex.exp (∑ i : J, (2 * Real.pi * (k i : ℝ) * x i : ℝ) * Complex.I) := by
  change (∏ i : J, fourier (k i) (↑(x i) : UnitAddCircle)) = _
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma integral_K3_mFourier_neg_mul_pderiv {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : IsOnePeriodic f) (k : Freq) (i : J) :
    ∫ x in K3, mFourier (-k) (wrap x) * (pderiv i f x : ℂ) =
      (2 * Real.pi * (k i : ℝ) * Complex.I) * ∫ x in K3, mFourier (-k) (wrap x) * (f x : ℂ) := by
  let g : E3 → ℂ := fun x => mFourier (-k) (wrap x) * (f x : ℂ)
  have hper_m : IsOnePeriodic (fun x : E3 => mFourier (-k) (wrap x)) := fun x j => by
    have hw : wrap (x + EuclideanSpace.single j (1 : ℝ)) = wrap x := by
      funext r
      change (↑(x r + EuclideanSpace.single j (1 : ℝ) r) : UnitAddCircle) = ↑(x r)
      by_cases hrj : r = j
      · subst hrj; simp [AddCircle.coe_add_period]
      · simp [PiLp.single_apply, hrj]
    dsimp only
    rw [hw]
  have hcd_m : ContDiff ℝ ∞ (fun x : E3 => mFourier (-k) (wrap x)) := by
    have heq : (fun x : E3 => mFourier (-k) (wrap x)) =
        fun x => Complex.exp (∑ r : J, (2 * Real.pi * ((-k r : ℤ) : ℝ) * x r : ℝ) * Complex.I) :=
      funext fun x => mFourier_wrap_eq (-k) x
    rw [heq]
    refine Complex.contDiff_exp.comp (ContDiff.sum fun r _ => ?_)
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (projE3 r).contDiff)).mul contDiff_const
  have hderiv_m : ∀ x : E3,
      pderivC i (fun y => mFourier (-k) (wrap y)) x =
        -(2 * Real.pi * (k i : ℝ) * Complex.I) * mFourier (-k) (wrap x) := fun x => by
    have hline : HasDerivAt (fun s : ℝ => mFourier (-k) (wrap (x + s • e i)))
        (-(2 * Real.pi * (k i : ℝ) * Complex.I) * mFourier (-k) (wrap x)) 0 := by
      have hphase : ∀ s : ℝ,
          mFourier (-k) (wrap (x + s • e i)) =
            mFourier (-k) (wrap x) * Complex.exp ((-(2 * Real.pi * (k i : ℝ) * Complex.I)) * (s : ℂ)) := fun s => by
        rw [mFourier_wrap_eq, mFourier_wrap_eq, ← Complex.exp_add]
        congr 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, Pi.neg_apply, Int.cast_neg]
        fin_cases i <;> simp [Fin.sum_univ_three, PiLp.single_apply] <;> push_cast <;> ring
      simp_rw [hphase]
      have h0 := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul
        (-(2 * Real.pi * (k i : ℝ) * Complex.I))).cexp).const_mul (mFourier (-k) (wrap x))
      simpa [mul_comm, mul_left_comm, mul_assoc] using h0
    have hline2 : HasDerivAt (fun s : ℝ => mFourier (-k) (wrap (x + s • e i)))
        (pderivC i (fun y => mFourier (-k) (wrap y)) x) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => x + s • e i) (e i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
      have hfd := (hcd_m.differentiable (by simp) (x + (0 : ℝ) • e i)).hasFDerivAt.comp_hasDerivAt 0 hlin
      simpa [pderivC, Function.comp_def] using hfd
    exact hline2.unique hline
  have hre_per : IsOnePeriodic (fun x => (g x).re) := fun x j => by
    simp only [g, hper_m x j, hper x j]
  have him_per : IsOnePeriodic (fun x => (g x).im) := fun x j => by
    simp only [g, hper_m x j, hper x j]
  have hcd_g : ContDiff ℝ ∞ g := hcd_m.mul (Complex.ofRealCLM.contDiff.comp hf)
  have h0_re : ∫ x in K3, pderiv i (fun y => (g y).re) x = 0 :=
    integral_K3_pderiv_eq_zero (Complex.reCLM.contDiff.comp hcd_g) hre_per i
  have h0_im : ∫ x in K3, pderiv i (fun y => (g y).im) x = 0 :=
    integral_K3_pderiv_eq_zero (Complex.imCLM.contDiff.comp hcd_g) him_per i
  have hpg : ∀ x : E3, pderivC i g x =
      -(2 * Real.pi * (k i : ℝ) * Complex.I) * (mFourier (-k) (wrap x) * (f x : ℂ)) +
        mFourier (-k) (wrap x) * (pderiv i f x : ℂ) := fun x => by
    have hfd_f : HasFDerivAt (fun y : E3 => (f y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    have hfd_g := (hcd_m.differentiable (by simp) x).hasFDerivAt.mul hfd_f
    have hval := congrArg (fun L => L (e i)) hfd_g.fderiv
    change pderivC i g x = mFourier (-k) (wrap x) * (pderiv i f x : ℂ) +
      (f x : ℂ) * pderivC i (fun y => mFourier (-k) (wrap y)) x at hval
    rw [hval, hderiv_m x]; ring
  have hpg_re : ∀ x : E3, pderiv i (fun y => (g y).re) x = (pderivC i g x).re := fun x => by
    have hfd := Complex.reCLM.hasFDerivAt.comp x (hcd_g.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L => L (e i)) hfd.fderiv
  have hpg_im : ∀ x : E3, pderiv i (fun y => (g y).im) x = (pderivC i g x).im := fun x => by
    have hfd := Complex.imCLM.hasFDerivAt.comp x (hcd_g.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L => L (e i)) hfd.fderiv
  have hint_pg : IntegrableOn (pderivC i g) K3 volume :=
    (contDiff_pderivC_infty hcd_g i).continuous.continuousOn.integrableOn_compact isCompact_K3
  have h0_c : ∫ x in K3, pderivC i g x = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]
      change Complex.reCLM (∫ x in K3, pderivC i g x) = 0
      rw [← Complex.reCLM.integral_comp_comm hint_pg]
      change ∫ x in K3, (pderivC i g x).re = 0
      simpa only [← hpg_re] using h0_re
    · rw [Complex.zero_im]
      change Complex.imCLM (∫ x in K3, pderivC i g x) = 0
      rw [← Complex.imCLM.integral_comp_comm hint_pg]
      change ∫ x in K3, (pderivC i g x).im = 0
      simpa only [← hpg_im] using h0_im
  simp_rw [hpg] at h0_c
  have hint1 : IntegrableOn (fun x => -(2 * Real.pi * (k i : ℝ) * Complex.I) *
      (mFourier (-k) (wrap x) * (f x : ℂ))) K3 volume :=
    (continuous_const.mul (hcd_m.continuous.mul (Complex.continuous_ofReal.comp hf.continuous))).continuousOn.integrableOn_compact isCompact_K3
  have hint2 : IntegrableOn (fun x => mFourier (-k) (wrap x) * (pderiv i f x : ℂ)) K3 volume :=
    (hcd_m.continuous.mul (Complex.continuous_ofReal.comp (contDiff_pderiv_infty hf i).continuous)).continuousOn.integrableOn_compact isCompact_K3
  rw [integral_add hint1 hint2, integral_const_mul] at h0_c
  linear_combination h0_c

def fcoeff (f : E3 → ℝ) (k : Freq) : ℂ :=
  ∫ x in K3, mFourier (-k) (wrap x) * (f x : ℂ)

lemma fcoeff_eq_mFourierCoeff {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f) (k : Freq) :
    fcoeff f k = mFourierCoeff (descend (fun x => (f x : ℂ))) k := by
  have hperC : IsOnePeriodic (fun x => (f x : ℂ)) := fun x j => by simp [hper x j]
  have hcont : Continuous (fun y : Tor => mFourier (-k) y * descend (fun x => (f x : ℂ)) y) :=
    (mFourier (-k)).continuous.mul (continuous_descend (Complex.continuous_ofReal.comp hf.continuous) hperC)
  rw [mFourierCoeff]
  simp_rw [smul_eq_mul]
  rw [integral_tor_eq_K3 _ hcont]
  refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => ?_
  rw [descend_wrap hperC x]

lemma fcoeff_zero_eq_integral {f : E3 → ℝ} :
    fcoeff f 0 = ((∫ x in K3, f x : ℝ) : ℂ) := by
  simp only [fcoeff, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_mul]
  exact integral_ofReal

lemma fcoeff_pderiv {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f)
    (k : Freq) (i : J) :
    fcoeff (pderiv i f) k = (2 * Real.pi * (k i : ℝ) * Complex.I) * fcoeff f k :=
  integral_K3_mFourier_neg_mul_pderiv hf hper k i

lemma fcoeff_pderiv2 {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f)
    (k : Freq) (i : J) :
    fcoeff (pderiv i (pderiv i f)) k =
      -((2 * Real.pi * (k i : ℝ)) ^ 2 : ℝ) * fcoeff f k := by
  rw [fcoeff_pderiv (contDiff_pderiv_infty hf i) (isOnePeriodic_pderiv hper i) k i,
    fcoeff_pderiv hf hper k i, ← mul_assoc]
  congr 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (k i : ℂ)) ^ 2 * hI

lemma fcoeff_sum_pderiv2 {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f) (k : Freq) :
    fcoeff (fun x => ∑ i : J, pderiv i (pderiv i f) x) k =
      -(((4 * Real.pi ^ 2) * (∑ i : J, (k i : ℝ) ^ 2) : ℝ) : ℂ) * fcoeff f k := by
  have hint : ∀ i : J, IntegrableOn (fun x => mFourier (-k) (wrap x) * (pderiv i (pderiv i f) x : ℂ)) K3 volume := fun i => by
    have hcd_m : Continuous (fun x : E3 => mFourier (-k) (wrap x)) :=
      (mFourier (-k)).continuous.comp (continuous_pi fun r => (AddCircle.continuous_mk' (1 : ℝ)).comp (projE3 r).continuous)
    exact (hcd_m.mul (Complex.continuous_ofReal.comp
      (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i).continuous)).continuousOn.integrableOn_compact isCompact_K3
  change ∫ x in K3, mFourier (-k) (wrap x) * ((∑ i : J, pderiv i (pderiv i f) x : ℝ) : ℂ) = _
  have hrew : (fun x => mFourier (-k) (wrap x) * ((∑ i : J, pderiv i (pderiv i f) x : ℝ) : ℂ)) =
      fun x => ∑ i : J, mFourier (-k) (wrap x) * (pderiv i (pderiv i f) x : ℂ) := by
    ext x; rw [Complex.ofReal_sum, Finset.mul_sum]
  rw [hrew, integral_finsetSum (f := fun i x => mFourier (-k) (wrap x) * (pderiv i (pderiv i f) x : ℂ))
    Finset.univ fun i _ => hint i]
  have hterm : ∀ i : J,
      ∫ x in K3, mFourier (-k) (wrap x) * (pderiv i (pderiv i f) x : ℂ) =
        -((2 * Real.pi * (k i : ℝ)) ^ 2 : ℝ) * fcoeff f k := fun i => fcoeff_pderiv2 hf hper k i
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  simp only [Fin.sum_univ_three]
  push_cast
  ring

lemma parseval_K3 {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f) :
    HasSum (fun k : Freq => ‖fcoeff f k‖ ^ 2) (∫ x in K3, f x ^ 2) := by
  have hperC : IsOnePeriodic (fun x => (f x : ℂ)) := fun x j => by simp [hper x j]
  let F : C(Tor, ℂ) := ⟨descend (fun x => (f x : ℂ)),
    continuous_descend (Complex.continuous_ofReal.comp hf.continuous) hperC⟩
  have hP := UnitAddTorus.hasSum_sq_mFourierCoeff (F.toLp 2 volume ℂ)
  have hcoeff : ∀ k : Freq, ‖mFourierCoeff (F.toLp 2 volume ℂ) k‖ ^ 2 = ‖fcoeff f k‖ ^ 2 := fun k => by
    rw [UnitAddTorus.mFourierCoeff_toLp]
    change ‖mFourierCoeff (descend (fun x => (f x : ℂ))) k‖ ^ 2 = ‖fcoeff f k‖ ^ 2
    rw [← fcoeff_eq_mFourierCoeff hf hper k]
  have hint : ∫ y : Tor, ‖(F.toLp 2 volume ℂ) y‖ ^ 2 = ∫ x in K3, f x ^ 2 := by
    have hae : (fun y : Tor => ‖(F.toLp 2 volume ℂ) y‖ ^ 2) =ᵐ[volume] fun y => ‖F y‖ ^ 2 := by
      filter_upwards [F.coeFn_toAEEqFun volume] with y hy
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hy
    rw [integral_congr_ae hae, integral_tor_eq_K3 (fun y => ‖F y‖ ^ 2) (F.continuous.norm.pow 2)]
    refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => ?_
    change ‖descend (fun z => (f z : ℂ)) (wrap x)‖ ^ 2 = f x ^ 2
    rw [descend_wrap hperC x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hint] at hP
  exact hP.congr_fun fun k => (hcoeff k).symm

-- Lattice shell counting for 3D Agmon inequality

def freqSq (k : Freq) : ℝ := ∑ i : J, (k i : ℝ) ^ 2

lemma freqSq_nonneg (k : Freq) : 0 ≤ freqSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def maxAbs (k : Freq) : ℕ := max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)

lemma maxAbs_eq_zero_iff (k : Freq) : maxAbs k = 0 ↔ k = 0 := by
  constructor
  · intro h
    unfold maxAbs at h
    have h0 : (k 0).natAbs = 0 := by omega
    have h1 : (k 1).natAbs = 0 := by omega
    have h2 : (k 2).natAbs = 0 := by omega
    ext i
    fin_cases i
    · exact Int.natAbs_eq_zero.mp h0
    · exact Int.natAbs_eq_zero.mp h1
    · exact Int.natAbs_eq_zero.mp h2
  · rintro rfl; simp [maxAbs]

lemma maxAbs_sq_le_freqSq (k : Freq) : ((maxAbs k : ℝ) ^ 2) ≤ freqSq k := by
  have hle : ∀ i : J, ((k i).natAbs : ℝ) ^ 2 ≤ freqSq k := fun i => by
    have h1 : ((k i).natAbs : ℝ) ^ 2 = (k i : ℝ) ^ 2 := by
      have hz := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_sq (k i))
      simpa using hz
    rw [h1]
    exact Finset.single_le_sum (f := fun j : J => (k j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hcases : maxAbs k = (k 0).natAbs ∨ maxAbs k = (k 1).natAbs ∨ maxAbs k = (k 2).natAbs := by
    unfold maxAbs
    rcases le_total (k 1).natAbs (k 2).natAbs with h12 | h21
    · rw [max_eq_right h12]
      rcases le_total (k 0).natAbs (k 2).natAbs with h02 | h20
      · right; right; exact max_eq_right h02
      · left; exact max_eq_left h20
    · rw [max_eq_left h21]
      rcases le_total (k 0).natAbs (k 1).natAbs with h01 | h10
      · right; left; exact max_eq_right h01
      · left; exact max_eq_left h10
  rcases hcases with h | h | h <;> rw [h]
  · exact hle 0
  · exact hle 1
  · exact hle 2

lemma one_le_freqSq_of_ne_zero {k : Freq} (hk : k ≠ 0) : (1 : ℝ) ≤ freqSq k := by
  have hm : 1 ≤ maxAbs k := Nat.pos_of_ne_zero (mt (maxAbs_eq_zero_iff k).mp hk)
  have hmR : (1 : ℝ) ≤ (maxAbs k : ℝ) := by exact_mod_cast hm
  nlinarith [maxAbs_sq_le_freqSq k]

def shell (m : ℕ) : Finset Freq :=
  (Fintype.piFinset fun _ : J => Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun k => maxAbs k = m)

lemma mem_shell_iff (m : ℕ) (k : Freq) : k ∈ shell m ↔ maxAbs k = m := by
  simp only [shell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hm i
  have hle : (k i).natAbs ≤ m := by
    rw [← hm]; unfold maxAbs
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨by omega, by omega⟩

lemma card_shell_le (m : ℕ) (hm : 1 ≤ m) : (shell m).card ≤ 27 * m ^ 2 := by
  have hsub : shell m ⊆
      (Fintype.piFinset fun _ : J => Finset.Icc (-(m : ℤ)) (m : ℤ)) \
      (Fintype.piFinset fun _ : J => Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ)) := by
    intro k hk
    rw [Finset.mem_sdiff]
    refine ⟨(Finset.mem_filter.mp hk).1, ?_⟩
    intro hsmall
    rw [Fintype.mem_piFinset] at hsmall
    have h0 : (k 0).natAbs ≤ m - 1 := by have := Finset.mem_Icc.mp (hsmall 0); omega
    have h1 : (k 1).natAbs ≤ m - 1 := by have := Finset.mem_Icc.mp (hsmall 1); omega
    have h2 : (k 2).natAbs ≤ m - 1 := by have := Finset.mem_Icc.mp (hsmall 2); omega
    have hmax : maxAbs k ≤ m - 1 := by unfold maxAbs; omega
    have heq : maxAbs k = m := (Finset.mem_filter.mp hk).2
    omega
  have hle := Finset.card_le_card hsub
  have hcard_box : ∀ r : ℕ,
      (Fintype.piFinset fun _ : J => Finset.Icc (-(r : ℤ)) (r : ℤ)).card = (2 * r + 1) ^ 3 := fun r => by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  have hsub_inner : (Fintype.piFinset fun _ : J => Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ)) ⊆
      (Fintype.piFinset fun _ : J => Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
    intro k hk
    rw [Fintype.mem_piFinset] at hk ⊢
    intro i
    have hi := Finset.mem_Icc.mp (hk i)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_sdiff_of_subset hsub_inner, hcard_box m, hcard_box (m - 1)] at hle
  have hpow : (2 * m + 1) ^ 3 - (2 * (m - 1) + 1) ^ 3 ≤ 27 * m ^ 2 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel]
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
  exact hle.trans hpow

lemma sum_inv_weight_le (α : ℝ) (hα : 1 ≤ α) (S : Finset Freq) :
    ∑ k ∈ S.filter (fun k => k ≠ 0), 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2) ≤ 81 := by
  let M : ℕ := (S.image maxAbs).sup id
  have hsub : S.filter (fun k => k ≠ 0) ⊆ (Finset.Icc 1 M).biUnion shell := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_biUnion]
    refine ⟨maxAbs k, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mt (maxAbs_eq_zero_iff k).mp hk.2), ?_⟩,
      (mem_shell_iff _ _).mpr rfl⟩
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem maxAbs hk.1)
  have hpos_term : ∀ k : Freq, 0 ≤ 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2) := fun k => by
    have := freqSq_nonneg k; positivity
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 M) : Set ℕ) shell := by
    intro a _ b _ hab
    change Disjoint (shell a) (shell b)
    rw [Finset.disjoint_left]
    intro k hka hkb
    rw [mem_shell_iff] at hka hkb
    exact hab (hka.symm.trans hkb)
  have h1 : ∑ k ∈ S.filter (fun k => k ≠ 0), 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2) ≤
      ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ shell m, 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hpos_term k
  have hshell_bound : ∀ m ∈ Finset.Icc 1 M,
      ∑ k ∈ shell m, 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2) ≤
        27 / (α + α⁻¹ * (m : ℝ) ^ 2) := fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hterm : ∀ k ∈ shell m,
        1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2) ≤
          1 / (α * (m : ℝ) ^ 2 + α⁻¹ * (m : ℝ) ^ 4) := fun k hk => by
      have hkm : maxAbs k = m := (mem_shell_iff m k).mp hk
      have hsq : (m : ℝ) ^ 2 ≤ freqSq k := by rw [← hkm]; exact maxAbs_sq_le_freqSq k
      have hden_pos : 0 < α * (m : ℝ) ^ 2 + α⁻¹ * (m : ℝ) ^ 4 := by positivity
      refine one_div_le_one_div_of_le hden_pos ?_
      have hsq2 : (m : ℝ) ^ 4 ≤ freqSq k ^ 2 := by nlinarith [freqSq_nonneg k]
      have hαi : 0 ≤ α⁻¹ := by positivity
      nlinarith
    calc ∑ k ∈ shell m, 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2)
        ≤ ∑ _k ∈ shell m, (1 / (α * (m : ℝ) ^ 2 + α⁻¹ * (m : ℝ) ^ 4)) := Finset.sum_le_sum hterm
      _ = ((shell m).card : ℝ) * (1 / (α * (m : ℝ) ^ 2 + α⁻¹ * (m : ℝ) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (27 * (m : ℝ) ^ 2) * (1 / (α * (m : ℝ) ^ 2 + α⁻¹ * (m : ℝ) ^ 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_shell_le m hm1
      _ = 27 / (α + α⁻¹ * (m : ℝ) ^ 2) := by
          have hm2 : (m : ℝ) ^ 2 ≠ 0 := by positivity
          have hd : α + α⁻¹ * (m : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp
  let N : ℕ := Nat.floor α
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_cast)
  have hN_le : (N : ℝ) ≤ α := Nat.floor_le (by linarith)
  have hα_lt : α < (N : ℝ) + 1 := Nat.lt_floor_add_one α
  have hsum_1D : ∑ m ∈ Finset.Icc 1 M, 1 / (α + α⁻¹ * (m : ℝ) ^ 2) ≤ 3 := by
    have hsplit : Finset.Icc 1 M ⊆ Finset.Icc 1 N ∪ Finset.Icc (N + 1) (max M N) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hmn : m ≤ N
      · exact Or.inl ⟨hm.1, hmn⟩
      · exact Or.inr ⟨by omega, le_trans hm.2 (le_max_left M N)⟩
    have hle_u : ∑ m ∈ Finset.Icc 1 M, 1 / (α + α⁻¹ * (m : ℝ) ^ 2) ≤
        (∑ m ∈ Finset.Icc 1 N, 1 / (α + α⁻¹ * (m : ℝ) ^ 2)) +
        (∑ m ∈ Finset.Icc (N + 1) (max M N), 1 / (α + α⁻¹ * (m : ℝ) ^ 2)) := by
      have hdisj2 : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (max M N)) := by
        rw [Finset.disjoint_left]; intro m h1' h2'
        rw [Finset.mem_Icc] at h1' h2'; omega
      rw [← Finset.sum_union hdisj2]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity
    have hlow : ∑ m ∈ Finset.Icc 1 N, 1 / (α + α⁻¹ * (m : ℝ) ^ 2) ≤ 1 := by
      calc ∑ m ∈ Finset.Icc 1 N, 1 / (α + α⁻¹ * (m : ℝ) ^ 2)
          ≤ ∑ _m ∈ Finset.Icc 1 N, (1 / α) := Finset.sum_le_sum fun m _ =>
            one_div_le_one_div_of_le (by linarith) (le_add_of_nonneg_right (by positivity))
        _ = (N : ℝ) * (1 / α) := by simp [Nat.card_Icc]
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; exact hN_le
    have hhigh : ∑ m ∈ Finset.Icc (N + 1) (max M N), 1 / (α + α⁻¹ * (m : ℝ) ^ 2) ≤ 2 := by
      have htel : ∀ r : ℕ, ∑ j ∈ Finset.range r,
          (1 / ((N + j : ℕ) : ℝ) - 1 / ((N + j + 1 : ℕ) : ℝ)) ≤ 1 / (N : ℝ) := fun r => by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ]
          have hsub_t : ∀ t : ℕ,
              ∑ j ∈ Finset.range t, (1 / ((N + j : ℕ) : ℝ) - 1 / ((N + j + 1 : ℕ) : ℝ)) =
                1 / (N : ℝ) - 1 / ((N + t : ℕ) : ℝ) := fun t => by
            induction t with
            | zero => simp
            | succ t iht =>
              rw [Finset.sum_range_succ, iht]
              push_cast; ring
          rw [hsub_t r]
          have hpos : (0 : ℝ) ≤ 1 / ((N + (r + 1) : ℕ) : ℝ) := by positivity
          have heq : 1 / (N : ℝ) - 1 / ((N + r : ℕ) : ℝ) +
              (1 / ((N + r : ℕ) : ℝ) - 1 / ((N + r + 1 : ℕ) : ℝ)) =
              1 / (N : ℝ) - 1 / ((N + (r + 1) : ℕ) : ℝ) := by push_cast; ring
          linarith
      have hterm_le : ∀ m ∈ Finset.Icc (N + 1) (max M N),
          1 / (α + α⁻¹ * (m : ℝ) ^ 2) ≤
            α * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := fun m hm => by
        have hmN : N + 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm2 : 2 ≤ m := by omega
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1R : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hdiff : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          rw [div_sub_div _ _ hm1R.ne' hmR.ne', one_mul, mul_one, hm_sub]; ring
        rw [hdiff, mul_one_div]
        have h1' : 1 / (α + α⁻¹ * (m : ℝ) ^ 2) ≤ α / (m : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : α * (α⁻¹ * (m : ℝ) ^ 2) = (m : ℝ) ^ 2 := by field_simp
          nlinarith [sq_nonneg α]
        have h2' : α / (m : ℝ) ^ 2 ≤ α / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
          rw [hm_sub]; nlinarith
        exact h1'.trans h2'
      have hsum_le : ∑ m ∈ Finset.Icc (N + 1) (max M N), 1 / (α + α⁻¹ * (m : ℝ) ^ 2) ≤
          α * ∑ m ∈ Finset.Icc (N + 1) (max M N), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      have hreindex : ∑ m ∈ Finset.Icc (N + 1) (max M N), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
          ∑ j ∈ Finset.range (max M N - N), (1 / ((N + j : ℕ) : ℝ) - 1 / ((N + j + 1 : ℕ) : ℝ)) := by
        have hIcc : Finset.Icc (N + 1) (max M N) = Finset.Ico (N + 1) (max M N + 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range]
        have hlen : max M N + 1 - (N + 1) = max M N - N := by omega
        rw [hlen]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1' : N + 1 + j - 1 = N + j := by omega
        have h2' : N + 1 + j = N + j + 1 := by omega
        rw [h1', h2']
      rw [hreindex] at hsum_le
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hα_le2N : α ≤ 2 * (N : ℝ) := by
        have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      calc ∑ m ∈ Finset.Icc (N + 1) (max M N), 1 / (α + α⁻¹ * (m : ℝ) ^ 2)
          ≤ α * (1 / (N : ℝ)) := hsum_le.trans (mul_le_mul_of_nonneg_left (htel _) (by linarith))
        _ = α / (N : ℝ) := by rw [mul_one_div]
        _ ≤ 2 := (div_le_iff₀ hNpos).mpr (by linarith)
    linarith
  calc ∑ k ∈ S.filter (fun k => k ≠ 0), 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2)
      ≤ ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ shell m, 1 / (α * freqSq k + α⁻¹ * freqSq k ^ 2) := h1
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (27 / (α + α⁻¹ * (m : ℝ) ^ 2)) := Finset.sum_le_sum hshell_bound
    _ = 27 * ∑ m ∈ Finset.Icc 1 M, (1 / (α + α⁻¹ * (m : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 27 * 3 := mul_le_mul_of_nonneg_left hsum_1D (by norm_num)
    _ = 81 := by norm_num

lemma summable_fcoeff {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f) :
    Summable (fcoeff f) := by
  have hperC : IsOnePeriodic (fun x => (f x : ℂ)) := fun x j => by simp [hper x j]
  have hP2 := parseval_K3 (contDiff_pderiv_infty (contDiff_pderiv_infty hf 0) 0 |>.add
    ((contDiff_pderiv_infty (contDiff_pderiv_infty hf 1) 1).add
      (contDiff_pderiv_infty (contDiff_pderiv_infty hf 2) 2)))
    (isOnePeriodic_add (isOnePeriodic_pderiv (isOnePeriodic_pderiv hper 0) 0)
      (isOnePeriodic_add (isOnePeriodic_pderiv (isOnePeriodic_pderiv hper 1) 1)
        (isOnePeriodic_pderiv (isOnePeriodic_pderiv hper 2) 2)))
  have hlap_eq : (fun x => pderiv 0 (pderiv 0 f) x + (pderiv 1 (pderiv 1 f) x + pderiv 2 (pderiv 2 f) x)) =
      fun x => ∑ i : J, pderiv i (pderiv i f) x := by ext x; simp [Fin.sum_univ_three, add_assoc]
  rw [hlap_eq] at hP2
  have hsum_d2 : Summable (fun k : Freq => freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2) := by
    have hs := hP2.summable
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
    rw [fcoeff_sum_pderiv2 hf hper k, norm_mul, mul_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    change freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2 ≤ (4 * Real.pi ^ 2 * freqSq k) ^ 2 * ‖fcoeff f k‖ ^ 2
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hpi2 : (1 : ℝ) ≤ (4 * Real.pi ^ 2) ^ 2 := by nlinarith
    have hsq : freqSq k ^ 2 ≤ (4 * Real.pi ^ 2 * freqSq k) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (freqSq k)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hinv_sum : Summable (fun k : Freq => if k = 0 then (0 : ℝ) else 1 / (freqSq k + freqSq k ^ 2)) := by
    refine summable_of_sum_le (fun k => by split_ifs <;> [exact le_refl 0; exact by have := freqSq_nonneg k; positivity])
      (c := 81) fun S => ?_
    have heq : ∑ k ∈ S, (if k = 0 then (0 : ℝ) else 1 / (freqSq k + freqSq k ^ 2)) =
        ∑ k ∈ S.filter (fun k => k ≠ 0), 1 / ((1 : ℝ) * freqSq k + (1 : ℝ)⁻¹ * freqSq k ^ 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h1 h2 <;> simp_all
    rw [heq]
    exact sum_inv_weight_le 1 (le_refl 1) S
  refine Summable.of_norm ?_
  have hdom : ∀ k : Freq, ‖fcoeff f k‖ ≤
      (if k = 0 then ‖fcoeff f 0‖ else 0) +
        (freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2 +
         (if k = 0 then (0 : ℝ) else 1 / (freqSq k + freqSq k ^ 2))) := fun k => by
    by_cases hk : k = 0
    · subst hk; simp; positivity
    · simp only [hk, if_false, zero_add]
      have h1 : (1 : ℝ) ≤ freqSq k := one_le_freqSq_of_ne_zero hk
      have h2 : freqSq k + freqSq k ^ 2 ≤ 2 * freqSq k ^ 2 := by nlinarith
      have hpos : 0 < freqSq k + freqSq k ^ 2 := by nlinarith
      have hprod : ‖fcoeff f k‖ ^ 2 ≤
          (2 * (freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2)) * (1 / (freqSq k + freqSq k ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ hpos]
        nlinarith [sq_nonneg ‖fcoeff f k‖]
      have ha : 0 ≤ freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2 := by positivity
      have hb : 0 ≤ 1 / (freqSq k + freqSq k ^ 2) := by positivity
      nlinarith [sq_nonneg (‖fcoeff f k‖ - (freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2 + 1 / (freqSq k + freqSq k ^ 2))),
        sq_nonneg (freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2 - 1 / (freqSq k + freqSq k ^ 2))]
  have hsingle : Summable (fun k : Freq => if k = 0 then ‖fcoeff f 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom (hsingle.add (hsum_d2.add hinv_sum))

/-- 3D Periodic Agmon inequality for smooth 1-periodic mean-zero scalar fields on `K3 = [0, 1]^3`. -/
lemma periodic_agmon_scalar {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f)
    (hmean : ∫ x in K3, f x = 0) (x : E3) :
    f x ^ 2 ≤ 162 * Real.sqrt (∫ y in K3, ∑ i : J, pderiv i f y ^ 2) *
      Real.sqrt (∫ y in K3, (∑ i : J, pderiv i (pderiv i f) y) ^ 2) := by
  set G2 : ℝ := ∫ y in K3, ∑ i : J, pderiv i f y ^ 2
  set D2 : ℝ := ∫ y in K3, (∑ i : J, pderiv i (pderiv i f) y) ^ 2
  have hG2_nn : 0 ≤ G2 := setIntegral_nonneg isCompact_K3.measurableSet
    fun y _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD2_nn : 0 ≤ D2 := setIntegral_nonneg isCompact_K3.measurableSet
    fun y _ => sq_nonneg _
  -- Parseval for gradient and Laplacian
  have hP1_i : ∀ i : J, HasSum (fun k : Freq => (2 * Real.pi * (k i : ℝ)) ^ 2 * ‖fcoeff f k‖ ^ 2)
      (∫ y in K3, pderiv i f y ^ 2) := fun i => by
    have hp := parseval_K3 (contDiff_pderiv_infty hf i) (isOnePeriodic_pderiv hper i)
    have hterm : ∀ k : Freq, ‖fcoeff (pderiv i f) k‖ ^ 2 =
        (2 * Real.pi * (k i : ℝ)) ^ 2 * ‖fcoeff f k‖ ^ 2 := fun k => by
      rw [fcoeff_pderiv hf hper k i, norm_mul, mul_pow]
      congr 1
      have hnorm : ‖(2 * (Real.pi : ℂ) * ((k i : ℝ) : ℂ) * Complex.I)‖ = |2 * Real.pi * (k i : ℝ)| := by
        have : (2 * (Real.pi : ℂ) * ((k i : ℝ) : ℂ) * Complex.I) =
            ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [hnorm, sq_abs]
    exact hp.congr_fun fun k => (hterm k).symm
  have hP1 : HasSum (fun k : Freq => (4 * Real.pi ^ 2 * freqSq k) * ‖fcoeff f k‖ ^ 2) G2 := by
    have hsum := ((hP1_i 0).add (hP1_i 1)).add (hP1_i 2)
    have hrhs : (∫ y in K3, pderiv 0 f y ^ 2) + (∫ y in K3, pderiv 1 f y ^ 2) +
        (∫ y in K3, pderiv 2 f y ^ 2) = G2 := by
      have hint_i : ∀ i : J, IntegrableOn (fun y => pderiv i f y ^ 2) K3 volume := fun i =>
        integrableOn_K3_of_continuous ((contDiff_pderiv_infty hf i).continuous.pow 2)
      dsimp only [G2]
      rw [integral_finsetSum (f := fun i y => pderiv i f y ^ 2) Finset.univ fun i _ => hint_i i,
        Fin.sum_univ_three, add_assoc]
    rw [hrhs] at hsum
    refine hsum.congr_fun fun k => ?_
    dsimp only [freqSq]; rw [Fin.sum_univ_three]; ring
  have hP2 : HasSum (fun k : Freq => (16 * Real.pi ^ 4 * freqSq k ^ 2) * ‖fcoeff f k‖ ^ 2) D2 := by
    have hcd_lap : ContDiff ℝ ∞ (fun y => ∑ i : J, pderiv i (pderiv i f) y) :=
      ContDiff.sum fun i _ => contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i
    have hper_lap : IsOnePeriodic (fun y => ∑ i : J, pderiv i (pderiv i f) y) :=
      isOnePeriodic_sum Finset.univ fun i _ => isOnePeriodic_pderiv (isOnePeriodic_pderiv hper i) i
    have hp := parseval_K3 hcd_lap hper_lap
    refine hp.congr_fun fun k => ?_
    rw [fcoeff_sum_pderiv2 hf hper k, norm_mul, mul_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    dsimp only [freqSq]; ring
  have hpi1 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi2 : (1 : ℝ) ≤ 16 * Real.pi ^ 4 := by nlinarith [Real.pi_gt_three]
  have hc0 : fcoeff f 0 = 0 := by rw [fcoeff_zero_eq_integral, hmean, Complex.ofReal_zero]
  -- Fourier inversion gives |f x| ≤ ∑' k, ‖fcoeff f k‖
  have hperC : IsOnePeriodic (fun y => (f y : ℂ)) := fun y j => by simp [hper y j]
  let F : C(Tor, ℂ) := ⟨descend (fun y => (f y : ℂ)),
    continuous_descend (Complex.continuous_ofReal.comp hf.continuous) hperC⟩
  have hsumm : Summable (mFourierCoeff (⇑F)) := by
    have heq : mFourierCoeff (⇑F) = fcoeff f := funext fun k => (fcoeff_eq_mFourierCoeff hf hper k).symm
    rw [heq]; exact summable_fcoeff hf hper
  have hrec := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumm (wrap x)).tsum_eq
  have hfx_eq : (f x : ℂ) = ∑' k : Freq, fcoeff f k * mFourier k (wrap x) := by
    have h1 : F (wrap x) = (f x : ℂ) := descend_wrap hperC x
    rw [← h1, ← hrec]
    refine tsum_congr fun k => ?_
    rw [smul_eq_mul]
    change mFourierCoeff (descend (fun y => (f y : ℂ))) k * mFourier k (wrap x) =
      fcoeff f k * mFourier k (wrap x)
    rw [← fcoeff_eq_mFourierCoeff hf hper k]
  have hfx_le_tsum : |f x| ≤ ∑' k : Freq, ‖fcoeff f k‖ := by
    have hnorm_sum : Summable (fun k : Freq => ‖fcoeff f k * mFourier k (wrap x)‖) := by
      refine (summable_fcoeff hf hper).norm.congr fun k => ?_
      have hm1 : ‖mFourier k (wrap x)‖ = 1 := by
        change ‖∏ i : J, fourier (k i) (↑(x i) : UnitAddCircle)‖ = 1
        rw [norm_prod]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [fourier_coe_apply]
        have : 2 * ↑Real.pi * Complex.I * ↑(k i) * ↑(x i) / ↑(1 : ℝ) =
            ((2 * Real.pi * (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hm1, mul_one]
    have h1 : ‖(f x : ℂ)‖ ≤ ∑' k : Freq, ‖fcoeff f k * mFourier k (wrap x)‖ := by
      rw [hfx_eq]; exact norm_tsum_le_tsum_norm hnorm_sum
    have h2 : (∑' k : Freq, ‖fcoeff f k * mFourier k (wrap x)‖) = ∑' k : Freq, ‖fcoeff f k‖ := by
      refine tsum_congr fun k => ?_
      have hm1 : ‖mFourier k (wrap x)‖ = 1 := by
        change ‖∏ i : J, fourier (k i) (↑(x i) : UnitAddCircle)‖ = 1
        rw [norm_prod]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [fourier_coe_apply]
        have : 2 * ↑Real.pi * Complex.I * ↑(k i) * ↑(x i) / ↑(1 : ℝ) =
            ((2 * Real.pi * (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hm1, mul_one]
    rw [Complex.norm_real, Real.norm_eq_abs, h2] at h1
    exact h1
  -- Case split on G2 = 0 vs G2 > 0
  rcases eq_or_lt_of_le hG2_nn with hG0 | hGpos
  · have hzero : ∀ k : Freq, ‖fcoeff f k‖ = 0 := fun k => by
      by_cases hk : k = 0
      · subst hk; simp [hc0]
      · have hle := hP1.summable.le_tsum k (fun j _ => by
          have hj : 0 ≤ freqSq j := Finset.sum_nonneg fun _ _ => sq_nonneg _
          positivity)
        rw [hP1.tsum_eq, ← hG0] at hle
        have hpos_c : 0 < 4 * Real.pi ^ 2 * freqSq k := by
          have := one_le_freqSq_of_ne_zero hk; positivity
        have hsq0 : ‖fcoeff f k‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖fcoeff f k‖]
        exact sq_eq_zero_iff.mp hsq0
    have hfx0 : |f x| ≤ 0 := by
      calc |f x| ≤ ∑' k : Freq, ‖fcoeff f k‖ := hfx_le_tsum
        _ = ∑' _k : Freq, (0 : ℝ) := tsum_congr hzero
        _ = 0 := tsum_zero
    have hf0 : f x = 0 := abs_eq_zero.mp (le_antisymm hfx0 (abs_nonneg _))
    rw [hf0, zero_pow two_ne_zero]; positivity
  -- Now G2 > 0; first note Poincaré G2 ≤ D2
  have hPoinc : G2 ≤ D2 := by
    rw [← hP1.tsum_eq, ← hP2.tsum_eq]
    refine hP1.summable.tsum_le_tsum (fun k => ?_) hP2.summable
    by_cases hk : k = 0
    · subst hk; simp [hc0]
    · have h1 := one_le_freqSq_of_ne_zero hk
      have h1pi : 4 * Real.pi ^ 2 ≤ 16 * Real.pi ^ 4 := by nlinarith [Real.pi_gt_three]
      have h1f : freqSq k ≤ freqSq k ^ 2 := by nlinarith
      have hcoef : 4 * Real.pi ^ 2 * freqSq k ≤ 16 * Real.pi ^ 4 * freqSq k ^ 2 :=
        mul_le_mul h1pi h1f (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  set G : ℝ := Real.sqrt G2
  set D : ℝ := Real.sqrt D2
  have hG_pos : 0 < G := Real.sqrt_pos.mpr hGpos
  have hG_le_D : G ≤ D := Real.sqrt_le_sqrt hPoinc
  set α : ℝ := D / G
  have hα : 1 ≤ α := (one_le_div hG_pos).mpr hG_le_D
  -- Bound every finite partial sum of ‖fcoeff f k‖ by √(162 * G * D)
  have hpart : ∀ S : Finset Freq, (∑ k ∈ S, ‖fcoeff f k‖) ^ 2 ≤ 162 * G * D := fun S => by
    let S' := S.filter (fun k => k ≠ 0)
    have hSeq : ∑ k ∈ S, ‖fcoeff f k‖ = ∑ k ∈ S', ‖fcoeff f k‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · push_neg at hk; subst hk; simp [hc0]
    rw [hSeq]
    let w : Freq → ℝ := fun k => α * freqSq k + α⁻¹ * freqSq k ^ 2
    have hw_pos : ∀ k ∈ S', 0 < w k := fun k hk => by
      have h1 := one_le_freqSq_of_ne_zero (Finset.mem_filter.mp hk).2
      dsimp only [w]; positivity
    have hsplit : ∑ k ∈ S', ‖fcoeff f k‖ =
        ∑ k ∈ S', (Real.sqrt (w k) * ‖fcoeff f k‖) * (1 / Real.sqrt (w k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hsq : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos k hk)).ne'
      field_simp
    rw [hsplit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S'
      (fun k => Real.sqrt (w k) * ‖fcoeff f k‖) (fun k => 1 / Real.sqrt (w k))
    have hA : ∑ k ∈ S', (Real.sqrt (w k) * ‖fcoeff f k‖) ^ 2 ≤ 2 * G * D := by
      have hrew : ∑ k ∈ S', (Real.sqrt (w k) * ‖fcoeff f k‖) ^ 2 =
          α * (∑ k ∈ S', freqSq k * ‖fcoeff f k‖ ^ 2) +
          α⁻¹ * (∑ k ∈ S', freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [mul_pow, Real.sq_sqrt (hw_pos k hk).le]
        dsimp only [w]; ring
      rw [hrew]
      have hS1 : ∑ k ∈ S', freqSq k * ‖fcoeff f k‖ ^ 2 ≤ G2 := by
        calc ∑ k ∈ S', freqSq k * ‖fcoeff f k‖ ^ 2
            ≤ ∑ k ∈ S', (4 * Real.pi ^ 2 * freqSq k) * ‖fcoeff f k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have : freqSq k ≤ 4 * Real.pi ^ 2 * freqSq k := by nlinarith [freqSq_nonneg k]
              exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ ≤ ∑' k : Freq, (4 * Real.pi ^ 2 * freqSq k) * ‖fcoeff f k‖ ^ 2 :=
              hP1.summable.sum_le_tsum S' fun k _ =>
                mul_nonneg (mul_nonneg (by positivity) (freqSq_nonneg k)) (sq_nonneg _)
          _ = G2 := hP1.tsum_eq
      have hS2 : ∑ k ∈ S', freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2 ≤ D2 := by
        calc ∑ k ∈ S', freqSq k ^ 2 * ‖fcoeff f k‖ ^ 2
            ≤ ∑ k ∈ S', (16 * Real.pi ^ 4 * freqSq k ^ 2) * ‖fcoeff f k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have : freqSq k ^ 2 ≤ 16 * Real.pi ^ 4 * freqSq k ^ 2 := by
                nlinarith [sq_nonneg (freqSq k)]
              exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ ≤ ∑' k : Freq, (16 * Real.pi ^ 4 * freqSq k ^ 2) * ‖fcoeff f k‖ ^ 2 :=
              hP2.summable.sum_le_tsum S' fun _ _ => by positivity
          _ = D2 := hP2.tsum_eq
      have hGD : α * G2 + α⁻¹ * D2 = 2 * G * D := by
        have hG2e : G2 = G ^ 2 := (Real.sq_sqrt hG2_nn).symm
        have hD2e : D2 = D ^ 2 := (Real.sq_sqrt hD2_nn).symm
        have hDpos : 0 < D := lt_of_lt_of_le hG_pos hG_le_D
        rw [hG2e, hD2e]; dsimp only [α]; field_simp; ring
      have hαi : 0 ≤ α⁻¹ := by positivity
      nlinarith
    have hB : ∑ k ∈ S', (1 / Real.sqrt (w k)) ^ 2 ≤ 81 := by
      have hrew : ∑ k ∈ S', (1 / Real.sqrt (w k)) ^ 2 = ∑ k ∈ S', 1 / w k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [one_div_pow, Real.sq_sqrt (hw_pos k hk).le]
      rw [hrew]
      exact sum_inv_weight_le α hα S
    have hA_nn : 0 ≤ ∑ k ∈ S', (Real.sqrt (w k) * ‖fcoeff f k‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ ∑ k ∈ S', (1 / Real.sqrt (w k)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ S', (Real.sqrt (w k) * ‖fcoeff f k‖) * (1 / Real.sqrt (w k))) ^ 2
        ≤ (∑ k ∈ S', (Real.sqrt (w k) * ‖fcoeff f k‖) ^ 2) *
          (∑ k ∈ S', (1 / Real.sqrt (w k)) ^ 2) := hcs
      _ ≤ (2 * G * D) * 81 := mul_le_mul hA hB hB_nn (by positivity)
      _ = 162 * G * D := by ring
  have htsum_le : ∑' k : Freq, ‖fcoeff f k‖ ≤ Real.sqrt (162 * G * D) := by
    refine le_of_tendsto (summable_fcoeff hf hper).norm.hasSum (Filter.Eventually.of_forall fun S => ?_)
    have hnn : 0 ≤ ∑ k ∈ S, ‖fcoeff f k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsq := hpart S
    have hsq2 : (Real.sqrt (162 * G * D)) ^ 2 = 162 * G * D := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (162 * G * D)]
  have hfx_le : |f x| ≤ Real.sqrt (162 * G * D) := hfx_le_tsum.trans htsum_le
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (162 * G * D)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfx_le 2
    _ = 162 * G * D := Real.sq_sqrt (by positivity)

-- Section 3: Space-time calculus and differentiation under the integral on K3

lemma contDiff_slice_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {g : E3 → ℝ → F} (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => g x t) :=
  contDiffOn_univ.mp <| hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ => ⟨trivial, ht⟩)

lemma contDiffAt_uncurry_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {G : E3 × ℝ → F} (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ ∞ G (x, t) :=
  hg.contDiffAt <| Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩)
    (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)

lemma continuousOn_deriv_uncurry {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T)) :
    ContinuousOn (fun q : E3 × ℝ => deriv (fun s => G (q.1, s)) q.2) (univ ×ˢ Ioo 0 T) := by
  let ev : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))
  have hf : ContinuousOn (fun q : E3 × ℝ => fderiv ℝ G q ((0 : E3), (1 : ℝ))) (univ ×ˢ Ioo 0 T) :=
    fun q hq => (ev.continuous.continuousAt.comp
      ((contDiffAt_uncurry_Ioo hg q.1 hq.2).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  refine hf.congr fun q hq => ?_
  have hda : DifferentiableAt ℝ G q := (contDiffAt_uncurry_Ioo hg q.1 hq.2).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : E3), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hda.hasFDerivAt.comp_hasDerivAt q.2 hl).deriv

lemma continuousOn_pderiv_uncurry {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T)) (i : J) :
    ContinuousOn (fun q : E3 × ℝ => pderiv i (fun y => G (y, q.2)) q.1) (univ ×ˢ Ioo 0 T) := by
  let ev : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i, (0 : ℝ))
  have hf : ContinuousOn (fun q : E3 × ℝ => fderiv ℝ G q (e i, (0 : ℝ))) (univ ×ˢ Ioo 0 T) :=
    fun q hq => (ev.continuous.continuousAt.comp
      ((contDiffAt_uncurry_Ioo hg q.1 hq.2).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  refine hf.congr fun q hq => ?_
  have hda : DifferentiableAt ℝ G q := (contDiffAt_uncurry_Ioo hg q.1 hq.2).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun y : E3 => (y, q.2))
      ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have h2 := congrArg (fun L => L (e i)) (hda.hasFDerivAt.comp q.1 h1).fderiv
  simpa [pderiv, Function.comp_def] using h2

lemma contDiffOn_pderiv_uncurry_Ioo {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T)) (i : J) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => pderiv i (fun y => G (y, q.2)) q.1) (univ ×ˢ Ioo 0 T) := by
  let ev : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i, (0 : ℝ))
  have hfd : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => fderiv ℝ G q (e i, (0 : ℝ))) (univ ×ˢ Ioo 0 T) :=
    fun q hq => (ev.contDiff.contDiffAt.comp q
      ((contDiffAt_uncurry_Ioo hg q.1 hq.2).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
  refine hfd.congr fun q hq => ?_
  have hda : DifferentiableAt ℝ G q := (contDiffAt_uncurry_Ioo hg q.1 hq.2).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun y : E3 => (y, q.2))
      ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have h2 := congrArg (fun L => L (e i)) (hda.hasFDerivAt.comp q.1 h1).fderiv
  simpa [pderiv, Function.comp_def] using h2

lemma hasDerivAt_pderiv_comm {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : J) :
    HasDerivAt (fun s => pderiv i (fun y => G (y, s)) x)
      (pderiv i (fun y => deriv (fun s => G (y, s)) t) x) t := by
  have hca : ContDiffAt ℝ ∞ G (x, t) := contDiffAt_uncurry_Ioo hg x ht
  have hcd_fderiv : ContDiffAt ℝ ∞ (fderiv ℝ G) (x, t) := hca.fderiv_right (m := ∞) (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (e i, 0) =
      fderiv ℝ (fderiv ℝ G) (x, t) (e i, 0) (0, 1) :=
    (hca.of_le (le_infty 2)).isSymmSndFDerivAt (by simp) (0, 1) (e i, 0)
  have h1 : HasDerivAt (fun s => fderiv ℝ G (x, s) (e i, 0))
      (fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (e i, 0)) t := by
    have hlin : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp := (hcd_fderiv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin
    exact ((ContinuousLinearMap.apply ℝ ℝ (e i, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hcomp)
  have heq1 : (fun s => pderiv i (fun y => G (y, s)) x) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ G (x, s) (e i, 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hd : DifferentiableAt ℝ G (x, s) := (contDiffAt_uncurry_Ioo hg x hs).differentiableAt (by simp)
    have h1' : HasFDerivAt (fun y : E3 => (y, s))
        ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have h2' := congrArg (fun L => L (e i)) (hd.hasFDerivAt.comp x h1').fderiv
    simpa [pderiv, Function.comp_def] using h2'
  have h2 : pderiv i (fun y => deriv (fun s => G (y, s)) t) x =
      fderiv ℝ (fderiv ℝ G) (x, t) (e i, 0) (0, 1) := by
    have heq2 : (fun y => deriv (fun s => G (y, s)) t) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ G (y, t) (0, 1)) := by
      refine Filter.Eventually.of_forall fun y => ?_
      have hd : DifferentiableAt ℝ G (y, t) := (contDiffAt_uncurry_Ioo hg y ht).differentiableAt (by simp)
      have hl : HasDerivAt (fun s : ℝ => (y, s)) (0, 1) t :=
        (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
      exact (hd.hasFDerivAt.comp_hasDerivAt t hl).deriv
    rw [pderiv, heq2.fderiv_eq]
    have hlin : HasFDerivAt (fun y : E3 => (y, t))
        ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hcomp := (hcd_fderiv.differentiableAt (by simp)).hasFDerivAt.comp x hlin
    have hcomp2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))).hasFDerivAt.comp x hcomp
    have hval := congrArg (fun L => L (e i)) hcomp2.fderiv
    change fderiv ℝ (fun y => fderiv ℝ G (y, t) ((0 : E3), (1 : ℝ))) x (e i) =
      fderiv ℝ (fderiv ℝ G) (x, t) (e i, (0 : ℝ)) ((0 : E3), (1 : ℝ)) at hval
    exact hval
  rw [h2, ← hsymm]
  exact h1.congr_of_eventuallyEq heq1

lemma hasDerivAt_integral_K3 {T : ℝ} {F F' : E3 → ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hF_cont : ContinuousOn (↿F) (univ ×ˢ Ioo 0 T))
    (hF'_cont : ContinuousOn (↿F') (univ ×ˢ Ioo 0 T))
    (hderiv : ∀ x : E3, ∀ s ∈ Ioo 0 T, HasDerivAt (F x) (F' x s) s) :
    HasDerivAt (fun s => ∫ x in K3, F x s) (∫ x in K3, F' x t) t := by
  let δ : ℝ := min (t / 2) ((T - t) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hsub : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := fun s hs => by
    have h1 : δ ≤ t / 2 := min_le_left _ _
    have h2 : δ ≤ (T - t) / 2 := min_le_right _ _
    exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hball_sub : Metric.ball t δ ⊆ Icc (t - δ) (t + δ) := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith, by linarith⟩
  have hcomp : IsCompact (K3 ×ˢ Icc (t - δ) (t + δ)) := isCompact_K3.prod isCompact_Icc
  have hbdd : ∃ M : ℝ, ∀ x ∈ K3, ∀ s ∈ Icc (t - δ) (t + δ), ‖F' x s‖ ≤ M := by
    have hne : (K3 ×ˢ Icc (t - δ) (t + δ)).Nonempty :=
      ⟨(0, t), fun _ => ⟨le_refl 0, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩
    have hc : ContinuousOn (fun q : E3 × ℝ => ‖↿F' q‖) (K3 ×ˢ Icc (t - δ) (t + δ)) :=
      (hF'_cont.mono (Set.prod_mono (subset_univ K3) hsub)).norm
    obtain ⟨q0, _, hmax⟩ := hcomp.exists_isMaxOn hne hc
    exact ⟨‖↿F' q0‖, fun x hx s hs => hmax (show (x, s) ∈ K3 ×ˢ Icc (t - δ) (t + δ) from ⟨hx, hs⟩)⟩
  obtain ⟨M, hM⟩ := hbdd
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => F x s) (volume.restrict K3) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (integrableOn_K3_of_continuous <| continuousOn_univ.mp <|
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨trivial, hs⟩)).aestronglyMeasurable
  have hint_t : Integrable (fun x => F x t) (volume.restrict K3) :=
    integrableOn_K3_of_continuous <| continuousOn_univ.mp <|
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨trivial, ht⟩)
  have hmeas' : AEStronglyMeasurable (fun x => F' x t) (volume.restrict K3) :=
    (integrableOn_K3_of_continuous <| continuousOn_univ.mp <|
      hF'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨trivial, ht⟩)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict K3), ∀ s ∈ Metric.ball t δ, ‖F' x s‖ ≤ M := by
    filter_upwards [ae_restrict_mem isCompact_K3.measurableSet] with x hx s hs
    exact hM x hx s (hball_sub hs)
  have hbound_int : Integrable (fun _ : E3 => M) (volume.restrict K3) :=
    integrableOn_K3_of_continuous continuous_const
  have hdiff : ∀ᵐ x ∂(volume.restrict K3), ∀ s ∈ Metric.ball t δ, HasDerivAt (F x) (F' x s) s :=
    Filter.Eventually.of_forall fun x s hs => hderiv x s (hsub (hball_sub hs))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ_pos)
    hmeas hint_t hmeas' hbound hbound_int hdiff).2

-- Section 4: Static periodic energy/enstrophy identities and bounds

lemma enstrophy_eq_dirichlet {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (hper : IsOnePeriodic u) :
    -(∫ x in K3, inner ℝ (u x) (Δ u x)) =
      ∫ x in K3, ∑ k : J, ∑ i : J, pderiv i (comp k u) x ^ 2 := by
  have hinner : ∀ x : E3, inner ℝ (u x) (Δ u x) =
      ∑ k : J, ∑ i : J, comp k u x * pderiv i (pderiv i (comp k u)) x := fun x => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) x k,
      RCLike.inner_apply, conj_trivial, mul_comm, Finset.mul_sum]
    rfl
  simp_rw [hinner]
  rw [integral_finsetSum (f := fun k x => ∑ i : J, comp k u x * pderiv i (pderiv i (comp k u)) x)
    Finset.univ fun k _ => integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun i _ =>
      (contDiff_comp hu k).continuous.mul
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) i) i).continuous)]
  rw [integral_finsetSum (f := fun k x => ∑ i : J, pderiv i (comp k u) x ^ 2)
    Finset.univ fun k _ => integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun i _ =>
      (contDiff_pderiv_infty (contDiff_comp hu k) i).continuous.pow 2)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum (f := fun i x => comp k u x * pderiv i (pderiv i (comp k u)) x)
    Finset.univ fun i _ => integrableOn_K3_of_continuous ((contDiff_comp hu k).continuous.mul
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) i) i).continuous)]
  rw [integral_finsetSum (f := fun i x => pderiv i (comp k u) x ^ 2)
    Finset.univ fun i _ => integrableOn_K3_of_continuous
      ((contDiff_pderiv_infty (contDiff_comp hu k) i).continuous.pow 2)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hibp := integral_K3_ibp (contDiff_comp hu k)
    (contDiff_pderiv_infty (contDiff_comp hu k) i)
    (isOnePeriodic_comp hper k)
    (isOnePeriodic_pderiv (isOnePeriodic_comp hper k) i) i
  have hsq : (fun x => pderiv i (comp k u) x * pderiv i (comp k u) x) =
      fun x => pderiv i (comp k u) x ^ 2 := by ext x; ring
  rw [hsq] at hibp
  linarith

lemma continuous_laplacian {u : E3 → E3} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun x => Δ u x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun J ℝ)]
  exact continuous_finsetSum Finset.univ fun j _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) E3
      ![EuclideanSpace.basisFun J ℝ j, EuclideanSpace.basisFun J ℝ j]).continuous.comp
      (hu.continuous_iteratedFDeriv (hm := le_infty 2))

lemma integral_K3_laplacian_grad_eq_zero {u : E3 → E3} {q : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    (hu_per : IsOnePeriodic u) (hq_per : IsOnePeriodic q)
    (hdiv : ∀ x : E3, ∇⬝ u x = 0) :
    ∫ x in K3, (∑ k : J, (Δ u x) k * pderiv k q x) = 0 := by
  have hlap_cd : ∀ k : J, ContDiff ℝ ∞ (fun x => (Δ u x) k) := fun k => by
    have heq : (fun x => (Δ u x) k) = fun x => ∑ i : J, pderiv i (pderiv i (comp k u)) x :=
      funext fun x => laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) x k
    rw [heq]
    exact ContDiff.sum fun i _ => contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) i) i
  have hlap_per : ∀ k : J, IsOnePeriodic (fun x => (Δ u x) k) := fun k => by
    have heq : (fun x => (Δ u x) k) = fun x => ∑ i : J, pderiv i (pderiv i (comp k u)) x :=
      funext fun x => laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) x k
    rw [heq]
    exact isOnePeriodic_sum Finset.univ fun i _ =>
      isOnePeriodic_pderiv (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) i) i
  rw [integral_finsetSum (f := fun k x => (Δ u x) k * pderiv k q x) Finset.univ fun k _ =>
    integrableOn_K3_of_continuous ((hlap_cd k).continuous.mul (contDiff_pderiv_infty hq k).continuous)]
  have hibp_k : ∀ k : J, ∫ x in K3, (Δ u x) k * pderiv k q x =
      -(∫ x in K3, pderiv k (fun y => (Δ u y) k) x * q x) := fun k =>
    integral_K3_ibp (hlap_cd k) hq (hlap_per k) hq_per k
  simp_rw [hibp_k]
  rw [Finset.sum_neg_distrib,
    ← integral_finsetSum (f := fun k x => pderiv k (fun y => (Δ u y) k) x * q x)
      Finset.univ fun k _ => integrableOn_K3_of_continuous
        ((contDiff_pderiv_infty (hlap_cd k) k).continuous.mul hq.continuous)]
  have hdiv_lap0 : ∀ x : E3, ∑ k : J, pderiv k (fun y => (Δ u y) k) x = 0 := fun x => by
    have h1 : ∀ k : J, pderiv k (fun y => (Δ u y) k) x =
        ∑ i : J, pderiv i (pderiv i (pderiv k (comp k u))) x := fun k => by
      have heq : (fun y => (Δ u y) k) = fun y => ∑ i : J, pderiv i (pderiv i (comp k u)) y :=
        funext fun y => laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) y k
      rw [heq, pderiv_sum Finset.univ (fun i _ =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) i) i).differentiable (by simp) x) k]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc1 : pderiv k (pderiv i (pderiv i (comp k u))) x =
          pderiv i (pderiv k (pderiv i (comp k u))) x :=
        pderiv_comm ((contDiff_pderiv_infty (contDiff_comp hu k) i).of_le (le_infty 2)) k i x
      have hc2 : pderiv k (pderiv i (comp k u)) = pderiv i (pderiv k (comp k u)) :=
        funext fun y => pderiv_comm ((contDiff_comp hu k).of_le (le_infty 2)) k i y
      rw [hc1, hc2]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsum_zero : (fun y => ∑ k : J, pderiv k (comp k u) y) = fun _ => (0 : ℝ) :=
      funext fun y => by
        rw [← divergence_eq_sum_pderiv (hu.differentiable (by simp) y)]
        exact hdiv y
    have h2 : ∑ k : J, pderiv i (pderiv i (pderiv k (comp k u))) x =
        pderiv i (pderiv i (fun y => ∑ k : J, pderiv k (comp k u) y)) x := by
      have hin : (fun y => ∑ k : J, pderiv i (pderiv k (comp k u)) y) =
          pderiv i (fun y => ∑ k : J, pderiv k (comp k u) y) :=
        funext fun y => (pderiv_sum Finset.univ (fun k _ =>
          (contDiff_pderiv_infty (contDiff_comp hu k) k).differentiable (by simp) y) i).symm
      rw [← hin]
      exact (pderiv_sum Finset.univ (fun k _ =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) k) i).differentiable (by simp) x) i).symm
    rw [h2, hsum_zero]
    have h0 : pderiv i (fun _ : E3 => (0 : ℝ)) = fun _ => 0 := funext fun _ => by simp [pderiv]
    rw [h0]
    simp [pderiv]
  have hz : ∀ x : E3, ∑ k : J, pderiv k (fun y => (Δ u y) k) x * q x = 0 := fun x => by
    rw [← Finset.sum_mul, hdiv_lap0 x, zero_mul]
  simp [hz]

lemma integral_K3_laplacian_pderiv_eq_zero {u : E3 → E3}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsOnePeriodic u) (j : J) :
    ∫ x in K3, (∑ k : J, (Δ u x) k * pderiv j (comp k u) x) = 0 := by
  have h1 : ∀ k : J, ∫ x in K3, (Δ u x) k * pderiv j (comp k u) x = 0 := fun k => by
    have heq : (fun x => (Δ u x) k * pderiv j (comp k u) x) =
        fun x => ∑ i : J, pderiv i (pderiv i (comp k u)) x * pderiv j (comp k u) x :=
      funext fun x => by
        rw [laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) x k, Finset.sum_mul]
    rw [heq, integral_finsetSum (f := fun i x =>
      pderiv i (pderiv i (comp k u)) x * pderiv j (comp k u) x) Finset.univ fun i _ =>
      integrableOn_K3_of_continuous ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) i) i).continuous.mul
        (contDiff_pderiv_infty (contDiff_comp hu k) j).continuous)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hibp := integral_K3_ibp (contDiff_pderiv_infty (contDiff_comp hu k) i)
      (contDiff_pderiv_infty (contDiff_comp hu k) j)
      (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) i)
      (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) j) i
    have hcomm : ∀ x : E3, pderiv i (pderiv j (comp k u)) x =
        pderiv j (pderiv i (comp k u)) x := fun x =>
      pderiv_comm ((contDiff_comp hu k).of_le (le_infty 2)) i j x
    have hsq : ∫ x in K3, pderiv i (comp k u) x * pderiv j (pderiv i (comp k u)) x = 0 := by
      have h0 := integral_K3_pderiv_eq_zero
        ((contDiff_pderiv_infty (contDiff_comp hu k) i).pow 2)
        (fun y r => by simp only [isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) i y r]) j
      have hp2 : ∀ x : E3, pderiv j (fun y => pderiv i (comp k u) y ^ 2) x =
          2 * (pderiv i (comp k u) x * pderiv j (pderiv i (comp k u)) x) := fun x => by
        rw [pderiv_sq ((contDiff_pderiv_infty (contDiff_comp hu k) i).differentiable (by simp) x) j]; ring
      simp_rw [hp2] at h0
      rw [integral_const_mul] at h0
      linarith
    have hcongr : ∫ x in K3, pderiv i (comp k u) x * pderiv i (pderiv j (comp k u)) x =
        ∫ x in K3, pderiv i (comp k u) x * pderiv j (pderiv i (comp k u)) x :=
      setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => by rw [hcomm x]
    linarith
  have hlap_cont := continuous_laplacian hu
  rw [integral_finsetSum (f := fun k x => (Δ u x) k * pderiv j (comp k u) x) Finset.univ fun k _ =>
    integrableOn_K3_of_continuous (((projE3 k).continuous.comp hlap_cont).mul
      (contDiff_pderiv_infty (contDiff_comp hu k) j).continuous)]
  exact Finset.sum_eq_zero fun k _ => h1 k

lemma integral_K3_cauchy_schwarz {A B : E3 → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hAnn : ∀ x, 0 ≤ A x) (hBnn : ∀ x, 0 ≤ B x) :
    ∫ x in K3, A x * B x ≤ Real.sqrt (∫ x in K3, A x ^ 2) * Real.sqrt (∫ x in K3, B x ^ 2) := by
  set D2 : ℝ := ∫ x in K3, A x ^ 2
  set Y2 : ℝ := ∫ x in K3, B x ^ 2
  set I : ℝ := ∫ x in K3, A x * B x
  have hD2_nn : 0 ≤ D2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hY2_nn : 0 ≤ Y2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hI_nn : 0 ≤ I := setIntegral_nonneg isCompact_K3.measurableSet fun x _ => mul_nonneg (hAnn x) (hBnn x)
  have hintA2 : IntegrableOn (fun x => A x ^ 2) K3 volume := integrableOn_K3_of_continuous (hA.pow 2)
  have hintB2 : IntegrableOn (fun x => B x ^ 2) K3 volume := integrableOn_K3_of_continuous (hB.pow 2)
  have hintAB : IntegrableOn (fun x => A x * B x) K3 volume := integrableOn_K3_of_continuous (hA.mul hB)
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * D2 - 2 * r * I + Y2 := fun r => by
    have h0 : 0 ≤ ∫ x in K3, (r * A x - B x) ^ 2 :=
      setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
    have hexp : (fun x => (r * A x - B x) ^ 2) =
        fun x => (r ^ 2 * A x ^ 2 - 2 * r * (A x * B x)) + B x ^ 2 := by ext x; ring
    have hint1 : IntegrableOn (fun x => r ^ 2 * A x ^ 2) K3 volume := hintA2.const_mul (r ^ 2)
    have hint2 : IntegrableOn (fun x => 2 * r * (A x * B x)) K3 volume := hintAB.const_mul (2 * r)
    have hint12 : IntegrableOn (fun x => r ^ 2 * A x ^ 2 - 2 * r * (A x * B x)) K3 volume :=
      hint1.sub hint2
    rw [hexp, integral_add hint12 hintB2, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le hD2_nn with hD0 | hDpos
  · have h1 : ∀ r : ℝ, 2 * r * I ≤ Y2 := fun r => by
      have hr := hquad r; rw [← hD0, mul_zero, zero_sub] at hr; linarith
    by_contra hgt
    have hIpos : 0 < I := by
      have : Real.sqrt D2 * Real.sqrt Y2 = 0 := by rw [← hD0, Real.sqrt_zero, zero_mul]
      linarith
    have := h1 ((Y2 + 1) / (2 * I))
    have hmul : 2 * ((Y2 + 1) / (2 * I)) * I = Y2 + 1 := by field_simp
    linarith
  · have hdisc := hquad (I / D2)
    have hcalc : (I / D2) ^ 2 * D2 - 2 * (I / D2) * I + Y2 = Y2 - I ^ 2 / D2 := by
      field_simp; ring
    rw [hcalc] at hdisc
    have hI2 : I ^ 2 ≤ D2 * Y2 := by
      have : I ^ 2 / D2 ≤ Y2 := by linarith
      exact ((div_le_iff₀ hDpos).mp this).trans (by rw [mul_comm])
    have hprod2 : (Real.sqrt D2 * Real.sqrt Y2) ^ 2 = D2 * Y2 := by
      rw [mul_pow, Real.sq_sqrt hD2_nn, Real.sq_sqrt hY2_nn]
    nlinarith [mul_nonneg (Real.sqrt_nonneg D2) (Real.sqrt_nonneg Y2)]

lemma periodic_agmon_vec {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (hu_per : IsOnePeriodic u) (x : E3) :
    let Yval : ℝ := ∫ y in K3, ∑ k : J, ∑ i : J, pderiv i (comp k u) y ^ 2;
    let D2 : ℝ := ∫ y in K3, ‖Δ u y‖ ^ 2;
    let c : J → ℝ := fun j => ∫ y in K3, comp j u y;
    let w : J → E3 → ℝ := fun j y => comp j u y - c j;
    ∑ j : J, w j x ^ 2 ≤ 162 * Real.sqrt Yval * Real.sqrt D2 := by
  intro Yval D2 c w
  have hY_nn : 0 ≤ Yval := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD2_nn : 0 ≤ D2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hlap_cont := continuous_laplacian hu
  have hw_cd : ∀ j : J, ContDiff ℝ ∞ (w j) := fun j => (contDiff_comp hu j).sub contDiff_const
  have hw_per : ∀ j : J, IsOnePeriodic (w j) := fun j =>
    isOnePeriodic_sub (isOnePeriodic_comp hu_per j) (isOnePeriodic_const (c j))
  have hw_mean : ∀ j : J, ∫ y in K3, w j y = 0 := fun j => by
    dsimp only [w, c]
    rw [integral_sub (integrableOn_K3_of_continuous (contDiff_comp hu j).continuous)
      (integrableOn_K3_of_continuous continuous_const), setIntegral_const, smul_eq_mul,
      Measure.real_def, volume_K3, ENNReal.toReal_one, one_mul, sub_self]
  have hw_pderiv : ∀ j i y, pderiv i (w j) y = pderiv i (comp j u) y := fun j i y => by
    dsimp only [w]
    rw [pderiv_sub ((contDiff_comp hu j).differentiable (by simp) y)
      (differentiableAt_const (c j)) i, pderiv_const, sub_zero]
  have hw_pderiv2 : ∀ j i y, pderiv i (pderiv i (w j)) y = pderiv i (pderiv i (comp j u)) y := fun j i y => by
    have : pderiv i (w j) = pderiv i (comp j u) := funext fun z => hw_pderiv j i z
    rw [this]
  have hcomp_ag : ∀ j : J,
      w j x ^ 2 ≤ 162 * Real.sqrt (∫ y in K3, ∑ i : J, pderiv i (comp j u) y ^ 2) *
        Real.sqrt (∫ y in K3, ((Δ u y) j) ^ 2) := fun j => by
    have hag := periodic_agmon_scalar (hw_cd j) (hw_per j) (hw_mean j) x
    have hg1 : (∫ y in K3, ∑ i : J, pderiv i (w j) y ^ 2) =
        ∫ y in K3, ∑ i : J, pderiv i (comp j u) y ^ 2 :=
      setIntegral_congr_fun isCompact_K3.measurableSet fun y _ =>
        Finset.sum_congr rfl fun i _ => by rw [hw_pderiv j i y]
    have hg2 : (∫ y in K3, (∑ i : J, pderiv i (pderiv i (w j)) y) ^ 2) =
        ∫ y in K3, ((Δ u y) j) ^ 2 :=
      setIntegral_congr_fun isCompact_K3.measurableSet fun y _ => by
        rw [laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) y j]
        congr 1; exact Finset.sum_congr rfl fun i _ => hw_pderiv2 j i y
    rw [hg1, hg2] at hag; exact hag
  set a : J → ℝ := fun j => Real.sqrt (∫ y in K3, ∑ i : J, pderiv i (comp j u) y ^ 2)
  set b : J → ℝ := fun j => Real.sqrt (∫ y in K3, ((Δ u y) j) ^ 2)
  have ha2 : ∑ j : J, a j ^ 2 = Yval := by
    dsimp only [Yval]
    rw [integral_finsetSum (f := fun j y => ∑ i : J, pderiv i (comp j u) y ^ 2)
      Finset.univ fun j _ => integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun i _ =>
        (contDiff_pderiv_infty (contDiff_comp hu j) i).continuous.pow 2)]
    refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (setIntegral_nonneg isCompact_K3.measurableSet
      fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb2 : ∑ j : J, b j ^ 2 = D2 := by
    dsimp only [D2]
    have hrew : (fun y => ‖Δ u y‖ ^ 2) = fun y => ∑ j : J, ((Δ u y) j) ^ 2 :=
      funext fun y => by rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hrew, integral_finsetSum (f := fun j y => ((Δ u y) j) ^ 2) Finset.univ fun j _ =>
      integrableOn_K3_of_continuous (((projE3 j).continuous.comp hlap_cont).pow 2)]
    refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (setIntegral_nonneg isCompact_K3.measurableSet
      fun _ _ => sq_nonneg _)
  have hcs : ∑ j : J, a j * b j ≤ Real.sqrt Yval * Real.sqrt D2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    rw [ha2, hb2] at hsq
    have hnn : 0 ≤ ∑ j : J, a j * b j := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod : (Real.sqrt Yval * Real.sqrt D2) ^ 2 = Yval * D2 := by
      rw [mul_pow, Real.sq_sqrt hY_nn, Real.sq_sqrt hD2_nn]
    nlinarith [mul_nonneg (Real.sqrt_nonneg Yval) (Real.sqrt_nonneg D2)]
  calc ∑ j : J, w j x ^ 2
      ≤ ∑ j : J, 162 * a j * b j := Finset.sum_le_sum fun j _ => hcomp_ag j
    _ = 162 * ∑ j : J, a j * b j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 162 * (Real.sqrt Yval * Real.sqrt D2) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 162 * Real.sqrt Yval * Real.sqrt D2 := by ring

lemma enstrophy_advection_bound {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (hu_per : IsOnePeriodic u) :
    let Yval : ℝ := ∫ x in K3, ∑ k : J, ∑ i : J, pderiv i (comp k u) x ^ 2;
    let D2 : ℝ := ∫ x in K3, ‖Δ u x‖ ^ 2;
    let c : J → ℝ := fun j => ∫ x in K3, comp j u x;
    let w : J → E3 → ℝ := fun j x => comp j u x - c j;
    (-2) * D2 + 2 * ∫ x in K3, ∑ k : J, (Δ u x) k * (∑ j : J, w j x * pderiv j (comp k u) x) ≤
      6000 * Yval ^ 3 := by
  intro Yval D2 c w
  have hY_nn : 0 ≤ Yval := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD2_nn : 0 ≤ D2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hlap_cont := continuous_laplacian hu
  have hw_cd : ∀ j : J, ContDiff ℝ ∞ (w j) := fun j => (contDiff_comp hu j).sub contDiff_const
  have hw_Linf : ∀ x : E3, ∑ j : J, w j x ^ 2 ≤ 162 * Real.sqrt Yval * Real.sqrt D2 := fun x =>
    periodic_agmon_vec hu hu_per x
  set M : ℝ := Real.sqrt (162 * Real.sqrt Yval * Real.sqrt D2)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 162 * Real.sqrt Yval * Real.sqrt D2 := Real.sq_sqrt (by positivity)
  have hpt_adv : ∀ x : E3,
      ∑ k : J, (Δ u x) k * (∑ j : J, w j x * pderiv j (comp k u) x) ≤
        M * (‖Δ u x‖ * Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2)) := fun x => by
    set g_norm : ℝ := Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2)
    have hsq_adv : (∑ k : J, (Δ u x) k * (∑ j : J, w j x * pderiv j (comp k u) x)) ^ 2 ≤
        (M * (‖Δ u x‖ * g_norm)) ^ 2 := by
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : J => (Δ u x) k) (fun k : J => ∑ j : J, w j x * pderiv j (comp k u) x)
      have hlap_sq : ∑ k : J, ((Δ u x) k) ^ 2 = ‖Δ u x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      have hcs2 : ∑ k : J, (∑ j : J, w j x * pderiv j (comp k u) x) ^ 2 ≤
          (∑ j : J, w j x ^ 2) * (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => w j x) (fun j => pderiv j (comp k u) x)
      have hw_le_M2 : ∑ j : J, w j x ^ 2 ≤ M ^ 2 := by
        rw [hM2]; exact hw_Linf x
      have hg_sq : g_norm ^ 2 = ∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hgn_nn : 0 ≤ ∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1' : (∑ k : J, (Δ u x) k * (∑ j : J, w j x * pderiv j (comp k u) x)) ^ 2 ≤
          ‖Δ u x‖ ^ 2 * ∑ k : J, (∑ j : J, w j x * pderiv j (comp k u) x) ^ 2 := by
        rwa [hlap_sq] at hcs1
      have h2' : ‖Δ u x‖ ^ 2 * ∑ k : J, (∑ j : J, w j x * pderiv j (comp k u) x) ^ 2 ≤
          ‖Δ u x‖ ^ 2 * ((∑ j : J, w j x ^ 2) * ∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      have h3' : ‖Δ u x‖ ^ 2 * ((∑ j : J, w j x ^ 2) * ∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2) ≤
          ‖Δ u x‖ ^ 2 * (M ^ 2 * ∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_le_M2 hgn_nn) (sq_nonneg _)
      have h4' : ‖Δ u x‖ ^ 2 * (M ^ 2 * ∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2) =
          (M * (‖Δ u x‖ * g_norm)) ^ 2 := by
        rw [mul_pow, mul_pow, hg_sq]; ring
      exact h1'.trans (h2'.trans (h3'.trans h4'.le))
    have hrhs_nn : 0 ≤ M * (‖Δ u x‖ * g_norm) := by positivity
    nlinarith
  have hint_adv_lhs : IntegrableOn (fun x => ∑ k : J, (Δ u x) k *
      (∑ j : J, w j x * pderiv j (comp k u) x)) K3 volume :=
    integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun k _ =>
      ((projE3 k).continuous.comp hlap_cont).mul (continuous_finsetSum Finset.univ fun j _ =>
        (hw_cd j).continuous.mul (contDiff_pderiv_infty (contDiff_comp hu k) j).continuous))
  have hB_cont : Continuous (fun x => Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun k _ =>
      continuous_finsetSum Finset.univ fun j _ => (contDiff_pderiv_infty (contDiff_comp hu k) j).continuous.pow 2)
  have hint_prod : IntegrableOn (fun x => ‖Δ u x‖ *
      Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2)) K3 volume :=
    integrableOn_K3_of_continuous (hlap_cont.norm.mul hB_cont)
  have hint_cs : ∫ x in K3, ‖Δ u x‖ *
      Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2) ≤ Real.sqrt D2 * Real.sqrt Yval := by
    have hcs := integral_K3_cauchy_schwarz hlap_cont.norm hB_cont
      (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _)
    have hB2 : (∫ x in K3, (Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2)) ^ 2) = Yval :=
      setIntegral_congr_fun isCompact_K3.measurableSet fun x _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rwa [hB2] at hcs
  have hadv_bound : ∫ x in K3, ∑ k : J, (Δ u x) k * (∑ j : J, w j x * pderiv j (comp k u) x) ≤
      M * (Real.sqrt D2 * Real.sqrt Yval) := by
    calc ∫ x in K3, ∑ k : J, (Δ u x) k * (∑ j : J, w j x * pderiv j (comp k u) x)
        ≤ ∫ x in K3, M * (‖Δ u x‖ * Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2)) :=
          setIntegral_mono_on hint_adv_lhs (hint_prod.const_mul M) isCompact_K3.measurableSet
            fun x _ => hpt_adv x
      _ = M * ∫ x in K3, ‖Δ u x‖ * Real.sqrt (∑ k : J, ∑ j : J, pderiv j (comp k u) x ^ 2) :=
          integral_const_mul M _
      _ ≤ M * (Real.sqrt D2 * Real.sqrt Yval) := mul_le_mul_of_nonneg_left hint_cs hM_nn
  set d : ℝ := Real.sqrt (Real.sqrt D2)
  set y : ℝ := Real.sqrt (Real.sqrt Yval)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = Real.sqrt D2 := Real.sq_sqrt (Real.sqrt_nonneg D2)
  have hd4 : d ^ 4 = D2 := by
    calc d ^ 4 = (d ^ 2) ^ 2 := by ring
      _ = (Real.sqrt D2) ^ 2 := by rw [hd2]
      _ = D2 := Real.sq_sqrt hD2_nn
  have hy2 : y ^ 2 = Real.sqrt Yval := Real.sq_sqrt (Real.sqrt_nonneg Yval)
  have hy4 : y ^ 4 = Yval := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt Yval) ^ 2 := by rw [hy2]
      _ = Yval := Real.sq_sqrt hY_nn
  have hM_eq : M = Real.sqrt 162 * y * d := by
    dsimp only [M]
    rw [← hy2, ← hd2]
    have heq : 162 * y ^ 2 * d ^ 2 = 162 * (y * d) ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hy_nn hd_nn), mul_assoc]
  have hyoung : 2 * (M * (Real.sqrt D2 * Real.sqrt Yval)) ≤ 2 * D2 + 6000 * Yval ^ 3 := by
    rw [hM_eq, ← hd2, ← hy2, ← hd4, ← hy4]
    set s : ℝ := Real.sqrt 162 * y ^ 3
    have hs_nn : 0 ≤ s := by positivity
    have hs4 : s ^ 4 = 162 ^ 2 * (y ^ 4) ^ 3 := by
      dsimp only [s]
      have h162 : Real.sqrt 162 ^ 2 = 162 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 162 * y ^ 3) ^ 4 = (Real.sqrt 162 ^ 2) ^ 2 * (y ^ 4) ^ 3 := by ring
        _ = 162 ^ 2 * (y ^ 4) ^ 3 := by rw [h162]
    have halg : 2 * s * d ^ 3 ≤ 2 * d ^ 4 + (27 / 128 : ℝ) * s ^ 4 := by
      have hq : 0 ≤ (d - (3 / 4 : ℝ) * s) ^ 2 *
          (3 * d ^ 2 + 2 * d * ((3 / 4 : ℝ) * s) + ((3 / 4 : ℝ) * s) ^ 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    have hconst_le : (27 / 128 : ℝ) * 162 ^ 2 ≤ 6000 := by norm_num
    have hterm_eq : 2 * (Real.sqrt 162 * y * d * (d ^ 2 * y ^ 2)) = 2 * s * d ^ 3 := by
      dsimp only [s]; ring
    rw [hterm_eq]
    calc 2 * s * d ^ 3 ≤ 2 * d ^ 4 + (27 / 128 : ℝ) * s ^ 4 := halg
      _ = 2 * d ^ 4 + ((27 / 128 : ℝ) * 162 ^ 2) * (y ^ 4) ^ 3 := by rw [hs4]; ring
      _ ≤ 2 * d ^ 4 + 6000 * (y ^ 4) ^ 3 := by nlinarith [pow_nonneg (pow_nonneg hy_nn 4) 3]
  linarith

lemma enstrophy_rhs_bound {u : E3 → E3} {q : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    (hu_per : IsOnePeriodic u) (hq_per : IsOnePeriodic q)
    (hdiv : ∀ x : E3, ∇⬝ u x = 0) :
    let g_dt : J → E3 → ℝ := fun k x =>
      (Δ u x) k - (∑ j : J, comp j u x * pderiv j (comp k u) x) - pderiv k q x
    let Yval : ℝ := ∫ x in K3, ∑ k : J, ∑ i : J, pderiv i (comp k u) x ^ 2
    (∫ x in K3, 2 * ∑ k : J, ∑ i : J, pderiv i (comp k u) x * pderiv i (g_dt k) x) ≤
      6000 * Yval ^ 3 := by
  intro g_dt Yval
  have hg_dt_cd : ∀ k : J, ContDiff ℝ ∞ (g_dt k) := fun k => by
    have heq : g_dt k = fun x =>
        (∑ i : J, pderiv i (pderiv i (comp k u)) x) -
        (∑ j : J, comp j u x * pderiv j (comp k u) x) - pderiv k q x := funext fun x => by
      dsimp only [g_dt]
      rw [laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) x k]
    rw [heq]
    exact ((ContDiff.sum fun i _ => contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) i) i).sub
      (ContDiff.sum fun j _ => (contDiff_comp hu j).mul (contDiff_pderiv_infty (contDiff_comp hu k) j))).sub
      (contDiff_pderiv_infty hq k)
  have hg_dt_per : ∀ k : J, IsOnePeriodic (g_dt k) := fun k => by
    have heq : g_dt k = fun x =>
        (∑ i : J, pderiv i (pderiv i (comp k u)) x) -
        (∑ j : J, comp j u x * pderiv j (comp k u) x) - pderiv k q x := funext fun x => by
      dsimp only [g_dt]
      rw [laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) x k]
    rw [heq]
    exact isOnePeriodic_sub
      (isOnePeriodic_sub
        (isOnePeriodic_sum Finset.univ fun i _ =>
          isOnePeriodic_pderiv (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) i) i)
        (isOnePeriodic_sum Finset.univ fun j _ =>
          isOnePeriodic_mul (isOnePeriodic_comp hu_per j) (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) j)))
      (isOnePeriodic_pderiv hq_per k)
  have hlap_cont := continuous_laplacian hu
  have hIBP_Y : (∫ x in K3, 2 * ∑ k : J, ∑ i : J, pderiv i (comp k u) x * pderiv i (g_dt k) x) =
      -2 * ∫ x in K3, ∑ k : J, (Δ u x) k * g_dt k x := by
    rw [integral_const_mul,
      integral_finsetSum (f := fun k x => ∑ i : J, pderiv i (comp k u) x * pderiv i (g_dt k) x)
        Finset.univ fun k _ => integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun i _ =>
          (contDiff_pderiv_infty (contDiff_comp hu k) i).continuous.mul
            (contDiff_pderiv_infty (hg_dt_cd k) i).continuous)]
    have hterm_k : ∀ k : J,
        ∫ x in K3, (∑ i : J, pderiv i (comp k u) x * pderiv i (g_dt k) x) =
          -(∫ x in K3, (Δ u x) k * g_dt k x) := fun k => by
      rw [integral_finsetSum (f := fun i x => pderiv i (comp k u) x * pderiv i (g_dt k) x)
        Finset.univ fun i _ => integrableOn_K3_of_continuous
          ((contDiff_pderiv_infty (contDiff_comp hu k) i).continuous.mul
            (contDiff_pderiv_infty (hg_dt_cd k) i).continuous)]
      have hibp_i : ∀ i : J, ∫ x in K3, pderiv i (comp k u) x * pderiv i (g_dt k) x =
          -(∫ x in K3, pderiv i (pderiv i (comp k u)) x * g_dt k x) := fun i =>
        integral_K3_ibp (contDiff_pderiv_infty (contDiff_comp hu k) i) (hg_dt_cd k)
          (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) i) (hg_dt_per k) i
      simp_rw [hibp_i]
      rw [Finset.sum_neg_distrib,
        ← integral_finsetSum (f := fun i x => pderiv i (pderiv i (comp k u)) x * g_dt k x)
          Finset.univ fun i _ => integrableOn_K3_of_continuous
            ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) i) i).continuous.mul
              (hg_dt_cd k).continuous)]
      congr 1
      refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => ?_
      rw [laplacian_apply_eq_sum_pderiv2 (hu.of_le (le_infty 2)) x k, Finset.sum_mul]
    simp_rw [hterm_k]
    rw [Finset.sum_neg_distrib,
      ← integral_finsetSum (f := fun k x => (Δ u x) k * g_dt k x) Finset.univ fun k _ =>
        integrableOn_K3_of_continuous (((projE3 k).continuous.comp hlap_cont).mul (hg_dt_cd k).continuous)]
    ring
  rw [hIBP_Y]
  let c : J → ℝ := fun j => ∫ x in K3, comp j u x
  let w : J → E3 → ℝ := fun j x => comp j u x - c j
  have hw_cd : ∀ j : J, ContDiff ℝ ∞ (w j) := fun j => (contDiff_comp hu j).sub contDiff_const
  let T1 : E3 → ℝ := fun x => ‖Δ u x‖ ^ 2
  let T2 : E3 → ℝ := fun x => ∑ k : J, (Δ u x) k * (∑ j : J, w j x * pderiv j (comp k u) x)
  let T3 : E3 → ℝ := fun x => ∑ j : J, c j * (∑ k : J, (Δ u x) k * pderiv j (comp k u) x)
  let T4 : E3 → ℝ := fun x => ∑ k : J, (Δ u x) k * pderiv k q x
  have hT1 : IntegrableOn T1 K3 volume := integrableOn_K3_of_continuous (hlap_cont.norm.pow 2)
  have hT2 : IntegrableOn T2 K3 volume := integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun k _ =>
    ((projE3 k).continuous.comp hlap_cont).mul (continuous_finsetSum Finset.univ fun j _ =>
      (hw_cd j).continuous.mul (contDiff_pderiv_infty (contDiff_comp hu k) j).continuous))
  have hT3 : IntegrableOn T3 K3 volume := integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun j _ =>
    continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
      ((projE3 k).continuous.comp hlap_cont).mul (contDiff_pderiv_infty (contDiff_comp hu k) j).continuous))
  have hT4 : IntegrableOn T4 K3 volume := integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun k _ =>
    ((projE3 k).continuous.comp hlap_cont).mul (contDiff_pderiv_infty hq k).continuous)
  have hT12 : IntegrableOn (fun x => T1 x - T2 x) K3 volume := hT1.sub hT2
  have hT123 : IntegrableOn (fun x => (T1 x - T2 x) - T3 x) K3 volume := hT12.sub hT3
  have hrew : ∀ x : E3, ∑ k : J, (Δ u x) k * g_dt k x = ((T1 x - T2 x) - T3 x) - T4 x := fun x => by
    dsimp only [T1, T2, T3, T4, g_dt]
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    have hvc : ∀ j : J, comp j u x = w j x + c j := fun j => by dsimp only [w]; ring
    simp_rw [hvc]
    simp only [Fin.sum_univ_three]
    ring
  have hI3 : ∫ x in K3, T3 x = 0 := by
    dsimp only [T3]
    rw [integral_finsetSum (f := fun j x => c j * (∑ k : J, (Δ u x) k * pderiv j (comp k u) x))
      Finset.univ fun j _ => integrableOn_K3_of_continuous (continuous_const.mul
        (continuous_finsetSum Finset.univ fun k _ =>
          ((projE3 k).continuous.comp hlap_cont).mul (contDiff_pderiv_infty (contDiff_comp hu k) j).continuous))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_K3_laplacian_pderiv_eq_zero hu hu_per j, mul_zero]
  have hI4 : ∫ x in K3, T4 x = 0 := integral_K3_laplacian_grad_eq_zero hu hq hu_per hq_per hdiv
  have hsplit : -2 * (∫ x in K3, ∑ k : J, (Δ u x) k * g_dt k x) =
      -2 * (∫ x in K3, T1 x) + 2 * (∫ x in K3, T2 x) := by
    simp_rw [hrew]
    rw [integral_sub hT123 hT4, integral_sub hT12 hT3, integral_sub hT1 hT2, hI3, hI4]
    ring
  rw [hsplit]
  exact enstrophy_advection_bound hu hu_per

-- Section 5: Main theorem closing H1

theorem ns_periodic_enstrophy_main :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro u₀ _hu₀ T hT v p ⟨hns, hdiv, _hv0, hv, hp, hv_per, hp_per⟩
  intro K E Y
  change ∃ C > (0 : ℝ), ∀ t ∈ Ioo 0 T, HasDerivAt E (-2 * Y t) t ∧
    0 ≤ Y t ∧ DifferentiableAt ℝ Y t ∧ deriv Y t ≤ C * (Y t) ^ 3
  refine ⟨6000, by norm_num, fun t ht => ?_⟩
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ∀ s ∈ Ico 0 T, ContDiff ℝ ∞ (v · s) := fun s hs => contDiff_slice_space hv hs
  have hp_s : ∀ s ∈ Ico 0 T, ContDiff ℝ ∞ (p · s) := fun s hs => contDiff_slice_space hp hs
  have hY_eq : ∀ s ∈ Ico 0 T,
      Y s = ∫ x in K3, ∑ k : J, ∑ i : J, pderiv i (comp k (v · s)) x ^ 2 := fun s hs =>
    enstrophy_eq_dirichlet (hv_s s hs) (hv_per s hs)
  have hY_nn : 0 ≤ Y t := by
    rw [hY_eq t ht_ico]
    exact setIntegral_nonneg isCompact_K3.measurableSet fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdt_eq : ∀ (x : E3) (s : ℝ) (_hs : s ∈ Ioo 0 T) (k : J),
      deriv (fun r => v x r k) s =
        (Δ (v · s) x) k - (∑ j : J, comp j (v · s) x * pderiv j (comp k (v · s)) x) - pderiv k (p · s) x := by
    intro x s hs k
    have hs_ico : s ∈ Ico 0 T := Ioo_subset_Ico_self hs
    have hns_x := hns x s hs_ico
    have hdw : derivWithin (v x ·) (Ici 0) s = deriv (v x ·) s :=
      derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)
    have hdiff_s : DifferentiableAt ℝ (v x ·) s :=
      ((contDiffAt_uncurry_Ioo hv x hs).differentiableAt (by simp)).comp s
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hdt_k : (deriv (v x ·) s) k = deriv (fun r => v x r k) s :=
      ((projE3 k).hasFDerivAt.comp_hasDerivAt s hdiff_s.hasDerivAt).deriv.symm
    rw [hdw] at hns_x
    have hk := congrArg (fun u : E3 => u k) hns_x
    change (deriv (v x ·) s) k + (fderiv ℝ (v · s) x (v x s)) k =
      (Δ (v · s) x) k - gradient (p · s) x k at hk
    rw [hdt_k, fderiv_apply_comp ((hv_s s hs_ico).differentiable (by simp) x) (v x s) k,
      gradient_apply_eq_pderiv k] at hk
    dsimp only [comp]; linarith
  have hv_comp_cd : ∀ k : J, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => v q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hv
  -- Part 1: HasDerivAt E (-2 * Y t) t
  have hE_deriv : HasDerivAt E (-2 * Y t) t := by
    let F : E3 → ℝ → ℝ := fun x s => ‖v x s‖ ^ 2
    let F' : E3 → ℝ → ℝ := fun x s => 2 * ∑ k : J, v x s k * deriv (fun r => v x r k) s
    have hF_c : ContinuousOn (↿F) (univ ×ˢ Ioo 0 T) :=
      ((hv.mono (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)).continuousOn.norm).pow 2
    have hF'_c : ContinuousOn (↿F') (univ ×ˢ Ioo 0 T) :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ =>
        ((hv_comp_cd k).mono (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)).continuousOn.mul
          (continuousOn_deriv_uncurry (hv_comp_cd k)))
    have hd_pt : ∀ x : E3, ∀ s ∈ Ioo 0 T, HasDerivAt (F x) (F' x s) s := fun x s hs => by
      have hFeq : F x = fun r => ∑ k : J, (v x r k) ^ 2 := by
        ext r; dsimp only [F]; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      rw [hFeq]
      have hterm : ∀ k : J, HasDerivAt (fun r => (v x r k) ^ 2)
          (2 * v x s k * deriv (fun r => v x r k) s) s := fun k => by
        have hdk : DifferentiableAt ℝ (fun r => v x r k) s :=
          ((contDiffAt_uncurry_Ioo (hv_comp_cd k) x hs).differentiableAt (by simp)).comp s
            ((differentiableAt_const x).prodMk differentiableAt_id)
        exact (hdk.hasDerivAt.pow 2).congr_deriv (by ring)
      have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
      exact hsum.congr_deriv (by dsimp only [F']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
    have hE_raw := hasDerivAt_integral_K3 ht hF_c hF'_c hd_pt
    have hval : ∫ x in K3, F' x t = -2 * Y t := by
      have hdiv_t : ∀ x : E3, ∑ j : J, pderiv j (comp j (v · t)) x = 0 := fun x => by
        rw [← divergence_eq_sum_pderiv ((hv_s t ht_ico).differentiable (by simp) x)]
        exact hdiv x t ht_ico
      let A1 : E3 → ℝ := fun x => 2 * inner ℝ (v x t) (Δ (v · t) x)
      let A2 : E3 → ℝ := fun x => ∑ j : J, comp j (v · t) x * pderiv j (fun y => ∑ k : J, comp k (v · t) y ^ 2) x
      let A3 : E3 → ℝ := fun x => 2 * ∑ k : J, comp k (v · t) x * pderiv k (p · t) x
      have hterm_eq : ∀ x : E3, F' x t = (A1 x - A2 x) - A3 x := fun x => by
        dsimp only [F', A1, A2, A3]
        have hp_sq : ∀ j : J, pderiv j (fun y => ∑ k : J, comp k (v · t) y ^ 2) x =
            ∑ k : J, 2 * comp k (v · t) x * pderiv j (comp k (v · t)) x := fun j => by
          rw [pderiv_sum Finset.univ (fun k _ => ((contDiff_comp (hv_s t ht_ico) k).pow 2).differentiable (by simp) x) j]
          exact Finset.sum_congr rfl fun k _ => pderiv_sq ((contDiff_comp (hv_s t ht_ico) k).differentiable (by simp) x) j
        simp_rw [hdt_eq x t ht, hp_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simp only [Fin.sum_univ_three, comp]
        ring
      have hA1 : IntegrableOn A1 K3 volume :=
        integrableOn_K3_of_continuous (continuous_const.mul ((hv_s t ht_ico).continuous.inner (continuous_laplacian (hv_s t ht_ico))))
      have hA2 : IntegrableOn A2 K3 volume :=
        integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun j _ =>
          (contDiff_comp (hv_s t ht_ico) j).continuous.mul
            (contDiff_pderiv_infty (ContDiff.sum fun k _ => (contDiff_comp (hv_s t ht_ico) k).pow 2) j).continuous)
      have hA3 : IntegrableOn A3 K3 volume :=
        integrableOn_K3_of_continuous (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
          (contDiff_comp (hv_s t ht_ico) k).continuous.mul (contDiff_pderiv_infty (hp_s t ht_ico) k).continuous))
      have hA12 : IntegrableOn (fun x => A1 x - A2 x) K3 volume := hA1.sub hA2
      have hadv0 : ∫ x in K3, A2 x = 0 := by
        dsimp only [A2]
        rw [integral_finsetSum (f := fun j x => comp j (v · t) x *
          pderiv j (fun y => ∑ k : J, comp k (v · t) y ^ 2) x) Finset.univ fun j _ =>
          integrableOn_K3_of_continuous ((contDiff_comp (hv_s t ht_ico) j).continuous.mul
            (contDiff_pderiv_infty (ContDiff.sum fun k _ => (contDiff_comp (hv_s t ht_ico) k).pow 2) j).continuous)]
        have hibp_j : ∀ j : J, ∫ x in K3, comp j (v · t) x *
            pderiv j (fun y => ∑ k : J, comp k (v · t) y ^ 2) x =
            -(∫ x in K3, pderiv j (comp j (v · t)) x * (∑ k : J, comp k (v · t) x ^ 2)) := fun j =>
          integral_K3_ibp (contDiff_comp (hv_s t ht_ico) j)
            (ContDiff.sum fun k _ => (contDiff_comp (hv_s t ht_ico) k).pow 2)
            (isOnePeriodic_comp (hv_per t ht_ico) j)
            (fun y r => Finset.sum_congr rfl fun k _ => by simp only [comp, hv_per t ht_ico y r]) j
        simp_rw [hibp_j]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum (f := fun j x => pderiv j (comp j (v · t)) x *
          (∑ k : J, comp k (v · t) x ^ 2)) Finset.univ fun j _ =>
          integrableOn_K3_of_continuous ((contDiff_pderiv_infty (contDiff_comp (hv_s t ht_ico) j) j).continuous.mul
            (continuous_finsetSum Finset.univ fun k _ => (contDiff_comp (hv_s t ht_ico) k).continuous.pow 2))]
        have hz : ∀ x : E3, ∑ j : J, pderiv j (comp j (v · t)) x * (∑ k : J, comp k (v · t) x ^ 2) = 0 := fun x => by
          rw [← Finset.sum_mul, hdiv_t x, zero_mul]
        simp [hz]
      have hpres0 : ∫ x in K3, A3 x = 0 := by
        dsimp only [A3]
        rw [integral_const_mul,
          integral_finsetSum (f := fun k x => comp k (v · t) x * pderiv k (p · t) x) Finset.univ fun k _ =>
          integrableOn_K3_of_continuous ((contDiff_comp (hv_s t ht_ico) k).continuous.mul
            (contDiff_pderiv_infty (hp_s t ht_ico) k).continuous)]
        have hibp_k : ∀ k : J, ∫ x in K3, comp k (v · t) x * pderiv k (p · t) x =
            -(∫ x in K3, pderiv k (comp k (v · t)) x * p x t) := fun k =>
          integral_K3_ibp (contDiff_comp (hv_s t ht_ico) k) (hp_s t ht_ico)
            (isOnePeriodic_comp (hv_per t ht_ico) k) (hp_per t ht_ico) k
        simp_rw [hibp_k]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum (f := fun k x => pderiv k (comp k (v · t)) x * p x t)
          Finset.univ fun k _ => integrableOn_K3_of_continuous
            ((contDiff_pderiv_infty (contDiff_comp (hv_s t ht_ico) k) k).continuous.mul (hp_s t ht_ico).continuous)]
        have hz : ∀ x : E3, ∑ k : J, pderiv k (comp k (v · t)) x * p x t = 0 := fun x => by
          rw [← Finset.sum_mul, hdiv_t x, zero_mul]
        simp [hz]
      simp_rw [hterm_eq]
      rw [integral_sub hA12 hA3, integral_sub hA1 hA2, hadv0, hpres0]
      dsimp only [A1, Y]
      rw [integral_const_mul]
      change (2 * ∫ x in K3, inner ℝ (v x t) (Δ (v · t) x)) - 0 - 0 =
        -2 * -(∫ x in K3, inner ℝ (v x t) (Δ (v · t) x))
      ring
    rw [hval] at hE_raw
    exact hE_raw
  -- Part 2: HasDerivAt Y and cubic enstrophy bound
  have hY_hasDeriv : HasDerivAt Y
      (∫ x in K3, 2 * ∑ k : J, ∑ i : J,
        pderiv i (comp k (v · t)) x * pderiv i (fun y => deriv (fun r => v y r k) t) x) t := by
    let F : E3 → ℝ → ℝ := fun x s => ∑ k : J, ∑ i : J, pderiv i (comp k (v · s)) x ^ 2
    let F' : E3 → ℝ → ℝ := fun x s =>
      2 * ∑ k : J, ∑ i : J, pderiv i (comp k (v · s)) x *
        pderiv i (fun y => deriv (fun r => v y r k) s) x
    have hF_c : ContinuousOn (↿F) (univ ×ˢ Ioo 0 T) :=
      continuousOn_finsetSum Finset.univ fun k _ => continuousOn_finsetSum Finset.univ fun i _ =>
        (continuousOn_pderiv_uncurry (hv_comp_cd k) i).pow 2
    have hF'_c : ContinuousOn (↿F') (univ ×ˢ Ioo 0 T) := by
      refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ =>
        continuousOn_finsetSum Finset.univ fun i _ =>
          (continuousOn_pderiv_uncurry (hv_comp_cd k) i).mul ?_)
      have hcd_p := contDiffOn_pderiv_uncurry_Ioo (hv_comp_cd k) i
      have hopen : IsOpen ((univ : Set E3) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
      let ev : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))
      have hdt_p : ContinuousOn (fun q : E3 × ℝ =>
          fderiv ℝ (fun r : E3 × ℝ => pderiv i (comp k (v · r.2)) r.1) q ((0 : E3), (1 : ℝ)))
          (univ ×ˢ Ioo 0 T) :=
        fun q hq => (ev.continuous.continuousAt.comp
          ((hcd_p.contDiffAt (hopen.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
      refine hdt_p.congr fun q hq => ?_
      have hcomm := hasDerivAt_pderiv_comm (hv_comp_cd k) q.1 hq.2 i
      have hda : DifferentiableAt ℝ (fun r : E3 × ℝ => pderiv i (comp k (v · r.2)) r.1) q :=
        (hcd_p.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
      have hl : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : E3), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have h2 := (hda.hasFDerivAt.comp_hasDerivAt q.2 hl).deriv
      have h1 := hcomm.deriv
      simp only [Function.comp_def, comp] at h1 h2
      exact h1.symm.trans h2
    have hd_pt : ∀ x : E3, ∀ s ∈ Ioo 0 T, HasDerivAt (F x) (F' x s) s := fun x s hs => by
      have hterm : ∀ k : J, ∀ i : J,
          HasDerivAt (fun r => pderiv i (comp k (v · r)) x ^ 2)
            (2 * pderiv i (comp k (v · s)) x *
              pderiv i (fun y => deriv (fun r => v y r k) s) x) s := fun k i =>
        ((hasDerivAt_pderiv_comm (hv_comp_cd k) x hs i).pow 2).congr_deriv (by
          have hce : comp k (v · s) = fun y => v y s k := rfl
          rw [hce]; ring)
      have hsum : HasDerivAt (F x)
          (∑ k : J, ∑ i : J, 2 * pderiv i (comp k (v · s)) x *
            pderiv i (fun y => deriv (fun r => v y r k) s) x) s :=
        HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun i _ => hterm k i
      refine hsum.congr_deriv ?_
      dsimp only [F']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hraw := hasDerivAt_integral_K3 ht hF_c hF'_c hd_pt
    have heq_nhds : Y =ᶠ[𝓝 t] fun s => ∫ x in K3, F x s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hY_eq s (Ioo_subset_Ico_self hs)
    exact hraw.congr_of_eventuallyEq heq_nhds
  have hY_bound : deriv Y t ≤ 6000 * (Y t) ^ 3 := by
    rw [hY_hasDeriv.deriv, hY_eq t ht_ico]
    have hfn_eq : ∀ k : J, (fun y => deriv (fun r => v y r k) t) =
        fun y => (Δ (v · t) y) k - (∑ j : J, comp j (v · t) y * pderiv j (comp k (v · t)) y) -
          pderiv k (p · t) y := fun k => funext fun y => hdt_eq y t ht k
    simp_rw [hfn_eq]
    exact enstrophy_rhs_bound (hv_s t ht_ico) (hp_s t ht_ico) (hv_per t ht_ico) (hp_per t ht_ico)
      (fun x => hdiv x t ht_ico)
  exact ⟨hE_deriv, hY_nn, hY_hasDeriv.differentiableAt, hY_bound⟩

end
end OMA.P_NS_Periodic_Enstrophy

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1.H1 :=
  OMA.P_NS_Periodic_Enstrophy.ns_periodic_enstrophy_main
