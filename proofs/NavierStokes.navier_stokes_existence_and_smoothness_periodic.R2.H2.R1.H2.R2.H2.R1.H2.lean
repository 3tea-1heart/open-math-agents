import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
Step `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R2.H2.R1.H2`:
Second-derivative growth estimate `Z'(t) ≤ D * Y(t)^2 * Z(t)` for smooth 1-periodic
divergence-free solutions of 3D Navier-Stokes on `[0, 1]^3`, where
`Y(t) = -∫_K ⟨v, Δv⟩ = ∫_K |∇v|^2` and `Z(t) = 1 + ∫_K (‖v‖^2 + ‖Δv‖^2)`.

Proved via:
1. Elementary 3D periodic Poincare (`L2 ≤ 3 G2`), 3D Loomis-Whitney Sobolev (`L6 ≤ (√L2 + 4√G2)^6`),
   and `L4` interpolation (`∫_K g^4 ≤ 216 * √L2 * G2 * √G2`) from 1D FTC, Fubini, and Cauchy-Schwarz.
2. Periodic integration by parts on `K3 = [0, 1]^3` for Hessian norms (`∑ ‖∂_i ∂_j f‖_2^2 = ‖Δf‖_2^2`),
   pressure cancellation, transport cancellation, and `W'(t) = -2 D3 + N`.
3. Young inequality `4 c y^3 ≤ y^4 + 3 c^4` giving `W'(t) ≤ D * Y(t)^2 * W(t)` and hence
   `Z'(t) = -2 Y(t) + W'(t) ≤ D * Y(t)^2 * Z(t)`.
Credit: @benfavre
-/

namespace OMA.P_NS_Periodic_H2Growth

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology Metric
open scoped Laplacian BigOperators RealInnerProductSpace

noncomputable section

abbrev E3 := ℝ³
abbrev J := Fin 3

def e (i : J) : E3 := EuclideanSpace.single i (1 : ℝ)

def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

def K3 : Set E3 := {z : E3 | ∀ i : J, z i ∈ Icc (0 : ℝ) 1}

def I1 : Set ℝ := Icc (0 : ℝ) 1

def I2 : Set (ℝ × ℝ) := I1 ×ˢ I1

lemma mk3_eta (x : E3) : mk3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma e3_eq_sum (x : E3) : x = ∑ i : J, x i • e i := by
  ext j
  change x j = ∑ i : J, x i * (EuclideanSpace.single i (1 : ℝ) j)
  fin_cases j <;> simp [PiLp.single_apply]

lemma le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

def comp (k : J) (u : E3 → E3) (x : E3) : ℝ := u x k

def pderiv (i : J) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (e i)

def lapScalar (f : E3 → ℝ) (x : E3) : ℝ := ∑ i : J, pderiv i (pderiv i f) x

def projE3 (k : J) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

@[simp] lemma projE3_apply (k : J) (x : E3) : projE3 k x = x k := rfl

-- Section 1: Coordinate calculus, Laplacian, periodicity, and periodic IBP on K3

lemma contDiff_comp {n : WithTop ℕ∞} {u : E3 → E3} (hu : ContDiff ℝ n u) (k : J) :
    ContDiff ℝ n (comp k u) :=
  (projE3 k).contDiff.comp hu

lemma contDiff_pderiv_infty {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : J) :
    ContDiff ℝ ∞ (pderiv i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hf.fderiv_right (by simp))

lemma contDiff_lapScalar_infty {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lapScalar f) :=
  ContDiff.sum fun i _ => contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i

lemma pderiv_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : J) : pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  simp only [pderiv, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply]

lemma pderiv_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : J) : pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  simp only [pderiv, fderiv_fun_sub hf hg, FunLike.coe_sub, Pi.sub_apply]

lemma pderiv_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : J) : pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  simp only [pderiv, fderiv_fun_mul hf hg, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma pderiv_sq {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (i : J) :
    pderiv i (fun y => f y ^ 2) x = 2 * f x * pderiv i f x := by
  have heq : (fun y => f y ^ 2) = fun y => f y * f y := by ext y; ring
  rw [heq, pderiv_mul hf hf]; ring

lemma pderiv_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {x : E3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : J) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  simp only [pderiv, fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]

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

lemma lapScalar_add {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E3) :
    lapScalar (fun y => f y + g y) x = lapScalar f x + lapScalar g x := by
  unfold lapScalar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : pderiv i (fun y => f y + g y) = fun y => pderiv i f y + pderiv i g y :=
    funext fun y => pderiv_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) i
  rw [heq]
  exact pderiv_add ((contDiff_pderiv_infty hf i).differentiable (by simp) x)
    ((contDiff_pderiv_infty hg i).differentiable (by simp) x) i

lemma lapScalar_sub {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E3) :
    lapScalar (fun y => f y - g y) x = lapScalar f x - lapScalar g x := by
  unfold lapScalar
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : pderiv i (fun y => f y - g y) = fun y => pderiv i f y - pderiv i g y :=
    funext fun y => pderiv_sub (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) i
  rw [heq]
  exact pderiv_sub ((contDiff_pderiv_infty hf i).differentiable (by simp) x)
    ((contDiff_pderiv_infty hg i).differentiable (by simp) x) i

lemma lapScalar_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) (x : E3) :
    lapScalar (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, lapScalar (f a) x := by
  unfold lapScalar
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : pderiv i (fun y => ∑ a ∈ s, f a y) = fun y => ∑ a ∈ s, pderiv i (f a) y :=
    funext fun y => pderiv_sum s (fun a ha => (hf a ha).differentiable (by simp) y) i
  rw [heq]
  exact pderiv_sum s (fun a ha => (contDiff_pderiv_infty (hf a ha) i).differentiable (by simp) x) i

lemma lapScalar_mul {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E3) :
    lapScalar (fun y => f y * g y) x =
      lapScalar f x * g x + 2 * (∑ i : J, pderiv i f x * pderiv i g x) + f x * lapScalar g x := by
  unfold lapScalar
  have hterm : ∀ i : J, pderiv i (pderiv i (fun y => f y * g y)) x =
      pderiv i (pderiv i f) x * g x + 2 * (pderiv i f x * pderiv i g x) +
        f x * pderiv i (pderiv i g) x := fun i => by
    have h1 : pderiv i (fun y => f y * g y) = fun y => pderiv i f y * g y + f y * pderiv i g y :=
      funext fun y => pderiv_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) i
    rw [h1]
    have hda : DifferentiableAt ℝ (fun y => pderiv i f y * g y) x :=
      ((contDiff_pderiv_infty hf i).mul hg).differentiable (by simp) x
    have hdb : DifferentiableAt ℝ (fun y => f y * pderiv i g y) x :=
      (hf.mul (contDiff_pderiv_infty hg i)).differentiable (by simp) x
    rw [pderiv_add hda hdb i,
      pderiv_mul ((contDiff_pderiv_infty hf i).differentiable (by simp) x)
        (hg.differentiable (by simp) x) i,
      pderiv_mul (hf.differentiable (by simp) x)
        ((contDiff_pderiv_infty hg i).differentiable (by simp) x) i]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum]

lemma lapScalar_pderiv_comm {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : J) (x : E3) :
    lapScalar (pderiv j f) x = pderiv j (lapScalar f) x := by
  unfold lapScalar
  rw [pderiv_sum Finset.univ (fun i _ =>
    (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i).differentiable (by simp) x) j]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 : pderiv i (pderiv j f) = pderiv j (pderiv i f) :=
    funext fun y => pderiv_comm (hf.of_le (le_infty 2)) i j y
  rw [hc1]
  exact pderiv_comm ((contDiff_pderiv_infty hf i).of_le (le_infty 2)) i j x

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

lemma laplacian_apply_eq_lapScalar {u : E3 → E3} (hu : ContDiff ℝ 2 u) (x : E3) (k : J) :
    (Δ u x) k = lapScalar (comp k u) x := by
  unfold lapScalar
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

lemma isOnePeriodic_lapScalar {f : E3 → ℝ} (hf : IsOnePeriodic f) :
    IsOnePeriodic (lapScalar f) :=
  isOnePeriodic_sum Finset.univ fun i _ => isOnePeriodic_pderiv (isOnePeriodic_pderiv hf i) i

-- Measure-preserving cube splitting and periodic IBP on K3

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

lemma prod3Equiv_preimage_K3 : prod3Equiv ⁻¹' K3 = I1 ×ˢ I2 := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_preimage, K3, I1, I2, Set.mem_ofPred_eq, Set.mem_prod]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1', h2⟩ j; fin_cases j <;> simpa [prod3Equiv, mk3]

lemma isCompact_K3 : IsCompact K3 := by
  have himg : K3 = prod3Equiv '' (I1 ×ˢ I2) := by
    ext x
    constructor
    · intro hx; exact ⟨(x 0, (x 1, x 2)), ⟨hx 0, hx 1, hx 2⟩, mk3_eta x⟩
    · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩
      intro i; fin_cases i <;> simpa [prod3Equiv, mk3]
  rw [himg]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image prod3Equiv_continuous

lemma isCompact_I2 : IsCompact I2 := isCompact_Icc.prod isCompact_Icc

lemma volume_I1 : (volume : Measure ℝ) I1 = 1 := by
  simp [I1, Real.volume_Icc]

lemma volume_K3 : (volume : Measure E3) K3 = 1 := by
  rw [← prod3Equiv_measurePreserving.measure_preimage_emb prod3Equiv.measurableEmbedding K3,
    prod3Equiv_preimage_K3, I2, Measure.prod_prod, Measure.prod_prod, volume_I1, mul_one, mul_one]

lemma integrableOn_K3_of_continuous {f : E3 → ℝ} (hf : Continuous f) :
    IntegrableOn f K3 volume :=
  hf.continuousOn.integrableOn_compact isCompact_K3

lemma integrableOn_I1_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f I1 volume :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

lemma integrableOn_I2_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f I2 volume :=
  hf.continuousOn.integrableOn_compact isCompact_I2

lemma integral_I2_eq_prod {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ y in I2, f y = ∫ z1 in I1, ∫ z2 in I1, f (z1, z2) := by
  change ∫ y in I1 ×ˢ I1, f y ∂(volume.prod volume) = _
  rw [← Measure.prod_restrict]
  have hint : Integrable f ((volume.restrict I1).prod (volume.restrict I1)) := by
    rw [Measure.prod_restrict]; exact integrableOn_I2_of_continuous hf
  exact MeasureTheory.integral_prod f hint

lemma integral_I2_eq_prod_symm {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ y in I2, f y = ∫ z2 in I1, ∫ z1 in I1, f (z1, z2) := by
  change ∫ y in I1 ×ˢ I1, f y ∂(volume.prod volume) = _
  rw [← Measure.prod_restrict]
  have hint : Integrable f ((volume.restrict I1).prod (volume.restrict I1)) := by
    rw [Measure.prod_restrict]; exact integrableOn_I2_of_continuous hf
  exact MeasureTheory.integral_prod_symm f hint

lemma integral_I2_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ y in I2, f (y.2, y.1) = ∫ y in I2, f y := by
  rw [integral_I2_eq_prod (f := fun y => f (y.2, y.1)) (hf.comp continuous_swap),
    integral_I2_eq_prod_symm hf]

lemma integral_K3_eq_fubini {f : E3 → ℝ} (hf : Continuous f) :
    ∫ x in K3, f x = ∫ y in I2, ∫ s in I1, f (mk3 s y.1 y.2) := by
  have h1 : ∫ x in K3, f x =
      ∫ p in (I1 ×ˢ I2), f (prod3Equiv p) ∂(volume.prod (volume.prod volume)) := by
    rw [← prod3Equiv_preimage_K3]
    exact (prod3Equiv_measurePreserving.setIntegral_preimage_emb
      prod3Equiv.measurableEmbedding f K3).symm
  rw [h1, ← Measure.prod_restrict]
  have hint : Integrable (fun p : ℝ × (ℝ × ℝ) => f (prod3Equiv p))
      ((volume.restrict I1).prod ((volume.prod volume).restrict I2)) := by
    rw [Measure.prod_restrict]
    exact (hf.comp prod3Equiv_continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_I2)
  exact MeasureTheory.integral_prod_symm _ hint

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

lemma integral_K3_comp_swap0 (i : J) (f : E3 → ℝ) :
    ∫ x in K3, f (swap0 i x) = ∫ x in K3, f x := by
  have hmp := (swap0 i).measurePreserving.setIntegral_preimage_emb
    (swap0 i).toHomeomorph.toMeasurableEquiv.measurableEmbedding f K3
  rw [swap0_preimage_K3] at hmp
  exact hmp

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
    rw [← integral_K3_comp_swap0 i (pderiv i f)]
    refine setIntegral_congr_fun isCompact_K3.measurableSet fun y _ => (hp_eq y).symm
  rw [h1, integral_K3_eq_fubini (contDiff_pderiv_infty hg_cd 0).continuous]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  let h : ℝ → ℝ := fun s => g (mk3 s q.1 q.2)
  have hline : ∀ s : ℝ, mk3 s q.1 q.2 = mk3 0 q.1 q.2 + s • e 0 := fun s => by
    ext j; fin_cases j <;> simp [mk3, e]
  have hh_cd : ContDiff ℝ ∞ h := hg_cd.comp (by
    have heq : (fun s : ℝ => mk3 s q.1 q.2) = fun s => mk3 0 q.1 q.2 + s • e 0 := funext hline
    rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
  have hderiv_eq : ∀ s : ℝ, pderiv 0 g (mk3 s q.1 q.2) = deriv h s := fun s => by
    have hfd := hasDerivAt_line_pderiv (x := mk3 0 q.1 q.2) (i := 0) (t := s)
      (hg_cd.differentiable (by simp) (mk3 0 q.1 q.2 + s • e 0))
    have hcon : (fun r : ℝ => g (mk3 0 q.1 q.2 + r • e 0)) = h := by
      ext r; change g (mk3 0 q.1 q.2 + r • e 0) = g (mk3 r q.1 q.2); rw [← hline r]
    rw [hcon] at hfd
    rw [hline s, hfd.deriv]
  simp_rw [hderiv_eq]
  rw [I1, MeasureTheory.integral_Icc_eq_integral_Ioc,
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

lemma integral_K3_lapScalar_eq_zero {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f) :
    ∫ x in K3, lapScalar f x = 0 := by
  unfold lapScalar
  rw [integral_finsetSum (f := fun i x => pderiv i (pderiv i f) x) Finset.univ fun i _ =>
    integrableOn_K3_of_continuous (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i).continuous]
  exact Finset.sum_eq_zero fun i _ =>
    integral_K3_pderiv_eq_zero (contDiff_pderiv_infty hf i) (isOnePeriodic_pderiv hper i) i

lemma integral_K3_mul_lapScalar {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f) :
    ∫ x in K3, f x * lapScalar f x = -(∫ x in K3, ∑ i : J, pderiv i f x ^ 2) := by
  have hrew : (fun x => f x * lapScalar f x) = fun x => ∑ i : J, f x * pderiv i (pderiv i f) x :=
    funext fun x => by unfold lapScalar; rw [Finset.mul_sum]
  rw [hrew,
    integral_finsetSum (f := fun i x => f x * pderiv i (pderiv i f) x) Finset.univ fun i _ =>
      integrableOn_K3_of_continuous (hf.continuous.mul
        (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i).continuous),
    integral_finsetSum (f := fun i x => pderiv i f x ^ 2) Finset.univ fun i _ =>
      integrableOn_K3_of_continuous ((contDiff_pderiv_infty hf i).continuous.pow 2),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hibp := integral_K3_ibp hf (contDiff_pderiv_infty hf i) hper (isOnePeriodic_pderiv hper i) i
  have hsq : (fun x => pderiv i f x * pderiv i f x) = fun x => pderiv i f x ^ 2 := by ext x; ring
  rw [hsq] at hibp
  exact hibp

lemma integral_K3_hessian_eq_lapScalar_sq {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f) :
    ∑ i : J, ∑ j : J, ∫ x in K3, pderiv i (pderiv j f) x ^ 2 = ∫ x in K3, lapScalar f x ^ 2 := by
  have hlap_sq : (fun x => lapScalar f x ^ 2) =
      fun x => ∑ i : J, ∑ j : J, pderiv i (pderiv i f) x * pderiv j (pderiv j f) x :=
    funext fun x => by
      unfold lapScalar
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hlap_sq,
    integral_finsetSum (f := fun i x => ∑ j : J, pderiv i (pderiv i f) x * pderiv j (pderiv j f) x)
      Finset.univ fun i _ => integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun j _ =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty hf j) j).continuous)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (f := fun j x => pderiv i (pderiv i f) x * pderiv j (pderiv j f) x)
    Finset.univ fun j _ => integrableOn_K3_of_continuous
      ((contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i).continuous.mul
        (contDiff_pderiv_infty (contDiff_pderiv_infty hf j) j).continuous)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := integral_K3_ibp (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i)
    (contDiff_pderiv_infty hf j)
    (isOnePeriodic_pderiv (isOnePeriodic_pderiv hper i) i)
    (isOnePeriodic_pderiv hper j) j
  have h2 := integral_K3_ibp (contDiff_pderiv_infty hf i)
    (contDiff_pderiv_infty (contDiff_pderiv_infty hf j) i)
    (isOnePeriodic_pderiv hper i)
    (isOnePeriodic_pderiv (isOnePeriodic_pderiv hper j) i) i
  have hcomm1 : ∀ x : E3, pderiv j (pderiv i (pderiv i f)) x = pderiv i (pderiv j (pderiv i f)) x :=
    fun x => pderiv_comm ((contDiff_pderiv_infty hf i).of_le (le_infty 2)) j i x
  have hcomm2 : ∀ x : E3, pderiv j (pderiv i f) x = pderiv i (pderiv j f) x :=
    fun x => pderiv_comm (hf.of_le (le_infty 2)) j i x
  have hcomm3 : ∀ x : E3, pderiv i (pderiv i (pderiv j f)) x =
      pderiv j (pderiv i (pderiv i f)) x := fun x => by
    rw [hcomm1 x]
    have : pderiv j (pderiv i f) = pderiv i (pderiv j f) := funext hcomm2
    rw [this]
  have h3 := integral_K3_ibp (contDiff_pderiv_infty hf j)
    (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i)
    (isOnePeriodic_pderiv hper j)
    (isOnePeriodic_pderiv (isOnePeriodic_pderiv hper i) i) j
  -- Direct two-step IBP:
  -- ∫ (∂_i ∂_i f)(∂_j ∂_j f) = -∫ (∂_j ∂_i ∂_i f)(∂_j f) = -∫ (∂_i ∂_i ∂_j f)(∂_j f) = ∫ (∂_i ∂_j f)^2
  have hstep1 : ∫ x in K3, pderiv i (pderiv i f) x * pderiv j (pderiv j f) x =
      -(∫ x in K3, pderiv i (pderiv i (pderiv j f)) x * pderiv j f x) := by
    rw [h1]
    congr 1
    refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => by rw [hcomm3 x]
  have hstep2 : ∫ x in K3, pderiv i (pderiv i (pderiv j f)) x * pderiv j f x =
      -(∫ x in K3, pderiv i (pderiv j f) x ^ 2) := by
    have hibp := integral_K3_ibp (contDiff_pderiv_infty hf j)
      (contDiff_pderiv_infty (contDiff_pderiv_infty hf j) i)
      (isOnePeriodic_pderiv hper j)
      (isOnePeriodic_pderiv (isOnePeriodic_pderiv hper j) i) i
    have hmul : (fun x => pderiv i (pderiv j f) x * pderiv i (pderiv j f) x) =
        fun x => pderiv i (pderiv j f) x ^ 2 := by ext x; ring
    have hcomm_mul : (fun x => pderiv i (pderiv i (pderiv j f)) x * pderiv j f x) =
        fun x => pderiv j f x * pderiv i (pderiv i (pderiv j f)) x := by ext x; ring
    rw [hcomm_mul, hibp, hmul]
  rw [hstep1, hstep2, neg_neg]

-- Section 2: Elementary 3D periodic Poincare, Loomis-Whitney Sobolev L^6, and L^4 interpolation

lemma integral_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hA2 : Integrable (fun x => A x ^ 2) μ)
    (hB2 : Integrable (fun x => B x ^ 2) μ)
    (hAB : Integrable (fun x => A x * B x) μ)
    (hAnn : ∀ x, 0 ≤ A x) (hBnn : ∀ x, 0 ≤ B x) :
    ∫ x, A x * B x ∂μ ≤ Real.sqrt (∫ x, A x ^ 2 ∂μ) * Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  set D2 : ℝ := ∫ x, A x ^ 2 ∂μ
  set Y2 : ℝ := ∫ x, B x ^ 2 ∂μ
  set I : ℝ := ∫ x, A x * B x ∂μ
  have hD2_nn : 0 ≤ D2 := integral_nonneg fun _ => sq_nonneg _
  have hY2_nn : 0 ≤ Y2 := integral_nonneg fun _ => sq_nonneg _
  have hI_nn : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hAnn x) (hBnn x)
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * D2 - 2 * r * I + Y2 := fun r => by
    have h0 : 0 ≤ ∫ x, (r * A x - B x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (r * A x - B x) ^ 2) =
        fun x => (r ^ 2 * A x ^ 2 - 2 * r * (A x * B x)) + B x ^ 2 := by ext x; ring
    have hint1 : Integrable (fun x => r ^ 2 * A x ^ 2) μ := hA2.const_mul (r ^ 2)
    have hint2 : Integrable (fun x => 2 * r * (A x * B x)) μ := hAB.const_mul (2 * r)
    have hint12 : Integrable (fun x => r ^ 2 * A x ^ 2 - 2 * r * (A x * B x)) μ := hint1.sub hint2
    rw [hexp, integral_add hint12 hB2, integral_sub hint1 hint2,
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

lemma sq_integral_le_integral_sq_I1 {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ s in I1, h s) ^ 2 ≤ ∫ s in I1, h s ^ 2 := by
  have h1 : |∫ s in I1, h s| ≤ ∫ s in I1, |h s| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := h) (μ := volume.restrict I1)
  have hcs := integral_cauchy_schwarz (μ := volume.restrict I1)
    (A := fun _ => (1 : ℝ)) (B := fun s => |h s|)
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
    ((hh.abs.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul hh.abs).continuousOn.integrableOn_compact isCompact_Icc)
    (fun _ => zero_le_one) (fun _ => abs_nonneg _)
  have hvol1 : ∫ _ : ℝ in I1, (1 : ℝ) ^ 2 = 1 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1]; norm_num
  have hsq_abs : (fun s => |h s| ^ 2) = fun s => h s ^ 2 := funext fun s => sq_abs (h s)
  have hone_mul : (fun s => (1 : ℝ) * |h s|) = fun s => |h s| := funext fun s => one_mul _
  rw [hvol1, Real.sqrt_one, one_mul, hsq_abs, hone_mul] at hcs
  have hle : |∫ s in I1, h s| ≤ Real.sqrt (∫ s in I1, h s ^ 2) := h1.trans hcs
  have hnn : 0 ≤ ∫ s in I1, h s ^ 2 :=
    setIntegral_nonneg isCompact_Icc.measurableSet fun _ _ => sq_nonneg _
  calc (∫ s in I1, h s) ^ 2 = |∫ s in I1, h s| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (∫ s in I1, h s ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = ∫ s in I1, h s ^ 2 := Real.sq_sqrt hnn

lemma continuous_integral_I1 {β : Type*} [TopologicalSpace β]
    {H : ℝ × β → ℝ} (hH : Continuous H) :
    Continuous (fun y : β => ∫ s in I1, H (s, y)) := by
  have heq : (fun y : β => ∫ s in I1, H (s, y)) = fun y => ∫ s in (0 : ℝ)..1, H (s, y) :=
    funext fun y => by
      rw [I1, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y s => H (s, y)) (hH.comp continuous_swap) 0 1

lemma ftc_abs_sub_le_I1 {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {a b : ℝ}
    (ha : a ∈ I1) (hb : b ∈ I1) :
    |h b - h a| ≤ ∫ r in I1, |deriv h r| := by
  have hftc : h b - h a = ∫ r in a..b, deriv h r :=
    (intervalIntegral.integral_deriv_eq_sub
      (fun r _ => hh.differentiable (by simp) r)
      ((hh.continuous_deriv (by simp)).intervalIntegrable a b)).symm
  rw [hftc]
  have hstep : ∀ u v : ℝ, u ∈ I1 → v ∈ I1 → u ≤ v →
      |∫ r in u..v, deriv h r| ≤ ∫ r in I1, |deriv h r| := fun u v hu hv huv => by
    rw [intervalIntegral.integral_of_le huv]
    have h1 : |∫ r in Ioc u v, deriv h r| ≤ ∫ r in Ioc u v, |deriv h r| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (f := deriv h) (μ := volume.restrict (Ioc u v))
    have hsub : Ioc u v ⊆ I1 := fun r hr => ⟨hu.1.trans (le_of_lt hr.1), hr.2.trans hv.2⟩
    have h2 : ∫ r in Ioc u v, |deriv h r| ≤ ∫ r in I1, |deriv h r| :=
      setIntegral_mono_set
        ((hh.continuous_deriv (by simp)).abs.continuousOn.integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall hsub)
    exact h1.trans h2
  rcases le_total a b with hab | hba
  · exact hstep a b ha hb hab
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact hstep b a hb ha hba

lemma ftc_line_abs_sub_le {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {x0 s : ℝ}
    (hx0 : x0 ∈ I1) (hs : s ∈ I1) (q : ℝ × ℝ) :
    |g (mk3 x0 q.1 q.2) - g (mk3 s q.1 q.2)| ≤
      ∫ r in I1, |pderiv 0 g (mk3 r q.1 q.2)| := by
  let h : ℝ → ℝ := fun r => g (mk3 r q.1 q.2)
  have hline : ∀ r : ℝ, mk3 r q.1 q.2 = mk3 0 q.1 q.2 + r • e 0 := fun r => by
    ext j; fin_cases j <;> simp [mk3, e]
  have hh_cd : ContDiff ℝ ∞ h := hg.comp (by
    have heq : (fun r : ℝ => mk3 r q.1 q.2) = fun r => mk3 0 q.1 q.2 + r • e 0 := funext hline
    rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
  have hderiv_eq : ∀ r : ℝ, deriv h r = pderiv 0 g (mk3 r q.1 q.2) := fun r => by
    have hfd := hasDerivAt_line_pderiv (x := mk3 0 q.1 q.2) (i := 0) (t := r)
      (hg.differentiable (by simp) (mk3 0 q.1 q.2 + r • e 0))
    have hcon : (fun s' : ℝ => g (mk3 0 q.1 q.2 + s' • e 0)) = h := by
      ext s'; change g (mk3 0 q.1 q.2 + s' • e 0) = g (mk3 s' q.1 q.2); rw [← hline s']
    rw [hcon] at hfd
    rw [hline r, hfd.deriv]
  simpa [h, hderiv_eq] using ftc_abs_sub_le_I1 hh_cd hs hx0

lemma slice_bound_pow4 {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {x0 : ℝ} (hx0 : x0 ∈ I1) (q : ℝ × ℝ) :
    g (mk3 x0 q.1 q.2) ^ 4 ≤
      ∫ s in I1, (g (mk3 s q.1 q.2) ^ 4 + 4 * |g (mk3 s q.1 q.2)| ^ 3 * |pderiv 0 g (mk3 s q.1 q.2)|) := by
  have hg4 : ContDiff ℝ ∞ (fun y => g y ^ 4) := hg.pow 4
  have hp4 : ∀ y : E3, pderiv 0 (fun z => g z ^ 4) y = 4 * g y ^ 3 * pderiv 0 g y := fun y => by
    have hline : HasDerivAt (fun s : ℝ => g (y + s • e 0) ^ 4)
        (4 * g (y + (0 : ℝ) • e 0) ^ 3 * pderiv 0 g (y + (0 : ℝ) • e 0)) 0 := by
      have h1 := hasDerivAt_line_pderiv (x := y) (i := 0) (t := 0)
        (hg.differentiable (by simp) (y + (0 : ℝ) • e 0))
      exact (h1.pow 4).congr_deriv (by ring)
    have h2 := hasDerivAt_line_pderiv (f := fun z => g z ^ 4) (x := y) (i := 0) (t := 0)
      (hg4.differentiable (by simp) (y + (0 : ℝ) • e 0))
    have hu := h2.unique hline
    simpa using hu
  have hpt : ∀ s ∈ I1, g (mk3 x0 q.1 q.2) ^ 4 ≤
      g (mk3 s q.1 q.2) ^ 4 +
        ∫ r in I1, 4 * |g (mk3 r q.1 q.2)| ^ 3 * |pderiv 0 g (mk3 r q.1 q.2)| := fun s hs => by
    have hftc := ftc_line_abs_sub_le hg4 hx0 hs q
    have habs : ∀ r : ℝ, |pderiv 0 (fun z => g z ^ 4) (mk3 r q.1 q.2)| =
        4 * |g (mk3 r q.1 q.2)| ^ 3 * |pderiv 0 g (mk3 r q.1 q.2)| := fun r => by
      rw [hp4, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    simp_rw [habs] at hftc
    have hle := le_abs_self (g (mk3 x0 q.1 q.2) ^ 4 - g (mk3 s q.1 q.2) ^ 4)
    linarith
  have hcont_line : Continuous (fun s : ℝ => mk3 s q.1 q.2) :=
    prod3Equiv_continuous.comp (continuous_id.prodMk continuous_const)
  have hint_g4 : IntegrableOn (fun s => g (mk3 s q.1 q.2) ^ 4) I1 volume :=
    ((hg.continuous.comp hcont_line).pow 4).continuousOn.integrableOn_compact isCompact_Icc
  have hint_rest : IntegrableOn
      (fun s => 4 * |g (mk3 s q.1 q.2)| ^ 3 * |pderiv 0 g (mk3 s q.1 q.2)|) I1 volume :=
    (((continuous_const.mul ((hg.continuous.comp hcont_line).abs.pow 3)).mul
      ((contDiff_pderiv_infty hg 0).continuous.comp hcont_line).abs)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hconst_int : ∫ _s in I1, g (mk3 x0 q.1 q.2) ^ 4 = g (mk3 x0 q.1 q.2) ^ 4 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul]
  have hconst_int2 :
      ∫ _s in I1, (∫ r in I1, 4 * |g (mk3 r q.1 q.2)| ^ 3 * |pderiv 0 g (mk3 r q.1 q.2)|) =
      ∫ r in I1, 4 * |g (mk3 r q.1 q.2)| ^ 3 * |pderiv 0 g (mk3 r q.1 q.2)| := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul]
  have hmono : ∫ _s in I1, g (mk3 x0 q.1 q.2) ^ 4 ≤
      ∫ s in I1, (g (mk3 s q.1 q.2) ^ 4 +
        ∫ r in I1, 4 * |g (mk3 r q.1 q.2)| ^ 3 * |pderiv 0 g (mk3 r q.1 q.2)|) :=
    setIntegral_mono_on
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      (hint_g4.add (continuous_const.continuousOn.integrableOn_compact isCompact_Icc))
      isCompact_Icc.measurableSet hpt
  rw [hconst_int, integral_add hint_g4 (continuous_const.continuousOn.integrableOn_compact isCompact_Icc),
    hconst_int2, ← integral_add hint_g4 hint_rest] at hmono
  exact hmono

lemma loomis_whitney_3d {f0 f1 f2 : ℝ × ℝ → ℝ}
    (hf0 : Continuous f0) (hf1 : Continuous f1) (hf2 : Continuous f2)
    (h0nn : ∀ y, 0 ≤ f0 y) (h1nn : ∀ y, 0 ≤ f1 y) (h2nn : ∀ y, 0 ≤ f2 y) :
    ∫ x in K3, Real.sqrt (f0 (x 1, x 2)) * Real.sqrt (f1 (x 0, x 2)) * Real.sqrt (f2 (x 0, x 1)) ≤
      Real.sqrt (∫ y in I2, f0 y) * Real.sqrt (∫ y in I2, f1 y) * Real.sqrt (∫ y in I2, f2 y) := by
  have hcont_tot : Continuous (fun x : E3 =>
      Real.sqrt (f0 (x 1, x 2)) * Real.sqrt (f1 (x 0, x 2)) * Real.sqrt (f2 (x 0, x 1))) :=
    (((hf0.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).sqrt).mul
      ((hf1.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).sqrt)).mul
      ((hf2.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 1))).sqrt)
  rw [integral_K3_eq_fubini hcont_tot]
  let g1 : ℝ → ℝ := fun z2 => ∫ x0 in I1, f1 (x0, z2)
  let g2 : ℝ → ℝ := fun z1 => ∫ x0 in I1, f2 (x0, z1)
  have hg1_c : Continuous g1 := continuous_integral_I1 hf1
  have hg2_c : Continuous g2 := continuous_integral_I1 hf2
  have hg1_nn : ∀ z2, 0 ≤ g1 z2 := fun z2 =>
    setIntegral_nonneg isCompact_Icc.measurableSet fun _ _ => h1nn _
  have hg2_nn : ∀ z1, 0 ≤ g2 z1 := fun z1 =>
    setIntegral_nonneg isCompact_Icc.measurableSet fun _ _ => h2nn _
  have hinner : ∀ y : ℝ × ℝ,
      ∫ s in I1, Real.sqrt (f0 (mk3 s y.1 y.2 1, mk3 s y.1 y.2 2)) *
          Real.sqrt (f1 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 2)) *
          Real.sqrt (f2 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 1)) ≤
        Real.sqrt (f0 y) * Real.sqrt (g1 y.2 * g2 y.1) := fun y => by
    have hrew : (fun s : ℝ => Real.sqrt (f0 (mk3 s y.1 y.2 1, mk3 s y.1 y.2 2)) *
          Real.sqrt (f1 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 2)) *
          Real.sqrt (f2 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 1))) =
        fun s => Real.sqrt (f0 y) * (Real.sqrt (f1 (s, y.2)) * Real.sqrt (f2 (s, y.1))) :=
      funext fun s => by simp [mk3, mul_assoc]
    rw [hrew, integral_const_mul, Real.sqrt_mul (hg1_nn y.2)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hcs := integral_cauchy_schwarz (μ := volume.restrict I1)
      (A := fun s => Real.sqrt (f1 (s, y.2)))
      (B := fun s => Real.sqrt (f2 (s, y.1)))
      ((((hf1.comp (continuous_id.prodMk continuous_const)).sqrt).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      ((((hf2.comp (continuous_id.prodMk continuous_const)).sqrt).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      ((((hf1.comp (continuous_id.prodMk continuous_const)).sqrt).mul
        ((hf2.comp (continuous_id.prodMk continuous_const)).sqrt)).continuousOn.integrableOn_compact isCompact_Icc)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    have hsq1 : (fun s => Real.sqrt (f1 (s, y.2)) ^ 2) = fun s => f1 (s, y.2) :=
      funext fun s => Real.sq_sqrt (h1nn _)
    have hsq2 : (fun s => Real.sqrt (f2 (s, y.1)) ^ 2) = fun s => f2 (s, y.1) :=
      funext fun s => Real.sq_sqrt (h2nn _)
    rw [hsq1, hsq2] at hcs
    exact hcs
  have houter_c : Continuous (fun y : ℝ × ℝ => ∫ s in I1,
      Real.sqrt (f0 (mk3 s y.1 y.2 1, mk3 s y.1 y.2 2)) *
      Real.sqrt (f1 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 2)) *
      Real.sqrt (f2 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 1))) :=
    continuous_integral_I1 (hcont_tot.comp prod3Equiv_continuous)
  have hstep1 : (∫ y in I2, ∫ s in I1,
      Real.sqrt (f0 (mk3 s y.1 y.2 1, mk3 s y.1 y.2 2)) *
      Real.sqrt (f1 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 2)) *
      Real.sqrt (f2 (mk3 s y.1 y.2 0, mk3 s y.1 y.2 1))) ≤
      ∫ y in I2, Real.sqrt (f0 y) * Real.sqrt (g1 y.2 * g2 y.1) :=
    setIntegral_mono_on
      (houter_c.continuousOn.integrableOn_compact isCompact_I2)
      ((hf0.sqrt.mul ((hg1_c.comp continuous_snd).mul (hg2_c.comp continuous_fst)).sqrt).continuousOn.integrableOn_compact isCompact_I2)
      isCompact_I2.measurableSet (fun y _ => hinner y)
  have hcs2 := integral_cauchy_schwarz (μ := volume.restrict I2)
    (A := fun y => Real.sqrt (f0 y))
    (B := fun y => Real.sqrt (g1 y.2 * g2 y.1))
    (integrableOn_I2_of_continuous (hf0.sqrt.pow 2))
    (integrableOn_I2_of_continuous (((hg1_c.comp continuous_snd).mul (hg2_c.comp continuous_fst)).sqrt.pow 2))
    (integrableOn_I2_of_continuous (hf0.sqrt.mul ((hg1_c.comp continuous_snd).mul (hg2_c.comp continuous_fst)).sqrt))
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  have hsq0 : (fun y => Real.sqrt (f0 y) ^ 2) = f0 := funext fun y => Real.sq_sqrt (h0nn y)
  have hsq12 : (fun y : ℝ × ℝ => Real.sqrt (g1 y.2 * g2 y.1) ^ 2) = fun y => g1 y.2 * g2 y.1 :=
    funext fun y => Real.sq_sqrt (mul_nonneg (hg1_nn y.2) (hg2_nn y.1))
  rw [hsq0, hsq12] at hcs2
  have hprod : ∫ y in I2, g1 y.2 * g2 y.1 = (∫ y in I2, f1 y) * (∫ y in I2, f2 y) := by
    have hsplit : ∫ y in I2, g1 y.2 * g2 y.1 = (∫ z1 in I1, g2 z1) * (∫ z2 in I1, g1 z2) := by
      have hcomm : (fun y : ℝ × ℝ => g1 y.2 * g2 y.1) = fun y => g2 y.1 * g1 y.2 := by
        ext y; ring
      rw [hcomm, integral_I2_eq_prod (f := fun y => g2 y.1 * g1 y.2)
        ((hg2_c.comp continuous_fst).mul (hg1_c.comp continuous_snd))]
      simp_rw [integral_const_mul]
      rw [integral_mul_const]
    have hI2_f1 : ∫ z2 in I1, g1 z2 = ∫ y in I2, f1 y := (integral_I2_eq_prod_symm hf1).symm
    have hI2_f2 : ∫ z1 in I1, g2 z1 = ∫ y in I2, f2 y := (integral_I2_eq_prod_symm hf2).symm
    rw [hsplit, hI2_f1, hI2_f2, mul_comm]
  rw [hprod, Real.sqrt_mul (setIntegral_nonneg isCompact_I2.measurableSet fun _ _ => h1nn _)] at hcs2
  calc _ ≤ ∫ y in I2, Real.sqrt (f0 y) * Real.sqrt (g1 y.2 * g2 y.1) := hstep1
    _ ≤ Real.sqrt (∫ y in I2, f0 y) * (Real.sqrt (∫ y in I2, f1 y) * Real.sqrt (∫ y in I2, f2 y)) := hcs2
    _ = Real.sqrt (∫ y in I2, f0 y) * Real.sqrt (∫ y in I2, f1 y) * Real.sqrt (∫ y in I2, f2 y) := by ring

lemma periodic_sobolev_L6 {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    let L2 : ℝ := ∫ x in K3, g x ^ 2;
    let G2 : ℝ := ∫ x in K3, ∑ i : J, pderiv i g x ^ 2;
    ∫ x in K3, g x ^ 6 ≤ (Real.sqrt L2 + 4 * Real.sqrt G2) ^ 6 := by
  intro L2 G2
  set L6 : ℝ := ∫ x in K3, g x ^ 6
  have hL6_nn : 0 ≤ L6 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => by positivity
  have hL2_nn : 0 ≤ L2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hG2_nn : 0 ≤ G2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  set M : ℝ := Real.sqrt L2 + 4 * Real.sqrt G2
  have hM_nn : 0 ≤ M := by positivity
  -- Construct f0, f1, f2 via swap0
  let B : (E3 → ℝ) → ℝ × ℝ → ℝ := fun h y =>
    ∫ s in I1, (h (mk3 s y.1 y.2) ^ 4 + 4 * |h (mk3 s y.1 y.2)| ^ 3 * |pderiv 0 h (mk3 s y.1 y.2)|)
  let g1 : E3 → ℝ := fun x => g (swap0 1 x)
  let g2 : E3 → ℝ := fun x => g (swap0 2 x)
  have hg1_cd : ContDiff ℝ ∞ g1 := hg.comp (swap0 1).contDiff
  have hg2_cd : ContDiff ℝ ∞ g2 := hg.comp (swap0 2).contDiff
  let f0 : ℝ × ℝ → ℝ := B g
  let f1 : ℝ × ℝ → ℝ := B g1
  let f2 : ℝ × ℝ → ℝ := fun y => B g2 (y.2, y.1)
  have hB_cont : ∀ h : E3 → ℝ, ContDiff ℝ ∞ h → Continuous (B h) := fun h hh =>
    continuous_integral_I1 ((((hh.continuous.comp prod3Equiv_continuous).pow 4).add
      ((continuous_const.mul ((hh.continuous.comp prod3Equiv_continuous).abs.pow 3)).mul
        ((contDiff_pderiv_infty hh 0).continuous.comp prod3Equiv_continuous).abs)))
  have hf0_c : Continuous f0 := hB_cont g hg
  have hf1_c : Continuous f1 := hB_cont g1 hg1_cd
  have hf2_c : Continuous f2 := (hB_cont g2 hg2_cd).comp continuous_swap
  have hB_nn : ∀ h : E3 → ℝ, ∀ y : ℝ × ℝ, 0 ≤ B h y := fun h y =>
    setIntegral_nonneg isCompact_Icc.measurableSet fun _ _ => by positivity
  have hpt : ∀ x ∈ K3,
      g x ^ 6 ≤ Real.sqrt (f0 (x 1, x 2)) * Real.sqrt (f1 (x 0, x 2)) * Real.sqrt (f2 (x 0, x 1)) := by
    intro x hx
    have hb0 : g x ^ 4 ≤ f0 (x 1, x 2) := by
      have := slice_bound_pow4 hg (hx 0) (x 1, x 2)
      rwa [mk3_eta] at this
    have hb1 : g x ^ 4 ≤ f1 (x 0, x 2) := by
      have hs : swap0 1 (mk3 (x 1) (x 0) (x 2)) = x := by
        ext j; fin_cases j <;> simp [swap0, swap0Linear, mk3, Equiv.swap_apply_def]
      have := slice_bound_pow4 hg1_cd (hx 1) (x 0, x 2)
      dsimp only [f1, B, g1] at this ⊢
      rwa [hs] at this
    have hb2 : g x ^ 4 ≤ f2 (x 0, x 1) := by
      have hs : swap0 2 (mk3 (x 2) (x 1) (x 0)) = x := by
        ext j; fin_cases j <;> simp [swap0, swap0Linear, mk3, Equiv.swap_apply_def]
      have := slice_bound_pow4 hg2_cd (hx 2) (x 1, x 0)
      dsimp only [f2, B, g2] at this ⊢
      rwa [hs] at this
    have hsq6 : g x ^ 6 = Real.sqrt (g x ^ 4) * Real.sqrt (g x ^ 4) * Real.sqrt (g x ^ 4) := by
      have hsq : Real.sqrt (g x ^ 4) = g x ^ 2 := by
        rw [show g x ^ 4 = (g x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      rw [hsq]; ring
    rw [hsq6]
    exact mul_le_mul
      (mul_le_mul (Real.sqrt_le_sqrt hb0) (Real.sqrt_le_sqrt hb1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_le_sqrt hb2) (Real.sqrt_nonneg _) (by positivity)
  have hB_int : ∀ (i : J) (h : E3 → ℝ) (hh : ContDiff ℝ ∞ h)
      (hswap : ∀ y : E3, h y = g (swap0 i y)),
      ∫ y in I2, B h y ≤ Real.sqrt L6 * M := fun i h hh hswap => by
    have hcont : Continuous (fun x : E3 => h x ^ 4 + 4 * |h x| ^ 3 * |pderiv 0 h x|) :=
      (hh.continuous.pow 4).add
        ((continuous_const.mul (hh.continuous.abs.pow 3)).mul (contDiff_pderiv_infty hh 0).continuous.abs)
    have hfub : ∫ y in I2, B h y = ∫ x in K3, (h x ^ 4 + 4 * |h x| ^ 3 * |pderiv 0 h x|) :=
      (integral_K3_eq_fubini hcont).symm
    rw [hfub]
    have hp_eq : ∀ y : E3, pderiv 0 h y = pderiv i g (swap0 i y) := fun y => by
      have heq : h = fun z => g (swap0 i z) := funext hswap
      rw [heq]
      have hfd : HasFDerivAt (fun z => g (swap0 i z))
          ((fderiv ℝ g (swap0 i y)).comp (swap0 i).toContinuousLinearMap) y :=
        (hg.differentiable (by simp) (swap0 i y)).hasFDerivAt.comp y
          (swap0 i).toContinuousLinearMap.hasFDerivAt
      have hc := congrArg (fun L => L (e 0)) hfd.fderiv
      simpa [pderiv, swap0_e0] using hc
    have heq_int : ∫ x in K3, (h x ^ 4 + 4 * |h x| ^ 3 * |pderiv 0 h x|) =
        ∫ x in K3, (g x ^ 4 + 4 * |g x| ^ 3 * |pderiv i g x|) := by
      rw [← integral_K3_comp_swap0 i (fun x => g x ^ 4 + 4 * |g x| ^ 3 * |pderiv i g x|)]
      refine setIntegral_congr_fun isCompact_K3.measurableSet fun y _ => by
        rw [hswap y, hp_eq y]
    rw [heq_int]
    have hint1 : IntegrableOn (fun x => g x ^ 4) K3 volume :=
      integrableOn_K3_of_continuous (hg.continuous.pow 4)
    have hint2 : IntegrableOn (fun x => |g x| ^ 3 * |pderiv i g x|) K3 volume :=
      integrableOn_K3_of_continuous ((hg.continuous.abs.pow 3).mul (contDiff_pderiv_infty hg i).continuous.abs)
    rw [show (fun x => g x ^ 4 + 4 * |g x| ^ 3 * |pderiv i g x|) =
        fun x => g x ^ 4 + 4 * (|g x| ^ 3 * |pderiv i g x|) by ext x; ring,
      integral_add hint1 (hint2.const_mul 4), integral_const_mul]
    have hcs1 : ∫ x in K3, g x ^ 4 ≤ Real.sqrt L6 * Real.sqrt L2 := by
      have hrew : (fun x => g x ^ 4) = fun x => |g x| ^ 3 * |g x| := funext fun x => by
        have : |g x| ^ 3 * |g x| = |g x| ^ 4 := by ring
        rw [this, show |g x| ^ 4 = (|g x| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [hrew]
      have hc := integral_cauchy_schwarz (μ := volume.restrict K3)
        (A := fun x => |g x| ^ 3) (B := fun x => |g x|)
        (integrableOn_K3_of_continuous ((hg.continuous.abs.pow 3).pow 2))
        (integrableOn_K3_of_continuous (hg.continuous.abs.pow 2))
        (integrableOn_K3_of_continuous ((hg.continuous.abs.pow 3).mul hg.continuous.abs))
        (fun _ => by positivity) (fun _ => abs_nonneg _)
      have ha6 : (fun x => (|g x| ^ 3) ^ 2) = fun x => g x ^ 6 := funext fun x => by
        rw [show (|g x| ^ 3) ^ 2 = (|g x| ^ 2) ^ 3 by ring, sq_abs]; ring
      have hb2 : (fun x => |g x| ^ 2) = fun x => g x ^ 2 := funext fun x => sq_abs _
      rw [ha6, hb2] at hc
      exact hc
    have hcs2 : ∫ x in K3, |g x| ^ 3 * |pderiv i g x| ≤ Real.sqrt L6 * Real.sqrt G2 := by
      have hc := integral_cauchy_schwarz (μ := volume.restrict K3)
        (A := fun x => |g x| ^ 3) (B := fun x => |pderiv i g x|)
        (integrableOn_K3_of_continuous ((hg.continuous.abs.pow 3).pow 2))
        (integrableOn_K3_of_continuous ((contDiff_pderiv_infty hg i).continuous.abs.pow 2))
        hint2
        (fun _ => by positivity) (fun _ => abs_nonneg _)
      have ha6 : (fun x => (|g x| ^ 3) ^ 2) = fun x => g x ^ 6 := funext fun x => by
        rw [show (|g x| ^ 3) ^ 2 = (|g x| ^ 2) ^ 3 by ring, sq_abs]; ring
      have hb2 : (fun x => |pderiv i g x| ^ 2) = fun x => pderiv i g x ^ 2 := funext fun x => sq_abs _
      rw [ha6, hb2] at hc
      have hgi : ∫ x in K3, pderiv i g x ^ 2 ≤ G2 :=
        setIntegral_mono_on
          (integrableOn_K3_of_continuous ((contDiff_pderiv_infty hg i).continuous.pow 2))
          (integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun j _ =>
            (contDiff_pderiv_infty hg j).continuous.pow 2))
          isCompact_K3.measurableSet
          (fun x _ => Finset.single_le_sum (f := fun j => pderiv j g x ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgi) (Real.sqrt_nonneg _))
    dsimp only [M]
    linarith
  have hI0 : ∫ y in I2, f0 y ≤ Real.sqrt L6 * M :=
    hB_int 0 g hg (fun y => by congr 1; ext j; fin_cases j <;> simp [swap0, swap0Linear])
  have hI1 : ∫ y in I2, f1 y ≤ Real.sqrt L6 * M := hB_int 1 g1 hg1_cd (fun _ => rfl)
  have hI2 : ∫ y in I2, f2 y ≤ Real.sqrt L6 * M := by
    have hsw : ∫ y in I2, f2 y = ∫ y in I2, B g2 y := integral_I2_swap (hB_cont g2 hg2_cd)
    rw [hsw]
    exact hB_int 2 g2 hg2_cd (fun _ => rfl)
  have hcont_rhs : Continuous (fun x : E3 =>
      Real.sqrt (f0 (x 1, x 2)) * Real.sqrt (f1 (x 0, x 2)) * Real.sqrt (f2 (x 0, x 1))) :=
    (((hf0_c.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).sqrt).mul
      ((hf1_c.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).sqrt)).mul
      ((hf2_c.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 1))).sqrt)
  have hlw := loomis_whitney_3d hf0_c hf1_c hf2_c (hB_nn g) (hB_nn g1) (fun y => hB_nn g2 (y.2, y.1))
  have hL6_le : L6 ≤ (Real.sqrt (Real.sqrt L6 * M)) ^ 3 := by
    have hmono : L6 ≤ ∫ x in K3,
        Real.sqrt (f0 (x 1, x 2)) * Real.sqrt (f1 (x 0, x 2)) * Real.sqrt (f2 (x 0, x 1)) :=
      setIntegral_mono_on (integrableOn_K3_of_continuous (hg.continuous.pow 6))
        (integrableOn_K3_of_continuous hcont_rhs) isCompact_K3.measurableSet hpt
    have hprod_le : Real.sqrt (∫ y in I2, f0 y) * Real.sqrt (∫ y in I2, f1 y) * Real.sqrt (∫ y in I2, f2 y) ≤
        Real.sqrt (Real.sqrt L6 * M) * Real.sqrt (Real.sqrt L6 * M) * Real.sqrt (Real.sqrt L6 * M) :=
      mul_le_mul
        (mul_le_mul (Real.sqrt_le_sqrt hI0) (Real.sqrt_le_sqrt hI1)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.sqrt_le_sqrt hI2) (Real.sqrt_nonneg _) (by positivity)
    calc L6 ≤ _ := hmono
      _ ≤ _ := hlw
      _ ≤ _ := hprod_le
      _ = (Real.sqrt (Real.sqrt L6 * M)) ^ 3 := by ring
  rcases eq_or_lt_of_le hL6_nn with h0 | hpos
  · rw [← h0]; positivity
  · have hsq1 : L6 ^ 2 ≤ ((Real.sqrt (Real.sqrt L6 * M)) ^ 3) ^ 2 :=
      pow_le_pow_left₀ hL6_nn hL6_le 2
    have hrhs1 : ((Real.sqrt (Real.sqrt L6 * M)) ^ 3) ^ 2 = (Real.sqrt L6 * M) ^ 3 := by
      rw [show ((Real.sqrt (Real.sqrt L6 * M)) ^ 3) ^ 2 = ((Real.sqrt (Real.sqrt L6 * M)) ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by positivity)]
    have hrhs2 : (Real.sqrt L6 * M) ^ 3 = L6 * (Real.sqrt L6 * M ^ 3) := by
      have : Real.sqrt L6 ^ 3 = L6 * Real.sqrt L6 := by
        rw [show Real.sqrt L6 ^ 3 = Real.sqrt L6 ^ 2 * Real.sqrt L6 by ring, Real.sq_sqrt hL6_nn]
      calc (Real.sqrt L6 * M) ^ 3 = Real.sqrt L6 ^ 3 * M ^ 3 := by ring
        _ = L6 * Real.sqrt L6 * M ^ 3 := by rw [this]
        _ = L6 * (Real.sqrt L6 * M ^ 3) := by ring
    rw [hrhs1, hrhs2] at hsq1
    have hL6_le2 : L6 ≤ Real.sqrt L6 * M ^ 3 := by nlinarith
    have hsq2 : L6 ^ 2 ≤ (Real.sqrt L6 * M ^ 3) ^ 2 := pow_le_pow_left₀ hL6_nn hL6_le2 2
    have hrhs3 : (Real.sqrt L6 * M ^ 3) ^ 2 = L6 * M ^ 6 := by
      rw [mul_pow, Real.sq_sqrt hL6_nn]; ring
    rw [hrhs3] at hsq2
    nlinarith

lemma periodic_poincare_scalar {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hmean : ∫ x in K3, g x = 0) :
    ∫ x in K3, g x ^ 2 ≤ 3 * ∫ x in K3, ∑ i : J, pderiv i g x ^ 2 := by
  let h0 : ℝ × ℝ → ℝ := fun q => ∫ s in I1, g (mk3 s q.1 q.2)
  let h1 : ℝ → ℝ := fun z2 => ∫ z1 in I1, h0 (z1, z2)
  have hh0_c : Continuous h0 := continuous_integral_I1 (hg.continuous.comp prod3Equiv_continuous)
  have hh1_c : Continuous h1 := continuous_integral_I1 (hh0_c.comp continuous_id)
  have hh1_mean : ∫ z2 in I1, h1 z2 = 0 := by
    have hfub := integral_K3_eq_fubini hg.continuous
    rw [hmean] at hfub
    have h2 : ∫ y in I2, h0 y = ∫ z2 in I1, h1 z2 := integral_I2_eq_prod_symm hh0_c
    linarith
  -- Step 1: ∫_K (g x - h0 (x 1, x 2))^2 ≤ ∫_K (∂_0 g)^2
  have hterm0 : ∫ x in K3, (g x - h0 (x 1, x 2)) ^ 2 ≤ ∫ x in K3, pderiv 0 g x ^ 2 := by
    have hc1 : Continuous (fun x : E3 => (g x - h0 (x 1, x 2)) ^ 2) :=
      (hg.continuous.sub (hh0_c.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2)))).pow 2
    rw [integral_K3_eq_fubini hc1,
      integral_K3_eq_fubini (f := fun x => pderiv 0 g x ^ 2) ((contDiff_pderiv_infty hg 0).continuous.pow 2)]
    refine setIntegral_mono_on
      ((continuous_integral_I1 (hc1.comp prod3Equiv_continuous)).continuousOn.integrableOn_compact isCompact_I2)
      ((continuous_integral_I1 (((contDiff_pderiv_infty hg 0).continuous.pow 2).comp prod3Equiv_continuous)).continuousOn.integrableOn_compact isCompact_I2)
      isCompact_I2.measurableSet fun q _ => ?_
    have hpt : ∀ x0 ∈ I1, (g (mk3 x0 q.1 q.2) - h0 (mk3 x0 q.1 q.2 1, mk3 x0 q.1 q.2 2)) ^ 2 ≤
        ∫ r in I1, pderiv 0 g (mk3 r q.1 q.2) ^ 2 := fun x0 hx0 => by
      have hq : (mk3 x0 q.1 q.2 1, mk3 x0 q.1 q.2 2) = q := by ext <;> rfl
      rw [hq]
      have hdiff : g (mk3 x0 q.1 q.2) - h0 q = ∫ s in I1, (g (mk3 x0 q.1 q.2) - g (mk3 s q.1 q.2)) := by
        dsimp only [h0]
        rw [integral_sub (integrableOn_I1_of_continuous continuous_const)
          (integrableOn_I1_of_continuous (f := fun s => g (mk3 s q.1 q.2))
            (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => q))))),
          setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul]
      have habs : |g (mk3 x0 q.1 q.2) - h0 q| ≤ ∫ r in I1, |pderiv 0 g (mk3 r q.1 q.2)| := by
        rw [hdiff]
        have h1' : |∫ s in I1, (g (mk3 x0 q.1 q.2) - g (mk3 s q.1 q.2))| ≤
            ∫ s in I1, |g (mk3 x0 q.1 q.2) - g (mk3 s q.1 q.2)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun s => g (mk3 x0 q.1 q.2) - g (mk3 s q.1 q.2)) (μ := volume.restrict I1)
        have h2' : ∫ s in I1, |g (mk3 x0 q.1 q.2) - g (mk3 s q.1 q.2)| ≤
            ∫ _s in I1, (∫ r in I1, |pderiv 0 g (mk3 r q.1 q.2)|) :=
          setIntegral_mono_on
            ((continuous_const.sub (hg.continuous.comp (prod3Equiv_continuous.comp
              (continuous_id.prodMk continuous_const)))).abs.continuousOn.integrableOn_compact isCompact_Icc)
            (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
            isCompact_Icc.measurableSet (fun s hs => ftc_line_abs_sub_le hg hx0 hs q)
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul] at h2'
        exact h1'.trans h2'
      have hsq : (∫ r in I1, |pderiv 0 g (mk3 r q.1 q.2)|) ^ 2 ≤
          ∫ r in I1, pderiv 0 g (mk3 r q.1 q.2) ^ 2 := by
        have hcr : Continuous (fun r : ℝ => |pderiv 0 g (mk3 r q.1 q.2)|) :=
          ((contDiff_pderiv_infty hg 0).continuous.comp
            (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => q)))).abs
        have hc' := sq_integral_le_integral_sq_I1 hcr
        simpa only [sq_abs] using hc'
      calc (g (mk3 x0 q.1 q.2) - h0 q) ^ 2 = |g (mk3 x0 q.1 q.2) - h0 q| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ r in I1, |pderiv 0 g (mk3 r q.1 q.2)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ ∫ r in I1, pderiv 0 g (mk3 r q.1 q.2) ^ 2 := hsq
    have hmon := setIntegral_mono_on
      (integrableOn_I1_of_continuous (hc1.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => q)))))
      (integrableOn_I1_of_continuous continuous_const)
      isCompact_Icc.measurableSet hpt
    rwa [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul] at hmon
  -- Step 2: ∫_K (h0 (x 1, x 2) - h1 (x 2))^2 ≤ ∫_K (∂_1 g)^2
  have hterm1 : ∫ x in K3, (h0 (x 1, x 2) - h1 (x 2)) ^ 2 ≤ ∫ x in K3, pderiv 1 g x ^ 2 := by
    have hline1 : ∀ (s a b c : ℝ), a ∈ I1 → b ∈ I1 →
        |g (mk3 s a c) - g (mk3 s b c)| ≤ ∫ r in I1, |pderiv 1 g (mk3 s r c)| := fun s a b c ha hb => by
      let g1 : E3 → ℝ := fun y => g (swap0 1 y)
      have hg1 : ContDiff ℝ ∞ g1 := hg.comp (swap0 1).contDiff
      have hsw : ∀ r : ℝ, swap0 1 (mk3 r s c) = mk3 s r c := fun r => by
        ext j; fin_cases j <;> simp [swap0, swap0Linear, mk3, Equiv.swap_apply_def]
      have hp1 : ∀ r : ℝ, pderiv 0 g1 (mk3 r s c) = pderiv 1 g (mk3 s r c) := fun r => by
        have hfd : HasFDerivAt g1 ((fderiv ℝ g (swap0 1 (mk3 r s c))).comp (swap0 1).toContinuousLinearMap)
            (mk3 r s c) :=
          (hg.differentiable (by simp) _).hasFDerivAt.comp _ (swap0 1).toContinuousLinearMap.hasFDerivAt
        have hc := congrArg (fun L => L (e 0)) hfd.fderiv
        simpa [pderiv, swap0_e0, hsw r] using hc
      have hftc := ftc_line_abs_sub_le hg1 ha hb (s, c)
      simpa only [g1, hsw, hp1] using hftc
    have hc2 : Continuous (fun x : E3 => (h0 (x 1, x 2) - h1 (x 2)) ^ 2) :=
      ((hh0_c.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).sub
        (hh1_c.comp (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).pow 2
    rw [integral_K3_eq_fubini hc2,
      integral_K3_eq_fubini (f := fun x => pderiv 1 g x ^ 2) ((contDiff_pderiv_infty hg 1).continuous.pow 2)]
    have hL : ∫ y in I2, ∫ s in I1,
        (h0 (mk3 s y.1 y.2 1, mk3 s y.1 y.2 2) - h1 (mk3 s y.1 y.2 2)) ^ 2 =
        ∫ z2 in I1, ∫ z1 in I1, (h0 (z1, z2) - h1 z2) ^ 2 := by
      have h1' : ∫ y in I2, ∫ _s in I1, (h0 y - h1 y.2) ^ 2 = ∫ y in I2, (h0 y - h1 y.2) ^ 2 := by
        refine setIntegral_congr_fun isCompact_I2.measurableSet fun y _ => ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul]
      have h2' : ∫ y in I2, (h0 y - h1 y.2) ^ 2 = ∫ z2 in I1, ∫ z1 in I1, (h0 (z1, z2) - h1 z2) ^ 2 :=
        integral_I2_eq_prod_symm ((hh0_c.sub (hh1_c.comp continuous_snd)).pow 2)
      have hcongr : ∫ y in I2, ∫ s in I1,
          (h0 (mk3 s y.1 y.2 1, mk3 s y.1 y.2 2) - h1 (mk3 s y.1 y.2 2)) ^ 2 =
          ∫ y in I2, ∫ _s in I1, (h0 y - h1 y.2) ^ 2 :=
        setIntegral_congr_fun isCompact_I2.measurableSet fun y _ =>
          setIntegral_congr_fun isCompact_Icc.measurableSet fun s _ => by
            have : (mk3 s y.1 y.2 1, mk3 s y.1 y.2 2) = y := by ext <;> rfl
            have : mk3 s y.1 y.2 2 = y.2 := rfl
            simp_all
      rw [hcongr, h1', h2']
    have hR : ∫ y in I2, ∫ s in I1, pderiv 1 g (mk3 s y.1 y.2) ^ 2 =
        ∫ z2 in I1, ∫ z1 in I1, ∫ s in I1, pderiv 1 g (mk3 s z1 z2) ^ 2 :=
      integral_I2_eq_prod_symm (continuous_integral_I1
        (((contDiff_pderiv_infty hg 1).continuous.pow 2).comp prod3Equiv_continuous))
    rw [hL, hR]
    refine setIntegral_mono_on
      ((continuous_integral_I1 ((hh0_c.sub (hh1_c.comp continuous_snd)).pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
      ((continuous_integral_I1 (continuous_integral_I1
        (((contDiff_pderiv_infty hg 1).continuous.pow 2).comp prod3Equiv_continuous))).continuousOn.integrableOn_compact isCompact_Icc)
      isCompact_Icc.measurableSet fun z2 _ => ?_
    have hpt : ∀ z1 ∈ I1, (h0 (z1, z2) - h1 z2) ^ 2 ≤
        ∫ r in I1, ∫ s in I1, pderiv 1 g (mk3 s r z2) ^ 2 := fun z1 hz1 => by
      have hdiff : h0 (z1, z2) - h1 z2 = ∫ w in I1, (h0 (z1, z2) - h0 (w, z2)) := by
        dsimp only [h1]
        rw [integral_sub (integrableOn_I1_of_continuous continuous_const)
          (integrableOn_I1_of_continuous (f := fun w => h0 (w, z2)) (hh0_c.comp (continuous_id.prodMk continuous_const))),
          setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul]
      have hjump : ∀ w ∈ I1, |h0 (z1, z2) - h0 (w, z2)| ≤
          ∫ s in I1, ∫ r in I1, |pderiv 1 g (mk3 s r z2)| := fun w hw => by
        dsimp only [h0]
        rw [← integral_sub
          (integrableOn_I1_of_continuous (f := fun s => g (mk3 s z1 z2))
            (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (z1, z2))))))
          (integrableOn_I1_of_continuous (f := fun s => g (mk3 s w z2))
            (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (w, z2))))))]
        have h1' : |∫ s in I1, (g (mk3 s z1 z2) - g (mk3 s w z2))| ≤
            ∫ s in I1, |g (mk3 s z1 z2) - g (mk3 s w z2)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun s => g (mk3 s z1 z2) - g (mk3 s w z2)) (μ := volume.restrict I1)
        have h2' : ∫ s in I1, |g (mk3 s z1 z2) - g (mk3 s w z2)| ≤
            ∫ s in I1, ∫ r in I1, |pderiv 1 g (mk3 s r z2)| :=
          setIntegral_mono_on
            (integrableOn_I1_of_continuous (f := fun s => |g (mk3 s z1 z2) - g (mk3 s w z2)|)
              ((hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (z1, z2))))).sub
                (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (w, z2)))))).abs)
            (integrableOn_I1_of_continuous (continuous_integral_I1 ((((contDiff_pderiv_infty hg 1).continuous.abs).comp
              (prod3Equiv_continuous.comp ((continuous_snd.prodMk (continuous_fst.prodMk continuous_const))))) : Continuous fun p : ℝ × ℝ => |pderiv 1 g (mk3 p.2 p.1 z2)|)))
            isCompact_Icc.measurableSet (fun s _ => hline1 s z1 w z2 hz1 hw)
        exact h1'.trans h2'
      have habs : |h0 (z1, z2) - h1 z2| ≤ ∫ s in I1, ∫ r in I1, |pderiv 1 g (mk3 s r z2)| := by
        rw [hdiff]
        have h1' : |∫ w in I1, (h0 (z1, z2) - h0 (w, z2))| ≤
            ∫ w in I1, |h0 (z1, z2) - h0 (w, z2)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun w => h0 (z1, z2) - h0 (w, z2)) (μ := volume.restrict I1)
        have h2' : ∫ w in I1, |h0 (z1, z2) - h0 (w, z2)| ≤
            ∫ _w in I1, (∫ s in I1, ∫ r in I1, |pderiv 1 g (mk3 s r z2)|) :=
          setIntegral_mono_on
            ((continuous_const.sub (hh0_c.comp (continuous_id.prodMk continuous_const))).abs.continuousOn.integrableOn_compact isCompact_Icc)
            (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
            isCompact_Icc.measurableSet hjump
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul] at h2'
        exact h1'.trans h2'
      have hsq_s : (∫ s in I1, ∫ r in I1, |pderiv 1 g (mk3 s r z2)|) ^ 2 ≤
          ∫ s in I1, ∫ r in I1, pderiv 1 g (mk3 s r z2) ^ 2 := by
        have h1' := sq_integral_le_integral_sq_I1 (continuous_integral_I1
          ((((contDiff_pderiv_infty hg 1).continuous.abs).comp
            (prod3Equiv_continuous.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))) :
            Continuous fun p : ℝ × ℝ => |pderiv 1 g (mk3 p.2 p.1 z2)|))
        have h2' : ∫ s in I1, (∫ r in I1, |pderiv 1 g (mk3 s r z2)|) ^ 2 ≤
            ∫ s in I1, ∫ r in I1, pderiv 1 g (mk3 s r z2) ^ 2 :=
          setIntegral_mono_on
            (((continuous_integral_I1
              ((((contDiff_pderiv_infty hg 1).continuous.abs).comp
                (prod3Equiv_continuous.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))) :
                Continuous fun p : ℝ × ℝ => |pderiv 1 g (mk3 p.2 p.1 z2)|)).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
            ((continuous_integral_I1
              ((((contDiff_pderiv_infty hg 1).continuous.pow 2).comp
                (prod3Equiv_continuous.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))) :
                Continuous fun p : ℝ × ℝ => pderiv 1 g (mk3 p.2 p.1 z2) ^ 2)).continuousOn.integrableOn_compact isCompact_Icc)
            isCompact_Icc.measurableSet fun s _ => by
              have hcr : Continuous (fun r : ℝ => |pderiv 1 g (mk3 s r z2)|) :=
                ((contDiff_pderiv_infty hg 1).continuous.comp
                  (prod3Equiv_continuous.comp ((continuous_const : Continuous fun _ : ℝ => s).prodMk
                    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => z2))))).abs
              have hc' := sq_integral_le_integral_sq_I1 hcr
              simpa only [sq_abs] using hc'
        exact h1'.trans h2'
      have hswap_sr : ∫ s in I1, ∫ r in I1, pderiv 1 g (mk3 s r z2) ^ 2 =
          ∫ r in I1, ∫ s in I1, pderiv 1 g (mk3 s r z2) ^ 2 := by
        have hint : Integrable (fun p : ℝ × ℝ => pderiv 1 g (mk3 p.1 p.2 z2) ^ 2)
            ((volume.restrict I1).prod (volume.restrict I1)) := by
          rw [Measure.prod_restrict]
          exact (((contDiff_pderiv_infty hg 1).continuous.pow 2).comp
            (prod3Equiv_continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).continuousOn.integrableOn_compact isCompact_I2
        rw [← MeasureTheory.integral_prod _ hint, MeasureTheory.integral_prod_symm _ hint]
      calc (h0 (z1, z2) - h1 z2) ^ 2 = |h0 (z1, z2) - h1 z2| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ s in I1, ∫ r in I1, |pderiv 1 g (mk3 s r z2)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ ∫ s in I1, ∫ r in I1, pderiv 1 g (mk3 s r z2) ^ 2 := hsq_s
        _ = ∫ r in I1, ∫ s in I1, pderiv 1 g (mk3 s r z2) ^ 2 := hswap_sr
    have hmon := setIntegral_mono_on
      (integrableOn_I1_of_continuous (f := fun z1 => (h0 (z1, z2) - h1 z2) ^ 2)
        (((hh0_c.comp (continuous_id.prodMk continuous_const)).sub continuous_const).pow 2))
      (integrableOn_I1_of_continuous continuous_const)
      isCompact_Icc.measurableSet hpt
    rwa [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul] at hmon
  -- Step 3: ∫_K (h1 (x 2))^2 ≤ ∫_K (∂_2 g)^2
  have hterm2 : ∫ x in K3, h1 (x 2) ^ 2 ≤ ∫ x in K3, pderiv 2 g x ^ 2 := by
    have hline2 : ∀ (s z1 a b : ℝ), a ∈ I1 → b ∈ I1 →
        |g (mk3 s z1 a) - g (mk3 s z1 b)| ≤ ∫ r in I1, |pderiv 2 g (mk3 s z1 r)| := fun s z1 a b ha hb => by
      let g2 : E3 → ℝ := fun y => g (swap0 2 y)
      have hg2 : ContDiff ℝ ∞ g2 := hg.comp (swap0 2).contDiff
      have hsw : ∀ r : ℝ, swap0 2 (mk3 r z1 s) = mk3 s z1 r := fun r => by
        ext j; fin_cases j <;> simp [swap0, swap0Linear, mk3, Equiv.swap_apply_def]
      have hp2 : ∀ r : ℝ, pderiv 0 g2 (mk3 r z1 s) = pderiv 2 g (mk3 s z1 r) := fun r => by
        have hfd : HasFDerivAt g2 ((fderiv ℝ g (swap0 2 (mk3 r z1 s))).comp (swap0 2).toContinuousLinearMap)
            (mk3 r z1 s) :=
          (hg.differentiable (by simp) _).hasFDerivAt.comp _ (swap0 2).toContinuousLinearMap.hasFDerivAt
        have hc := congrArg (fun L => L (e 0)) hfd.fderiv
        simpa [pderiv, swap0_e0, hsw r] using hc
      have hftc := ftc_line_abs_sub_le hg2 ha hb (z1, s)
      simpa only [g2, hsw, hp2] using hftc
    have hpt : ∀ z2 ∈ I1, h1 z2 ^ 2 ≤ ∫ x in K3, pderiv 2 g x ^ 2 := fun z2 hz2 => by
      have hdiff : h1 z2 = ∫ w in I1, (h1 z2 - h1 w) := by
        rw [integral_sub (integrableOn_I1_of_continuous continuous_const)
          (integrableOn_I1_of_continuous hh1_c),
          setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul,
          hh1_mean, sub_zero]
      have hjump : ∀ w ∈ I1, |h1 z2 - h1 w| ≤ ∫ x in K3, |pderiv 2 g x| := fun w hw => by
        have h12 : h1 z2 - h1 w = ∫ z1 in I1, ∫ s in I1, (g (mk3 s z1 z2) - g (mk3 s z1 w)) := by
          dsimp only [h1]
          rw [← integral_sub
            (integrableOn_I1_of_continuous (f := fun z1 => h0 (z1, z2)) (hh0_c.comp (continuous_id.prodMk continuous_const)))
            (integrableOn_I1_of_continuous (f := fun z1 => h0 (z1, w)) (hh0_c.comp (continuous_id.prodMk continuous_const)))]
          refine setIntegral_congr_fun isCompact_Icc.measurableSet fun z1 _ => ?_
          dsimp only [h0]
          rw [← integral_sub
            (integrableOn_I1_of_continuous (f := fun s => g (mk3 s z1 z2))
              (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (z1, z2))))))
            (integrableOn_I1_of_continuous (f := fun s => g (mk3 s z1 w))
              (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (z1, w))))))]
        rw [h12]
        have ha1 : |∫ z1 in I1, ∫ s in I1, (g (mk3 s z1 z2) - g (mk3 s z1 w))| ≤
            ∫ z1 in I1, |∫ s in I1, (g (mk3 s z1 z2) - g (mk3 s z1 w))| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun z1 => ∫ s in I1, (g (mk3 s z1 z2) - g (mk3 s z1 w))) (μ := volume.restrict I1)
        have ha2 : ∫ z1 in I1, |∫ s in I1, (g (mk3 s z1 z2) - g (mk3 s z1 w))| ≤
            ∫ z1 in I1, ∫ s in I1, ∫ r in I1, |pderiv 2 g (mk3 s z1 r)| :=
          setIntegral_mono_on
            (integrableOn_I1_of_continuous (continuous_integral_I1
              ((hg.continuous.comp (prod3Equiv_continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).sub
               (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))))).abs)
            (integrableOn_I1_of_continuous (continuous_integral_I1 (continuous_integral_I1
              (((contDiff_pderiv_infty hg 2).continuous.abs).comp
                (prod3Equiv_continuous.comp ((continuous_fst.comp continuous_snd).prodMk
                  ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))))))
            isCompact_Icc.measurableSet fun z1 _ => by
              have hb1 : |∫ s in I1, (g (mk3 s z1 z2) - g (mk3 s z1 w))| ≤
                  ∫ s in I1, |g (mk3 s z1 z2) - g (mk3 s z1 w)| := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (f := fun s => g (mk3 s z1 z2) - g (mk3 s z1 w)) (μ := volume.restrict I1)
              have hb2 : ∫ s in I1, |g (mk3 s z1 z2) - g (mk3 s z1 w)| ≤
                  ∫ s in I1, ∫ r in I1, |pderiv 2 g (mk3 s z1 r)| :=
                setIntegral_mono_on
                  (integrableOn_I1_of_continuous (f := fun s => |g (mk3 s z1 z2) - g (mk3 s z1 w)|)
                    ((hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (z1, z2))))).sub
                      (hg.continuous.comp (prod3Equiv_continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (z1, w)))))).abs)
                  (integrableOn_I1_of_continuous (continuous_integral_I1 (((contDiff_pderiv_infty hg 2).continuous.abs).comp
                    (prod3Equiv_continuous.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))))))
                  isCompact_Icc.measurableSet fun s _ => hline2 s z1 z2 w hz2 hw
              exact hb1.trans hb2
        have hK3_eq : ∫ z1 in I1, ∫ s in I1, ∫ r in I1, |pderiv 2 g (mk3 s z1 r)| =
            ∫ x in K3, |pderiv 2 g x| := by
          rw [integral_K3_eq_fubini (contDiff_pderiv_infty hg 2).continuous.abs,
            integral_I2_eq_prod (f := fun y => ∫ s in I1, |pderiv 2 g (mk3 s y.1 y.2)|)
              (continuous_integral_I1 (((contDiff_pderiv_infty hg 2).continuous.abs).comp prod3Equiv_continuous))]
          refine setIntegral_congr_fun isCompact_Icc.measurableSet fun z1 _ => ?_
          have hc_sr : Continuous (fun p : ℝ × ℝ => |pderiv 2 g (mk3 p.1 z1 p.2)|) :=
            ((contDiff_pderiv_infty hg 2).continuous.abs).comp
              (prod3Equiv_continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
          rw [← integral_I2_eq_prod hc_sr, integral_I2_eq_prod_symm hc_sr]
        exact (ha1.trans ha2).trans_eq hK3_eq
      have habs : |h1 z2| ≤ ∫ x in K3, |pderiv 2 g x| := by
        rw [hdiff]
        have ha1 : |∫ w in I1, (h1 z2 - h1 w)| ≤ ∫ w in I1, |h1 z2 - h1 w| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun w => h1 z2 - h1 w) (μ := volume.restrict I1)
        have ha2 : ∫ w in I1, |h1 z2 - h1 w| ≤ ∫ _w in I1, (∫ x in K3, |pderiv 2 g x|) :=
          setIntegral_mono_on
            ((continuous_const.sub hh1_c).abs.continuousOn.integrableOn_compact isCompact_Icc)
            (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
            isCompact_Icc.measurableSet hjump
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_I1, ENNReal.toReal_one, one_mul] at ha2
        exact ha1.trans ha2
      have hcs := integral_cauchy_schwarz (μ := volume.restrict K3)
        (A := fun _ => (1 : ℝ)) (B := fun x => |pderiv 2 g x|)
        (integrableOn_K3_of_continuous continuous_const)
        (integrableOn_K3_of_continuous ((contDiff_pderiv_infty hg 2).continuous.abs.pow 2))
        (integrableOn_K3_of_continuous (continuous_const.mul (contDiff_pderiv_infty hg 2).continuous.abs))
        (fun _ => zero_le_one) (fun _ => abs_nonneg _)
      have hvolK : ∫ _ : E3 in K3, (1 : ℝ) ^ 2 = 1 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_K3]; norm_num
      have hsq_abs : (fun x => |pderiv 2 g x| ^ 2) = fun x => pderiv 2 g x ^ 2 :=
        funext fun x => sq_abs _
      have hone_mul : (fun x => (1 : ℝ) * |pderiv 2 g x|) = fun x => |pderiv 2 g x| :=
        funext fun x => one_mul _
      rw [hvolK, Real.sqrt_one, one_mul, hsq_abs, hone_mul] at hcs
      have hle := habs.trans hcs
      have hnn : 0 ≤ ∫ x in K3, pderiv 2 g x ^ 2 :=
        setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
      calc h1 z2 ^ 2 = |h1 z2| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (∫ x in K3, pderiv 2 g x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = ∫ x in K3, pderiv 2 g x ^ 2 := Real.sq_sqrt hnn
    have hmon := setIntegral_mono_on
      (integrableOn_K3_of_continuous ((hh1_c.comp (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2)).pow 2))
      (integrableOn_K3_of_continuous continuous_const)
      isCompact_K3.measurableSet (fun x hx => hpt (x 2) (hx 2))
    rwa [setIntegral_const, smul_eq_mul, Measure.real_def, volume_K3, ENNReal.toReal_one, one_mul] at hmon
  -- Combine via (a + b + c)^2 ≤ 3 (a^2 + b^2 + c^2)
  have hpt_comb : ∀ x : E3, g x ^ 2 ≤
      3 * ((g x - h0 (x 1, x 2)) ^ 2 + (h0 (x 1, x 2) - h1 (x 2)) ^ 2 + h1 (x 2) ^ 2) := fun x => by
    nlinarith [sq_nonneg ((g x - h0 (x 1, x 2)) - (h0 (x 1, x 2) - h1 (x 2))),
      sq_nonneg ((g x - h0 (x 1, x 2)) - h1 (x 2)),
      sq_nonneg ((h0 (x 1, x 2) - h1 (x 2)) - h1 (x 2))]
  have hc0 : Continuous (fun x : E3 => (g x - h0 (x 1, x 2)) ^ 2) :=
    (hg.continuous.sub (hh0_c.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 1).prodMk
      (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2)))).pow 2
  have hc1 : Continuous (fun x : E3 => (h0 (x 1, x 2) - h1 (x 2)) ^ 2) :=
    ((hh0_c.comp ((PiLp.continuous_apply 2 (fun _ : J => ℝ) 1).prodMk
      (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).sub
      (hh1_c.comp (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2))).pow 2
  have hc2 : Continuous (fun x : E3 => h1 (x 2) ^ 2) :=
    (hh1_c.comp (PiLp.continuous_apply 2 (fun _ : J => ℝ) 2)).pow 2
  have hi0 : IntegrableOn (fun x : E3 => (g x - h0 (x 1, x 2)) ^ 2) K3 volume :=
    integrableOn_K3_of_continuous hc0
  have hi1 : IntegrableOn (fun x : E3 => (h0 (x 1, x 2) - h1 (x 2)) ^ 2) K3 volume :=
    integrableOn_K3_of_continuous hc1
  have hi2 : IntegrableOn (fun x : E3 => h1 (x 2) ^ 2) K3 volume :=
    integrableOn_K3_of_continuous hc2
  have hi01 : IntegrableOn (fun x : E3 => (g x - h0 (x 1, x 2)) ^ 2 + (h0 (x 1, x 2) - h1 (x 2)) ^ 2) K3 volume :=
    hi0.add hi1
  have hmono : ∫ x in K3, g x ^ 2 ≤
      ∫ x in K3, 3 * ((g x - h0 (x 1, x 2)) ^ 2 + (h0 (x 1, x 2) - h1 (x 2)) ^ 2 + h1 (x 2) ^ 2) :=
    setIntegral_mono_on
      (integrableOn_K3_of_continuous (f := fun x => g x ^ 2) (hg.continuous.pow 2))
      ((hi01.add hi2).const_mul 3)
      isCompact_K3.measurableSet (fun x _ => hpt_comb x)
  rw [integral_const_mul, integral_add hi01 hi2, integral_add hi0 hi1] at hmono
  have hsum3 : ∫ x in K3, ∑ i : J, pderiv i g x ^ 2 =
      (∫ x in K3, pderiv 0 g x ^ 2) + (∫ x in K3, pderiv 1 g x ^ 2) + (∫ x in K3, pderiv 2 g x ^ 2) := by
    rw [integral_finsetSum (f := fun i x => pderiv i g x ^ 2) Finset.univ fun i _ =>
      integrableOn_K3_of_continuous ((contDiff_pderiv_infty hg i).continuous.pow 2),
      Fin.sum_univ_three]
  rw [hsum3]
  linarith

lemma periodic_L4_interp {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hmean : ∫ x in K3, g x = 0) :
    let L2 : ℝ := ∫ x in K3, g x ^ 2;
    let G2 : ℝ := ∫ x in K3, ∑ i : J, pderiv i g x ^ 2;
    ∫ x in K3, g x ^ 4 ≤ 216 * Real.sqrt L2 * G2 * Real.sqrt G2 := by
  intro L2 G2
  have hL2_nn : 0 ≤ L2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hG2_nn : 0 ≤ G2 := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoinc : L2 ≤ 3 * G2 := periodic_poincare_scalar hg hmean
  have hsqrt_le : Real.sqrt L2 ≤ 2 * Real.sqrt G2 := by
    have : L2 ≤ 4 * G2 := by linarith
    calc Real.sqrt L2 ≤ Real.sqrt (4 * G2) := Real.sqrt_le_sqrt this
      _ = Real.sqrt 4 * Real.sqrt G2 := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt G2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL6 := periodic_sobolev_L6 hg
  have hL6_bound : ∫ x in K3, g x ^ 6 ≤ (6 * Real.sqrt G2) ^ 6 := by
    refine hL6.trans (pow_le_pow_left₀ (by positivity) ?_ 6)
    linarith
  have hcs : ∫ x in K3, g x ^ 4 ≤ Real.sqrt L2 * Real.sqrt (∫ x in K3, g x ^ 6) := by
    have hrew : (fun x => g x ^ 4) = fun x => |g x| * |g x| ^ 3 := funext fun x => by
      have : |g x| * |g x| ^ 3 = (|g x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    rw [hrew]
    have hc := integral_cauchy_schwarz (μ := volume.restrict K3)
      (A := fun x => |g x|) (B := fun x => |g x| ^ 3)
      (integrableOn_K3_of_continuous (hg.continuous.abs.pow 2))
      (integrableOn_K3_of_continuous ((hg.continuous.abs.pow 3).pow 2))
      (integrableOn_K3_of_continuous (hg.continuous.abs.mul (hg.continuous.abs.pow 3)))
      (fun _ => abs_nonneg _) (fun _ => by positivity)
    have ha2 : (fun x => |g x| ^ 2) = fun x => g x ^ 2 := funext fun x => sq_abs _
    have hb6 : (fun x => (|g x| ^ 3) ^ 2) = fun x => g x ^ 6 := funext fun x => by
      rw [show (|g x| ^ 3) ^ 2 = (|g x| ^ 2) ^ 3 by ring, sq_abs]; ring
    rw [ha2, hb6] at hc
    exact hc
  have hsqrt6 : Real.sqrt ((6 * Real.sqrt G2) ^ 6) = 216 * G2 * Real.sqrt G2 := by
    rw [show (6 * Real.sqrt G2) ^ 6 = ((6 * Real.sqrt G2) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    have hsq : Real.sqrt G2 ^ 3 = G2 * Real.sqrt G2 := by
      rw [show Real.sqrt G2 ^ 3 = Real.sqrt G2 ^ 2 * Real.sqrt G2 by ring, Real.sq_sqrt hG2_nn]
    calc (6 * Real.sqrt G2) ^ 3 = 216 * Real.sqrt G2 ^ 3 := by ring
      _ = 216 * (G2 * Real.sqrt G2) := by rw [hsq]
      _ = 216 * G2 * Real.sqrt G2 := by ring
  calc ∫ x in K3, g x ^ 4 ≤ Real.sqrt L2 * Real.sqrt (∫ x in K3, g x ^ 6) := hcs
    _ ≤ Real.sqrt L2 * Real.sqrt ((6 * Real.sqrt G2) ^ 6) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL6_bound) (Real.sqrt_nonneg _)
    _ = Real.sqrt L2 * (216 * G2 * Real.sqrt G2) := by rw [hsqrt6]
    _ = 216 * Real.sqrt L2 * G2 * Real.sqrt G2 := by ring

-- Section 3: Space-time calculus and differentiation under the integral on K3

lemma contDiff_slice_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {g : E3 → ℝ → F} (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => g x t) :=
  contDiffOn_univ.mp <| hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ => ⟨trivial, ht⟩)

lemma contDiffAt_uncurry_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {G : E3 × ℝ → F} (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ioo 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ ∞ G (x, t) :=
  hg.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩)

lemma continuousOn_deriv_uncurry_Ioo {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ioo 0 T)) :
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

lemma contDiffOn_pderiv_uncurry_Ioo {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ioo 0 T)) (i : J) :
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

lemma hasDerivAt_pderiv_comm_Ioo {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ioo 0 T))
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

lemma hasDerivAt_lapScalar_comm_Ioo {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ioo 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => lapScalar (fun y => G (y, s)) x)
      (lapScalar (fun y => deriv (fun s => G (y, s)) t) x) t := by
  unfold lapScalar
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hg_i : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => pderiv i (fun y => G (y, q.2)) q.1) (univ ×ˢ Ioo 0 T) :=
    contDiffOn_pderiv_uncurry_Ioo hg i
  have h1 := hasDerivAt_pderiv_comm_Ioo hg_i x ht i
  have hinner : (fun y => deriv (fun s => pderiv i (fun z => G (z, s)) y) t) =
      fun y => pderiv i (fun z => deriv (fun s => G (z, s)) t) y :=
    funext fun y => (hasDerivAt_pderiv_comm_Ioo hg y ht i).deriv
  simpa only [hinner] using h1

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

-- Section 4: Static H^2 nonlinear estimates for 3D periodic Navier-Stokes

lemma enstrophy_eq_dirichlet {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (hper : IsOnePeriodic u) :
    -(∫ x in K3, inner ℝ (u x) (Δ u x)) =
      ∫ x in K3, ∑ k : J, ∑ i : J, pderiv i (comp k u) x ^ 2 := by
  have hinner : ∀ x : E3, inner ℝ (u x) (Δ u x) =
      ∑ k : J, comp k u x * lapScalar (comp k u) x := fun x => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [laplacian_apply_eq_lapScalar (hu.of_le (le_infty 2)) x k,
      RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  simp_rw [hinner]
  rw [integral_finsetSum (f := fun k x => comp k u x * lapScalar (comp k u) x) Finset.univ fun k _ =>
      integrableOn_K3_of_continuous ((contDiff_comp hu k).continuous.mul
        (contDiff_lapScalar_infty (contDiff_comp hu k)).continuous),
    integral_finsetSum (f := fun k x => ∑ i : J, pderiv i (comp k u) x ^ 2) Finset.univ fun k _ =>
      integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun i _ =>
        (contDiff_pderiv_infty (contDiff_comp hu k) i).continuous.pow 2),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_K3_mul_lapScalar (contDiff_comp hu k) (isOnePeriodic_comp hper k), neg_neg]

lemma continuous_laplacian {u : E3 → E3} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun x => Δ u x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun J ℝ)]
  exact continuous_finsetSum Finset.univ fun j _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) E3
      ![EuclideanSpace.basisFun J ℝ j, EuclideanSpace.basisFun J ℝ j]).continuous.comp
      (hu.continuous_iteratedFDeriv (hm := le_infty 2))

lemma trilinear_L4_bound {a g1 g2 : E3 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hg1 : ContDiff ℝ ∞ g1) (hg2 : ContDiff ℝ ∞ g2)
    (hm1 : ∫ x in K3, g1 x = 0) (hm2 : ∫ x in K3, g2 x = 0)
    {Y W D3 : ℝ} (hY : 0 ≤ Y) (hW : 0 ≤ W) (hD3 : 0 ≤ D3)
    (haY : ∫ x in K3, a x ^ 2 ≤ Y)
    (hg1W : ∫ x in K3, g1 x ^ 2 ≤ W) (hg2W : ∫ x in K3, g2 x ^ 2 ≤ W)
    (hg1D : ∫ x in K3, ∑ i : J, pderiv i g1 x ^ 2 ≤ D3)
    (hg2D : ∫ x in K3, ∑ i : J, pderiv i g2 x ^ 2 ≤ D3) :
    |∫ x in K3, a x * g1 x * g2 x| ≤
      15 * Real.sqrt Y * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3 := by
  have h1 : |∫ x in K3, a x * g1 x * g2 x| ≤ ∫ x in K3, |a x| * (|g1 x| * |g2 x|) := by
    have habs : |∫ x in K3, a x * g1 x * g2 x| ≤ ∫ x in K3, |a x * g1 x * g2 x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun x => a x * g1 x * g2 x) (μ := volume.restrict K3)
    have hrew : (fun x => |a x * g1 x * g2 x|) = fun x => |a x| * (|g1 x| * |g2 x|) :=
      funext fun x => by rw [abs_mul, abs_mul, mul_assoc]
    rwa [hrew] at habs
  have hcs1 : ∫ x in K3, |a x| * (|g1 x| * |g2 x|) ≤
      Real.sqrt (∫ x in K3, a x ^ 2) * Real.sqrt (∫ x in K3, g1 x ^ 2 * g2 x ^ 2) := by
    have hc := integral_cauchy_schwarz (μ := volume.restrict K3)
      (A := fun x => |a x|) (B := fun x => |g1 x| * |g2 x|)
      (integrableOn_K3_of_continuous (ha.continuous.abs.pow 2))
      (integrableOn_K3_of_continuous ((hg1.continuous.abs.mul hg2.continuous.abs).pow 2))
      (integrableOn_K3_of_continuous (ha.continuous.abs.mul (hg1.continuous.abs.mul hg2.continuous.abs)))
      (fun _ => abs_nonneg _) (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have ha2 : (fun x => |a x| ^ 2) = fun x => a x ^ 2 := funext fun x => sq_abs _
    have hb2 : (fun x => (|g1 x| * |g2 x|) ^ 2) = fun x => g1 x ^ 2 * g2 x ^ 2 :=
      funext fun x => by rw [mul_pow, sq_abs, sq_abs]
    rw [ha2, hb2] at hc
    exact hc
  have hcs2 : ∫ x in K3, g1 x ^ 2 * g2 x ^ 2 ≤
      Real.sqrt (∫ x in K3, g1 x ^ 4) * Real.sqrt (∫ x in K3, g2 x ^ 4) := by
    have hc := integral_cauchy_schwarz (μ := volume.restrict K3)
      (A := fun x => g1 x ^ 2) (B := fun x => g2 x ^ 2)
      (integrableOn_K3_of_continuous ((hg1.continuous.pow 2).pow 2))
      (integrableOn_K3_of_continuous ((hg2.continuous.pow 2).pow 2))
      (integrableOn_K3_of_continuous ((hg1.continuous.pow 2).mul (hg2.continuous.pow 2)))
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    have h41 : (fun x => (g1 x ^ 2) ^ 2) = fun x => g1 x ^ 4 := funext fun x => by ring
    have h42 : (fun x => (g2 x ^ 2) ^ 2) = fun x => g2 x ^ 4 := funext fun x => by ring
    rw [h41, h42] at hc
    exact hc
  have hL4_1 : ∫ x in K3, g1 x ^ 4 ≤ 216 * Real.sqrt W * D3 * Real.sqrt D3 := by
    have h := periodic_L4_interp hg1 hm1
    have h1' : Real.sqrt (∫ x in K3, g1 x ^ 2) ≤ Real.sqrt W := Real.sqrt_le_sqrt hg1W
    have h2' : Real.sqrt (∫ x in K3, ∑ i : J, pderiv i g1 x ^ 2) ≤ Real.sqrt D3 :=
      Real.sqrt_le_sqrt hg1D
    have hnn1 : 0 ≤ ∫ x in K3, ∑ i : J, pderiv i g1 x ^ 2 :=
      setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∫ x in K3, g1 x ^ 4
        ≤ 216 * Real.sqrt (∫ x in K3, g1 x ^ 2) *
            (∫ x in K3, ∑ i : J, pderiv i g1 x ^ 2) *
            Real.sqrt (∫ x in K3, ∑ i : J, pderiv i g1 x ^ 2) := h
      _ ≤ 216 * Real.sqrt W * D3 * Real.sqrt D3 := by
          have ha' : 216 * Real.sqrt (∫ x in K3, g1 x ^ 2) ≤ 216 * Real.sqrt W := by linarith
          have hb' := mul_le_mul ha' hg1D hnn1 (by positivity)
          exact mul_le_mul hb' h2' (Real.sqrt_nonneg _) (by positivity)
  have hL4_2 : ∫ x in K3, g2 x ^ 4 ≤ 216 * Real.sqrt W * D3 * Real.sqrt D3 := by
    have h := periodic_L4_interp hg2 hm2
    have h1' : Real.sqrt (∫ x in K3, g2 x ^ 2) ≤ Real.sqrt W := Real.sqrt_le_sqrt hg2W
    have h2' : Real.sqrt (∫ x in K3, ∑ i : J, pderiv i g2 x ^ 2) ≤ Real.sqrt D3 :=
      Real.sqrt_le_sqrt hg2D
    have hnn2 : 0 ≤ ∫ x in K3, ∑ i : J, pderiv i g2 x ^ 2 :=
      setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∫ x in K3, g2 x ^ 4
        ≤ 216 * Real.sqrt (∫ x in K3, g2 x ^ 2) *
            (∫ x in K3, ∑ i : J, pderiv i g2 x ^ 2) *
            Real.sqrt (∫ x in K3, ∑ i : J, pderiv i g2 x ^ 2) := h
      _ ≤ 216 * Real.sqrt W * D3 * Real.sqrt D3 := by
          have ha' : 216 * Real.sqrt (∫ x in K3, g2 x ^ 2) ≤ 216 * Real.sqrt W := by linarith
          have hb' := mul_le_mul ha' hg2D hnn2 (by positivity)
          exact mul_le_mul hb' h2' (Real.sqrt_nonneg _) (by positivity)
  have hprod : ∫ x in K3, g1 x ^ 2 * g2 x ^ 2 ≤ 225 * Real.sqrt W * D3 * Real.sqrt D3 := by
    have hle1 : Real.sqrt (∫ x in K3, g1 x ^ 4) ≤ Real.sqrt (216 * Real.sqrt W * D3 * Real.sqrt D3) :=
      Real.sqrt_le_sqrt hL4_1
    have hle2 : Real.sqrt (∫ x in K3, g2 x ^ 4) ≤ Real.sqrt (216 * Real.sqrt W * D3 * Real.sqrt D3) :=
      Real.sqrt_le_sqrt hL4_2
    have hmul := mul_le_mul hle1 hle2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← sq, Real.sq_sqrt (by positivity)] at hmul
    have hnonneg : 0 ≤ Real.sqrt W * D3 * Real.sqrt D3 := by positivity
    linarith [hcs2.trans hmul]
  have hsqrt_prod : Real.sqrt (∫ x in K3, g1 x ^ 2 * g2 x ^ 2) ≤
      15 * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3 := by
    have hsq_rhs : (15 * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3) ^ 2 =
        225 * Real.sqrt W * D3 * Real.sqrt D3 := by
      have hd6 : ((Real.sqrt (Real.sqrt D3)) ^ 3) ^ 2 = D3 * Real.sqrt D3 := by
        rw [show ((Real.sqrt (Real.sqrt D3)) ^ 3) ^ 2 = ((Real.sqrt (Real.sqrt D3)) ^ 2) ^ 3 by ring,
          Real.sq_sqrt (Real.sqrt_nonneg _),
          show Real.sqrt D3 ^ 3 = Real.sqrt D3 ^ 2 * Real.sqrt D3 by ring,
          Real.sq_sqrt hD3]
      calc (15 * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3) ^ 2
          = 225 * (Real.sqrt (Real.sqrt W)) ^ 2 * ((Real.sqrt (Real.sqrt D3)) ^ 3) ^ 2 := by ring
        _ = 225 * Real.sqrt W * (D3 * Real.sqrt D3) := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), hd6]
        _ = 225 * Real.sqrt W * D3 * Real.sqrt D3 := by ring
    calc Real.sqrt (∫ x in K3, g1 x ^ 2 * g2 x ^ 2)
        ≤ Real.sqrt (225 * Real.sqrt W * D3 * Real.sqrt D3) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt ((15 * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3) ^ 2) := by
          rw [hsq_rhs]
      _ = 15 * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3 :=
          Real.sqrt_sq (by positivity)
  have hYsqrt : Real.sqrt (∫ x in K3, a x ^ 2) ≤ Real.sqrt Y := Real.sqrt_le_sqrt haY
  calc |∫ x in K3, a x * g1 x * g2 x|
      ≤ ∫ x in K3, |a x| * (|g1 x| * |g2 x|) := h1
    _ ≤ Real.sqrt (∫ x in K3, a x ^ 2) * Real.sqrt (∫ x in K3, g1 x ^ 2 * g2 x ^ 2) := hcs1
    _ ≤ Real.sqrt Y * (15 * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3) :=
        mul_le_mul hYsqrt hsqrt_prod (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 15 * Real.sqrt Y * Real.sqrt (Real.sqrt W) * (Real.sqrt (Real.sqrt D3)) ^ 3 := by ring

lemma h2_rhs_bound {u : E3 → E3} {q : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    (hu_per : IsOnePeriodic u) (hq_per : IsOnePeriodic q)
    (hdiv : ∀ x : E3, ∇⬝ u x = 0) :
    let Yval : ℝ := ∫ x in K3, ∑ k : J, ∑ i : J, pderiv i (comp k u) x ^ 2;
    let Wval : ℝ := ∫ x in K3, ‖Δ u x‖ ^ 2;
    let rhs : J → E3 → ℝ := fun k y =>
      lapScalar (comp k u) y - (∑ j : J, comp j u y * pderiv j (comp k u) y) - pderiv k q y;
    ∫ x in K3, 2 * ∑ k : J, lapScalar (comp k u) x * lapScalar (rhs k) x ≤
      500000000000 * Yval ^ 2 * Wval := by
  intro Yval Wval rhs
  set D3 : ℝ := ∑ k : J, ∫ x in K3, ∑ i : J, pderiv i (lapScalar (comp k u)) x ^ 2
  have hY_nn : 0 ≤ Yval := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_nn : 0 ≤ Wval := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hD3_nn : 0 ≤ D3 := Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiv_sum : ∀ x : E3, ∑ j : J, pderiv j (comp j u) x = 0 := fun x => by
    rw [← divergence_eq_sum_pderiv (hu.differentiable (by simp) x)]
    exact hdiv x
  have hW_eq : Wval = ∑ k : J, ∫ x in K3, lapScalar (comp k u) x ^ 2 := by
    dsimp only [Wval]
    have hrew : (fun x => ‖Δ u x‖ ^ 2) = fun x => ∑ k : J, lapScalar (comp k u) x ^ 2 :=
      funext fun x => by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.norm_eq_abs, sq_abs, laplacian_apply_eq_lapScalar (hu.of_le (le_infty 2)) x k]
    rw [hrew, integral_finsetSum (f := fun k x => lapScalar (comp k u) x ^ 2) Finset.univ fun k _ =>
      integrableOn_K3_of_continuous ((contDiff_lapScalar_infty (contDiff_comp hu k)).continuous.pow 2)]
  -- Norm domination helpers for trilinear_L4_bound
  have hgrad_le_Y : ∀ k j : J, ∫ x in K3, pderiv j (comp k u) x ^ 2 ≤ Yval := fun k j =>
    setIntegral_mono_on
      (integrableOn_K3_of_continuous ((contDiff_pderiv_infty (contDiff_comp hu k) j).continuous.pow 2))
      (integrableOn_K3_of_continuous (continuous_finsetSum Finset.univ fun k' _ =>
        continuous_finsetSum Finset.univ fun i' _ =>
          (contDiff_pderiv_infty (contDiff_comp hu k') i').continuous.pow 2))
      isCompact_K3.measurableSet fun x _ =>
        (Finset.single_le_sum (f := fun i' => pderiv i' (comp k u) x ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun k' => ∑ i' : J, pderiv i' (comp k' u) x ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  have hlap_le_W : ∀ k : J, ∫ x in K3, lapScalar (comp k u) x ^ 2 ≤ Wval := fun k => by
    rw [hW_eq]
    exact Finset.single_le_sum (f := fun k' => ∫ x in K3, lapScalar (comp k' u) x ^ 2)
      (fun _ _ => setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  have hhess_le_W : ∀ k i j : J, ∫ x in K3, pderiv i (pderiv j (comp k u)) x ^ 2 ≤ Wval := fun k i j => by
    have hsum := integral_K3_hessian_eq_lapScalar_sq (contDiff_comp hu k) (isOnePeriodic_comp hu_per k)
    have hle1 : ∫ x in K3, pderiv i (pderiv j (comp k u)) x ^ 2 ≤
        ∑ i' : J, ∑ j' : J, ∫ x in K3, pderiv i' (pderiv j' (comp k u)) x ^ 2 :=
      (Finset.single_le_sum (f := fun j' => ∫ x in K3, pderiv i (pderiv j' (comp k u)) x ^ 2)
        (fun _ _ => setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j' : J, ∫ x in K3, pderiv i' (pderiv j' (comp k u)) x ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
    rw [hsum] at hle1
    exact hle1.trans (hlap_le_W k)
  have hlap_grad_le_D3 : ∀ k : J, ∫ x in K3, ∑ a : J, pderiv a (lapScalar (comp k u)) x ^ 2 ≤ D3 :=
    fun k => Finset.single_le_sum (f := fun k' => ∫ x in K3, ∑ a : J, pderiv a (lapScalar (comp k' u)) x ^ 2)
      (fun _ _ => setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  have hhess_grad_le_D3 : ∀ k i j : J,
      ∫ x in K3, ∑ a : J, pderiv a (pderiv i (pderiv j (comp k u))) x ^ 2 ≤ D3 := fun k i j => by
    rw [integral_finsetSum (f := fun a x => pderiv a (pderiv i (pderiv j (comp k u))) x ^ 2)
      Finset.univ fun a _ => integrableOn_K3_of_continuous
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) j) i) a).continuous.pow 2)]
    have hterm_le : ∀ a : J, ∫ x in K3, pderiv a (pderiv i (pderiv j (comp k u))) x ^ 2 ≤
        ∫ x in K3, pderiv a (lapScalar (comp k u)) x ^ 2 := fun a => by
      have hcomm : ∀ x : E3, pderiv a (pderiv i (pderiv j (comp k u))) x =
          pderiv i (pderiv j (pderiv a (comp k u))) x := fun x => by
        have h1 := pderiv_comm ((contDiff_pderiv_infty (contDiff_comp hu k) j).of_le (le_infty 2)) a i x
        have h2 : pderiv a (pderiv j (comp k u)) = pderiv j (pderiv a (comp k u)) :=
          funext fun y => pderiv_comm ((contDiff_comp hu k).of_le (le_infty 2)) a j y
        rw [h1, h2]
      have hcongr : ∫ x in K3, pderiv a (pderiv i (pderiv j (comp k u))) x ^ 2 =
          ∫ x in K3, pderiv i (pderiv j (pderiv a (comp k u))) x ^ 2 :=
        setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => by rw [hcomm x]
      rw [hcongr]
      have hsum := integral_K3_hessian_eq_lapScalar_sq
        (contDiff_pderiv_infty (contDiff_comp hu k) a)
        (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) a)
      have hle := (Finset.single_le_sum (f := fun j' => ∫ x in K3, pderiv i (pderiv j' (pderiv a (comp k u))) x ^ 2)
        (fun _ _ => setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j' : J, ∫ x in K3, pderiv i' (pderiv j' (pderiv a (comp k u))) x ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
      rw [hsum] at hle
      have hcomm_lap : ∫ x in K3, lapScalar (pderiv a (comp k u)) x ^ 2 =
          ∫ x in K3, pderiv a (lapScalar (comp k u)) x ^ 2 :=
        setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => by
          rw [lapScalar_pderiv_comm (contDiff_comp hu k) a x]
      rwa [hcomm_lap] at hle
    have hsum_le : ∑ a : J, ∫ x in K3, pderiv a (pderiv i (pderiv j (comp k u))) x ^ 2 ≤
        ∑ a : J, ∫ x in K3, pderiv a (lapScalar (comp k u)) x ^ 2 :=
      Finset.sum_le_sum fun a _ => hterm_le a
    rw [← integral_finsetSum (f := fun a x => pderiv a (lapScalar (comp k u)) x ^ 2)
      Finset.univ fun a _ => integrableOn_K3_of_continuous
        ((contDiff_pderiv_infty (contDiff_lapScalar_infty (contDiff_comp hu k)) a).continuous.pow 2)] at hsum_le
    exact hsum_le.trans (hlap_grad_le_D3 k)
  -- Expand lapScalar (rhs k)
  have hrhs_cd : ∀ k : J, ContDiff ℝ ∞ (rhs k) := fun k =>
    ((contDiff_lapScalar_infty (contDiff_comp hu k)).sub
      (ContDiff.sum fun j _ => (contDiff_comp hu j).mul (contDiff_pderiv_infty (contDiff_comp hu k) j))).sub
      (contDiff_pderiv_infty hq k)
  have hlap_rhs : ∀ k : J, ∀ x : E3, lapScalar (rhs k) x =
      lapScalar (lapScalar (comp k u)) x
      - (∑ j : J, (lapScalar (comp j u) x * pderiv j (comp k u) x +
          2 * (∑ i : J, pderiv i (comp j u) x * pderiv i (pderiv j (comp k u)) x) +
          comp j u x * pderiv j (lapScalar (comp k u)) x))
      - pderiv k (lapScalar q) x := fun k x => by
    dsimp only [rhs]
    have hsum_cd : ContDiff ℝ ∞ (fun y => ∑ j : J, comp j u y * pderiv j (comp k u) y) :=
      ContDiff.sum fun j _ => (contDiff_comp hu j).mul (contDiff_pderiv_infty (contDiff_comp hu k) j)
    have h1 := lapScalar_sub
      ((contDiff_lapScalar_infty (contDiff_comp hu k)).sub hsum_cd)
      (contDiff_pderiv_infty hq k) x
    have h2 := lapScalar_sub (contDiff_lapScalar_infty (contDiff_comp hu k)) hsum_cd x
    have h3 := lapScalar_sum Finset.univ
      (f := fun j y => comp j u y * pderiv j (comp k u) y)
      (fun j _ => (contDiff_comp hu j).mul (contDiff_pderiv_infty (contDiff_comp hu k) j)) x
    rw [h1, h2, h3, lapScalar_pderiv_comm hq k x]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lapScalar_mul (contDiff_comp hu j) (contDiff_pderiv_infty (contDiff_comp hu k) j) x,
      lapScalar_pderiv_comm (contDiff_comp hu k) j x]
  -- Split the integral into dissipation, pressure, transport, and two nonlinear sums
  rw [integral_const_mul,
    integral_finsetSum (f := fun k x => lapScalar (comp k u) x * lapScalar (rhs k) x)
      Finset.univ fun k _ => integrableOn_K3_of_continuous
        ((contDiff_lapScalar_infty (contDiff_comp hu k)).continuous.mul
          (contDiff_lapScalar_infty (hrhs_cd k)).continuous)]
  -- 1. Dissipation term = -D3
  have hdiss : ∑ k : J, ∫ x in K3, lapScalar (comp k u) x * lapScalar (lapScalar (comp k u)) x = -D3 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ =>
      integral_K3_mul_lapScalar (contDiff_lapScalar_infty (contDiff_comp hu k))
        (isOnePeriodic_lapScalar (isOnePeriodic_comp hu_per k))
  -- 2. Pressure term = 0
  have hpres : ∑ k : J, ∫ x in K3, lapScalar (comp k u) x * pderiv k (lapScalar q) x = 0 := by
    have hibp_k : ∀ k : J, ∫ x in K3, lapScalar (comp k u) x * pderiv k (lapScalar q) x =
        -(∫ x in K3, pderiv k (lapScalar (comp k u)) x * lapScalar q x) := fun k =>
      integral_K3_ibp (contDiff_lapScalar_infty (contDiff_comp hu k)) (contDiff_lapScalar_infty hq)
        (isOnePeriodic_lapScalar (isOnePeriodic_comp hu_per k)) (isOnePeriodic_lapScalar hq_per) k
    simp_rw [hibp_k]
    rw [Finset.sum_neg_distrib,
      ← integral_finsetSum (f := fun k x => pderiv k (lapScalar (comp k u)) x * lapScalar q x)
        Finset.univ fun k _ => integrableOn_K3_of_continuous
          ((contDiff_pderiv_infty (contDiff_lapScalar_infty (contDiff_comp hu k)) k).continuous.mul
            (contDiff_lapScalar_infty hq).continuous)]
    have hz : ∀ x : E3, ∑ k : J, pderiv k (lapScalar (comp k u)) x * lapScalar q x = 0 := fun x => by
      rw [← Finset.sum_mul]
      have hdiv_lap : ∑ k : J, pderiv k (lapScalar (comp k u)) x = 0 := by
        have hcomm : ∀ k : J, pderiv k (lapScalar (comp k u)) x = lapScalar (pderiv k (comp k u)) x :=
          fun k => (lapScalar_pderiv_comm (contDiff_comp hu k) k x).symm
        simp_rw [hcomm]
        rw [← lapScalar_sum Finset.univ (fun k _ => contDiff_pderiv_infty (contDiff_comp hu k) k) x]
        have hfun0 : (fun y => ∑ k : J, pderiv k (comp k u) y) = fun _ => (0 : ℝ) := funext hdiv_sum
        rw [hfun0]
        unfold lapScalar
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : pderiv i (fun _ : E3 => (0 : ℝ)) = fun _ => 0 := funext fun _ => pderiv_const 0 i _
        rw [h0]; exact pderiv_const 0 i x
      rw [hdiv_lap, zero_mul]
    simp [hz]
  -- 3. Transport term = 0
  have htrans : ∀ k : J,
      ∫ x in K3, ∑ j : J, lapScalar (comp k u) x * (comp j u x * pderiv j (lapScalar (comp k u)) x) = 0 := by
    intro k
    let w := lapScalar (comp k u)
    have hw_cd : ContDiff ℝ ∞ w := contDiff_lapScalar_infty (contDiff_comp hu k)
    have hw_per : IsOnePeriodic w := isOnePeriodic_lapScalar (isOnePeriodic_comp hu_per k)
    have hrew : (fun x => ∑ j : J, w x * (comp j u x * pderiv j w x)) =
        fun x => (1 / 2 : ℝ) * ∑ j : J, comp j u x * pderiv j (fun y => w y ^ 2) x :=
      funext fun x => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_sq (hw_cd.differentiable (by simp) x) j]; ring
    rw [hrew, integral_const_mul,
      integral_finsetSum (f := fun j x => comp j u x * pderiv j (fun y => w y ^ 2) x)
        Finset.univ fun j _ => integrableOn_K3_of_continuous
          ((contDiff_comp hu j).continuous.mul (contDiff_pderiv_infty (hw_cd.pow 2) j).continuous)]
    have hibp_j : ∀ j : J, ∫ x in K3, comp j u x * pderiv j (fun y => w y ^ 2) x =
        -(∫ x in K3, pderiv j (comp j u) x * w x ^ 2) := fun j =>
      integral_K3_ibp (contDiff_comp hu j) (hw_cd.pow 2)
        (isOnePeriodic_comp hu_per j) (fun y r => by simp only [hw_per y r]) j
    simp_rw [hibp_j]
    rw [Finset.sum_neg_distrib,
      ← integral_finsetSum (f := fun j x => pderiv j (comp j u) x * w x ^ 2)
        Finset.univ fun j _ => integrableOn_K3_of_continuous
          ((contDiff_pderiv_infty (contDiff_comp hu j) j).continuous.mul (hw_cd.continuous.pow 2))]
    have hz : ∀ x : E3, ∑ j : J, pderiv j (comp j u) x * w x ^ 2 = 0 := fun x => by
      rw [← Finset.sum_mul, hdiv_sum x, zero_mul]
    simp [hz]
  -- 4. Nonlinear term bounds
  set S : ℝ := 15 * Real.sqrt Yval * Real.sqrt (Real.sqrt Wval) * (Real.sqrt (Real.sqrt D3)) ^ 3
  have hS_nn : 0 ≤ S := by positivity
  have hN1_bound : ∀ k j : J,
      |∫ x in K3, pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x| ≤ S :=
    fun k j => trilinear_L4_bound
      (contDiff_pderiv_infty (contDiff_comp hu k) j)
      (contDiff_lapScalar_infty (contDiff_comp hu k))
      (contDiff_lapScalar_infty (contDiff_comp hu j))
      (integral_K3_lapScalar_eq_zero (contDiff_comp hu k) (isOnePeriodic_comp hu_per k))
      (integral_K3_lapScalar_eq_zero (contDiff_comp hu j) (isOnePeriodic_comp hu_per j))
      hY_nn hW_nn hD3_nn (hgrad_le_Y k j) (hlap_le_W k) (hlap_le_W j)
      (hlap_grad_le_D3 k) (hlap_grad_le_D3 j)
  have hN2_bound : ∀ k j i : J,
      |∫ x in K3, pderiv i (comp j u) x * lapScalar (comp k u) x * pderiv i (pderiv j (comp k u)) x| ≤ S :=
    fun k j i => trilinear_L4_bound
      (contDiff_pderiv_infty (contDiff_comp hu j) i)
      (contDiff_lapScalar_infty (contDiff_comp hu k))
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) j) i)
      (integral_K3_lapScalar_eq_zero (contDiff_comp hu k) (isOnePeriodic_comp hu_per k))
      (integral_K3_pderiv_eq_zero (contDiff_pderiv_infty (contDiff_comp hu k) j)
        (isOnePeriodic_pderiv (isOnePeriodic_comp hu_per k) j) i)
      hY_nn hW_nn hD3_nn (hgrad_le_Y j i) (hlap_le_W k) (hhess_le_W k i j)
      (hlap_grad_le_D3 k) (hhess_grad_le_D3 k i j)
  -- Assemble the exact algebraic split for each k
  have hsplit_k : ∀ k : J,
      ∫ x in K3, lapScalar (comp k u) x * lapScalar (rhs k) x =
      (∫ x in K3, lapScalar (comp k u) x * lapScalar (lapScalar (comp k u)) x)
      - (∑ j : J, ∫ x in K3, pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x)
      - 2 * (∑ j : J, ∑ i : J, ∫ x in K3,
          pderiv i (comp j u) x * lapScalar (comp k u) x * pderiv i (pderiv j (comp k u)) x)
      - (∫ x in K3, lapScalar (comp k u) x * pderiv k (lapScalar q) x) := fun k => by
    let P1 : E3 → ℝ := fun x => lapScalar (comp k u) x * lapScalar (lapScalar (comp k u)) x
    let P2 : E3 → ℝ := fun x => ∑ j : J, pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x
    let P3 : E3 → ℝ := fun x => 2 * ∑ j : J, ∑ i : J,
      pderiv i (comp j u) x * lapScalar (comp k u) x * pderiv i (pderiv j (comp k u)) x
    let P4 : E3 → ℝ := fun x => ∑ j : J, lapScalar (comp k u) x * (comp j u x * pderiv j (lapScalar (comp k u)) x)
    let P5 : E3 → ℝ := fun x => lapScalar (comp k u) x * pderiv k (lapScalar q) x
    have hpt : ∀ x : E3, lapScalar (comp k u) x * lapScalar (rhs k) x =
        (((P1 x - P2 x) - P3 x) - P4 x) - P5 x := fun x => by
      rw [hlap_rhs k x]
      dsimp only [P1, P2, P3, P4, P5]
      simp only [Fin.sum_univ_three]
      ring
    have hI1 : IntegrableOn P1 K3 volume := integrableOn_K3_of_continuous
      ((contDiff_lapScalar_infty (contDiff_comp hu k)).continuous.mul
        (contDiff_lapScalar_infty (contDiff_lapScalar_infty (contDiff_comp hu k))).continuous)
    have hI2 : IntegrableOn P2 K3 volume := integrableOn_K3_of_continuous
      (continuous_finsetSum Finset.univ fun j _ =>
        ((contDiff_pderiv_infty (contDiff_comp hu k) j).continuous.mul
          (contDiff_lapScalar_infty (contDiff_comp hu k)).continuous).mul
          (contDiff_lapScalar_infty (contDiff_comp hu j)).continuous)
    have hI3 : IntegrableOn P3 K3 volume := integrableOn_K3_of_continuous
      (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
        continuous_finsetSum Finset.univ fun i _ =>
          ((contDiff_pderiv_infty (contDiff_comp hu j) i).continuous.mul
            (contDiff_lapScalar_infty (contDiff_comp hu k)).continuous).mul
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) j) i).continuous))
    have hI4 : IntegrableOn P4 K3 volume := integrableOn_K3_of_continuous
      (continuous_finsetSum Finset.univ fun j _ =>
        (contDiff_lapScalar_infty (contDiff_comp hu k)).continuous.mul
          ((contDiff_comp hu j).continuous.mul
            (contDiff_pderiv_infty (contDiff_lapScalar_infty (contDiff_comp hu k)) j).continuous))
    have hI5 : IntegrableOn P5 K3 volume := integrableOn_K3_of_continuous
      ((contDiff_lapScalar_infty (contDiff_comp hu k)).continuous.mul
        (contDiff_pderiv_infty (contDiff_lapScalar_infty hq) k).continuous)
    have hI12 : IntegrableOn (fun x => P1 x - P2 x) K3 volume := hI1.sub hI2
    have hI123 : IntegrableOn (fun x => P1 x - P2 x - P3 x) K3 volume := hI12.sub hI3
    have hI1234 : IntegrableOn (fun x => P1 x - P2 x - P3 x - P4 x) K3 volume := hI123.sub hI4
    simp_rw [hpt]
    rw [integral_sub hI1234 hI5, integral_sub hI123 hI4, integral_sub hI12 hI3, integral_sub hI1 hI2,
      htrans k, sub_zero]
    dsimp only [P1, P2, P3, P5]
    rw [integral_finsetSum (f := fun j x => pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x)
        Finset.univ fun j _ => integrableOn_K3_of_continuous
          (((contDiff_pderiv_infty (contDiff_comp hu k) j).continuous.mul
            (contDiff_lapScalar_infty (contDiff_comp hu k)).continuous).mul
            (contDiff_lapScalar_infty (contDiff_comp hu j)).continuous),
      integral_const_mul,
      integral_finsetSum (f := fun j x => ∑ i : J, pderiv i (comp j u) x * lapScalar (comp k u) x *
        pderiv i (pderiv j (comp k u)) x) Finset.univ fun j _ => integrableOn_K3_of_continuous
          (continuous_finsetSum Finset.univ fun i _ =>
            ((contDiff_pderiv_infty (contDiff_comp hu j) i).continuous.mul
              (contDiff_lapScalar_infty (contDiff_comp hu k)).continuous).mul
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) j) i).continuous)]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun j _ =>
      integral_finsetSum (f := fun i x => pderiv i (comp j u) x * lapScalar (comp k u) x *
        pderiv i (pderiv j (comp k u)) x) Finset.univ fun i _ => integrableOn_K3_of_continuous
          (((contDiff_pderiv_infty (contDiff_comp hu j) i).continuous.mul
            (contDiff_lapScalar_infty (contDiff_comp hu k)).continuous).mul
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) j) i).continuous)
  simp_rw [hsplit_k]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hdiss, hpres, sub_zero]
  have hsum_N1 : -(∑ k : J, ∑ j : J, ∫ x in K3,
      pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x) ≤ 9 * S := by
    have h1 : ∀ k j : J, -(∫ x in K3, pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x) ≤ S :=
      fun k j => (neg_le_abs _).trans (hN1_bound k j)
    rw [← Finset.sum_neg_distrib]
    calc ∑ k : J, -(∑ j : J, ∫ x in K3, pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x)
        = ∑ k : J, ∑ j : J, -(∫ x in K3, pderiv j (comp k u) x * lapScalar (comp k u) x * lapScalar (comp j u) x) :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ _k : J, ∑ _j : J, S := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => h1 k j
      _ = 9 * S := by simp [Fin.sum_univ_three]; ring
  have hsum_N2 : -(∑ k : J, ∑ j : J, ∑ i : J, ∫ x in K3,
      pderiv i (comp j u) x * lapScalar (comp k u) x * pderiv i (pderiv j (comp k u)) x) ≤ 27 * S := by
    have h1 : ∀ k j i : J, -(∫ x in K3, pderiv i (comp j u) x * lapScalar (comp k u) x *
        pderiv i (pderiv j (comp k u)) x) ≤ S :=
      fun k j i => (neg_le_abs _).trans (hN2_bound k j i)
    rw [← Finset.sum_neg_distrib]
    calc ∑ k : J, -(∑ j : J, ∑ i : J, ∫ x in K3, pderiv i (comp j u) x * lapScalar (comp k u) x *
          pderiv i (pderiv j (comp k u)) x)
        = ∑ k : J, ∑ j : J, ∑ i : J, -(∫ x in K3, pderiv i (comp j u) x * lapScalar (comp k u) x *
          pderiv i (pderiv j (comp k u)) x) :=
          Finset.sum_congr rfl fun _ _ => by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ _k : J, ∑ _j : J, ∑ _i : J, S :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h1 k j i
      _ = 27 * S := by simp [Fin.sum_univ_three]; ring
  -- Young inequality: 4 c y^3 ≤ 3 y^4 + c^4
  set y : ℝ := Real.sqrt (Real.sqrt D3)
  set c : ℝ := 1000 * Real.sqrt Yval * Real.sqrt (Real.sqrt Wval)
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hc_nn : 0 ≤ c := by positivity
  have hy4 : y ^ 4 = D3 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hD3_nn]
  have hc4 : c ^ 4 = 1000000000000 * Yval ^ 2 * Wval := by
    dsimp only [c]
    have hw4 : (Real.sqrt (Real.sqrt Wval)) ^ 4 = Wval := by
      rw [show (Real.sqrt (Real.sqrt Wval)) ^ 4 = ((Real.sqrt (Real.sqrt Wval)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hW_nn]
    have hy4' : (Real.sqrt Yval) ^ 4 = Yval ^ 2 := by
      rw [show (Real.sqrt Yval) ^ 4 = ((Real.sqrt Yval) ^ 2) ^ 2 by ring, Real.sq_sqrt hY_nn]
    calc (1000 * Real.sqrt Yval * Real.sqrt (Real.sqrt Wval)) ^ 4
        = 1000 ^ 4 * (Real.sqrt Yval) ^ 4 * (Real.sqrt (Real.sqrt Wval)) ^ 4 := by ring
      _ = 1000000000000 * Yval ^ 2 * Wval := by rw [hy4', hw4]; norm_num
  have hyoung : 4 * c * y ^ 3 ≤ 3 * y ^ 4 + c ^ 4 := by
    have hpoly : 0 ≤ (y - c) ^ 2 * (3 * y ^ 2 + 2 * c * y + c ^ 2) := by positivity
    have hid : 3 * y ^ 4 + c ^ 4 - 4 * c * y ^ 3 = (y - c) ^ 2 * (3 * y ^ 2 + 2 * c * y + c ^ 2) := by ring
    linarith
  have h126 : 126 * S ≤ 2 * c * y ^ 3 := by
    dsimp only [S, c, y]
    have : 0 ≤ Real.sqrt Yval * Real.sqrt (Real.sqrt Wval) * (Real.sqrt (Real.sqrt D3)) ^ 3 := by
      positivity
    linarith
  have hYW_nn : 0 ≤ Yval ^ 2 * Wval := by positivity
  rw [hy4, hc4] at hyoung
  linarith

-- Section 5: Main theorem closing H2

theorem ns_periodic_h2_growth_main :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro u₀ _hu₀ T hT v p ⟨hns, hdiv, _hv0, hv, hp, hv_per, hp_per⟩
  intro K Y Z
  change ∃ D > (0 : ℝ), ∀ t ∈ Ioo 0 T,
    0 < Z t ∧ DifferentiableAt ℝ Z t ∧ deriv Z t ≤ D * (Y t) ^ 2 * Z t
  refine ⟨500000000000, by norm_num, fun t ht => ?_⟩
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
  have hv_ioo : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ioo 0 T) :=
    hv.mono (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)
  have hv_comp_ioo : ∀ k : J, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => v q.1 q.2 k) (univ ×ˢ Ioo 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hv_ioo
  -- 0 < Z t and W t ≤ Z t
  let E : ℝ → ℝ := fun s => ∫ x in K3, ‖v x s‖ ^ 2
  let W : ℝ → ℝ := fun s => ∫ x in K3, ‖Δ (v · s) x‖ ^ 2
  have hZ_split : ∀ s ∈ Ico 0 T, Z s = 1 + E s + W s := fun s hs => by
    dsimp only [Z, E, W]
    have h1 : IntegrableOn (fun x => ‖v x s‖ ^ 2) K3 volume :=
      integrableOn_K3_of_continuous ((hv_s s hs).continuous.norm.pow 2)
    have h2 : IntegrableOn (fun x => ‖Δ (v · s) x‖ ^ 2) K3 volume :=
      integrableOn_K3_of_continuous ((continuous_laplacian (hv_s s hs)).norm.pow 2)
    change 1 + ∫ x in K3, (‖v x s‖ ^ 2 + ‖Δ (v · s) x‖ ^ 2) = _
    rw [integral_add h1 h2]; ring
  have hE_nn : 0 ≤ E t := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hW_nn : 0 ≤ W t := setIntegral_nonneg isCompact_K3.measurableSet fun _ _ => sq_nonneg _
  have hZ_pos : 0 < Z t := by rw [hZ_split t ht_ico]; linarith
  have hW_le_Z : W t ≤ Z t := by rw [hZ_split t ht_ico]; linarith
  -- PDE component identity on Ioo 0 T
  have hdt_eq : ∀ (x : E3) (s : ℝ) (_hs : s ∈ Ioo 0 T) (k : J),
      deriv (fun r => v x r k) s =
        lapScalar (comp k (v · s)) x - (∑ j : J, comp j (v · s) x * pderiv j (comp k (v · s)) x) -
          pderiv k (p · s) x := by
    intro x s hs k
    have hs_ico : s ∈ Ico 0 T := Ioo_subset_Ico_self hs
    have hns_x := hns x s hs_ico
    have hdw : derivWithin (v x ·) (Ici 0) s = deriv (v x ·) s :=
      derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)
    have hdiff_s : DifferentiableAt ℝ (v x ·) s :=
      ((contDiffAt_uncurry_Ioo hv_ioo x hs).differentiableAt (by simp)).comp s
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hdt_k : (deriv (v x ·) s) k = deriv (fun r => v x r k) s :=
      ((projE3 k).hasFDerivAt.comp_hasDerivAt s hdiff_s.hasDerivAt).deriv.symm
    rw [hdw] at hns_x
    have hk := congrArg (fun u : E3 => u k) hns_x
    change (deriv (v x ·) s) k + (fderiv ℝ (v · s) x (v x s)) k =
      (Δ (v · s) x) k - gradient (p · s) x k at hk
    rw [hdt_k, fderiv_apply_comp ((hv_s s hs_ico).differentiable (by simp) x) (v x s) k,
      gradient_apply_eq_pderiv k,
      laplacian_apply_eq_lapScalar ((hv_s s hs_ico).of_le (le_infty 2)) x k] at hk
    dsimp only [comp]; linarith
  -- Part 1: HasDerivAt E (-2 * Y t) t
  have hE_deriv : HasDerivAt E (-2 * Y t) t := by
    let F : E3 → ℝ → ℝ := fun x s => ‖v x s‖ ^ 2
    let F' : E3 → ℝ → ℝ := fun x s => 2 * ∑ k : J, v x s k * deriv (fun r => v x r k) s
    have hF_c : ContinuousOn (↿F) (univ ×ˢ Ioo 0 T) := (hv_ioo.continuousOn.norm).pow 2
    have hF'_c : ContinuousOn (↿F') (univ ×ˢ Ioo 0 T) :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ =>
        (hv_comp_ioo k).continuousOn.mul (continuousOn_deriv_uncurry_Ioo (hv_comp_ioo k)))
    have hd_pt : ∀ x : E3, ∀ s ∈ Ioo 0 T, HasDerivAt (F x) (F' x s) s := fun x s hs => by
      have hFeq : F x = fun r => ∑ k : J, (v x r k) ^ 2 := by
        ext r; dsimp only [F]; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      rw [hFeq]
      have hterm : ∀ k : J, HasDerivAt (fun r => (v x r k) ^ 2)
          (2 * v x s k * deriv (fun r => v x r k) s) s := fun k => by
        have hdk : DifferentiableAt ℝ (fun r => v x r k) s :=
          ((contDiffAt_uncurry_Ioo (hv_comp_ioo k) x hs).differentiableAt (by simp)).comp s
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
        have hlap_k : ∀ k : J, (Δ (v · t) x) k = lapScalar (comp k (v · t)) x :=
          fun k => laplacian_apply_eq_lapScalar ((hv_s t ht_ico).of_le (le_infty 2)) x k
        simp_rw [hdt_eq x t ht, hp_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hlap_k]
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
      have hA12 : IntegrableOn (fun x => A1 x - A2 x) K3 volume := hA1.sub hA2
      simp_rw [hterm_eq]
      rw [integral_sub hA12 hA3, integral_sub hA1 hA2, hadv0, hpres0]
      dsimp only [A1, Y]
      rw [integral_const_mul]
      change (2 * ∫ x in K3, inner ℝ (v x t) (Δ (v · t) x)) - 0 - 0 =
        -2 * -(∫ x in K3, inner ℝ (v x t) (Δ (v · t) x))
      ring
    rw [hval] at hE_raw
    exact hE_raw
  -- Part 2: HasDerivAt W and H^2 growth bound
  have hlap_cd_ioo : ∀ k : J,
      ContDiffOn ℝ ∞ (fun q : E3 × ℝ => lapScalar (comp k (v · q.2)) q.1) (univ ×ˢ Ioo 0 T) := fun k => by
    have heq : (fun q : E3 × ℝ => lapScalar (comp k (v · q.2)) q.1) =
        fun q => ∑ i : J, pderiv i (fun y => pderiv i (fun z => v z q.2 k) y) q.1 := rfl
    rw [heq]
    exact ContDiffOn.sum fun i _ => contDiffOn_pderiv_uncurry_Ioo
      (contDiffOn_pderiv_uncurry_Ioo (hv_comp_ioo k) i) i
  have hW_hasDeriv : HasDerivAt W
      (∫ x in K3, 2 * ∑ k : J, lapScalar (comp k (v · t)) x *
        lapScalar (fun y => deriv (fun r => v y r k) t) x) t := by
    let F : E3 → ℝ → ℝ := fun x s => ∑ k : J, lapScalar (comp k (v · s)) x ^ 2
    let F' : E3 → ℝ → ℝ := fun x s =>
      2 * ∑ k : J, lapScalar (comp k (v · s)) x *
        lapScalar (fun y => deriv (fun r => v y r k) s) x
    have hF_c : ContinuousOn (↿F) (univ ×ˢ Ioo 0 T) :=
      continuousOn_finsetSum Finset.univ fun k _ => ((hlap_cd_ioo k).continuousOn).pow 2
    have hF'_c : ContinuousOn (↿F') (univ ×ˢ Ioo 0 T) := by
      refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ =>
        (hlap_cd_ioo k).continuousOn.mul ?_)
      have hdt := continuousOn_deriv_uncurry_Ioo (hlap_cd_ioo k)
      refine hdt.congr fun q hq => ?_
      dsimp only [comp]
      exact (hasDerivAt_lapScalar_comm_Ioo (hv_comp_ioo k) q.1 hq.2).deriv.symm
    have hd_pt : ∀ x : E3, ∀ s ∈ Ioo 0 T, HasDerivAt (F x) (F' x s) s := fun x s hs => by
      have hterm : ∀ k : J, HasDerivAt (fun r => lapScalar (comp k (v · r)) x ^ 2)
          (2 * lapScalar (comp k (v · s)) x *
            lapScalar (fun y => deriv (fun r => v y r k) s) x) s := fun k =>
        ((hasDerivAt_lapScalar_comm_Ioo (hv_comp_ioo k) x hs).pow 2).congr_deriv (by
          have hce : comp k (v · s) = fun y => (v y s).ofLp k := rfl
          rw [hce]; ring)
      have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
      refine hsum.congr_deriv ?_
      dsimp only [F']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hraw := hasDerivAt_integral_K3 ht hF_c hF'_c hd_pt
    have heq_nhds : W =ᶠ[𝓝 t] fun s => ∫ x in K3, F x s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      dsimp only [W, F]
      refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.norm_eq_abs, sq_abs,
        laplacian_apply_eq_lapScalar ((hv_s s (Ioo_subset_Ico_self hs)).of_le (le_infty 2)) x k]
    exact hraw.congr_of_eventuallyEq heq_nhds
  -- Combine E and W into Z
  have hZ_hasDeriv : HasDerivAt Z
      (-2 * Y t + ∫ x in K3, 2 * ∑ k : J, lapScalar (comp k (v · t)) x *
        lapScalar (fun y => deriv (fun r => v y r k) t) x) t := by
    have h1 : HasDerivAt (fun s => 1 + E s + W s)
        (0 + (-2 * Y t) + ∫ x in K3, 2 * ∑ k : J, lapScalar (comp k (v · t)) x *
          lapScalar (fun y => deriv (fun r => v y r k) t) x) t :=
      ((hasDerivAt_const t (1 : ℝ)).add hE_deriv).add hW_hasDeriv
    rw [zero_add] at h1
    have heq : Z =ᶠ[𝓝 t] fun s => 1 + E s + W s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hZ_split s (Ioo_subset_Ico_self hs)
    exact h1.congr_of_eventuallyEq heq
  have hW_bound : ∫ x in K3, 2 * ∑ k : J, lapScalar (comp k (v · t)) x *
      lapScalar (fun y => deriv (fun r => v y r k) t) x ≤
      500000000000 * (Y t) ^ 2 * W t := by
    rw [hY_eq t ht_ico]
    have hfn_eq : ∀ k : J, (fun y => deriv (fun r => v y r k) t) =
        fun y => lapScalar (comp k (v · t)) y -
          (∑ j : J, comp j (v · t) y * pderiv j (comp k (v · t)) y) - pderiv k (p · t) y :=
      fun k => funext fun y => hdt_eq y t ht k
    simp_rw [hfn_eq]
    exact h2_rhs_bound (hv_s t ht_ico) (hp_s t ht_ico) (hv_per t ht_ico) (hp_per t ht_ico)
      (fun x => hdiv x t ht_ico)
  have hZ_bound : deriv Z t ≤ 500000000000 * (Y t) ^ 2 * Z t := by
    rw [hZ_hasDeriv.deriv]
    have h1 : 500000000000 * (Y t) ^ 2 * W t ≤ 500000000000 * (Y t) ^ 2 * Z t :=
      mul_le_mul_of_nonneg_left hW_le_Z (by positivity)
    linarith
  exact ⟨hZ_pos, hZ_hasDeriv.differentiableAt, hZ_bound⟩

end
end OMA.P_NS_Periodic_H2Growth

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1.H2 :=
  OMA.P_NS_Periodic_H2Growth.ns_periodic_h2_growth_main
