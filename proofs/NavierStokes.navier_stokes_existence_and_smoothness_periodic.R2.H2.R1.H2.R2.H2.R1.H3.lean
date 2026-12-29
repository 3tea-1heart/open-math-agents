import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
Step `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R2.H2.R1.H3`:
Static periodic H^2 comparison on the unit cube `K = [0, 1]^3`:
for smooth 1-periodic `w : ℝ³ → ℝ³`, `m ≤ 2`, and `a ∈ K`,
  `∫ x in K ∩ Metric.ball a 1, ‖iteratedFDeriv ℝ m w x‖^2 ≤ 1 + ∫ x in K, (‖w x‖^2 + ‖Δ w x‖^2)`.

Proved by bounding the operator norm of `iteratedFDeriv ℝ m w x` by the Hilbert-Schmidt sum of
partial derivatives of order `m` (`m = 0, 1, 2`), and integrating by parts on the 1-periodic cube
`K = [0, 1]^3` via Fubini and 1D FTC (`f(1) = f(0)`).
Credit: @benfavre
-/

namespace OMA.P_NS_Periodic_StaticH2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology Metric
open scoped Laplacian BigOperators RealInnerProductSpace

noncomputable section

abbrev E3 := ℝ³

def e (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

def K3 : Set E3 := {z : E3 | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

lemma mk3_eta (x : E3) : mk3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma e3_eq_sum (x : E3) : x = ∑ i : Fin 3, x i • e i := by
  ext j
  change x j = ∑ i : Fin 3, x i * (EuclideanSpace.single i (1 : ℝ) j)
  fin_cases j <;> simp [Fin.sum_univ_three, PiLp.single_apply]

lemma le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

def comp (k : Fin 3) (u : E3 → E3) (x : E3) : ℝ := u x k

def pderiv (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (e i)

def projE3 (k : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

@[simp] lemma projE3_apply (k : Fin 3) (x : E3) : projE3 k x = x k := rfl

lemma contDiff_comp {n : WithTop ℕ∞} {u : E3 → E3} (hu : ContDiff ℝ n u) (k : Fin 3) :
    ContDiff ℝ n (comp k u) :=
  (projE3 k).contDiff.comp hu

lemma contDiff_pderiv_infty {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (pderiv i f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp h1

lemma pderiv_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  simp only [pderiv, fderiv_fun_mul hf hg, ContinuousLinearMap.coe_add', Pi.add_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  ring

lemma hasDerivAt_line_pderiv {f : E3 → ℝ} {x : E3} {i : Fin 3} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • e i)) :
    HasDerivAt (fun s : ℝ => f (x + s • e i)) (pderiv i f (x + t • e i)) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • e i) (e i) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • e i) ((1 : ℝ) • e i) t :=
      (hasDerivAt_id t).smul_const (e i)
    simpa using h1.const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

lemma pderiv_comm {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : E3) :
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

lemma pderiv_comp_eq_fderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (i k : Fin 3) :
    pderiv i (comp k u) x = (fderiv ℝ u x (e i)) k := by
  have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u x)) x :=
    (projE3 k).hasFDerivAt.comp x hu.hasFDerivAt
  simpa [pderiv, projE3] using congrArg (fun L => L (e i)) hfd.fderiv

lemma fderiv_apply_comp {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (v : E3) (k : Fin 3) :
    (fderiv ℝ u x v) k = ∑ j : Fin 3, v j * pderiv j (comp k u) x := by
  conv_lhs => rw [e3_eq_sum v]
  rw [map_sum]
  simp only [map_smul, pderiv_comp_eq_fderiv hu]
  change (∑ j : Fin 3, v j • fderiv ℝ u x (e j)) k = _
  simp [Fin.sum_univ_three]

lemma iteratedFDeriv_two_basis_comp {u : E3 → E3} (hu : ContDiff ℝ 2 u) (x : E3) (i j k : Fin 3) :
    (iteratedFDeriv ℝ 2 u x ![e i, e j]) k = pderiv i (pderiv j (comp k u)) x := by
  rw [iteratedFDeriv_two_apply]
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have hcomp_eq : pderiv j (comp k u) = fun y => (projE3 k) ((fderiv ℝ u y) (e j)) := by
    ext y; exact pderiv_comp_eq_fderiv (hu.differentiable (by simp) y) j k
  rw [hcomp_eq]
  have hL : HasFDerivAt (fun y => projE3 k ((ContinuousLinearMap.apply ℝ E3 (e j)) (fderiv ℝ u y)))
      (((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).hasFDerivAt.comp x hu1.hasFDerivAt
  simpa [pderiv, projE3] using (congrArg (fun L => L (e i)) hL.fderiv).symm

lemma iteratedFDeriv_two_apply_comp {u : E3 → E3} (hu : ContDiff ℝ 2 u) (x : E3)
    (v : Fin 2 → E3) (k : Fin 3) :
    (iteratedFDeriv ℝ 2 u x v) k =
      ∑ p : Fin 3 × Fin 3, (v 0 p.1 * v 1 p.2) * pderiv p.1 (pderiv p.2 (comp k u)) x := by
  have hv_eq : v = ![v 0, v 1] := by
    ext r; fin_cases r <;> rfl
  rw [hv_eq, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  let L : E3 →L[ℝ] E3 →L[ℝ] E3 := fderiv ℝ (fderiv ℝ u) x
  have hL : (L (v 0) (v 1)) k =
      ∑ i : Fin 3, ∑ j : Fin 3, (v 0 i * v 1 j) * (L (e i) (e j)) k := by
    conv_lhs => rw [e3_eq_sum (v 0), e3_eq_sum (v 1)]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    simp [Fin.sum_univ_three]
    ring
  change (L (v 0) (v 1)) k = _
  rw [hL, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hb := iteratedFDeriv_two_basis_comp hu x i j k
  rw [iteratedFDeriv_two_apply] at hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  rw [hb]

lemma laplacian_apply_eq_sum_pderiv2 {u : E3 → E3} (hu : ContDiff ℝ 2 u) (x : E3) (k : Fin 3) :
    (Δ u x) k = ∑ j : Fin 3, pderiv j (pderiv j (comp k u)) x := by
  have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hval := congrFun hlap x
  rw [hval]
  change (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun (Fin 3) ℝ j,
    EuclideanSpace.basisFun (Fin 3) ℝ j]) k = _
  have hsum : (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun (Fin 3) ℝ j,
      EuclideanSpace.basisFun (Fin 3) ℝ j]) k =
      ∑ j : Fin 3, (iteratedFDeriv ℝ 2 u x ![e j, e j]) k := by
    simp [e, Fin.sum_univ_three]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => iteratedFDeriv_two_basis_comp hu x j j k

-- Periodicity helpers

lemma isOnePeriodic_comp {w : E3 → E3} (hw : IsOnePeriodic w) (k : Fin 3) :
    IsOnePeriodic (comp k w) := fun x i => congrArg (fun v : E3 => v k) (hw x i)

lemma isOnePeriodic_mul {f g : E3 → ℝ} (hf : IsOnePeriodic f) (hg : IsOnePeriodic g) :
    IsOnePeriodic (fun x => f x * g x) := fun x i => by
  simp only [hf x i, hg x i]

lemma isOnePeriodic_pderiv {f : E3 → ℝ} (hf : IsOnePeriodic f) (i : Fin 3) :
    IsOnePeriodic (pderiv i f) := fun x j => by
  have hshift : (fun y : E3 => f (y + EuclideanSpace.single j (1 : ℝ))) = f :=
    funext fun y => hf y j
  have hfd : fderiv ℝ f (x + EuclideanSpace.single j (1 : ℝ)) = fderiv ℝ f x := by
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (EuclideanSpace.single j (1 : ℝ))
    rw [hshift] at this
    exact this.symm
  simp only [pderiv, hfd]

-- Measure-preserving coordinate splitting and swaps on K3

def prod3Equiv : (ℝ × (ℝ × ℝ)) ≃ᵐ E3 where
  toFun p := mk3 p.1 p.2.1 p.2.2
  invFun x := (x 0, (x 1, x 2))
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv x := mk3_eta x
  measurable_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]; intro i; fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  measurable_invFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable.prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable))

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
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (Fin 3 → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h4 : MeasurePreserving (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure E3) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hcomp := h4.comp (h3.comp h2)
  convert hcomp using 1
  ext ⟨a, b, c⟩ i; fin_cases i <;> rfl

lemma isCompact_K3 : IsCompact K3 := by
  have himg : K3 = prod3Equiv '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    ext x
    constructor
    · intro hx
      refine ⟨(x 0, (x 1, x 2)), ⟨hx 0, hx 1, hx 2⟩, mk3_eta x⟩
    · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩
      intro i; fin_cases i <;> simpa [prod3Equiv, mk3]
  rw [himg]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image prod3Equiv_continuous

lemma integrableOn_K3_of_continuous {f : E3 → ℝ} (hf : Continuous f) :
    IntegrableOn f K3 volume :=
  hf.continuousOn.integrableOn_compact isCompact_K3

def swap0Linear (i : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun j => x (Equiv.swap (0 : Fin 3) i j))
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl

def swap0 (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (swap0Linear i) (swap0Linear i)
      (by ext x j; simp [swap0Linear])
      (by ext x j; simp [swap0Linear])
    norm_map' := fun x => by
      change ‖swap0Linear i x‖ = ‖x‖
      have hs12 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have hs21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      have hsq : ‖swap0Linear i x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        fin_cases i <;> simp [swap0Linear, Fin.sum_univ_three, hs12, hs21] <;> ring
      nlinarith [norm_nonneg (swap0Linear i x), norm_nonneg x] }

lemma swap0_e (i j : Fin 3) : swap0 i (e j) = e (Equiv.swap (0 : Fin 3) i j) := by
  ext k
  change (e j) (Equiv.swap (0 : Fin 3) i k) = (e (Equiv.swap (0 : Fin 3) i j)) k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e, PiLp.single_apply, Equiv.swap_apply_def]

lemma swap0_e0 (i : Fin 3) : swap0 i (e 0) = e i := by
  simpa using swap0_e i 0

lemma swap0_preimage_K3 (i : Fin 3) : (swap0 i) ⁻¹' K3 = K3 := by
  ext x
  simp only [Set.mem_preimage, K3, Set.mem_setOf_eq]
  constructor
  · intro hx j
    have := hx (Equiv.swap (0 : Fin 3) i j)
    simpa [swap0, swap0Linear] using this
  · intro hx j
    exact hx (Equiv.swap (0 : Fin 3) i j)

-- Periodic integration by parts on K3 = [0, 1]^3

lemma integral_K3_pderiv_eq_zero {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsOnePeriodic f)
    (i : Fin 3) : ∫ x in K3, pderiv i f x = 0 := by
  let g : E3 → ℝ := fun y => f (swap0 i y)
  have hg_cd : ContDiff ℝ ∞ g := hf.comp (swap0 i).contDiff
  have hg_per : IsOnePeriodic g := fun y j => by
    change f (swap0 i (y + EuclideanSpace.single j (1 : ℝ))) = f (swap0 i y)
    rw [map_add]
    have heq : swap0 i (EuclideanSpace.single j (1 : ℝ)) =
        EuclideanSpace.single (Equiv.swap (0 : Fin 3) i j) (1 : ℝ) := swap0_e i j
    rw [heq]
    exact hper (swap0 i y) (Equiv.swap (0 : Fin 3) i j)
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
    simp only [Set.mem_preimage, K3, Set.mem_setOf_eq, Set.mem_prod]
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
    have hm1 : mk3 1 q.1 q.2 = mk3 0 q.1 q.2 + EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext j; fin_cases j <;> simp [mk3, PiLp.single_apply]
    rw [hm1]
    exact hg_per (mk3 0 q.1 q.2) 0
  rw [h1eq, sub_self]
  rfl

lemma integral_K3_ibp {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hpf : IsOnePeriodic f) (hpg : IsOnePeriodic g) (i : Fin 3) :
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

-- Pointwise Hilbert-Schmidt norm bounds for m = 1 and m = 2

lemma norm_fderiv_sq_le_sum_pderiv_sq {w : E3 → E3} (hw : ContDiff ℝ ∞ w) (x : E3) :
    ‖iteratedFDeriv ℝ 1 w x‖ ^ 2 ≤ ∑ k : Fin 3, ∑ i : Fin 3, pderiv i (comp k w) x ^ 2 := by
  rw [norm_iteratedFDeriv_one]
  set S : ℝ := ∑ k : Fin 3, ∑ i : Fin 3, pderiv i (comp k w) x ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hop : ‖fderiv ℝ w x‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun v => ?_
    have hsq : ‖fderiv ℝ w x v‖ ^ 2 ≤ (Real.sqrt S * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_nn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      calc ∑ k : Fin 3, (fderiv ℝ w x v k) ^ 2
          = ∑ k : Fin 3, (∑ i : Fin 3, v i * pderiv i (comp k w) x) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [fderiv_apply_comp (hw.differentiable (by simp) x) v k]
        _ ≤ ∑ k : Fin 3, (∑ i : Fin 3, v i ^ 2) * (∑ i : Fin 3, pderiv i (comp k w) x ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i)
              (fun i => pderiv i (comp k w) x)
        _ = S * ∑ i : Fin 3, v i ^ 2 := by
            rw [← Finset.mul_sum, mul_comm]
    nlinarith [norm_nonneg (fderiv ℝ w x v), mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)]
  calc ‖fderiv ℝ w x‖ ^ 2 ≤ (Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = S := Real.sq_sqrt hS_nn

lemma norm_iteratedFDeriv_two_sq_le_sum_pderiv2_sq {w : E3 → E3} (hw : ContDiff ℝ ∞ w) (x : E3) :
    ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 ≤
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2 := by
  set S : ℝ := ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  have hop : ‖iteratedFDeriv ℝ 2 w x‖ ≤ Real.sqrt S := by
    refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg S) fun v => ?_
    have hprod : ∏ r : Fin 2, ‖v r‖ = ‖v 0‖ * ‖v 1‖ := Fin.prod_univ_two _
    rw [hprod]
    have hsq : ‖iteratedFDeriv ℝ 2 w x v‖ ^ 2 ≤ (Real.sqrt S * (‖v 0‖ * ‖v 1‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_nn, mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      have hfactor : ∑ p : Fin 3 × Fin 3, (v 0 p.1 * v 1 p.2) ^ 2 =
          (∑ i : Fin 3, v 0 i ^ 2) * (∑ j : Fin 3, v 1 j ^ 2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc ∑ k : Fin 3, ((iteratedFDeriv ℝ 2 w x v) k) ^ 2
          = ∑ k : Fin 3, (∑ p : Fin 3 × Fin 3,
              (v 0 p.1 * v 1 p.2) * pderiv p.1 (pderiv p.2 (comp k w)) x) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [iteratedFDeriv_two_apply_comp (hw.of_le (le_infty 2)) x v k]
        _ ≤ ∑ k : Fin 3, (∑ p : Fin 3 × Fin 3, (v 0 p.1 * v 1 p.2) ^ 2) *
              (∑ p : Fin 3 × Fin 3, pderiv p.1 (pderiv p.2 (comp k w)) x ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun p : Fin 3 × Fin 3 => v 0 p.1 * v 1 p.2)
              (fun p : Fin 3 × Fin 3 => pderiv p.1 (pderiv p.2 (comp k w)) x)
        _ = (∑ p : Fin 3 × Fin 3, (v 0 p.1 * v 1 p.2) ^ 2) *
              ∑ k : Fin 3, ∑ p : Fin 3 × Fin 3, pderiv p.1 (pderiv p.2 (comp k w)) x ^ 2 := by
            rw [← Finset.mul_sum]
        _ = S * ((∑ i : Fin 3, v 0 i ^ 2) * (∑ j : Fin 3, v 1 j ^ 2)) := by
            rw [hfactor, mul_comm]
            congr 1
            refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
    have hrhs_nn : 0 ≤ Real.sqrt S * (‖v 0‖ * ‖v 1‖) := by positivity
    nlinarith [norm_nonneg (iteratedFDeriv ℝ 2 w x v)]
  calc ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 ≤ (Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = S := Real.sq_sqrt hS_nn

-- Integrated H^1 and H^2 bounds on K3

lemma integral_K3_m1_le {w : E3 → E3} (hw : ContDiff ℝ ∞ w) (hper : IsOnePeriodic w) :
    ∫ x in K3, ‖iteratedFDeriv ℝ 1 w x‖ ^ 2 ≤ ∫ x in K3, (‖w x‖ ^ 2 + ‖Δ w x‖ ^ 2) := by
  have hint_lhs : IntegrableOn (fun x => ‖iteratedFDeriv ℝ 1 w x‖ ^ 2) K3 volume :=
    integrableOn_K3_of_continuous (((hw.continuous_iteratedFDeriv (hm := le_infty 1)).norm).pow 2)
  have hint_hs : IntegrableOn (fun x => ∑ k : Fin 3, ∑ i : Fin 3, pderiv i (comp k w) x ^ 2) K3 volume :=
    integrableOn_K3_of_continuous (continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun i _ => (contDiff_pderiv_infty (contDiff_comp hw k) i).continuous.pow 2)
  have hstep1 : ∫ x in K3, ‖iteratedFDeriv ℝ 1 w x‖ ^ 2 ≤
      ∫ x in K3, ∑ k : Fin 3, ∑ i : Fin 3, pderiv i (comp k w) x ^ 2 :=
    setIntegral_mono_on hint_lhs hint_hs isCompact_K3.measurableSet
      fun x _ => norm_fderiv_sq_le_sum_pderiv_sq hw x
  have hstep2 : ∫ x in K3, (∑ k : Fin 3, ∑ i : Fin 3, pderiv i (comp k w) x ^ 2) =
      ∫ x in K3, (-(∑ k : Fin 3, comp k w x * (Δ w x) k)) := by
    rw [integral_finsetSum (f := fun k x => ∑ i : Fin 3, pderiv i (comp k w) x ^ 2) Finset.univ
      fun k _ => integrableOn_K3_of_continuous
        (continuous_finsetSum _ fun i _ =>
          (contDiff_pderiv_infty (contDiff_comp hw k) i).continuous.pow 2)]
    have hterm : ∀ k : Fin 3,
        ∫ x in K3, (∑ i : Fin 3, pderiv i (comp k w) x ^ 2) =
          ∫ x in K3, (-(comp k w x * (Δ w x) k)) := fun k => by
      rw [integral_finsetSum (f := fun i x => pderiv i (comp k w) x ^ 2) Finset.univ
        fun i _ => integrableOn_K3_of_continuous
          ((contDiff_pderiv_infty (contDiff_comp hw k) i).continuous.pow 2)]
      have hibp : ∀ i : Fin 3,
          ∫ x in K3, pderiv i (comp k w) x ^ 2 =
            -(∫ x in K3, comp k w x * pderiv i (pderiv i (comp k w)) x) := fun i => by
        have hsq : (fun x => pderiv i (comp k w) x ^ 2) =
            fun x => pderiv i (comp k w) x * pderiv i (comp k w) x := by ext x; ring
        rw [hsq]
        have h := integral_K3_ibp (contDiff_comp hw k) (contDiff_pderiv_infty (contDiff_comp hw k) i)
          (isOnePeriodic_comp hper k) (isOnePeriodic_pderiv (isOnePeriodic_comp hper k) i) i
        linarith
      simp_rw [hibp]
      rw [Finset.sum_neg_distrib]
      rw [← integral_finsetSum (f := fun i x => comp k w x * pderiv i (pderiv i (comp k w)) x)
        Finset.univ fun i _ => integrableOn_K3_of_continuous ((contDiff_comp hw k).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) i) i).continuous),
        ← integral_neg]
      refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => ?_
      rw [laplacian_apply_eq_sum_pderiv2 (hw.of_le (le_infty 2)) x k, Finset.mul_sum]
    simp_rw [hterm]
    rw [← integral_finsetSum (f := fun k x => -(comp k w x * (Δ w x) k)) Finset.univ
      fun k _ => integrableOn_K3_of_continuous
        (((contDiff_comp hw k).continuous.mul (continuous_finsetSum Finset.univ fun j _ =>
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) j) j).continuous)).neg.congr
          (fun x => by
            rw [laplacian_apply_eq_sum_pderiv2 (hw.of_le (le_infty 2)) x k]
            rfl))]
    refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ =>
      Finset.sum_neg_distrib (f := fun i => comp i w x * (Δ w x) i)
  have hlap_cont : Continuous (fun x => Δ w x) := by
    have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
      (EuclideanSpace.basisFun (Fin 3) ℝ)
    rw [hlap]
    exact continuous_finsetSum _ fun j _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) E3
        ![EuclideanSpace.basisFun (Fin 3) ℝ j, EuclideanSpace.basisFun (Fin 3) ℝ j]).continuous.comp
        (hw.continuous_iteratedFDeriv (hm := le_infty 2))
  have hint_neg : IntegrableOn (fun x => -(∑ k : Fin 3, comp k w x * (Δ w x) k)) K3 volume :=
    integrableOn_K3_of_continuous ((continuous_finsetSum _ fun k _ =>
      (contDiff_comp hw k).continuous.mul ((projE3 k).continuous.comp hlap_cont)).neg)
  have hint_rhs : IntegrableOn (fun x => ‖w x‖ ^ 2 + ‖Δ w x‖ ^ 2) K3 volume :=
    integrableOn_K3_of_continuous ((hw.continuous.norm.pow 2).add (hlap_cont.norm.pow 2))
  have hstep3 : ∫ x in K3, (-(∑ k : Fin 3, comp k w x * (Δ w x) k)) ≤
      ∫ x in K3, (‖w x‖ ^ 2 + ‖Δ w x‖ ^ 2) := by
    refine setIntegral_mono_on hint_neg hint_rhs isCompact_K3.measurableSet fun x _ => ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [comp]
    nlinarith [sq_nonneg (w x k + (Δ w x) k)]
  linarith

lemma integral_K3_m2_le {w : E3 → E3} (hw : ContDiff ℝ ∞ w) (hper : IsOnePeriodic w) :
    ∫ x in K3, ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 ≤ ∫ x in K3, (‖w x‖ ^ 2 + ‖Δ w x‖ ^ 2) := by
  have hint_lhs : IntegrableOn (fun x => ‖iteratedFDeriv ℝ 2 w x‖ ^ 2) K3 volume :=
    integrableOn_K3_of_continuous (((hw.continuous_iteratedFDeriv (hm := le_infty 2)).norm).pow 2)
  have hint_hs : IntegrableOn
      (fun x => ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2)
      K3 volume :=
    integrableOn_K3_of_continuous (continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) j) i).continuous.pow 2)
  have hstep1 : ∫ x in K3, ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 ≤
      ∫ x in K3, ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2 :=
    setIntegral_mono_on hint_lhs hint_hs isCompact_K3.measurableSet
      fun x _ => norm_iteratedFDeriv_two_sq_le_sum_pderiv2_sq hw x
  have hstep2 : ∫ x in K3,
      (∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2) =
      ∫ x in K3, ‖Δ w x‖ ^ 2 := by
    have hpair : ∀ (k i j : Fin 3),
        ∫ x in K3, pderiv i (pderiv j (comp k w)) x ^ 2 =
          ∫ x in K3, pderiv j (pderiv j (comp k w)) x * pderiv i (pderiv i (comp k w)) x := by
      intro k i j
      set f : E3 → ℝ := comp k w
      have hf : ContDiff ℝ ∞ f := contDiff_comp hw k
      have hpf : IsOnePeriodic f := isOnePeriodic_comp hper k
      have hfj : ContDiff ℝ ∞ (pderiv j f) := contDiff_pderiv_infty hf j
      have hpfj : IsOnePeriodic (pderiv j f) := isOnePeriodic_pderiv hpf j
      have hfij : ContDiff ℝ ∞ (pderiv i (pderiv j f)) := contDiff_pderiv_infty hfj i
      have hpfij : IsOnePeriodic (pderiv i (pderiv j f)) := isOnePeriodic_pderiv hpfj i
      have hsq : (fun x => pderiv i (pderiv j f) x ^ 2) =
          fun x => pderiv i (pderiv j f) x * pderiv i (pderiv j f) x := by ext x; ring
      rw [hsq]
      have hibp1 := integral_K3_ibp hfj hfij hpfj hpfij i
      have hcomm : ∀ x : E3, pderiv i (pderiv i (pderiv j f)) x =
          pderiv j (pderiv i (pderiv i f)) x := fun x => by
        have h1 : pderiv i (pderiv j f) = pderiv j (pderiv i f) :=
          funext fun y => pderiv_comm (hf.of_le (le_infty 2)) i j y
        rw [h1]
        exact pderiv_comm ((contDiff_pderiv_infty hf i).of_le (le_infty 2)) i j x
      have hfii : ContDiff ℝ ∞ (pderiv i (pderiv i f)) :=
        contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i
      have hpfii : IsOnePeriodic (pderiv i (pderiv i f)) :=
        isOnePeriodic_pderiv (isOnePeriodic_pderiv hpf i) i
      have hibp2 := integral_K3_ibp hfj hfii hpfj hpfii j
      have heq_int : ∫ x in K3, pderiv j f x * pderiv i (pderiv i (pderiv j f)) x =
          ∫ x in K3, pderiv j f x * pderiv j (pderiv i (pderiv i f)) x :=
        setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => by rw [hcomm x]
      linarith
    rw [integral_finsetSum (f := fun k x =>
      ∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2) Finset.univ
      fun k _ => integrableOn_K3_of_continuous
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) j) i).continuous.pow 2))]
    have hcomp_lap : ∀ k : Fin 3,
        ∫ x in K3, (∑ i : Fin 3, ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2) =
          ∫ x in K3, ((Δ w x) k) ^ 2 := fun k => by
      rw [integral_finsetSum (f := fun i x =>
        ∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2) Finset.univ
        fun i _ => integrableOn_K3_of_continuous
          (continuous_finsetSum _ fun j _ =>
            ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) j) i).continuous.pow 2))]
      have hi_eq : ∀ i : Fin 3,
          ∫ x in K3, (∑ j : Fin 3, pderiv i (pderiv j (comp k w)) x ^ 2) =
            ∫ x in K3, (∑ j : Fin 3,
              pderiv j (pderiv j (comp k w)) x * pderiv i (pderiv i (comp k w)) x) := fun i => by
        rw [integral_finsetSum (f := fun j x => pderiv i (pderiv j (comp k w)) x ^ 2) Finset.univ
          fun j _ => integrableOn_K3_of_continuous
            ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) j) i).continuous.pow 2)]
        rw [integral_finsetSum (f := fun j x =>
          pderiv j (pderiv j (comp k w)) x * pderiv i (pderiv i (comp k w)) x) Finset.univ
          fun j _ => integrableOn_K3_of_continuous
            ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) j) j).continuous.mul
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) i) i).continuous)]
        exact Finset.sum_congr rfl fun j _ => hpair k i j
      simp_rw [hi_eq]
      rw [← integral_finsetSum (f := fun i x =>
        ∑ j : Fin 3, pderiv j (pderiv j (comp k w)) x * pderiv i (pderiv i (comp k w)) x) Finset.univ
        fun i _ => integrableOn_K3_of_continuous
          (continuous_finsetSum _ fun j _ =>
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) j) j).continuous.mul
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hw k) i) i).continuous)]
      refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => ?_
      rw [laplacian_apply_eq_sum_pderiv2 (hw.of_le (le_infty 2)) x k, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [hcomp_lap]
    have hlap_cont : Continuous (fun x => Δ w x) := by
      have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
        (EuclideanSpace.basisFun (Fin 3) ℝ)
      rw [hlap]
      exact continuous_finsetSum _ fun j _ =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) E3
          ![EuclideanSpace.basisFun (Fin 3) ℝ j, EuclideanSpace.basisFun (Fin 3) ℝ j]).continuous.comp
          (hw.continuous_iteratedFDeriv (hm := le_infty 2))
    rw [← integral_finsetSum (f := fun k x => ((Δ w x) k) ^ 2) Finset.univ fun k _ =>
      integrableOn_K3_of_continuous (((projE3 k).continuous.comp hlap_cont).pow 2)]
    refine setIntegral_congr_fun isCompact_K3.measurableSet fun x _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
  have hlap_cont : Continuous (fun x => Δ w x) := by
    have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
      (EuclideanSpace.basisFun (Fin 3) ℝ)
    rw [hlap]
    exact continuous_finsetSum _ fun j _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) E3
        ![EuclideanSpace.basisFun (Fin 3) ℝ j, EuclideanSpace.basisFun (Fin 3) ℝ j]).continuous.comp
        (hw.continuous_iteratedFDeriv (hm := le_infty 2))
  have hstep3 : ∫ x in K3, ‖Δ w x‖ ^ 2 ≤ ∫ x in K3, (‖w x‖ ^ 2 + ‖Δ w x‖ ^ 2) :=
    setIntegral_mono_on (integrableOn_K3_of_continuous (hlap_cont.norm.pow 2))
      (integrableOn_K3_of_continuous ((hw.continuous.norm.pow 2).add (hlap_cont.norm.pow 2)))
      isCompact_K3.measurableSet fun x _ => le_add_of_nonneg_left (sq_nonneg _)
  linarith

-- Main theorem closing H3

theorem ns_periodic_static_h2_main :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1.H3 := by
  intro w hw hper K m hm a _ha
  change (∫ x in K3 ∩ Metric.ball a 1, ‖iteratedFDeriv ℝ m w x‖ ^ 2) ≤
    1 + ∫ x in K3, (‖w x‖ ^ 2 + ‖Δ w x‖ ^ 2)
  have hint_m : IntegrableOn (fun x => ‖iteratedFDeriv ℝ m w x‖ ^ 2) K3 volume :=
    integrableOn_K3_of_continuous (((hw.continuous_iteratedFDeriv (hm := le_infty m)).norm).pow 2)
  have hsub : ∫ x in K3 ∩ Metric.ball a 1, ‖iteratedFDeriv ℝ m w x‖ ^ 2 ≤
      ∫ x in K3, ‖iteratedFDeriv ℝ m w x‖ ^ 2 :=
    setIntegral_mono_set hint_m (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hx.1)
  have hbound : ∫ x in K3, ‖iteratedFDeriv ℝ m w x‖ ^ 2 ≤
      ∫ x in K3, (‖w x‖ ^ 2 + ‖Δ w x‖ ^ 2) := by
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hlap_cont : Continuous (fun x => Δ w x) := by
        have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
          (EuclideanSpace.basisFun (Fin 3) ℝ)
        rw [hlap]
        exact continuous_finsetSum _ fun j _ =>
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) E3
            ![EuclideanSpace.basisFun (Fin 3) ℝ j, EuclideanSpace.basisFun (Fin 3) ℝ j]).continuous.comp
            (hw.continuous_iteratedFDeriv (hm := le_infty 2))
      refine setIntegral_mono_on hint_m
        (integrableOn_K3_of_continuous ((hw.continuous.norm.pow 2).add (hlap_cont.norm.pow 2)))
        isCompact_K3.measurableSet fun x _ => ?_
      rw [norm_iteratedFDeriv_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · exact integral_K3_m1_le hw hper
    · exact integral_K3_m2_le hw hper
  linarith

end
end OMA.P_NS_Periodic_StaticH2

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1.H3 :=
  OMA.P_NS_Periodic_StaticH2.ns_periodic_static_h2_main
