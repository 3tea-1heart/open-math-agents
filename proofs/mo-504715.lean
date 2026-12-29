import OMAStatements.S_mo_504715
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

open scoped Manifold ContDiff Bundle Topology
open Set Filter Function

namespace F1Disproof

/-! ### Section 1: Equivalence `ℂ × ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 4)` and standard `J0` -/

abbrev E4 := EuclideanSpace ℝ (Fin (2 * 2))
abbrev C2 := ℂ × ℂ

noncomputable def eC2Linear : C2 ≃ₗ[ℝ] E4 where
  toFun p := WithLp.toLp 2 ![p.1.re, p.1.im, p.2.re, p.2.im]
  invFun x := (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' r p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    rcases p with ⟨u, v⟩
    ext <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp

noncomputable def eC2 : C2 ≃L[ℝ] E4 :=
  eC2Linear.toContinuousLinearEquiv

lemma eC2_apply_0 (p : C2) : eC2 p 0 = p.1.re := rfl
lemma eC2_apply_1 (p : C2) : eC2 p 1 = p.1.im := rfl
lemma eC2_apply_2 (p : C2) : eC2 p 2 = p.2.re := rfl
lemma eC2_apply_3 (p : C2) : eC2 p 3 = p.2.im := rfl

lemma eC2_symm_fst (x : E4) : (eC2.symm x).1 = ⟨x 0, x 1⟩ := rfl
lemma eC2_symm_snd (x : E4) : (eC2.symm x).2 = ⟨x 2, x 3⟩ := rfl

noncomputable def mulIC2 : C2 →L[ℝ] C2 :=
  (LinearMap.lsmul ℂ C2 Complex.I).restrictScalars ℝ |>.toContinuousLinearMap

lemma mulIC2_apply (p : C2) : mulIC2 p = (Complex.I * p.1, Complex.I * p.2) := rfl

noncomputable def J0 : E4 →L[ℝ] E4 :=
  (eC2.toContinuousLinearMap.comp mulIC2).comp eC2.symm.toContinuousLinearMap

lemma J0_eC2 (p : C2) : J0 (eC2 p) = eC2 (Complex.I * p.1, Complex.I * p.2) := by
  simp [J0, mulIC2_apply]

lemma J0_sq (v : E4) : J0 (J0 v) = -v := by
  have hv := eC2.apply_symm_apply v
  rw [← hv, J0_eC2, J0_eC2]
  have h1 : Complex.I * (Complex.I * (eC2.symm v).1) = -(eC2.symm v).1 := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  have h2 : Complex.I * (Complex.I * (eC2.symm v).2) = -(eC2.symm v).2 := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [h1, h2]
  change eC2 (-(eC2.symm v)) = -eC2 (eC2.symm v)
  exact map_neg eC2 _

lemma J0_smul_circle (z : Circle) (p : C2) :
    (z : ℂ).re • eC2 p + (z : ℂ).im • J0 (eC2 p) = eC2 ((z : ℂ) * p.1, (z : ℂ) * p.2) := by
  rw [J0_eC2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Prod.ext <;> apply Complex.ext <;> simp <;> ring

lemma fderiv_comm_J0_of_differentiableAt {f : C2 → C2} {z : C2}
    (hf : DifferentiableAt ℂ f z) (v : E4) :
    fderiv ℝ (fun x : E4 ↦ eC2 (f (eC2.symm x))) (eC2 z) (J0 v) =
      J0 (fderiv ℝ (fun x : E4 ↦ eC2 (f (eC2.symm x))) (eC2 z) v) := by
  have h1 : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z :=
    hf.hasFDerivAt.restrictScalars ℝ
  have h1' : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) (eC2.symm (eC2 z)) := by
    simpa using h1
  have h2 : HasFDerivAt (fun x : E4 ↦ f (eC2.symm x))
      (((fderiv ℂ f z).restrictScalars ℝ).comp eC2.symm.toContinuousLinearMap) (eC2 z) :=
    h1'.comp (eC2 z) eC2.symm.hasFDerivAt
  have hcomp : HasFDerivAt (fun x : E4 ↦ eC2 (f (eC2.symm x)))
      ((eC2.toContinuousLinearMap.comp ((fderiv ℂ f z).restrictScalars ℝ)).comp
        eC2.symm.toContinuousLinearMap) (eC2 z) := by
    have h3 := eC2.hasFDerivAt.comp (eC2 z) h2
    rw [← ContinuousLinearMap.comp_assoc] at h3
    exact h3
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, J0, mulIC2_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hsmul : (Complex.I * (eC2.symm v).1, Complex.I * (eC2.symm v).2) =
      Complex.I • eC2.symm v := rfl
  rw [hsmul]
  change eC2 ((fderiv ℂ f z) (Complex.I • eC2.symm v)) =
    eC2 (Complex.I • (fderiv ℂ f z) (eC2.symm v))
  rw [map_smul]

lemma differentiableAt_complex_of_comm_J0 {F : E4 → E4} {z : C2}
    (hF : DifferentiableAt ℝ F (eC2 z))
    (hJ : ∀ v : E4, fderiv ℝ F (eC2 z) (J0 v) = J0 (fderiv ℝ F (eC2 z) v)) :
    DifferentiableAt ℂ (fun w : C2 ↦ eC2.symm (F (eC2 w))) z := by
  set g : C2 → C2 := fun w ↦ eC2.symm (F (eC2 w))
  have hg : HasFDerivAt g
      ((eC2.symm.toContinuousLinearMap.comp (fderiv ℝ F (eC2 z))).comp
        eC2.toContinuousLinearMap) z :=
    eC2.symm.hasFDerivAt.comp z (hF.hasFDerivAt.comp z eC2.hasFDerivAt)
  set L : C2 →L[ℝ] C2 :=
    (eC2.symm.toContinuousLinearMap.comp (fderiv ℝ F (eC2 z))).comp eC2.toContinuousLinearMap
  have hLI : ∀ w : C2, L (Complex.I • w) = Complex.I • L w := by
    intro w
    have hw : eC2 (Complex.I • w) = J0 (eC2 w) := by
      rw [J0_eC2]; rfl
    change eC2.symm (fderiv ℝ F (eC2 z) (eC2 (Complex.I • w))) =
      Complex.I • eC2.symm (fderiv ℝ F (eC2 z) (eC2 w))
    rw [hw, hJ (eC2 w)]
    set u := fderiv ℝ F (eC2 z) (eC2 w)
    have hu := eC2.apply_symm_apply u
    rw [← hu, J0_eC2, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  let Lc : C2 →L[ℂ] C2 :=
    { toLinearMap :=
        { toFun := L
          map_add' := L.map_add
          map_smul' := fun c w ↦ by
            have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
            rw [hc, add_smul, map_add, mul_smul, Complex.coe_smul, Complex.coe_smul,
              map_smul, map_smul, hLI, ← Complex.coe_smul, ← Complex.coe_smul,
              ← mul_smul, ← add_smul]
            rfl }
      cont := L.continuous }
  have hgc : HasFDerivAt g Lc z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
    simpa [Lc] using hg
  exact hgc.differentiableAt

lemma contDiffOn_real_of_complex {f : C2 → C2} {s : Set E4}
    (hf : ContDiffOn ℂ ∞ f (eC2.symm '' s)) :
    ContDiffOn ℝ ∞ (fun x : E4 ↦ eC2 (f (eC2.symm x))) s := by
  have h1 : ContDiffOn ℝ ∞ f (eC2.symm '' s) := hf.restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (fun x : E4 ↦ f (eC2.symm x)) s :=
    h1.comp eC2.symm.contDiff.contDiffOn (mapsTo_image _ _)
  exact eC2.contDiff.comp_contDiffOn h2

/-! ### Section 2: Construction of the Hirzebruch surface `F1 = Bl_0(ℂP²)` -/

abbrev Amb := (Fin 3 → Fin 3 → ℂ) × (Fin 2 → Fin 2 → ℂ)

noncomputable def normSq3 (x : Fin 3 → ℂ) : ℝ := ∑ i : Fin 3, ‖x i‖ ^ 2
noncomputable def normSq2 (y : Fin 2 → ℂ) : ℝ := ∑ j : Fin 2, ‖y j‖ ^ 2

noncomputable def proj3 (x : Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun i j ↦ (x i * star (x j)) / (normSq3 x : ℂ)

noncomputable def proj2 (y : Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j ↦ (y i * star (y j)) / (normSq2 y : ℂ)

noncomputable def mkAmb (x : Fin 3 → ℂ) (y : Fin 2 → ℂ) : Amb :=
  (proj3 x, proj2 y)

lemma normSq3_nonneg (x : Fin 3 → ℂ) : 0 ≤ normSq3 x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma normSq2_nonneg (y : Fin 2 → ℂ) : 0 ≤ normSq2 y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma normSq3_pos_of_ne {x : Fin 3 → ℂ} {i : Fin 3} (hi : x i ≠ 0) : 0 < normSq3 x := by
  have hle : ‖x i‖ ^ 2 ≤ normSq3 x :=
    Finset.single_le_sum (f := fun k : Fin 3 ↦ ‖x k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi)) hle

lemma normSq2_pos_of_ne {y : Fin 2 → ℂ} {j : Fin 2} (hj : y j ≠ 0) : 0 < normSq2 y := by
  have hle : ‖y j‖ ^ 2 ≤ normSq2 y :=
    Finset.single_le_sum (f := fun k : Fin 2 ↦ ‖y k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj)) hle

lemma normSq3_smul (c : ℂ) (x : Fin 3 → ℂ) :
    normSq3 (c • x) = ‖c‖ ^ 2 * normSq3 x := by
  simp only [normSq3, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma normSq2_smul (c : ℂ) (y : Fin 2 → ℂ) :
    normSq2 (c • y) = ‖c‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma mul_star_self_eq_norm_sq (c : ℂ) : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma proj3_smul {c : ℂ} (hc : c ≠ 0) (x : Fin 3 → ℂ) : proj3 (c • x) = proj3 x := by
  ext i j
  simp only [proj3, Pi.smul_apply, smul_eq_mul, star_mul', normSq3_smul, Complex.ofReal_mul]
  have hc2 : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hmul : c * x i * (star c * star (x j)) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (x i * star (x j)) := by
    rw [← mul_star_self_eq_norm_sq]; ring
  rw [hmul, mul_div_mul_left _ _ hc2]

lemma proj2_smul {c : ℂ} (hc : c ≠ 0) (y : Fin 2 → ℂ) : proj2 (c • y) = proj2 y := by
  ext i j
  simp only [proj2, Pi.smul_apply, smul_eq_mul, star_mul', normSq2_smul, Complex.ofReal_mul]
  have hc2 : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hmul : c * y i * (star c * star (y j)) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (y i * star (y j)) := by
    rw [← mul_star_self_eq_norm_sq]; ring
  rw [hmul, mul_div_mul_left _ _ hc2]

lemma proj3_div_diag {x : Fin 3 → ℂ} {i j : Fin 3} (hj : x j ≠ 0) :
    proj3 x i j / proj3 x j j = x i / x j := by
  have hn : (normSq3 x : ℂ) ≠ 0 := by
    exact_mod_cast (normSq3_pos_of_ne hj).ne'
  have hsj : star (x j) ≠ 0 := star_ne_zero.mpr hj
  simp only [proj3]
  rw [div_div_div_cancel_right₀ hn, mul_div_mul_right _ _ hsj]

lemma proj2_div_diag {y : Fin 2 → ℂ} {i j : Fin 2} (hj : y j ≠ 0) :
    proj2 y i j / proj2 y j j = y i / y j := by
  have hn : (normSq2 y : ℂ) ≠ 0 := by
    exact_mod_cast (normSq2_pos_of_ne hj).ne'
  have hsj : star (y j) ≠ 0 := star_ne_zero.mpr hj
  simp only [proj2]
  rw [div_div_div_cancel_right₀ hn, mul_div_mul_right _ _ hsj]

lemma proj3_diag_ne_zero_iff {x : Fin 3 → ℂ} (hx : 0 < normSq3 x) (i : Fin 3) :
    proj3 x i i ≠ 0 ↔ x i ≠ 0 := by
  have hn : (normSq3 x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp [proj3, hn]

lemma proj2_diag_ne_zero_iff {y : Fin 2 → ℂ} (hy : 0 < normSq2 y) (j : Fin 2) :
    proj2 y j j ≠ 0 ↔ y j ≠ 0 := by
  have hn : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  simp [proj2, hn]

def F1Set : Set Amb :=
  { p | ∃ (x : Fin 3 → ℂ) (y : Fin 2 → ℂ),
    normSq3 x = 1 ∧ normSq2 y = 1 ∧ x 0 * y 1 = x 1 * y 0 ∧ p = mkAmb x y }

abbrev F1 := { p : Amb // p ∈ F1Set }

lemma mkAmb_mem_F1Set {x : Fin 3 → ℂ} {y : Fin 2 → ℂ}
    (hx : 0 < normSq3 x) (hy : 0 < normSq2 y) (hxy : x 0 * y 1 = x 1 * y 0) :
    mkAmb x y ∈ F1Set := by
  set rx : ℝ := Real.sqrt (normSq3 x)
  set ry : ℝ := Real.sqrt (normSq2 y)
  have hrx : 0 < rx := Real.sqrt_pos.mpr hx
  have hry : 0 < ry := Real.sqrt_pos.mpr hy
  set cx : ℂ := ((rx⁻¹ : ℝ) : ℂ)
  set cy : ℂ := ((ry⁻¹ : ℝ) : ℂ)
  have hcx : cx ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hrx.ne')
  have hcy : cy ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hry.ne')
  refine ⟨cx • x, cy • y, ?_, ?_, ?_, ?_⟩
  · rw [normSq3_smul]
    have hnorm : ‖cx‖ ^ 2 = (normSq3 x)⁻¹ := by
      simp [cx, rx, Real.sq_sqrt hx.le, inv_pow]
    rw [hnorm, inv_mul_cancel₀ hx.ne']
  · rw [normSq2_smul]
    have hnorm : ‖cy‖ ^ 2 = (normSq2 y)⁻¹ := by
      simp [cy, ry, Real.sq_sqrt hy.le, inv_pow]
    rw [hnorm, inv_mul_cancel₀ hy.ne']
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc cx * x 0 * (cy * y 1) = cx * cy * (x 0 * y 1) := by ring
      _ = cx * cy * (x 1 * y 0) := by rw [hxy]
      _ = cx * x 1 * (cy * y 0) := by ring
  · simp only [mkAmb, proj3_smul hcx, proj2_smul hcy]

noncomputable def mkF1 (x : Fin 3 → ℂ) (y : Fin 2 → ℂ)
    (hx : 0 < normSq3 x) (hy : 0 < normSq2 y) (hxy : x 0 * y 1 = x 1 * y 0) : F1 :=
  ⟨mkAmb x y, mkAmb_mem_F1Set hx hy hxy⟩

instance instCompactSpaceF1 : CompactSpace F1 := by
  rw [← isCompact_univ_iff]
  have hcomp : IsCompact F1Set := by
    let K : Set ((Fin 3 → ℂ) × (Fin 2 → ℂ)) :=
      { xy | normSq3 xy.1 = 1 ∧ normSq2 xy.2 = 1 ∧ xy.1 0 * xy.2 1 = xy.1 1 * xy.2 0 }
    have hK_closed : IsClosed K := by
      have h1 : IsClosed { xy : (Fin 3 → ℂ) × (Fin 2 → ℂ) | normSq3 xy.1 = 1 } :=
        isClosed_eq (by unfold normSq3; fun_prop) continuous_const
      have h2 : IsClosed { xy : (Fin 3 → ℂ) × (Fin 2 → ℂ) | normSq2 xy.2 = 1 } :=
        isClosed_eq (by unfold normSq2; fun_prop) continuous_const
      have h3 : IsClosed { xy : (Fin 3 → ℂ) × (Fin 2 → ℂ) | xy.1 0 * xy.2 1 = xy.1 1 * xy.2 0 } :=
        isClosed_eq (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter h3)
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun xy hxy ↦ ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      constructor
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hle : ‖xy.1 i‖ ^ 2 ≤ 1 := by
          rw [← hxy.1]
          exact Finset.single_le_sum (f := fun k ↦ ‖xy.1 k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        nlinarith [norm_nonneg (xy.1 i)]
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have hle : ‖xy.2 j‖ ^ 2 ≤ 1 := by
          rw [← hxy.2.1]
          exact Finset.single_le_sum (f := fun k ↦ ‖xy.2 k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        nlinarith [norm_nonneg (xy.2 j)]
    have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    have hcont : ContinuousOn (fun xy : (Fin 3 → ℂ) × (Fin 2 → ℂ) ↦ mkAmb xy.1 xy.2) K := by
      refine ContinuousOn.prodMk ?_ ?_
      · refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
        refine ContinuousOn.div (by fun_prop) (by unfold normSq3; fun_prop) fun xy hxy ↦ ?_
        simp [hxy.1]
      · refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
        refine ContinuousOn.div (by fun_prop) (by unfold normSq2; fun_prop) fun xy hxy ↦ ?_
        simp [hxy.2.1]
    have himg : (fun xy : (Fin 3 → ℂ) × (Fin 2 → ℂ) ↦ mkAmb xy.1 xy.2) '' K = F1Set := by
      ext p
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
        exact ⟨x, y, hx, hy, hxy, rfl⟩
      · rintro ⟨x, y, hx, hy, hxy, rfl⟩
        exact ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    rw [← himg]
    exact hK_comp.image_of_continuousOn hcont
  exact isCompact_iff_isCompact_univ.mp hcomp

/-! ### The 4 holomorphic charts on `F1` -/

noncomputable def c00Inv (z : E4) : F1 :=
  let uv := eC2.symm z
  mkF1 ![1, uv.1, uv.2] ![1, uv.1]
    (normSq3_pos_of_ne (i := 0) (by simp))
    (normSq2_pos_of_ne (j := 0) (by simp))
    (by simp)

noncomputable def c11Inv (z : E4) : F1 :=
  let uv := eC2.symm z
  mkF1 ![uv.1, 1, uv.2] ![uv.1, 1]
    (normSq3_pos_of_ne (i := 1) (by simp))
    (normSq2_pos_of_ne (j := 1) (by simp))
    (by simp)

noncomputable def c20Inv (z : E4) : F1 :=
  let uv := eC2.symm z
  mkF1 ![uv.1, uv.1 * uv.2, 1] ![1, uv.2]
    (normSq3_pos_of_ne (i := 2) (by simp))
    (normSq2_pos_of_ne (j := 0) (by simp))
    (by simp)

noncomputable def c21Inv (z : E4) : F1 :=
  let uv := eC2.symm z
  mkF1 ![uv.1 * uv.2, uv.1, 1] ![uv.2, 1]
    (normSq3_pos_of_ne (i := 2) (by simp))
    (normSq2_pos_of_ne (j := 1) (by simp))
    (by simp)

lemma continuous_mkAmb_of_pos {α : Type*} [TopologicalSpace α]
    {fx : α → Fin 3 → ℂ} {fy : α → Fin 2 → ℂ}
    (hfx : Continuous fx) (hfy : Continuous fy)
    (hpx : ∀ a, 0 < normSq3 (fx a)) (hpy : ∀ a, 0 < normSq2 (fy a)) :
    Continuous (fun a ↦ mkAmb (fx a) (fy a)) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    refine Continuous.div (by fun_prop) (by unfold normSq3; fun_prop) fun a ↦ ?_
    exact_mod_cast (hpx a).ne'
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    refine Continuous.div (by fun_prop) (by unfold normSq2; fun_prop) fun a ↦ ?_
    exact_mod_cast (hpy a).ne'

noncomputable def c00 : OpenPartialHomeomorph F1 E4 where
  toFun p := eC2 (p.val.1 1 0 / p.val.1 0 0, p.val.1 2 0 / p.val.1 0 0)
  invFun := c00Inv
  source := { p : F1 | p.val.1 0 0 ≠ 0 }
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := by
    change proj3 ![1, (eC2.symm z).1, (eC2.symm z).2] 0 0 ≠ 0
    rw [proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 0) (by simp))]
    simp
  left_inv' p hp := by
    rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
    have hxpos : 0 < normSq3 x := by linarith
    have hypos : 0 < normSq2 y := by linarith
    have hx0 : x 0 ≠ 0 := (proj3_diag_ne_zero_iff hxpos 0).mp hp
    have hy0 : y 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hxy
      have hy1' : y 1 = 0 := (mul_eq_zero.mp hxy).resolve_left hx0
      have : normSq2 y = 0 := by
        simp [normSq2, Fin.sum_univ_two, h0, hy1']
      linarith
    ext1
    change mkAmb ![1, proj3 x 1 0 / proj3 x 0 0, proj3 x 2 0 / proj3 x 0 0]
      ![1, proj3 x 1 0 / proj3 x 0 0] = mkAmb x y
    rw [proj3_div_diag hx0, proj3_div_diag hx0]
    have hx_eq : ![1, x 1 / x 0, x 2 / x 0] = (x 0)⁻¹ • x := by
      ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hx0]
    have hy_eq : ![1, x 1 / x 0] = (y 0)⁻¹ • y := by
      ext j; fin_cases j
      · simp [inv_mul_cancel₀ hy0]
      · change x 1 / x 0 = (y 0)⁻¹ * y 1
        field_simp [hx0, hy0]; linear_combination -hxy
    rw [hx_eq, hy_eq]
    simp only [mkAmb, proj3_smul (inv_ne_zero hx0), proj2_smul (inv_ne_zero hy0)]
  right_inv' z _ := by
    change eC2 (proj3 ![1, (eC2.symm z).1, (eC2.symm z).2] 1 0 /
        proj3 ![1, (eC2.symm z).1, (eC2.symm z).2] 0 0,
      proj3 ![1, (eC2.symm z).1, (eC2.symm z).2] 2 0 /
        proj3 ![1, (eC2.symm z).1, (eC2.symm z).2] 0 0) = z
    rw [proj3_div_diag (by simp), proj3_div_diag (by simp)]
    simp
  open_source := isOpen_ne.preimage (by fun_prop)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine eC2.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_mkAmb_of_pos ?_ ?_ (fun z ↦ normSq3_pos_of_ne (i := 0) (by simp))
      (fun z ↦ normSq2_pos_of_ne (j := 0) (by simp))
    · refine continuous_pi fun i ↦ ?_
      fin_cases i <;> dsimp <;> fun_prop
    · refine continuous_pi fun j ↦ ?_
      fin_cases j <;> dsimp <;> fun_prop

noncomputable def c11 : OpenPartialHomeomorph F1 E4 where
  toFun p := eC2 (p.val.1 0 1 / p.val.1 1 1, p.val.1 2 1 / p.val.1 1 1)
  invFun := c11Inv
  source := { p : F1 | p.val.1 1 1 ≠ 0 }
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := by
    change proj3 ![(eC2.symm z).1, 1, (eC2.symm z).2] 1 1 ≠ 0
    rw [proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 1) (by simp))]
    simp
  left_inv' p hp := by
    rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
    have hxpos : 0 < normSq3 x := by linarith
    have hypos : 0 < normSq2 y := by linarith
    have hx1' : x 1 ≠ 0 := (proj3_diag_ne_zero_iff hxpos 1).mp hp
    have hy1' : y 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero] at hxy
      have hy0' : y 0 = 0 := (mul_eq_zero.mp hxy.symm).resolve_left hx1'
      have : normSq2 y = 0 := by
        simp [normSq2, Fin.sum_univ_two, hy0', h1]
      linarith
    ext1
    change mkAmb ![proj3 x 0 1 / proj3 x 1 1, 1, proj3 x 2 1 / proj3 x 1 1]
      ![proj3 x 0 1 / proj3 x 1 1, 1] = mkAmb x y
    rw [proj3_div_diag hx1', proj3_div_diag hx1']
    have hx_eq : ![x 0 / x 1, 1, x 2 / x 1] = (x 1)⁻¹ • x := by
      ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hx1']
    have hy_eq : ![x 0 / x 1, 1] = (y 1)⁻¹ • y := by
      ext j; fin_cases j
      · change x 0 / x 1 = (y 1)⁻¹ * y 0
        field_simp [hx1', hy1']; linear_combination hxy
      · simp [inv_mul_cancel₀ hy1']
    rw [hx_eq, hy_eq]
    simp only [mkAmb, proj3_smul (inv_ne_zero hx1'), proj2_smul (inv_ne_zero hy1')]
  right_inv' z _ := by
    change eC2 (proj3 ![(eC2.symm z).1, 1, (eC2.symm z).2] 0 1 /
        proj3 ![(eC2.symm z).1, 1, (eC2.symm z).2] 1 1,
      proj3 ![(eC2.symm z).1, 1, (eC2.symm z).2] 2 1 /
        proj3 ![(eC2.symm z).1, 1, (eC2.symm z).2] 1 1) = z
    rw [proj3_div_diag (by simp), proj3_div_diag (by simp)]
    simp
  open_source := isOpen_ne.preimage (by fun_prop)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine eC2.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_mkAmb_of_pos ?_ ?_ (fun z ↦ normSq3_pos_of_ne (i := 1) (by simp))
      (fun z ↦ normSq2_pos_of_ne (j := 1) (by simp))
    · refine continuous_pi fun i ↦ ?_
      fin_cases i <;> dsimp <;> fun_prop
    · refine continuous_pi fun j ↦ ?_
      fin_cases j <;> dsimp <;> fun_prop

noncomputable def c20 : OpenPartialHomeomorph F1 E4 where
  toFun p := eC2 (p.val.1 0 2 / p.val.1 2 2, p.val.2 1 0 / p.val.2 0 0)
  invFun := c20Inv
  source := { p : F1 | p.val.1 2 2 ≠ 0 ∧ p.val.2 0 0 ≠ 0 }
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := by
    refine ⟨?_, ?_⟩
    · change proj3 ![(eC2.symm z).1, (eC2.symm z).1 * (eC2.symm z).2, 1] 2 2 ≠ 0
      rw [proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp))]; simp
    · change proj2 ![1, (eC2.symm z).2] 0 0 ≠ 0
      rw [proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 0) (by simp))]; simp
  left_inv' p hp := by
    rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
    have hxpos : 0 < normSq3 x := by linarith
    have hypos : 0 < normSq2 y := by linarith
    have hx2 : x 2 ≠ 0 := (proj3_diag_ne_zero_iff hxpos 2).mp hp.1
    have hy0 : y 0 ≠ 0 := (proj2_diag_ne_zero_iff hypos 0).mp hp.2
    ext1
    change mkAmb ![proj3 x 0 2 / proj3 x 2 2,
        (proj3 x 0 2 / proj3 x 2 2) * (proj2 y 1 0 / proj2 y 0 0), 1]
      ![1, proj2 y 1 0 / proj2 y 0 0] = mkAmb x y
    rw [proj3_div_diag hx2, proj2_div_diag hy0]
    have hx_eq : ![x 0 / x 2, (x 0 / x 2) * (y 1 / y 0), 1] = (x 2)⁻¹ • x := by
      ext i; fin_cases i
      · simp [div_eq_inv_mul]
      · change (x 0 / x 2) * (y 1 / y 0) = (x 2)⁻¹ * x 1
        field_simp [hx2, hy0]; linear_combination hxy
      · simp [inv_mul_cancel₀ hx2]
    have hy_eq : ![1, y 1 / y 0] = (y 0)⁻¹ • y := by
      ext j; fin_cases j <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hy0]
    rw [hx_eq, hy_eq]
    simp only [mkAmb, proj3_smul (inv_ne_zero hx2), proj2_smul (inv_ne_zero hy0)]
  right_inv' z _ := by
    change eC2 (proj3 ![(eC2.symm z).1, (eC2.symm z).1 * (eC2.symm z).2, 1] 0 2 /
        proj3 ![(eC2.symm z).1, (eC2.symm z).1 * (eC2.symm z).2, 1] 2 2,
      proj2 ![1, (eC2.symm z).2] 1 0 / proj2 ![1, (eC2.symm z).2] 0 0) = z
    rw [proj3_div_diag (by simp), proj2_div_diag (by simp)]
    simp
  open_source := (isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine eC2.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp.1
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp.2
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_mkAmb_of_pos ?_ ?_ (fun z ↦ normSq3_pos_of_ne (i := 2) (by simp))
      (fun z ↦ normSq2_pos_of_ne (j := 0) (by simp))
    · refine continuous_pi fun i ↦ ?_
      fin_cases i <;> dsimp <;> fun_prop
    · refine continuous_pi fun j ↦ ?_
      fin_cases j <;> dsimp <;> fun_prop

noncomputable def c21 : OpenPartialHomeomorph F1 E4 where
  toFun p := eC2 (p.val.1 1 2 / p.val.1 2 2, p.val.2 0 1 / p.val.2 1 1)
  invFun := c21Inv
  source := { p : F1 | p.val.1 2 2 ≠ 0 ∧ p.val.2 1 1 ≠ 0 }
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := by
    refine ⟨?_, ?_⟩
    · change proj3 ![(eC2.symm z).1 * (eC2.symm z).2, (eC2.symm z).1, 1] 2 2 ≠ 0
      rw [proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp))]; simp
    · change proj2 ![(eC2.symm z).2, 1] 1 1 ≠ 0
      rw [proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 1) (by simp))]; simp
  left_inv' p hp := by
    rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
    have hxpos : 0 < normSq3 x := by linarith
    have hypos : 0 < normSq2 y := by linarith
    have hx2 : x 2 ≠ 0 := (proj3_diag_ne_zero_iff hxpos 2).mp hp.1
    have hy1' : y 1 ≠ 0 := (proj2_diag_ne_zero_iff hypos 1).mp hp.2
    ext1
    change mkAmb ![(proj3 x 1 2 / proj3 x 2 2) * (proj2 y 0 1 / proj2 y 1 1),
        proj3 x 1 2 / proj3 x 2 2, 1]
      ![proj2 y 0 1 / proj2 y 1 1, 1] = mkAmb x y
    rw [proj3_div_diag hx2, proj2_div_diag hy1']
    have hx_eq : ![(x 1 / x 2) * (y 0 / y 1), x 1 / x 2, 1] = (x 2)⁻¹ • x := by
      ext i; fin_cases i
      · change (x 1 / x 2) * (y 0 / y 1) = (x 2)⁻¹ * x 0
        field_simp [hx2, hy1']; linear_combination -hxy
      · simp [div_eq_inv_mul]
      · simp [inv_mul_cancel₀ hx2]
    have hy_eq : ![y 0 / y 1, 1] = (y 1)⁻¹ • y := by
      ext j; fin_cases j <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hy1']
    rw [hx_eq, hy_eq]
    simp only [mkAmb, proj3_smul (inv_ne_zero hx2), proj2_smul (inv_ne_zero hy1')]
  right_inv' z _ := by
    change eC2 (proj3 ![(eC2.symm z).1 * (eC2.symm z).2, (eC2.symm z).1, 1] 1 2 /
        proj3 ![(eC2.symm z).1 * (eC2.symm z).2, (eC2.symm z).1, 1] 2 2,
      proj2 ![(eC2.symm z).2, 1] 0 1 / proj2 ![(eC2.symm z).2, 1] 1 1) = z
    rw [proj3_div_diag (by simp), proj2_div_diag (by simp)]
    simp
  open_source := (isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine eC2.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp.1
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hp.2
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_mkAmb_of_pos ?_ ?_ (fun z ↦ normSq3_pos_of_ne (i := 2) (by simp))
      (fun z ↦ normSq2_pos_of_ne (j := 1) (by simp))
    · refine continuous_pi fun i ↦ ?_
      fin_cases i <;> dsimp <;> fun_prop
    · refine continuous_pi fun j ↦ ?_
      fin_cases j <;> dsimp <;> fun_prop

lemma mem_charts_cover (p : F1) :
    p ∈ c00.source ∨ p ∈ c11.source ∨ p ∈ c20.source ∨ p ∈ c21.source := by
  rcases p with ⟨p, x, y, hx1, hy1, _, rfl⟩
  have hxpos : 0 < normSq3 x := by linarith
  have hypos : 0 < normSq2 y := by linarith
  by_cases h0 : x 0 ≠ 0
  · exact Or.inl ((proj3_diag_ne_zero_iff hxpos 0).mpr h0)
  · by_cases h1 : x 1 ≠ 0
    · exact Or.inr (Or.inl ((proj3_diag_ne_zero_iff hxpos 1).mpr h1))
    · push Not at h0 h1
      have h2 : x 2 ≠ 0 := by
        intro h2
        have : normSq3 x = 0 := by simp [normSq3, Fin.sum_univ_three, h0, h1, h2]
        linarith
      have h2' : proj3 x 2 2 ≠ 0 := (proj3_diag_ne_zero_iff hxpos 2).mpr h2
      by_cases hy0 : y 0 ≠ 0
      · exact Or.inr (Or.inr (Or.inl ⟨h2', (proj2_diag_ne_zero_iff hypos 0).mpr hy0⟩))
      · push Not at hy0
        have hy1' : y 1 ≠ 0 := by
          intro h
          have : normSq2 y = 0 := by simp [normSq2, Fin.sum_univ_two, hy0, h]
          linarith
        exact Or.inr (Or.inr (Or.inr ⟨h2', (proj2_diag_ne_zero_iff hypos 1).mpr hy1'⟩))

instance instConnectedSpaceF1 : ConnectedSpace F1 := by
  let p0 : F1 := c00.symm (eC2 (1, 1))
  have hp0_00 : p0 ∈ c00.source := c00.map_target trivial
  have hp0_11 : p0 ∈ c11.source := by
    change proj3 ![1, 1, 1] 1 1 ≠ 0
    rw [proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 0) (by simp))]; simp
  have hp0_20 : p0 ∈ c20.source := by
    refine ⟨?_, ?_⟩
    · change proj3 ![1, 1, 1] 2 2 ≠ 0
      rw [proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 0) (by simp))]; simp
    · change proj2 ![1, 1] 0 0 ≠ 0
      rw [proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 0) (by simp))]; simp
  have hp0_21 : p0 ∈ c21.source := by
    refine ⟨?_, ?_⟩
    · change proj3 ![1, 1, 1] 2 2 ≠ 0
      rw [proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 0) (by simp))]; simp
    · change proj2 ![1, 1] 1 1 ≠ 0
      rw [proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 0) (by simp))]; simp
  have hpre : ∀ c : OpenPartialHomeomorph F1 E4, c.target = univ → IsPreconnected c.source := by
    intro c hc
    have hsrc : c.source = c.symm '' univ := by
      rw [← hc, c.symm_image_target_eq_source]
    rw [hsrc]
    exact isPreconnected_univ.image _ (hc ▸ c.continuousOn_invFun)
  have h00 := hpre c00 rfl
  have h11 := hpre c11 rfl
  have h20 := hpre c20 rfl
  have h21 := hpre c21 rfl
  have hu1 : IsPreconnected (c00.source ∪ c11.source) :=
    h00.union' ⟨p0, hp0_00, hp0_11⟩ h11
  have hu2 : IsPreconnected ((c00.source ∪ c11.source) ∪ c20.source) :=
    hu1.union' ⟨p0, Or.inl hp0_00, hp0_20⟩ h20
  have hu3 : IsPreconnected (((c00.source ∪ c11.source) ∪ c20.source) ∪ c21.source) :=
    hu2.union' ⟨p0, Or.inl (Or.inl hp0_00), hp0_21⟩ h21
  have huniv : (((c00.source ∪ c11.source) ∪ c20.source) ∪ c21.source) = univ := by
    ext p; simp only [mem_union, mem_univ, iff_true]
    rcases mem_charts_cover p with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [huniv] at hu3
  exact @ConnectedSpace.mk F1 _ ⟨hu3⟩ ⟨p0⟩

/-! ### ChartedSpace, holomorphic transitions, `IsManifold`, and `J_F1` -/

noncomputable instance instChartedSpaceF1 : ChartedSpace E4 F1 where
  atlas := {c00, c11, c20, c21}
  chartAt p := by
    classical
    exact if p ∈ c00.source then c00
    else if p ∈ c11.source then c11
    else if p ∈ c20.source then c20
    else c21
  mem_chart_source p := by
    classical
    split_ifs with h0 h1 h2
    · exact h0
    · exact h1
    · exact h2
    · rcases mem_charts_cover p with h | h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact absurd h h2
      · exact h
  chart_mem_atlas p := by
    classical
    split_ifs <;> simp

/-- Helper: if `e' ∘ e.symm` agrees on `(e.symm ≫ₕ e').source` with a complex-smooth function `g`,
then `e' ∘ e.symm` is `C^∞` over `ℝ` and its `fderiv` commutes with `J0` on `(e.symm ≫ₕ e').source`. -/
lemma transition_smooth_and_hol {e e' : OpenPartialHomeomorph F1 E4}
    {g : C2 → C2}
    (hdom : ∀ x ∈ (e.symm ≫ₕ e').source, e' (e.symm x) = eC2 (g (eC2.symm x)))
    (hg : ContDiffOn ℂ ∞ g (eC2.symm '' (e.symm ≫ₕ e').source)) :
    ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source ∧
      ∀ x ∈ (e.symm ≫ₕ e').source, ∀ v : E4,
        fderiv ℝ (e.symm ≫ₕ e') x (J0 v) = J0 (fderiv ℝ (e.symm ≫ₕ e') x v) := by
  have hopen : IsOpen (e.symm ≫ₕ e').source := (e.symm ≫ₕ e').open_source
  have hcont : ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
    (contDiffOn_real_of_complex hg).congr fun x hx ↦ hdom x hx
  refine ⟨hcont, fun x hx v ↦ ?_⟩
  have hEq : (e.symm ≫ₕ e') =ᶠ[𝓝 x] (fun y : E4 ↦ eC2 (g (eC2.symm y))) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ hdom y hy
  rw [hEq.fderiv_eq]
  have hUopen : IsOpen (eC2.symm '' (e.symm ≫ₕ e').source) :=
    eC2.symm.toHomeomorph.isOpenMap _ hopen
  have hdiff : DifferentiableAt ℂ g (eC2.symm x) :=
    (hg.differentiableOn (by simp)).differentiableAt (hUopen.mem_nhds (mem_image_of_mem _ hx))
  have h := fderiv_comm_J0_of_differentiableAt hdiff v
  simpa using h

lemma trans_c00_c11 :
    ContDiffOn ℝ ∞ (c00.symm ≫ₕ c11) (c00.symm ≫ₕ c11).source ∧
    ∀ x ∈ (c00.symm ≫ₕ c11).source, ∀ v : E4,
      fderiv ℝ (c00.symm ≫ₕ c11) x (J0 v) = J0 (fderiv ℝ (c00.symm ≫ₕ c11) x v) := by
  have hne : ∀ x ∈ (c00.symm ≫ₕ c11).source, (eC2.symm x).1 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 1 1 ≠ 0 := hx.2
    have h2 := (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 0) (by simp)) 1).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (1 / uv.1, uv.2 / uv.1)) ?_ ?_
  · intro x hx
    have hu := hne x hx
    change eC2 (proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 0 1 /
        proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 1 1,
      proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 2 1 /
        proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 1 1) = _
    rw [proj3_div_diag (by simpa using hu), proj3_div_diag (by simpa using hu)]
    simp
  · refine ContDiffOn.prodMk ?_ ?_
    · exact contDiffOn_const.div contDiffOn_fst fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact hne x hx
    · exact contDiffOn_snd.div contDiffOn_fst fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_c11_c00 :
    ContDiffOn ℝ ∞ (c11.symm ≫ₕ c00) (c11.symm ≫ₕ c00).source ∧
    ∀ x ∈ (c11.symm ≫ₕ c00).source, ∀ v : E4,
      fderiv ℝ (c11.symm ≫ₕ c00) x (J0 v) = J0 (fderiv ℝ (c11.symm ≫ₕ c00) x v) := by
  have hne : ∀ x ∈ (c11.symm ≫ₕ c00).source, (eC2.symm x).1 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 0 0 ≠ 0 := hx.2
    have h2 := (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 1) (by simp)) 0).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (1 / uv.1, uv.2 / uv.1)) ?_ ?_
  · intro x hx
    have hu := hne x hx
    change eC2 (proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 1 0 /
        proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 0 0,
      proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 2 0 /
        proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 0 0) = _
    rw [proj3_div_diag (by simpa using hu), proj3_div_diag (by simpa using hu)]
    simp
  · refine ContDiffOn.prodMk ?_ ?_
    · exact contDiffOn_const.div contDiffOn_fst fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact hne x hx
    · exact contDiffOn_snd.div contDiffOn_fst fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_c00_c20 :
    ContDiffOn ℝ ∞ (c00.symm ≫ₕ c20) (c00.symm ≫ₕ c20).source ∧
    ∀ x ∈ (c00.symm ≫ₕ c20).source, ∀ v : E4,
      fderiv ℝ (c00.symm ≫ₕ c20) x (J0 v) = J0 (fderiv ℝ (c00.symm ≫ₕ c20) x v) := by
  have hne : ∀ x ∈ (c00.symm ≫ₕ c20).source, (eC2.symm x).2 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 2 2 ≠ 0 := hx.2.1
    have h2 := (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 0) (by simp)) 2).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (1 / uv.2, uv.1)) ?_ ?_
  · intro x hx
    have hv := hne x hx
    change eC2 (proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 0 2 /
        proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 2 2,
      proj2 ![1, (eC2.symm x).1] 1 0 / proj2 ![1, (eC2.symm x).1] 0 0) = _
    rw [proj3_div_diag (by simpa using hv), proj2_div_diag (by simp)]
    simp
  · refine ContDiffOn.prodMk ?_ contDiffOn_fst
    exact contDiffOn_const.div contDiffOn_snd fun uv huv ↦ by
      rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_c20_c00 :
    ContDiffOn ℝ ∞ (c20.symm ≫ₕ c00) (c20.symm ≫ₕ c00).source ∧
    ∀ x ∈ (c20.symm ≫ₕ c00).source, ∀ v : E4,
      fderiv ℝ (c20.symm ≫ₕ c00) x (J0 v) = J0 (fderiv ℝ (c20.symm ≫ₕ c00) x v) := by
  have hne : ∀ x ∈ (c20.symm ≫ₕ c00).source, (eC2.symm x).1 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 0 0 ≠ 0 := hx.2
    have h2 := (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 0).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (uv.2, 1 / uv.1)) ?_ ?_
  · intro x hx
    have hu := hne x hx
    change eC2 (proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 1 0 /
        proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 0 0,
      proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 2 0 /
        proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 0 0) = _
    rw [proj3_div_diag (by simpa using hu), proj3_div_diag (by simpa using hu)]
    simp [mul_div_cancel_left₀ _ hu]
  · refine ContDiffOn.prodMk contDiffOn_snd ?_
    exact contDiffOn_const.div contDiffOn_fst fun uv huv ↦ by
      rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_c00_c21 :
    ContDiffOn ℝ ∞ (c00.symm ≫ₕ c21) (c00.symm ≫ₕ c21).source ∧
    ∀ x ∈ (c00.symm ≫ₕ c21).source, ∀ v : E4,
      fderiv ℝ (c00.symm ≫ₕ c21) x (J0 v) = J0 (fderiv ℝ (c00.symm ≫ₕ c21) x v) := by
  have hne : ∀ x ∈ (c00.symm ≫ₕ c21).source, (eC2.symm x).2 ≠ 0 ∧ (eC2.symm x).1 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 2 2 ≠ 0 := hx.2.1
    have h2 : proj2 ![1, (eC2.symm x).1] 1 1 ≠ 0 := hx.2.2
    exact ⟨by simpa using (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 0) (by simp)) 2).mp h1,
           by simpa using (proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 0) (by simp)) 1).mp h2⟩
  refine transition_smooth_and_hol (g := fun uv ↦ (uv.1 / uv.2, 1 / uv.1)) ?_ ?_
  · intro x hx
    have ⟨hv, hu⟩ := hne x hx
    change eC2 (proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 1 2 /
        proj3 ![1, (eC2.symm x).1, (eC2.symm x).2] 2 2,
      proj2 ![1, (eC2.symm x).1] 0 1 / proj2 ![1, (eC2.symm x).1] 1 1) = _
    rw [proj3_div_diag (by simpa using hv), proj2_div_diag (by simpa using hu)]
    simp
  · refine ContDiffOn.prodMk ?_ ?_
    · exact contDiffOn_fst.div contDiffOn_snd fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact (hne x hx).1
    · exact contDiffOn_const.div contDiffOn_fst fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact (hne x hx).2

lemma trans_c21_c00 :
    ContDiffOn ℝ ∞ (c21.symm ≫ₕ c00) (c21.symm ≫ₕ c00).source ∧
    ∀ x ∈ (c21.symm ≫ₕ c00).source, ∀ v : E4,
      fderiv ℝ (c21.symm ≫ₕ c00) x (J0 v) = J0 (fderiv ℝ (c21.symm ≫ₕ c00) x v) := by
  have hne : ∀ x ∈ (c21.symm ≫ₕ c00).source, (eC2.symm x).1 ≠ 0 ∧ (eC2.symm x).2 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 0 0 ≠ 0 := hx.2
    have h2 : (eC2.symm x).1 * (eC2.symm x).2 ≠ 0 := by
      simpa using (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 0).mp h1
    exact mul_ne_zero_iff.mp h2
  refine transition_smooth_and_hol (g := fun uv ↦ (1 / uv.2, 1 / (uv.1 * uv.2))) ?_ ?_
  · intro x hx
    have ⟨hu, hv⟩ := hne x hx
    have huv : (eC2.symm x).1 * (eC2.symm x).2 ≠ 0 := mul_ne_zero hu hv
    change eC2 (proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 1 0 /
        proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 0 0,
      proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 2 0 /
        proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 0 0) = _
    rw [proj3_div_diag (by simpa using huv), proj3_div_diag (by simpa using huv)]
    simp [div_mul_eq_div_div, div_self hu]
  · refine ContDiffOn.prodMk ?_ ?_
    · exact contDiffOn_const.div contDiffOn_snd fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact (hne x hx).2
    · exact contDiffOn_const.div (contDiffOn_fst.mul contDiffOn_snd) fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact mul_ne_zero (hne x hx).1 (hne x hx).2

lemma trans_c11_c20 :
    ContDiffOn ℝ ∞ (c11.symm ≫ₕ c20) (c11.symm ≫ₕ c20).source ∧
    ∀ x ∈ (c11.symm ≫ₕ c20).source, ∀ v : E4,
      fderiv ℝ (c11.symm ≫ₕ c20) x (J0 v) = J0 (fderiv ℝ (c11.symm ≫ₕ c20) x v) := by
  have hne : ∀ x ∈ (c11.symm ≫ₕ c20).source, (eC2.symm x).2 ≠ 0 ∧ (eC2.symm x).1 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 2 2 ≠ 0 := hx.2.1
    have h2 : proj2 ![(eC2.symm x).1, 1] 0 0 ≠ 0 := hx.2.2
    exact ⟨by simpa using (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 1) (by simp)) 2).mp h1,
           by simpa using (proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 1) (by simp)) 0).mp h2⟩
  refine transition_smooth_and_hol (g := fun uv ↦ (uv.1 / uv.2, 1 / uv.1)) ?_ ?_
  · intro x hx
    have ⟨hv, hu⟩ := hne x hx
    change eC2 (proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 0 2 /
        proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 2 2,
      proj2 ![(eC2.symm x).1, 1] 1 0 / proj2 ![(eC2.symm x).1, 1] 0 0) = _
    rw [proj3_div_diag (by simpa using hv), proj2_div_diag (by simpa using hu)]
    simp
  · refine ContDiffOn.prodMk ?_ ?_
    · exact contDiffOn_fst.div contDiffOn_snd fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact (hne x hx).1
    · exact contDiffOn_const.div contDiffOn_fst fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact (hne x hx).2

lemma trans_c20_c11 :
    ContDiffOn ℝ ∞ (c20.symm ≫ₕ c11) (c20.symm ≫ₕ c11).source ∧
    ∀ x ∈ (c20.symm ≫ₕ c11).source, ∀ v : E4,
      fderiv ℝ (c20.symm ≫ₕ c11) x (J0 v) = J0 (fderiv ℝ (c20.symm ≫ₕ c11) x v) := by
  have hne : ∀ x ∈ (c20.symm ≫ₕ c11).source, (eC2.symm x).1 ≠ 0 ∧ (eC2.symm x).2 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 1 1 ≠ 0 := hx.2
    have h2 : (eC2.symm x).1 * (eC2.symm x).2 ≠ 0 := by
      simpa using (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 1).mp h1
    exact mul_ne_zero_iff.mp h2
  refine transition_smooth_and_hol (g := fun uv ↦ (1 / uv.2, 1 / (uv.1 * uv.2))) ?_ ?_
  · intro x hx
    have ⟨hu, hv⟩ := hne x hx
    have huv : (eC2.symm x).1 * (eC2.symm x).2 ≠ 0 := mul_ne_zero hu hv
    change eC2 (proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 0 1 /
        proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 1 1,
      proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 2 1 /
        proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 1 1) = _
    rw [proj3_div_diag (by simpa using huv), proj3_div_diag (by simpa using huv)]
    simp [div_mul_eq_div_div, div_self hu]
  · refine ContDiffOn.prodMk ?_ ?_
    · exact contDiffOn_const.div contDiffOn_snd fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact (hne x hx).2
    · exact contDiffOn_const.div (contDiffOn_fst.mul contDiffOn_snd) fun uv huv ↦ by
        rcases huv with ⟨x, hx, rfl⟩; exact mul_ne_zero (hne x hx).1 (hne x hx).2

lemma trans_c11_c21 :
    ContDiffOn ℝ ∞ (c11.symm ≫ₕ c21) (c11.symm ≫ₕ c21).source ∧
    ∀ x ∈ (c11.symm ≫ₕ c21).source, ∀ v : E4,
      fderiv ℝ (c11.symm ≫ₕ c21) x (J0 v) = J0 (fderiv ℝ (c11.symm ≫ₕ c21) x v) := by
  have hne : ∀ x ∈ (c11.symm ≫ₕ c21).source, (eC2.symm x).2 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 2 2 ≠ 0 := hx.2.1
    have h2 := (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 1) (by simp)) 2).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (1 / uv.2, uv.1)) ?_ ?_
  · intro x hx
    have hv := hne x hx
    change eC2 (proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 1 2 /
        proj3 ![(eC2.symm x).1, 1, (eC2.symm x).2] 2 2,
      proj2 ![(eC2.symm x).1, 1] 0 1 / proj2 ![(eC2.symm x).1, 1] 1 1) = _
    rw [proj3_div_diag (by simpa using hv), proj2_div_diag (by simp)]
    simp
  · refine ContDiffOn.prodMk ?_ contDiffOn_fst
    exact contDiffOn_const.div contDiffOn_snd fun uv huv ↦ by
      rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_c21_c11 :
    ContDiffOn ℝ ∞ (c21.symm ≫ₕ c11) (c21.symm ≫ₕ c11).source ∧
    ∀ x ∈ (c21.symm ≫ₕ c11).source, ∀ v : E4,
      fderiv ℝ (c21.symm ≫ₕ c11) x (J0 v) = J0 (fderiv ℝ (c21.symm ≫ₕ c11) x v) := by
  have hne : ∀ x ∈ (c21.symm ≫ₕ c11).source, (eC2.symm x).1 ≠ 0 := by
    intro x hx
    have h1 : proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 1 1 ≠ 0 := hx.2
    have h2 := (proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 1).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (uv.2, 1 / uv.1)) ?_ ?_
  · intro x hx
    have hu := hne x hx
    change eC2 (proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 0 1 /
        proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 1 1,
      proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 2 1 /
        proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 1 1) = _
    rw [proj3_div_diag (by simpa using hu), proj3_div_diag (by simpa using hu)]
    simp [mul_div_cancel_left₀ _ hu]
  · refine ContDiffOn.prodMk contDiffOn_snd ?_
    exact contDiffOn_const.div contDiffOn_fst fun uv huv ↦ by
      rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_c20_c21 :
    ContDiffOn ℝ ∞ (c20.symm ≫ₕ c21) (c20.symm ≫ₕ c21).source ∧
    ∀ x ∈ (c20.symm ≫ₕ c21).source, ∀ v : E4,
      fderiv ℝ (c20.symm ≫ₕ c21) x (J0 v) = J0 (fderiv ℝ (c20.symm ≫ₕ c21) x v) := by
  have hne : ∀ x ∈ (c20.symm ≫ₕ c21).source, (eC2.symm x).2 ≠ 0 := by
    intro x hx
    have h1 : proj2 ![1, (eC2.symm x).2] 1 1 ≠ 0 := hx.2.2
    have h2 := (proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 0) (by simp)) 1).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (uv.1 * uv.2, 1 / uv.2)) ?_ ?_
  · intro x hx
    have hv := hne x hx
    change eC2 (proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 1 2 /
        proj3 ![(eC2.symm x).1, (eC2.symm x).1 * (eC2.symm x).2, 1] 2 2,
      proj2 ![1, (eC2.symm x).2] 0 1 / proj2 ![1, (eC2.symm x).2] 1 1) = _
    rw [proj3_div_diag (by simp), proj2_div_diag (by simpa using hv)]
    simp
  · refine ContDiffOn.prodMk (contDiffOn_fst.mul contDiffOn_snd) ?_
    exact contDiffOn_const.div contDiffOn_snd fun uv huv ↦ by
      rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_c21_c20 :
    ContDiffOn ℝ ∞ (c21.symm ≫ₕ c20) (c21.symm ≫ₕ c20).source ∧
    ∀ x ∈ (c21.symm ≫ₕ c20).source, ∀ v : E4,
      fderiv ℝ (c21.symm ≫ₕ c20) x (J0 v) = J0 (fderiv ℝ (c21.symm ≫ₕ c20) x v) := by
  have hne : ∀ x ∈ (c21.symm ≫ₕ c20).source, (eC2.symm x).2 ≠ 0 := by
    intro x hx
    have h1 : proj2 ![(eC2.symm x).2, 1] 0 0 ≠ 0 := hx.2.2
    have h2 := (proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 1) (by simp)) 0).mp h1
    simpa using h2
  refine transition_smooth_and_hol (g := fun uv ↦ (uv.1 * uv.2, 1 / uv.2)) ?_ ?_
  · intro x hx
    have hv := hne x hx
    change eC2 (proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 0 2 /
        proj3 ![(eC2.symm x).1 * (eC2.symm x).2, (eC2.symm x).1, 1] 2 2,
      proj2 ![(eC2.symm x).2, 1] 1 0 / proj2 ![(eC2.symm x).2, 1] 0 0) = _
    rw [proj3_div_diag (by simp), proj2_div_diag (by simpa using hv)]
    simp
  · refine ContDiffOn.prodMk (contDiffOn_fst.mul contDiffOn_snd) ?_
    exact contDiffOn_const.div contDiffOn_snd fun uv huv ↦ by
      rcases huv with ⟨x, hx, rfl⟩; exact hne x hx

lemma trans_self (e : OpenPartialHomeomorph F1 E4) :
    ContDiffOn ℝ ∞ (e.symm ≫ₕ e) (e.symm ≫ₕ e).source ∧
    ∀ x ∈ (e.symm ≫ₕ e).source, ∀ v : E4,
      fderiv ℝ (e.symm ≫ₕ e) x (J0 v) = J0 (fderiv ℝ (e.symm ≫ₕ e) x v) := by
  have hdom : ∀ x ∈ (e.symm ≫ₕ e).source, e (e.symm x) = eC2 (id (eC2.symm x)) := by
    intro x hx
    have hx' : x ∈ e.target := hx.1
    simp [e.right_inv hx']
  exact transition_smooth_and_hol hdom contDiffOn_id

lemma atlas_trans_smooth_and_hol {e e' : OpenPartialHomeomorph F1 E4}
    (he : e ∈ atlas E4 F1) (he' : e' ∈ atlas E4 F1) :
    ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source ∧
    ∀ x ∈ (e.symm ≫ₕ e').source, ∀ v : E4,
      fderiv ℝ (e.symm ≫ₕ e') x (J0 v) = J0 (fderiv ℝ (e.symm ≫ₕ e') x v) := by
  change e ∈ ({c00, c11, c20, c21} : Set _) at he
  change e' ∈ ({c00, c11, c20, c21} : Set _) at he'
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl
  · exact trans_self c00
  · exact trans_c00_c11
  · exact trans_c00_c20
  · exact trans_c00_c21
  · exact trans_c11_c00
  · exact trans_self c11
  · exact trans_c11_c20
  · exact trans_c11_c21
  · exact trans_c20_c00
  · exact trans_c20_c11
  · exact trans_self c20
  · exact trans_c20_c21
  · exact trans_c21_c00
  · exact trans_c21_c11
  · exact trans_c21_c20
  · exact trans_self c21

instance instHasGroupoidF1 : HasGroupoid F1 (contDiffGroupoid ∞ (𝓡 (2 * 2))) := by
  refine ⟨fun {e e'} he he' ↦ ?_⟩
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    preimage_id, Set.range_id, Set.inter_univ]
  exact ⟨(atlas_trans_smooth_and_hol he he').1, (atlas_trans_smooth_and_hol he' he).1⟩

instance instIsManifoldF1 : IsManifold (𝓡 (2 * 2)) ∞ F1 := ⟨⟩

lemma tangentCoordChange_comm_J0 {x y z : F1}
    (hzx : z ∈ (chartAt E4 x).source) (hzy : z ∈ (chartAt E4 y).source) (v : E4) :
    tangentCoordChange (𝓡 (2 * 2)) x y z (J0 v) = J0 (tangentCoordChange (𝓡 (2 * 2)) x y z v) := by
  have hmem : chartAt E4 x z ∈ ((chartAt E4 x).symm ≫ₕ chartAt E4 y).source :=
    ⟨(chartAt E4 x).map_source hzx, by simpa [(chartAt E4 x).left_inv hzx] using hzy⟩
  have h := (atlas_trans_smooth_and_hol (chart_mem_atlas E4 x) (chart_mem_atlas E4 y)).2
    (chartAt E4 x z) hmem v
  simpa [tangentCoordChange_def, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    fderivWithin_univ] using h

lemma c00_mem_atlas : c00 ∈ atlas E4 F1 := by show c00 ∈ ({c00, c11, c20, c21} : Set _); simp
lemma c11_mem_atlas : c11 ∈ atlas E4 F1 := by show c11 ∈ ({c00, c11, c20, c21} : Set _); simp
lemma c20_mem_atlas : c20 ∈ atlas E4 F1 := by show c20 ∈ ({c00, c11, c20, c21} : Set _); simp
lemma c21_mem_atlas : c21 ∈ atlas E4 F1 := by show c21 ∈ ({c00, c11, c20, c21} : Set _); simp

@[simp] lemma c00_apply_symm (z : E4) : c00 (c00.symm z) = z := c00.right_inv trivial
@[simp] lemma c11_apply_symm (z : E4) : c11 (c11.symm z) = z := c11.right_inv trivial
@[simp] lemma c20_apply_symm (z : E4) : c20 (c20.symm z) = z := c20.right_inv trivial
@[simp] lemma c21_apply_symm (z : E4) : c21 (c21.symm z) = z := c21.right_inv trivial

noncomputable def J_F1 : OMA.S_mo_504715.AlmostComplexStructure 2 F1 where
  J _ := J0
  J_sq _ v := J0_sq v
  contMDiff := by
    intro x
    let s : ∀ z : F1, TangentSpace (𝓡 (2 * 2)) z →L[ℝ] TangentSpace (𝓡 (2 * 2)) z := fun _ ↦ J0
    change ContMDiffAt (𝓡 (2 * 2))
      ((𝓡 (2 * 2)).prod 𝓘(ℝ, E4 →L[ℝ] E4)) ∞ (fun z : F1 ↦ Bundle.TotalSpace.mk' (E4 →L[ℝ] E4) z (s z)) x
    rw [Bundle.contMDiffAt_section]
    have htriv :
        ∀ᶠ y in 𝓝 x,
          (trivializationAt (E4 →L[ℝ] E4)
            (fun z : F1 ↦ TangentSpace (𝓡 (2 * 2)) z →L[ℝ] TangentSpace (𝓡 (2 * 2)) z) x
            (Bundle.TotalSpace.mk' (E4 →L[ℝ] E4) y (s y))).2 = J0 := by
      have hopen : IsOpen (chartAt E4 x).source := (chartAt E4 x).open_source
      filter_upwards [hopen.mem_nhds (mem_chart_source E4 x)] with y hy
      rw [hom_trivializationAt_apply]
      ext v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
        TangentBundle.symmL_trivializationAt_eq_core hy]
      have h1 : ∀ w : E4,
          (tangentBundleCore (𝓡 (2 * 2)) F1).coordChange (achart E4 y) (achart E4 x) y (J0 w) =
          J0 ((tangentBundleCore (𝓡 (2 * 2)) F1).coordChange (achart E4 y) (achart E4 x) y w) :=
        tangentCoordChange_comm_J0 (x := y) (y := x) (z := y) (mem_chart_source E4 y) hy
      have h2 : ∀ w : E4,
          (tangentBundleCore (𝓡 (2 * 2)) F1).coordChange (achart E4 y) (achart E4 x) y
            ((tangentBundleCore (𝓡 (2 * 2)) F1).coordChange (achart E4 x) (achart E4 y) y w) = w := by
        intro w
        have hcomp := tangentCoordChange_comp (I := 𝓡 (2 * 2)) (w := x) (x := y) (y := x) (z := y)
          (v := w) ⟨⟨by simpa [extChartAt] using hy, by simpa [extChartAt] using mem_chart_source E4 y⟩,
            by simpa [extChartAt] using hy⟩
        rw [hcomp, tangentCoordChange_self (I := 𝓡 (2 * 2)) (by simpa [extChartAt] using hy)]
      change ((tangentBundleCore (𝓡 (2 * 2)) F1).coordChange (achart E4 y) (achart E4 x) y
        (J0 ((tangentBundleCore (𝓡 (2 * 2)) F1).coordChange (achart E4 x) (achart E4 y) y v))).ofLp _ =
        (J0 v).ofLp _
      rw [h1, h2]
    exact contMDiffAt_const.congr_of_eventuallyEq htriv

/-! ### Section 3: Helper lemmas for charts, `mfderiv`, and `HasPointwiseU1Action 2 F1 J_F1` -/

lemma contMDiffAt_chart_of_atlas {e : OpenPartialHomeomorph F1 E4} (he : e ∈ atlas E4 F1)
    {p : F1} (hp : p ∈ e.source) :
    ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ e p :=
  contMDiffAt_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he) hp

lemma contMDiffAt_chart_symm_of_atlas {e : OpenPartialHomeomorph F1 E4} (he : e ∈ atlas E4 F1)
    (ht : e.target = univ) (z : E4) :
    ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ e.symm z :=
  contMDiffAt_symm_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he) (by rw [ht]; trivial)

lemma mfderiv_chart_comm_J0 {e : OpenPartialHomeomorph F1 E4} (he : e ∈ atlas E4 F1)
    {p : F1} (hp : p ∈ e.source) (v : TangentSpace (𝓡 (2 * 2)) p) :
    mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p (J_F1.J p v) =
      J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p v) := by
  have hmem : chartAt E4 p p ∈ ((chartAt E4 p).symm ≫ₕ e).source :=
    ⟨(chartAt E4 p).map_source (mem_chart_source E4 p),
      by simpa [(chartAt E4 p).left_inv (mem_chart_source E4 p)] using hp⟩
  have hcomm := (atlas_trans_smooth_and_hol (chart_mem_atlas E4 p) he).2
    (chartAt E4 p p) hmem v
  have hdiff : MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p :=
    (contMDiffAt_chart_of_atlas he hp).mdifferentiableAt (by simp)
  have hmf : ∀ w : E4, (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p w : E4) =
      fderiv ℝ ((chartAt E4 p).symm ≫ₕ e) (chartAt E4 p p) w := by
    intro w
    simp only [mfderiv, hdiff, writtenInExtChartAt, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, OpenPartialHomeomorph.coe_trans,
      chartAt_self_eq, range_id, fderivWithin_univ]
    rfl
  change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p (J0 v) : E4) =
    J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p v : E4)
  rw [hmf (J0 v), hmf v]
  exact hcomm

lemma mfderiv_chart_symm_comm_J0 {e : OpenPartialHomeomorph F1 E4} (he : e ∈ atlas E4 F1)
    (ht : e.target = univ) (z : E4) (v : E4) :
    mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm z (J0 v) =
      J_F1.J (e.symm z) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm z v) := by
  have hz : z ∈ e.target := by rw [ht]; trivial
  have hmem : z ∈ (e.symm ≫ₕ chartAt E4 (e.symm z)).source :=
    ⟨hz, mem_chart_source E4 (e.symm z)⟩
  have hcomm := (atlas_trans_smooth_and_hol he (chart_mem_atlas E4 (e.symm z))).2 z hmem v
  have hdiff : MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm z :=
    (contMDiffAt_chart_symm_of_atlas he ht z).mdifferentiableAt (by simp)
  have hmf : ∀ w : E4, (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm z w : E4) =
      fderiv ℝ (e.symm ≫ₕ chartAt E4 (e.symm z)) z w := by
    intro w
    simp only [mfderiv, hdiff, writtenInExtChartAt, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, OpenPartialHomeomorph.coe_trans,
      chartAt_self_eq, range_id, fderivWithin_univ]
    rfl
  change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm z (J0 v) : E4) =
    J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm z v : E4)
  rw [hmf (J0 v), hmf v]
  exact hcomm

lemma contMDiffAt_and_J_of_chart {f : F1 → F1} {p : F1}
    {e e' : OpenPartialHomeomorph F1 E4} (he : e ∈ atlas E4 F1) (he' : e' ∈ atlas E4 F1)
    (ht' : e'.target = univ) (hp : p ∈ e.source)
    {U : Set C2} (hU : IsOpen U) (hpU : eC2.symm (e p) ∈ U)
    {g : C2 → C2} (hg : ContDiffOn ℂ ∞ g U)
    (hmap : ∀ x ∈ e.source, eC2.symm (e x) ∈ U → f x = e'.symm (eC2 (g (eC2.symm (e x))))) :
    ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ f p ∧
      ∀ v : TangentSpace (𝓡 (2 * 2)) p, mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f p (J_F1.J p v) =
        J_F1.J (f p) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f p v) := by
  let F : E4 → E4 := fun y ↦ eC2 (g (eC2.symm y))
  have hVopen : IsOpen (eC2.symm ⁻¹' U) := hU.preimage eC2.symm.continuous
  have hWopen : IsOpen (e.source ∩ e ⁻¹' (eC2.symm ⁻¹' U)) :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source hVopen
  have hpW : p ∈ e.source ∩ e ⁻¹' (eC2.symm ⁻¹' U) := ⟨hp, hpU⟩
  have hEq : f =ᶠ[𝓝 p] (fun x ↦ e'.symm (F (e x))) :=
    Filter.eventuallyEq_of_mem (hWopen.mem_nhds hpW) fun x hx ↦ hmap x hx.1 hx.2
  have hfp : f p = e'.symm (F (e p)) := hmap p hp hpU
  have hF_smooth : ContDiffAt ℝ ∞ F (e p) := by
    have h1 : ContDiffOn ℝ ∞ F (eC2.symm ⁻¹' U) :=
      contDiffOn_real_of_complex (hg.mono (image_preimage_subset _ _))
    exact h1.contDiffAt (hVopen.mem_nhds hpU)
  have hF_mdiff : ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ F (e p) :=
    hF_smooth.contMDiffAt
  have he_mdiff : ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ e p :=
    contMDiffAt_chart_of_atlas he hp
  have he'_mdiff : ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ e'.symm (F (e p)) :=
    contMDiffAt_chart_symm_of_atlas he' ht' (F (e p))
  have hcomp_mdiff : ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ (fun x ↦ e'.symm (F (e x))) p :=
    he'_mdiff.comp p (hF_mdiff.comp p he_mdiff)
  refine ⟨hcomp_mdiff.congr_of_eventuallyEq hEq, fun v ↦ ?_⟩
  have hmf_eq : ∀ w : TangentSpace (𝓡 (2 * 2)) p,
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f p w : E4) =
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e'.symm (F (e p))
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (e p)
            (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p w)) : E4) := by
    intro w
    have h1 := congrArg (fun L ↦ (L w : E4)) (hEq.mfderiv_eq (I := 𝓡 (2 * 2)) (I' := 𝓡 (2 * 2)))
    have hd1 := he'_mdiff.mdifferentiableAt (by simp)
    have hd2 := hF_mdiff.mdifferentiableAt (by simp)
    have hd3 := he_mdiff.mdifferentiableAt (by simp)
    have h12 : MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) (F ∘ e) p := hd2.comp p hd3
    have h2 : mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (e'.symm ∘ (F ∘ e)) p =
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e'.symm (F (e p))).comp
          ((mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (e p)).comp
            (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p)) := by
      rw [mfderiv_comp p hd1 h12, mfderiv_comp p hd2 hd3]; rfl
    exact h1.trans (congrArg (fun L ↦ (L w : E4)) h2)
  change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f p (J_F1.J p v) : E4) =
    J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f p v : E4)
  rw [hmf_eq (J_F1.J p v), hmf_eq v, mfderiv_chart_comm_J0 he hp v]
  have hF_comm : (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (e p)
      (J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p v)) : E4) =
      J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (e p) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p v)) := by
    have hmfF : ∀ w : E4, (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (e p) w : E4) = fderiv ℝ F (e p) w := by
      intro w
      exact congrArg (fun L ↦ L w) (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E4) (E' := E4) (f := F) (x := e p))
    let u : E4 := mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e p v
    change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (e p) (J0 u) : E4) =
      J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (e p) u : E4)
    rw [hmfF (J0 u), hmfF u]
    have hdiff_g : DifferentiableAt ℂ g (eC2.symm (e p)) :=
      (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpU)
    have h := fderiv_comm_J0_of_differentiableAt hdiff_g u
    have h' : fderiv ℝ F (e p) (J0 u) = J0 (fderiv ℝ F (e p) u) := by
      simpa [F, ContinuousLinearEquiv.apply_symm_apply] using h
    exact h'
  rw [hF_comm]
  exact mfderiv_chart_symm_comm_J0 he' ht' (F (e p)) _

/-- Conjugating a pointwise `U(1)`-action at `p₀` by a `J`-preserving diffeomorphism `T`
gives a pointwise `U(1)`-action at `T p₀`. -/
lemma u1Action_conj {p₀ : F1} {φ₀ : Circle → F1 → F1}
    (hcont : ContMDiff ((𝓡 1).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞ (Function.uncurry φ₀))
    (hone : ∀ x, φ₀ 1 x = x)
    (hmul : ∀ z w x, φ₀ (z * w) x = φ₀ z (φ₀ w x))
    (hJ : ∀ z x (v : TangentSpace (𝓡 (2 * 2)) x),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) x (J_F1.J x v) =
        J_F1.J (φ₀ z x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) x v))
    (hfix : ∀ z, φ₀ z p₀ = p₀)
    (hderiv : ∀ z (v : TangentSpace (𝓡 (2 * 2)) p₀),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) p₀ v =
        (z : ℂ).re • v + (z : ℂ).im • J_F1.J p₀ v)
    (T : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1)
    (hTJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 T) :
    ∃ φ : Circle → F1 → F1,
      ContMDiff ((𝓡 1).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞ (Function.uncurry φ) ∧
      (∀ x : F1, φ 1 x = x) ∧
      (∀ (z w : Circle) (x : F1), φ (z * w) x = φ z (φ w x)) ∧
      (∀ (z : Circle) (x : F1) (v : TangentSpace (𝓡 (2 * 2)) x),
        mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ z) x (J_F1.J x v) =
          J_F1.J (φ z x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ z) x v)) ∧
      (∀ z : Circle, φ z (T p₀) = T p₀) ∧
      (∀ (z : Circle) (v : TangentSpace (𝓡 (2 * 2)) (T p₀)),
        mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ z) (T p₀) v =
          (z : ℂ).re • v + (z : ℂ).im • J_F1.J (T p₀) v) := by
  let φ : Circle → F1 → F1 := fun z x ↦ T (φ₀ z (T.symm x))
  have hT_md : ∀ x, MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) T x :=
    fun x ↦ T.contMDiff.mdifferentiable (by simp) x
  have hTs_md : ∀ x, MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm x :=
    fun x ↦ T.symm.contMDiff.mdifferentiable (by simp) x
  have hφ0_md : ∀ z x, MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) x := fun z x ↦
    (hcont.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) x
  have hTTs : ∀ x (v : TangentSpace (𝓡 (2 * 2)) x),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T (T.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm x v) = v := by
    intro x v
    have h := mfderiv_comp x (hT_md (T.symm x)) (hTs_md x)
    have hid : (T ∘ T.symm) = id := funext T.apply_symm_apply
    rw [hid, mfderiv_id] at h
    exact congrArg (fun L ↦ L v) h.symm
  have hTsT : ∀ x (v : TangentSpace (𝓡 (2 * 2)) x),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T x v) = v := by
    intro x v
    have h := mfderiv_comp x (hTs_md (T x)) (hT_md x)
    have hid : (T.symm ∘ T) = id := funext T.symm_apply_apply
    rw [hid, mfderiv_id] at h
    exact congrArg (fun L ↦ L v) h.symm
  have hTsJ : ∀ x (v : TangentSpace (𝓡 (2 * 2)) x),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm x (J_F1.J x v) =
        J_F1.J (T.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm x v) := by
    intro x v
    have h1 : mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T (T.symm x)
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm x (J_F1.J x v)) =
        mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T (T.symm x)
        (J_F1.J (T.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm x v)) := by
      rw [hTTs, hTJ (T.symm x), hTTs]
      rfl
    have := congrArg (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T (T.symm x))) h1
    rw [hTsT, hTsT] at this
    exact this
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact T.contMDiff.comp (hcont.comp (contMDiff_fst.prodMk (T.symm.contMDiff.comp contMDiff_snd)))
  · intro x; simp [φ, hone]
  · intro z w x; simp [φ, hmul]
  · intro z x v
    change mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (T ∘ (φ₀ z ∘ T.symm)) x (J_F1.J x v) =
      J_F1.J (T (φ₀ z (T.symm x))) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (T ∘ (φ₀ z ∘ T.symm)) x v)
    rw [mfderiv_comp x (hT_md _) ((hφ0_md z _).comp x (hTs_md x)),
        mfderiv_comp x (hφ0_md z _) (hTs_md x)]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [hTsJ, hJ, hTJ]
  · intro z; simp [φ, hfix]
  · intro z v
    change mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (T ∘ (φ₀ z ∘ T.symm)) (T p₀) v =
      (z : ℂ).re • v + (z : ℂ).im • J_F1.J (T p₀) v
    rw [mfderiv_comp (T p₀) (hT_md _) ((hφ0_md z _).comp (T p₀) (hTs_md (T p₀))),
        mfderiv_comp (T p₀) (hφ0_md z _) (hTs_md (T p₀))]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    have hsym : T.symm (T p₀) = p₀ := T.symm_apply_apply p₀
    have hTTs0 : ∀ w : TangentSpace (𝓡 (2 * 2)) (T p₀),
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T p₀) w) : E4) = w := by
      intro w
      have := hTTs (T p₀) w
      rw [hsym] at this
      exact this
    have hder_aux : ∀ (q : F1), q = p₀ → ∀ (u : TangentSpace (𝓡 (2 * 2)) q),
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) q u : E4) =
          (z : ℂ).re • (show E4 from u) + (z : ℂ).im • J0 (show E4 from u) := by
      rintro _ rfl u
      exact hderiv z u
    let wE : E4 := mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T p₀) v
    have hder : (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) (T.symm (T p₀))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T p₀) v) : E4) =
        (z : ℂ).re • wE + (z : ℂ).im • J0 wE :=
      hder_aux (T.symm (T p₀)) hsym (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T p₀) v)
    have hfix' : φ₀ z (T.symm (T p₀)) = p₀ := by rw [hsym, hfix]
    have hstep1 : (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T (φ₀ z (T.symm (T p₀)))
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) (T.symm (T p₀))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T p₀) v)) : E4) =
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ ((z : ℂ).re • wE + (z : ℂ).im • J0 wE) : E4) := by
      have harg : ∀ (q : F1) (hq : q = p₀) (a : TangentSpace (𝓡 (2 * 2)) q) (b : E4),
          (a : E4) = b → (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T q a : E4) =
            (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ b : E4) := by
        rintro _ rfl a _ rfl; rfl
      exact harg _ hfix' _ _ hder
    let vE : E4 := v
    change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T (φ₀ z (T.symm (T p₀)))
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φ₀ z) (T.symm (T p₀))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T.symm (T p₀) v)) : E4) =
      (z : ℂ).re • vE + (z : ℂ).im • J0 vE
    rw [hstep1]
    have hlin : ∀ a b : E4,
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ (a + b) : E4) =
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ a : E4) +
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ b : E4) := fun a b ↦
      map_add (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀) a b
    have hsm : ∀ (r : ℝ) (a : E4),
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ (r • a) : E4) =
          r • (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ a : E4) := fun r a ↦
      map_smul (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀) r a
    have hTJ0 : (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ (J0 wE) : E4) =
        J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) T p₀ wE : E4) :=
      hTJ p₀ wE
    rw [hlin, hsm, hsm, hTJ0, hTTs0 v]
    rfl

/-! ### Explicit `Circle` actions `φOut` (at `c00.symm 0`) and `φExc` (at `c20.symm 0`) -/

lemma contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere

lemma contMDiff_circle_star : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ star (z : ℂ)) :=
  Complex.conjCLE.contDiff.contMDiff.comp contMDiff_circle_coe

lemma contMDiffAt_circle_chart {φ : Circle → F1 → F1} {z₀ : Circle} {p₀ : F1}
    {e : OpenPartialHomeomorph F1 E4} (he : e ∈ atlas E4 F1) (ht : e.target = univ)
    (hp₀ : p₀ ∈ e.source)
    {g : ℂ → C2 → C2}
    (hg : ContDiff ℝ ∞ (fun q : ℂ × C2 ↦ g q.1 q.2))
    (hmap : ∀ z x, x ∈ e.source → φ z x = e.symm (eC2 (g (z : ℂ) (eC2.symm (e x))))) :
    ContMDiffAt ((𝓡 1).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞ (Function.uncurry φ) (z₀, p₀) := by
  have hEq : Function.uncurry φ =ᶠ[𝓝 (z₀, p₀)]
      (fun q : Circle × F1 ↦ e.symm (eC2 (g (q.1 : ℂ) (eC2.symm (e q.2))))) := by
    have hmem : (univ : Set Circle) ×ˢ e.source ∈ 𝓝 (z₀, p₀) :=
      prod_mem_nhds Filter.univ_mem (e.open_source.mem_nhds hp₀)
    filter_upwards [hmem] with q hq
    exact hmap q.1 q.2 hq.2
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hEq
  have h1 : ContMDiffAt ((𝓡 1).prod (𝓡 (2 * 2))) 𝓘(ℝ, ℂ) ∞ (fun q : Circle × F1 ↦ (q.1 : ℂ)) (z₀, p₀) :=
    contMDiff_circle_coe.contMDiffAt.comp (z₀, p₀) contMDiffAt_fst
  have h2 : ContMDiffAt ((𝓡 1).prod (𝓡 (2 * 2))) 𝓘(ℝ, C2) ∞
      (fun q : Circle × F1 ↦ eC2.symm (e q.2)) (z₀, p₀) :=
    eC2.symm.contDiff.contMDiff.contMDiffAt.comp (z₀, p₀)
      ((contMDiffAt_chart_of_atlas he hp₀).comp (z₀, p₀) contMDiffAt_snd)
  have h3 : ContMDiffAt ((𝓡 1).prod (𝓡 (2 * 2))) 𝓘(ℝ, C2) ∞
      (fun q : Circle × F1 ↦ g (q.1 : ℂ) (eC2.symm (e q.2))) (z₀, p₀) :=
    hg.contMDiff.contMDiffAt.comp (z₀, p₀) (h1.prodMk_space h2)
  have h4 : ContMDiffAt ((𝓡 1).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞
      (fun q : Circle × F1 ↦ eC2 (g (q.1 : ℂ) (eC2.symm (e q.2)))) (z₀, p₀) :=
    eC2.contDiff.contMDiff.contMDiffAt.comp (z₀, p₀) h3
  exact (contMDiffAt_chart_symm_of_atlas he ht _).comp (z₀, p₀) h4

@[simp] lemma circle_star_mul_self (z : Circle) : (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1 := by
  have h : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [mul_star_self_eq_norm_sq, Circle.norm_coe]; simp
  rw [mul_comm]; exact h

lemma circle_inv_eq_star (z : Circle) : ((z : ℂ))⁻¹ = star (z : ℂ) := by
  have hz : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [mul_star_self_eq_norm_sq, Circle.norm_coe]; simp
  exact (eq_inv_of_mul_eq_one_right hz).symm

/-- Linear action on `Amb` for `φOut z ([x0:x1:x2], [y0:y1]) = ([x0 : z*x1 : z*x2], [y0 : z*y1])`. -/
noncomputable def φOutAmb (z : Circle) (p : Amb) : Amb :=
  let w3 : Fin 3 → ℂ := ![1, (z : ℂ), (z : ℂ)]
  let w2 : Fin 2 → ℂ := ![1, (z : ℂ)]
  (fun i j ↦ w3 i * star (w3 j) * p.1 i j, fun i j ↦ w2 i * star (w2 j) * p.2 i j)

lemma φOutAmb_mkAmb (z : Circle) (x : Fin 3 → ℂ) (y : Fin 2 → ℂ) :
    φOutAmb z (mkAmb x y) = mkAmb ![x 0, (z : ℂ) * x 1, (z : ℂ) * x 2] ![y 0, (z : ℂ) * y 1] := by
  have hns3 : normSq3 ![x 0, (z : ℂ) * x 1, (z : ℂ) * x 2] = normSq3 x := by
    simp [normSq3, Fin.sum_univ_three, Circle.norm_coe]
  have hns2 : normSq2 ![y 0, (z : ℂ) * y 1] = normSq2 y := by
    simp [normSq2, Fin.sum_univ_two, Circle.norm_coe]
  apply Prod.ext
  · ext i j
    simp only [φOutAmb, mkAmb, proj3, hns3]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j
    simp only [φOutAmb, mkAmb, proj2, hns2]
    fin_cases i <;> fin_cases j <;> simp <;> ring

noncomputable def φOut (z : Circle) (p : F1) : F1 :=
  ⟨φOutAmb z p.val, by
    rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
    rw [φOutAmb_mkAmb]
    refine mkAmb_mem_F1Set ?_ ?_ ?_
    · have : normSq3 ![x 0, (z : ℂ) * x 1, (z : ℂ) * x 2] = normSq3 x := by
        simp [normSq3, Fin.sum_univ_three, Circle.norm_coe]
      linarith
    · have : normSq2 ![y 0, (z : ℂ) * y 1] = normSq2 y := by
        simp [normSq2, Fin.sum_univ_two, Circle.norm_coe]
      linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      calc x 0 * ((z : ℂ) * y 1) = (z : ℂ) * (x 0 * y 1) := by ring
        _ = (z : ℂ) * (x 1 * y 0) := by rw [hxy]
        _ = (z : ℂ) * x 1 * y 0 := by ring⟩

lemma φOut_one (p : F1) : φOut 1 p = p := by
  rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
  ext1
  change φOutAmb 1 (mkAmb x y) = mkAmb x y
  rw [φOutAmb_mkAmb]
  have hx : ![x 0, (1 : Circle) * x 1, (1 : Circle) * x 2] = x := by ext i; fin_cases i <;> simp
  have hy : ![y 0, (1 : Circle) * y 1] = y := by ext j; fin_cases j <;> simp
  rw [hx, hy]

lemma φOut_mul (z w : Circle) (p : F1) : φOut (z * w) p = φOut z (φOut w p) := by
  rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
  ext1
  change φOutAmb (z * w) (mkAmb x y) = φOutAmb z (φOutAmb w (mkAmb x y))
  rw [φOutAmb_mkAmb, φOutAmb_mkAmb, φOutAmb_mkAmb]
  have hx : ![x 0, ((z * w : Circle) : ℂ) * x 1, ((z * w : Circle) : ℂ) * x 2] =
      ![(![x 0, (w : ℂ) * x 1, (w : ℂ) * x 2] : Fin 3 → ℂ) 0,
        (z : ℂ) * (![x 0, (w : ℂ) * x 1, (w : ℂ) * x 2] : Fin 3 → ℂ) 1,
        (z : ℂ) * (![x 0, (w : ℂ) * x 1, (w : ℂ) * x 2] : Fin 3 → ℂ) 2] := by
    ext i; fin_cases i <;> simp [mul_assoc]
  have hy : ![y 0, ((z * w : Circle) : ℂ) * y 1] =
      ![(![y 0, (w : ℂ) * y 1] : Fin 2 → ℂ) 0,
        (z : ℂ) * (![y 0, (w : ℂ) * y 1] : Fin 2 → ℂ) 1] := by
    ext j; fin_cases j <;> simp [mul_assoc]
  rw [hx, hy]

lemma φOut_c00 (z : Circle) (p : F1) (hp : p ∈ c00.source) :
    φOut z p = c00.symm (eC2 ((z : ℂ) * (eC2.symm (c00 p)).1, (z : ℂ) * (eC2.symm (c00 p)).2)) := by
  have hp' := (c00.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φOutAmb z (mkAmb ![1, (eC2.symm (c00 p)).1, (eC2.symm (c00 p)).2]
    ![1, (eC2.symm (c00 p)).1]) = _
  rw [φOutAmb_mkAmb]
  rfl

lemma φOut_c11 (z : Circle) (p : F1) (hp : p ∈ c11.source) :
    φOut z p = c11.symm (eC2 (star (z : ℂ) * (eC2.symm (c11 p)).1, (eC2.symm (c11 p)).2)) := by
  have hp' := (c11.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φOutAmb z (mkAmb ![(eC2.symm (c11 p)).1, 1, (eC2.symm (c11 p)).2]
    ![(eC2.symm (c11 p)).1, 1]) = _
  rw [φOutAmb_mkAmb]
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hzs : star (z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hx : ![star (z : ℂ) * (eC2.symm (c11 p)).1, 1, (eC2.symm (c11 p)).2] =
      star (z : ℂ) • ![(eC2.symm (c11 p)).1, (z : ℂ) * 1, (z : ℂ) * (eC2.symm (c11 p)).2] := by
    ext i; fin_cases i <;> simp [← mul_assoc]
  have hy : ![star (z : ℂ) * (eC2.symm (c11 p)).1, 1] =
      star (z : ℂ) • ![(eC2.symm (c11 p)).1, (z : ℂ) * 1] := by
    ext j; fin_cases j <;> simp [← mul_assoc]
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx, hy]
  simp only [mkAmb, proj3_smul hzs, proj2_smul hzs]
  rfl

lemma φOut_c20 (z : Circle) (p : F1) (hp : p ∈ c20.source) :
    φOut z p = c20.symm (eC2 (star (z : ℂ) * (eC2.symm (c20 p)).1, (z : ℂ) * (eC2.symm (c20 p)).2)) := by
  have hp' := (c20.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φOutAmb z (mkAmb ![(eC2.symm (c20 p)).1, (eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2, 1]
    ![1, (eC2.symm (c20 p)).2]) = _
  rw [φOutAmb_mkAmb]
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hzs : star (z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hx : ![star (z : ℂ) * (eC2.symm (c20 p)).1,
      (star (z : ℂ) * (eC2.symm (c20 p)).1) * ((z : ℂ) * (eC2.symm (c20 p)).2), 1] =
      star (z : ℂ) • ![(eC2.symm (c20 p)).1, (z : ℂ) * ((eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2),
        (z : ℂ) * 1] := by
    ext i; fin_cases i
    · simp
    · change star (z : ℂ) * (eC2.symm (c20 p)).1 * ((z : ℂ) * (eC2.symm (c20 p)).2) =
        star (z : ℂ) * ((z : ℂ) * ((eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2))
      ring
    · simp [← mul_assoc]
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx]
  simp only [mkAmb, proj3_smul hzs]
  rfl

lemma φOut_c21 (z : Circle) (p : F1) (hp : p ∈ c21.source) :
    φOut z p = c21.symm (eC2 ((eC2.symm (c21 p)).1, star (z : ℂ) * (eC2.symm (c21 p)).2)) := by
  have hp' := (c21.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φOutAmb z (mkAmb ![(eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2, (eC2.symm (c21 p)).1, 1]
    ![(eC2.symm (c21 p)).2, 1]) = _
  rw [φOutAmb_mkAmb]
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hzs : star (z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hx : ![(eC2.symm (c21 p)).1 * (star (z : ℂ) * (eC2.symm (c21 p)).2), (eC2.symm (c21 p)).1, 1] =
      star (z : ℂ) • ![(eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2, (z : ℂ) * (eC2.symm (c21 p)).1,
        (z : ℂ) * 1] := by
    ext i; fin_cases i
    · change (eC2.symm (c21 p)).1 * (star (z : ℂ) * (eC2.symm (c21 p)).2) =
        star (z : ℂ) * ((eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2)
      ring
    · simp [← mul_assoc]
    · simp [← mul_assoc]
  have hy : ![star (z : ℂ) * (eC2.symm (c21 p)).2, 1] =
      star (z : ℂ) • ![(eC2.symm (c21 p)).2, (z : ℂ) * 1] := by
    ext j; fin_cases j <;> simp [← mul_assoc]
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx, hy]
  simp only [mkAmb, proj3_smul hzs, proj2_smul hzs]
  rfl

lemma φOut_contMDiff :
    ContMDiff ((𝓡 1).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞ (Function.uncurry φOut) := by
  rintro ⟨z₀, p₀⟩
  rcases mem_charts_cover p₀ with hp | hp | hp | hp
  · exact contMDiffAt_circle_chart (e := c00) c00_mem_atlas rfl hp
      (g := fun c uv ↦ (c * uv.1, c * uv.2)) (by fun_prop) (fun z x hx ↦ φOut_c00 z x hx)
  · exact contMDiffAt_circle_chart (e := c11) c11_mem_atlas rfl hp
      (g := fun c uv ↦ (star c * uv.1, uv.2))
      (by
        have hst : ContDiff ℝ ∞ (fun c : ℂ ↦ star c) := Complex.conjCLE.contDiff
        exact (hst.comp contDiff_fst |>.mul (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_snd.comp contDiff_snd))
      (fun z x hx ↦ φOut_c11 z x hx)
  · exact contMDiffAt_circle_chart (e := c20) c20_mem_atlas rfl hp
      (g := fun c uv ↦ (star c * uv.1, c * uv.2))
      (by
        have hst : ContDiff ℝ ∞ (fun c : ℂ ↦ star c) := Complex.conjCLE.contDiff
        exact (hst.comp contDiff_fst |>.mul (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_fst.mul (contDiff_snd.comp contDiff_snd)))
      (fun z x hx ↦ φOut_c20 z x hx)
  · exact contMDiffAt_circle_chart (e := c21) c21_mem_atlas rfl hp
      (g := fun c uv ↦ (uv.1, star c * uv.2))
      (by
        have hst : ContDiff ℝ ∞ (fun c : ℂ ↦ star c) := Complex.conjCLE.contDiff
        exact (contDiff_fst.comp contDiff_snd).prodMk
          (hst.comp contDiff_fst |>.mul (contDiff_snd.comp contDiff_snd)))
      (fun z x hx ↦ φOut_c21 z x hx)

lemma φOut_preservesJ (z : Circle) (x : F1) (v : TangentSpace (𝓡 (2 * 2)) x) :
    mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φOut z) x (J_F1.J x v) =
      J_F1.J (φOut z x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φOut z) x v) := by
  rcases mem_charts_cover x with hx | hx | hx | hx
  · exact (contMDiffAt_and_J_of_chart (e := c00) (e' := c00) c00_mem_atlas c00_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ ((z : ℂ) * uv.1, (z : ℂ) * uv.2))
      ((contDiffOn_const.mul contDiffOn_fst).prodMk (contDiffOn_const.mul contDiffOn_snd))
      (fun y hy _ ↦ φOut_c00 z y hy)).2 v
  · exact (contMDiffAt_and_J_of_chart (e := c11) (e' := c11) c11_mem_atlas c11_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ (star (z : ℂ) * uv.1, uv.2))
      ((contDiffOn_const.mul contDiffOn_fst).prodMk contDiffOn_snd)
      (fun y hy _ ↦ φOut_c11 z y hy)).2 v
  · exact (contMDiffAt_and_J_of_chart (e := c20) (e' := c20) c20_mem_atlas c20_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ (star (z : ℂ) * uv.1, (z : ℂ) * uv.2))
      ((contDiffOn_const.mul contDiffOn_fst).prodMk (contDiffOn_const.mul contDiffOn_snd))
      (fun y hy _ ↦ φOut_c20 z y hy)).2 v
  · exact (contMDiffAt_and_J_of_chart (e := c21) (e' := c21) c21_mem_atlas c21_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ (uv.1, star (z : ℂ) * uv.2))
      (contDiffOn_fst.prodMk (contDiffOn_const.mul contDiffOn_snd))
      (fun y hy _ ↦ φOut_c21 z y hy)).2 v

lemma φOut_fix (z : Circle) : φOut z (c00.symm 0) = c00.symm 0 := by
  rw [φOut_c00 z _ (c00.map_target trivial)]
  have h0 : eC2 (0, 0) = 0 := map_zero eC2
  simp [h0]

noncomputable def smulCircleE4 (z : Circle) : E4 →L[ℝ] E4 :=
  (z : ℂ).re • ContinuousLinearMap.id ℝ E4 + (z : ℂ).im • J0

lemma smulCircleE4_apply (z : Circle) (v : E4) :
    smulCircleE4 z v = (z : ℂ).re • v + (z : ℂ).im • J0 v := rfl

lemma smulCircleE4_eC2 (z : Circle) (uv : C2) :
    smulCircleE4 z (eC2 uv) = eC2 ((z : ℂ) * uv.1, (z : ℂ) * uv.2) := by
  rw [smulCircleE4_apply, ← J0_smul_circle]

lemma φOut_deriv (z : Circle) (v : TangentSpace (𝓡 (2 * 2)) (c00.symm 0)) :
    mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φOut z) (c00.symm 0) v =
      (z : ℂ).re • v + (z : ℂ).im • J_F1.J (c00.symm 0) v := by
  have hp0 : c00.symm 0 ∈ c00.source := c00.map_target trivial
  have hch : chartAt E4 (c00.symm 0) = c00 := by
    unfold chartAt instChartedSpaceF1
    simp [hp0]
  have hEq : φOut z =ᶠ[𝓝 (c00.symm 0)] (fun x ↦ c00.symm (smulCircleE4 z (c00 x))) :=
    Filter.eventuallyEq_of_mem (c00.open_source.mem_nhds hp0) fun x hx ↦ by
      rw [φOut_c00 z x hx, ← smulCircleE4_eC2, eC2.apply_symm_apply]
  have hdiffL : MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2))
      (fun x ↦ c00.symm (smulCircleE4 z (c00 x))) (c00.symm 0) :=
    ((contMDiffAt_chart_symm_of_atlas c00_mem_atlas rfl _).comp (c00.symm 0)
      ((smulCircleE4 z).contDiff.contMDiff.contMDiffAt.comp (c00.symm 0)
        (contMDiffAt_chart_of_atlas c00_mem_atlas hp0))).mdifferentiableAt (by simp)
  have hL : (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φOut z) (c00.symm 0) v : E4) = smulCircleE4 z v := by
    have h1 := congrArg (fun M ↦ (M v : E4)) (hEq.mfderiv_eq (I := 𝓡 (2 * 2)) (I' := 𝓡 (2 * 2)))
    rw [h1]
    have hwr : writtenInExtChartAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) (c00.symm 0)
        (fun x ↦ c00.symm (smulCircleE4 z (c00 x))) = smulCircleE4 z := by
      funext w
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq, c00_apply_symm,
        map_zero, hch]
    simp only [mfderiv, hdiffL, hwr, extChartAt, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, (smulCircleE4 z).hasFDerivAt.fderiv]
    rfl
  let vE : E4 := v
  change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φOut z) (c00.symm 0) v : E4) =
    (z : ℂ).re • vE + (z : ℂ).im • J0 vE
  rw [hL]
  exact smulCircleE4_apply z vE

/-- Linear action on `Amb` for `φExc z ([x0:x1:x2], [y0:y1]) = ([z*x0 : z^2*x1 : x2], [y0 : z*y1])`. -/
noncomputable def φExcAmb (z : Circle) (p : Amb) : Amb :=
  let w3 : Fin 3 → ℂ := ![(z : ℂ), (z : ℂ) ^ 2, 1]
  let w2 : Fin 2 → ℂ := ![1, (z : ℂ)]
  (fun i j ↦ w3 i * star (w3 j) * p.1 i j, fun i j ↦ w2 i * star (w2 j) * p.2 i j)

lemma φExcAmb_mkAmb (z : Circle) (x : Fin 3 → ℂ) (y : Fin 2 → ℂ) :
    φExcAmb z (mkAmb x y) = mkAmb ![(z : ℂ) * x 0, (z : ℂ) ^ 2 * x 1, x 2] ![y 0, (z : ℂ) * y 1] := by
  have hns3 : normSq3 ![(z : ℂ) * x 0, (z : ℂ) ^ 2 * x 1, x 2] = normSq3 x := by
    simp [normSq3, Fin.sum_univ_three, Circle.norm_coe]
  have hns2 : normSq2 ![y 0, (z : ℂ) * y 1] = normSq2 y := by
    simp [normSq2, Fin.sum_univ_two, Circle.norm_coe]
  apply Prod.ext
  · ext i j
    simp only [φExcAmb, mkAmb, proj3, hns3]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j
    simp only [φExcAmb, mkAmb, proj2, hns2]
    fin_cases i <;> fin_cases j <;> simp <;> ring

noncomputable def φExc (z : Circle) (p : F1) : F1 :=
  ⟨φExcAmb z p.val, by
    rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
    rw [φExcAmb_mkAmb]
    refine mkAmb_mem_F1Set ?_ ?_ ?_
    · have : normSq3 ![(z : ℂ) * x 0, (z : ℂ) ^ 2 * x 1, x 2] = normSq3 x := by
        simp [normSq3, Fin.sum_univ_three, Circle.norm_coe]
      linarith
    · have : normSq2 ![y 0, (z : ℂ) * y 1] = normSq2 y := by
        simp [normSq2, Fin.sum_univ_two, Circle.norm_coe]
      linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      calc (z : ℂ) * x 0 * ((z : ℂ) * y 1) = (z : ℂ) ^ 2 * (x 0 * y 1) := by ring
        _ = (z : ℂ) ^ 2 * (x 1 * y 0) := by rw [hxy]
        _ = (z : ℂ) ^ 2 * x 1 * y 0 := by ring⟩

lemma φExc_one (p : F1) : φExc 1 p = p := by
  rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
  ext1
  change φExcAmb 1 (mkAmb x y) = mkAmb x y
  rw [φExcAmb_mkAmb]
  have hx : ![((1 : Circle) : ℂ) * x 0, ((1 : Circle) : ℂ) ^ 2 * x 1, x 2] = x := by ext i; fin_cases i <;> simp
  have hy : ![y 0, ((1 : Circle) : ℂ) * y 1] = y := by ext j; fin_cases j <;> simp
  rw [hx, hy]

lemma φExc_mul (z w : Circle) (p : F1) : φExc (z * w) p = φExc z (φExc w p) := by
  rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
  ext1
  change φExcAmb (z * w) (mkAmb x y) = φExcAmb z (φExcAmb w (mkAmb x y))
  rw [φExcAmb_mkAmb, φExcAmb_mkAmb, φExcAmb_mkAmb]
  have hx : ![((z * w : Circle) : ℂ) * x 0, ((z * w : Circle) : ℂ) ^ 2 * x 1, x 2] =
      ![(z : ℂ) * (![(w : ℂ) * x 0, (w : ℂ) ^ 2 * x 1, x 2] : Fin 3 → ℂ) 0,
        (z : ℂ) ^ 2 * (![(w : ℂ) * x 0, (w : ℂ) ^ 2 * x 1, x 2] : Fin 3 → ℂ) 1,
        (![(w : ℂ) * x 0, (w : ℂ) ^ 2 * x 1, x 2] : Fin 3 → ℂ) 2] := by
    ext i; fin_cases i <;> simp <;> ring
  have hy : ![y 0, ((z * w : Circle) : ℂ) * y 1] =
      ![(![y 0, (w : ℂ) * y 1] : Fin 2 → ℂ) 0,
        (z : ℂ) * (![y 0, (w : ℂ) * y 1] : Fin 2 → ℂ) 1] := by
    ext j; fin_cases j <;> simp [mul_assoc]
  rw [hx, hy]

lemma φExc_c00 (z : Circle) (p : F1) (hp : p ∈ c00.source) :
    φExc z p = c00.symm (eC2 ((z : ℂ) * (eC2.symm (c00 p)).1, star (z : ℂ) * (eC2.symm (c00 p)).2)) := by
  have hp' := (c00.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φExcAmb z (mkAmb ![1, (eC2.symm (c00 p)).1, (eC2.symm (c00 p)).2]
    ![1, (eC2.symm (c00 p)).1]) = _
  rw [φExcAmb_mkAmb]
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hzs : star (z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hmul : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [mul_comm, mul_star_self_eq_norm_sq, Circle.norm_coe]; simp
  have hx : ![1, (z : ℂ) * (eC2.symm (c00 p)).1, star (z : ℂ) * (eC2.symm (c00 p)).2] =
      star (z : ℂ) • ![(z : ℂ) * 1, (z : ℂ) ^ 2 * (eC2.symm (c00 p)).1, (eC2.symm (c00 p)).2] := by
    ext i; fin_cases i
    · simp [← mul_assoc]
    · change (z : ℂ) * (eC2.symm (c00 p)).1 = star (z : ℂ) * ((z : ℂ) ^ 2 * (eC2.symm (c00 p)).1)
      calc (z : ℂ) * (eC2.symm (c00 p)).1 = (star (z : ℂ) * (z : ℂ)) * ((z : ℂ) * (eC2.symm (c00 p)).1) := by
            rw [hmul, one_mul]
        _ = star (z : ℂ) * ((z : ℂ) ^ 2 * (eC2.symm (c00 p)).1) := by ring
    · simp
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx]
  simp only [mkAmb, proj3_smul hzs]
  rfl

lemma φExc_c11 (z : Circle) (p : F1) (hp : p ∈ c11.source) :
    φExc z p = c11.symm (eC2 (star (z : ℂ) * (eC2.symm (c11 p)).1,
      star (z : ℂ) ^ 2 * (eC2.symm (c11 p)).2)) := by
  have hp' := (c11.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φExcAmb z (mkAmb ![(eC2.symm (c11 p)).1, 1, (eC2.symm (c11 p)).2]
    ![(eC2.symm (c11 p)).1, 1]) = _
  rw [φExcAmb_mkAmb]
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hzs : star (z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hzs2 : star (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hzs
  have hmul : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [mul_comm, mul_star_self_eq_norm_sq, Circle.norm_coe]; simp
  have hx : ![star (z : ℂ) * (eC2.symm (c11 p)).1, 1, star (z : ℂ) ^ 2 * (eC2.symm (c11 p)).2] =
      (star (z : ℂ) ^ 2) • ![(z : ℂ) * (eC2.symm (c11 p)).1, (z : ℂ) ^ 2 * 1, (eC2.symm (c11 p)).2] := by
    ext i; fin_cases i
    · change star (z : ℂ) * (eC2.symm (c11 p)).1 = star (z : ℂ) ^ 2 * ((z : ℂ) * (eC2.symm (c11 p)).1)
      calc star (z : ℂ) * (eC2.symm (c11 p)).1 =
          star (z : ℂ) * (star (z : ℂ) * (z : ℂ)) * (eC2.symm (c11 p)).1 := by rw [hmul, mul_one]
        _ = star (z : ℂ) ^ 2 * ((z : ℂ) * (eC2.symm (c11 p)).1) := by ring
    · change (1 : ℂ) = star (z : ℂ) ^ 2 * ((z : ℂ) ^ 2 * 1)
      calc (1 : ℂ) = (star (z : ℂ) * (z : ℂ)) ^ 2 := by rw [hmul, one_pow]
        _ = star (z : ℂ) ^ 2 * ((z : ℂ) ^ 2 * 1) := by ring
    · simp
  have hy : ![star (z : ℂ) * (eC2.symm (c11 p)).1, 1] =
      star (z : ℂ) • ![(eC2.symm (c11 p)).1, (z : ℂ) * 1] := by
    ext j; fin_cases j <;> simp [← mul_assoc]
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx, hy]
  simp only [mkAmb, proj3_smul hzs2, proj2_smul hzs]
  rfl

lemma φExc_c20 (z : Circle) (p : F1) (hp : p ∈ c20.source) :
    φExc z p = c20.symm (eC2 ((z : ℂ) * (eC2.symm (c20 p)).1, (z : ℂ) * (eC2.symm (c20 p)).2)) := by
  have hp' := (c20.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φExcAmb z (mkAmb ![(eC2.symm (c20 p)).1, (eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2, 1]
    ![1, (eC2.symm (c20 p)).2]) = _
  rw [φExcAmb_mkAmb]
  have hx : ![(z : ℂ) * (eC2.symm (c20 p)).1,
      (z : ℂ) ^ 2 * ((eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2), 1] =
      ![(z : ℂ) * (eC2.symm (c20 p)).1,
        ((z : ℂ) * (eC2.symm (c20 p)).1) * ((z : ℂ) * (eC2.symm (c20 p)).2), 1] := by
    ext i; fin_cases i
    · rfl
    · change (z : ℂ) ^ 2 * ((eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2) =
        (z : ℂ) * (eC2.symm (c20 p)).1 * ((z : ℂ) * (eC2.symm (c20 p)).2)
      ring
    · rfl
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [hx]

lemma φExc_c21 (z : Circle) (p : F1) (hp : p ∈ c21.source) :
    φExc z p = c21.symm (eC2 ((z : ℂ) ^ 2 * (eC2.symm (c21 p)).1, star (z : ℂ) * (eC2.symm (c21 p)).2)) := by
  have hp' := (c21.left_inv hp).symm
  conv_lhs => rw [hp']
  ext1
  change φExcAmb z (mkAmb ![(eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2, (eC2.symm (c21 p)).1, 1]
    ![(eC2.symm (c21 p)).2, 1]) = _
  rw [φExcAmb_mkAmb]
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hzs : star (z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hmul : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [mul_comm, mul_star_self_eq_norm_sq, Circle.norm_coe]; simp
  have hx : ![(z : ℂ) * ((eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2),
      (z : ℂ) ^ 2 * (eC2.symm (c21 p)).1, 1] =
      ![((z : ℂ) ^ 2 * (eC2.symm (c21 p)).1) * (star (z : ℂ) * (eC2.symm (c21 p)).2),
        (z : ℂ) ^ 2 * (eC2.symm (c21 p)).1, 1] := by
    ext i; fin_cases i
    · change (z : ℂ) * ((eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2) =
        (z : ℂ) ^ 2 * (eC2.symm (c21 p)).1 * (star (z : ℂ) * (eC2.symm (c21 p)).2)
      calc (z : ℂ) * ((eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2) =
          (z : ℂ) * (star (z : ℂ) * (z : ℂ)) * ((eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2) := by
            rw [hmul, mul_one]
        _ = (z : ℂ) ^ 2 * (eC2.symm (c21 p)).1 * (star (z : ℂ) * (eC2.symm (c21 p)).2) := by ring
    · rfl
    · rfl
  have hy : ![star (z : ℂ) * (eC2.symm (c21 p)).2, 1] =
      star (z : ℂ) • ![(eC2.symm (c21 p)).2, (z : ℂ) * 1] := by
    ext j; fin_cases j <;> simp [← mul_assoc]
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [hx, hy]
  simp only [mkAmb, proj2_smul hzs]

lemma φExc_contMDiff :
    ContMDiff ((𝓡 1).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞ (Function.uncurry φExc) := by
  rintro ⟨z₀, p₀⟩
  rcases mem_charts_cover p₀ with hp | hp | hp | hp
  · exact contMDiffAt_circle_chart (e := c00) c00_mem_atlas rfl hp
      (g := fun c uv ↦ (c * uv.1, star c * uv.2))
      (by
        have hst : ContDiff ℝ ∞ (fun c : ℂ ↦ star c) := Complex.conjCLE.contDiff
        exact (contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk
          (hst.comp contDiff_fst |>.mul (contDiff_snd.comp contDiff_snd)))
      (fun z x hx ↦ φExc_c00 z x hx)
  · exact contMDiffAt_circle_chart (e := c11) c11_mem_atlas rfl hp
      (g := fun c uv ↦ (star c * uv.1, star c ^ 2 * uv.2))
      (by
        have hst : ContDiff ℝ ∞ (fun c : ℂ ↦ star c) := Complex.conjCLE.contDiff
        exact (hst.comp contDiff_fst |>.mul (contDiff_fst.comp contDiff_snd)).prodMk
          (((hst.comp contDiff_fst).pow 2).mul (contDiff_snd.comp contDiff_snd)))
      (fun z x hx ↦ φExc_c11 z x hx)
  · exact contMDiffAt_circle_chart (e := c20) c20_mem_atlas rfl hp
      (g := fun c uv ↦ (c * uv.1, c * uv.2)) (by fun_prop) (fun z x hx ↦ φExc_c20 z x hx)
  · exact contMDiffAt_circle_chart (e := c21) c21_mem_atlas rfl hp
      (g := fun c uv ↦ (c ^ 2 * uv.1, star c * uv.2))
      (by
        have hst : ContDiff ℝ ∞ (fun c : ℂ ↦ star c) := Complex.conjCLE.contDiff
        exact ((contDiff_fst.pow 2).mul (contDiff_fst.comp contDiff_snd)).prodMk
          (hst.comp contDiff_fst |>.mul (contDiff_snd.comp contDiff_snd)))
      (fun z x hx ↦ φExc_c21 z x hx)

lemma φExc_preservesJ (z : Circle) (x : F1) (v : TangentSpace (𝓡 (2 * 2)) x) :
    mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φExc z) x (J_F1.J x v) =
      J_F1.J (φExc z x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φExc z) x v) := by
  rcases mem_charts_cover x with hx | hx | hx | hx
  · exact (contMDiffAt_and_J_of_chart (e := c00) (e' := c00) c00_mem_atlas c00_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ ((z : ℂ) * uv.1, star (z : ℂ) * uv.2))
      ((contDiffOn_const.mul contDiffOn_fst).prodMk (contDiffOn_const.mul contDiffOn_snd))
      (fun y hy _ ↦ φExc_c00 z y hy)).2 v
  · exact (contMDiffAt_and_J_of_chart (e := c11) (e' := c11) c11_mem_atlas c11_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ (star (z : ℂ) * uv.1, star (z : ℂ) ^ 2 * uv.2))
      ((contDiffOn_const.mul contDiffOn_fst).prodMk (contDiffOn_const.mul contDiffOn_snd))
      (fun y hy _ ↦ φExc_c11 z y hy)).2 v
  · exact (contMDiffAt_and_J_of_chart (e := c20) (e' := c20) c20_mem_atlas c20_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ ((z : ℂ) * uv.1, (z : ℂ) * uv.2))
      ((contDiffOn_const.mul contDiffOn_fst).prodMk (contDiffOn_const.mul contDiffOn_snd))
      (fun y hy _ ↦ φExc_c20 z y hy)).2 v
  · exact (contMDiffAt_and_J_of_chart (e := c21) (e' := c21) c21_mem_atlas c21_mem_atlas
      rfl hx isOpen_univ trivial (g := fun uv ↦ ((z : ℂ) ^ 2 * uv.1, star (z : ℂ) * uv.2))
      ((contDiffOn_const.mul contDiffOn_fst).prodMk (contDiffOn_const.mul contDiffOn_snd))
      (fun y hy _ ↦ φExc_c21 z y hy)).2 v

lemma φExc_fix (z : Circle) : φExc z (c20.symm 0) = c20.symm 0 := by
  rw [φExc_c20 z _ (c20.map_target trivial)]
  have h0 : eC2 (0, 0) = 0 := map_zero eC2
  simp [h0]

lemma φExc_deriv (z : Circle) (v : TangentSpace (𝓡 (2 * 2)) (c20.symm 0)) :
    mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φExc z) (c20.symm 0) v =
      (z : ℂ).re • v + (z : ℂ).im • J_F1.J (c20.symm 0) v := by
  have hp0 : c20.symm 0 ∈ c20.source := c20.map_target trivial
  have hnot00 : c20.symm 0 ∉ c00.source := by
    change ¬ (proj3 ![0, 0 * 0, 1] 0 0 ≠ 0)
    simp [proj3]
  have hnot11 : c20.symm 0 ∉ c11.source := by
    change ¬ (proj3 ![0, 0 * 0, 1] 1 1 ≠ 0)
    simp [proj3]
  have hch : chartAt E4 (c20.symm 0) = c20 := by
    unfold chartAt instChartedSpaceF1
    simp [hnot00, hnot11, hp0]
  have hEq : φExc z =ᶠ[𝓝 (c20.symm 0)] (fun x ↦ c20.symm (smulCircleE4 z (c20 x))) :=
    Filter.eventuallyEq_of_mem (c20.open_source.mem_nhds hp0) fun x hx ↦ by
      rw [φExc_c20 z x hx, ← smulCircleE4_eC2, eC2.apply_symm_apply]
  have hdiffL : MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2))
      (fun x ↦ c20.symm (smulCircleE4 z (c20 x))) (c20.symm 0) :=
    ((contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl _).comp (c20.symm 0)
      ((smulCircleE4 z).contDiff.contMDiff.contMDiffAt.comp (c20.symm 0)
        (contMDiffAt_chart_of_atlas c20_mem_atlas hp0))).mdifferentiableAt (by simp)
  have hL : (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φExc z) (c20.symm 0) v : E4) = smulCircleE4 z v := by
    have h1 := congrArg (fun M ↦ (M v : E4)) (hEq.mfderiv_eq (I := 𝓡 (2 * 2)) (I' := 𝓡 (2 * 2)))
    rw [h1]
    have hwr : writtenInExtChartAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) (c20.symm 0)
        (fun x ↦ c20.symm (smulCircleE4 z (c20 x))) = smulCircleE4 z := by
      funext w
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq, c20_apply_symm,
        map_zero, hch]
    simp only [mfderiv, hdiffL, hwr, extChartAt, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, (smulCircleE4 z).hasFDerivAt.fderiv]
    rfl
  let vE : E4 := v
  change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (φExc z) (c20.symm 0) v : E4) =
    (z : ℂ).re • vE + (z : ℂ).im • J0 vE
  rw [hL]
  exact smulCircleE4_apply z vE

/-! ### Biholomorphic automorphisms `swap01` and `shear a b` of `F1` -/

def swapFin3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def swapFin2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def swap01Amb (p : Amb) : Amb :=
  (fun i j ↦ p.1 (swapFin3 i) (swapFin3 j), fun i j ↦ p.2 (swapFin2 i) (swapFin2 j))

lemma swap01Amb_mkAmb (x : Fin 3 → ℂ) (y : Fin 2 → ℂ) :
    swap01Amb (mkAmb x y) = mkAmb ![x 1, x 0, x 2] ![y 1, y 0] := by
  have hns3 : normSq3 ![x 1, x 0, x 2] = normSq3 x := by
    simp [normSq3, Fin.sum_univ_three]; ring
  have hns2 : normSq2 ![y 1, y 0] = normSq2 y := by
    simp [normSq2, Fin.sum_univ_two]; ring
  have hswap2 : swapFin3 2 = 2 := by decide
  have hswap0 : swapFin3 0 = 1 := by decide
  have hswap1 : swapFin3 1 = 0 := by decide
  have hswap20 : swapFin2 0 = 1 := by decide
  have hswap21 : swapFin2 1 = 0 := by decide
  apply Prod.ext
  · ext i j
    simp only [swap01Amb, mkAmb, proj3, hns3]
    fin_cases i <;> fin_cases j <;> simp [hswap0, hswap1, hswap2]
  · ext i j
    simp only [swap01Amb, mkAmb, proj2, hns2]
    fin_cases i <;> fin_cases j <;> simp [hswap20, hswap21]

noncomputable def swap01Fun (p : F1) : F1 :=
  ⟨swap01Amb p.val, by
    rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
    rw [swap01Amb_mkAmb]
    refine mkAmb_mem_F1Set ?_ ?_ ?_
    · have : normSq3 ![x 1, x 0, x 2] = normSq3 x := by
        simp [normSq3, Fin.sum_univ_three]; ring
      linarith
    · have : normSq2 ![y 1, y 0] = normSq2 y := by
        simp [normSq2, Fin.sum_univ_two]; ring
      linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact hxy.symm⟩

lemma swap01Fun_invol (p : F1) : swap01Fun (swap01Fun p) = p := by
  rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
  ext1
  change swap01Amb (swap01Amb (mkAmb x y)) = mkAmb x y
  rw [swap01Amb_mkAmb, swap01Amb_mkAmb]
  have hx : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  have hy : ![y 0, y 1] = y := by ext j; fin_cases j <;> rfl
  simp [hx, hy]

lemma swap01Fun_c00 (p : F1) (hp : p ∈ c00.source) : swap01Fun p = c11.symm (c00 p) := by
  conv_lhs => rw [← c00.left_inv hp]
  ext1; change swap01Amb (mkAmb ![1, (eC2.symm (c00 p)).1, (eC2.symm (c00 p)).2]
    ![1, (eC2.symm (c00 p)).1]) = _; rw [swap01Amb_mkAmb]; rfl

lemma swap01Fun_c11 (p : F1) (hp : p ∈ c11.source) : swap01Fun p = c00.symm (c11 p) := by
  conv_lhs => rw [← c11.left_inv hp]
  ext1; change swap01Amb (mkAmb ![(eC2.symm (c11 p)).1, 1, (eC2.symm (c11 p)).2]
    ![(eC2.symm (c11 p)).1, 1]) = _; rw [swap01Amb_mkAmb]; rfl

lemma swap01Fun_c20 (p : F1) (hp : p ∈ c20.source) : swap01Fun p = c21.symm (c20 p) := by
  conv_lhs => rw [← c20.left_inv hp]
  ext1; change swap01Amb (mkAmb ![(eC2.symm (c20 p)).1, (eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2, 1]
    ![1, (eC2.symm (c20 p)).2]) = _; rw [swap01Amb_mkAmb]; rfl

lemma swap01Fun_c21 (p : F1) (hp : p ∈ c21.source) : swap01Fun p = c20.symm (c21 p) := by
  conv_lhs => rw [← c21.left_inv hp]
  ext1; change swap01Amb (mkAmb ![(eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2, (eC2.symm (c21 p)).1, 1]
    ![(eC2.symm (c21 p)).2, 1]) = _; rw [swap01Amb_mkAmb]; rfl

lemma swap01Fun_smooth_and_J (p : F1) :
    ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ swap01Fun p ∧
    ∀ v : TangentSpace (𝓡 (2 * 2)) p, mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) swap01Fun p (J_F1.J p v) =
      J_F1.J (swap01Fun p) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) swap01Fun p v) := by
  rcases mem_charts_cover p with hp | hp | hp | hp
  · exact contMDiffAt_and_J_of_chart (e := c00) (e' := c11) c00_mem_atlas c11_mem_atlas
      rfl hp isOpen_univ trivial (g := id) contDiffOn_id (fun y hy _ ↦ by simpa using swap01Fun_c00 y hy)
  · exact contMDiffAt_and_J_of_chart (e := c11) (e' := c00) c11_mem_atlas c00_mem_atlas
      rfl hp isOpen_univ trivial (g := id) contDiffOn_id (fun y hy _ ↦ by simpa using swap01Fun_c11 y hy)
  · exact contMDiffAt_and_J_of_chart (e := c20) (e' := c21) c20_mem_atlas c21_mem_atlas
      rfl hp isOpen_univ trivial (g := id) contDiffOn_id (fun y hy _ ↦ by simpa using swap01Fun_c20 y hy)
  · exact contMDiffAt_and_J_of_chart (e := c21) (e' := c20) c21_mem_atlas c20_mem_atlas
      rfl hp isOpen_univ trivial (g := id) contDiffOn_id (fun y hy _ ↦ by simpa using swap01Fun_c21 y hy)

noncomputable def swap01 : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1 where
  toFun := swap01Fun
  invFun := swap01Fun
  left_inv := swap01Fun_invol
  right_inv := swap01Fun_invol
  contMDiff_toFun p := (swap01Fun_smooth_and_J p).1
  contMDiff_invFun p := (swap01Fun_smooth_and_J p).1

lemma swap01_preservesJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 swap01 :=
  fun x v ↦ (swap01Fun_smooth_and_J x).2 v

/-- Shear automorphism `([x0:x1:x2], [y0:y1]) ↦ ([x0 : x1 + a*x0 : x2 + b*x0], [y0 : y1 + a*y0])`. -/
noncomputable def shearFun (a b : ℂ) (p : F1) : F1 :=
  let x : Fin 3 → ℂ := Classical.choose p.property
  let y : Fin 2 → ℂ := Classical.choose (Classical.choose_spec p.property)
  have hspec := Classical.choose_spec (Classical.choose_spec p.property)
  mkF1 ![x 0, x 1 + a * x 0, x 2 + b * x 0] ![y 0, y 1 + a * y 0]
    (by
      by_cases h0 : x 0 ≠ 0
      · exact normSq3_pos_of_ne (i := 0) (by simpa using h0)
      · push Not at h0
        have : normSq3 ![x 0, x 1 + a * x 0, x 2 + b * x 0] = normSq3 x := by
          simp [normSq3, Fin.sum_univ_three, h0]
        linarith [hspec.1])
    (by
      by_cases h0 : y 0 ≠ 0
      · exact normSq2_pos_of_ne (j := 0) (by simpa using h0)
      · push Not at h0
        have : normSq2 ![y 0, y 1 + a * y 0] = normSq2 y := by
          simp [normSq2, Fin.sum_univ_two, h0]
        linarith [hspec.2.1])
    (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination hspec.2.2.1)

lemma mkAmb_eq_iff_smul3 {x x' : Fin 3 → ℂ} (hx : 0 < normSq3 x) (hx' : 0 < normSq3 x')
    (h : proj3 x = proj3 x') : ∃ c : ℂ, c ≠ 0 ∧ x' = c • x := by
  have hex : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra hall; push Not at hall
    have : normSq3 x = 0 := by simp [normSq3, Fin.sum_univ_three, hall 0, hall 1, hall 2]
    linarith
  rcases hex with ⟨i, hi⟩
  have hdiag : proj3 x' i i = proj3 x i i := (congrFun (congrFun h i) i).symm
  have hi' : x' i ≠ 0 := (proj3_diag_ne_zero_iff hx' i).mp
    (hdiag ▸ (proj3_diag_ne_zero_iff hx i).mpr hi)
  refine ⟨x' i / x i, div_ne_zero hi' hi, ?_⟩
  ext k
  have hk : proj3 x' k i / proj3 x' i i = proj3 x k i / proj3 x i i := by rw [h]
  rw [proj3_div_diag hi', proj3_div_diag hi] at hk
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hi, hi'] at hk ⊢
  linear_combination hk

lemma mkAmb_eq_iff_smul2 {y y' : Fin 2 → ℂ} (hy : 0 < normSq2 y) (hy' : 0 < normSq2 y')
    (h : proj2 y = proj2 y') : ∃ c : ℂ, c ≠ 0 ∧ y' = c • y := by
  have hex : ∃ j : Fin 2, y j ≠ 0 := by
    by_contra hall; push Not at hall
    have : normSq2 y = 0 := by simp [normSq2, Fin.sum_univ_two, hall 0, hall 1]
    linarith
  rcases hex with ⟨j, hj⟩
  have hdiag : proj2 y' j j = proj2 y j j := (congrFun (congrFun h j) j).symm
  have hj' : y' j ≠ 0 := (proj2_diag_ne_zero_iff hy' j).mp
    (hdiag ▸ (proj2_diag_ne_zero_iff hy j).mpr hj)
  refine ⟨y' j / y j, div_ne_zero hj' hj, ?_⟩
  ext k
  have hk : proj2 y' k j / proj2 y' j j = proj2 y k j / proj2 y j j := by rw [h]
  rw [proj2_div_diag hj', proj2_div_diag hj] at hk
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hj, hj'] at hk ⊢
  linear_combination hk

lemma shearFun_mkF1 (a b : ℂ) (x : Fin 3 → ℂ) (y : Fin 2 → ℂ)
    (hx : 0 < normSq3 x) (hy : 0 < normSq2 y) (hxy : x 0 * y 1 = x 1 * y 0) :
    (shearFun a b (mkF1 x y hx hy hxy)).val =
      mkAmb ![x 0, x 1 + a * x 0, x 2 + b * x 0] ![y 0, y 1 + a * y 0] := by
  dsimp only [shearFun, mkF1]
  set x' := Classical.choose (mkAmb_mem_F1Set hx hy hxy)
  set y' := Classical.choose (Classical.choose_spec (mkAmb_mem_F1Set hx hy hxy))
  have hspec := Classical.choose_spec (Classical.choose_spec (mkAmb_mem_F1Set hx hy hxy))
  have hx' : 0 < normSq3 x' := by linarith [hspec.1]
  have hy' : 0 < normSq2 y' := by linarith [hspec.2.1]
  have hmk : mkAmb x y = mkAmb x' y' := hspec.2.2.2
  have ⟨cx, hcx, hx_eq⟩ := mkAmb_eq_iff_smul3 hx hx' (congrArg Prod.fst hmk)
  have ⟨cy, hcy, hy_eq⟩ := mkAmb_eq_iff_smul2 hy hy' (congrArg Prod.snd hmk)
  have h3 : ![x' 0, x' 1 + a * x' 0, x' 2 + b * x' 0] =
      cx • ![x 0, x 1 + a * x 0, x 2 + b * x 0] := by
    rw [hx_eq]; ext i; fin_cases i <;> simp <;> ring
  have h2 : ![y' 0, y' 1 + a * y' 0] = cy • ![y 0, y 1 + a * y 0] := by
    rw [hy_eq]; ext j; fin_cases j <;> simp <;> ring
  change mkAmb ![x' 0, x' 1 + a * x' 0, x' 2 + b * x' 0] ![y' 0, y' 1 + a * y' 0] = _
  simp only [mkAmb, h3, h2, proj3_smul hcx, proj2_smul hcy]

lemma shearFun_comp (a₁ b₁ a₂ b₂ : ℂ) (p : F1) :
    shearFun a₁ b₁ (shearFun a₂ b₂ p) = shearFun (a₁ + a₂) (b₁ + b₂) p := by
  rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
  have hx : 0 < normSq3 x := by linarith
  have hy : 0 < normSq2 y := by linarith
  have hp : (⟨mkAmb x y, mkAmb_mem_F1Set hx hy hxy⟩ : F1) = ⟨mkAmb x y, ⟨x, y, hx1, hy1, hxy, rfl⟩⟩ := rfl
  ext1
  have h2 := shearFun_mkF1 a₂ b₂ x y hx hy hxy
  have hx2 : 0 < normSq3 ![x 0, x 1 + a₂ * x 0, x 2 + b₂ * x 0] := by
    by_cases h0 : x 0 ≠ 0
    · exact normSq3_pos_of_ne (i := 0) (by simpa using h0)
    · push Not at h0; simp [normSq3, Fin.sum_univ_three, h0] at hx ⊢; linarith
  have hy2 : 0 < normSq2 ![y 0, y 1 + a₂ * y 0] := by
    by_cases h0 : y 0 ≠ 0
    · exact normSq2_pos_of_ne (j := 0) (by simpa using h0)
    · push Not at h0; simp [normSq2, Fin.sum_univ_two, h0] at hy ⊢; linarith
  have hxy2 : (![x 0, x 1 + a₂ * x 0, x 2 + b₂ * x 0] : Fin 3 → ℂ) 0 *
      (![y 0, y 1 + a₂ * y 0] : Fin 2 → ℂ) 1 =
      (![x 0, x 1 + a₂ * x 0, x 2 + b₂ * x 0] : Fin 3 → ℂ) 1 *
      (![y 0, y 1 + a₂ * y 0] : Fin 2 → ℂ) 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination hxy
  have hmid : shearFun a₂ b₂ ⟨mkAmb x y, ⟨x, y, hx1, hy1, hxy, rfl⟩⟩ =
      mkF1 ![x 0, x 1 + a₂ * x 0, x 2 + b₂ * x 0] ![y 0, y 1 + a₂ * y 0] hx2 hy2 hxy2 := by
    ext1; exact h2
  rw [hmid]
  have h1 := shearFun_mkF1 a₁ b₁ _ _ hx2 hy2 hxy2
  have h3 := shearFun_mkF1 (a₁ + a₂) (b₁ + b₂) x y hx hy hxy
  change (shearFun a₁ b₁ (mkF1 _ _ hx2 hy2 hxy2)).val =
    (shearFun (a₁ + a₂) (b₁ + b₂) (mkF1 x y hx hy hxy)).val
  rw [h1, h3]
  congr 1
  · ext i; fin_cases i <;> simp <;> ring
  · ext j; fin_cases j <;> simp <;> ring

lemma shearFun_zero (p : F1) : shearFun 0 0 p = p := by
  rcases p with ⟨p, x, y, hx1, hy1, hxy, rfl⟩
  ext1
  have h := shearFun_mkF1 0 0 x y (by linarith) (by linarith) hxy
  change (shearFun 0 0 (mkF1 x y (by linarith) (by linarith) hxy)).val = mkAmb x y
  rw [h]
  have hx : ![x 0, x 1 + 0 * x 0, x 2 + 0 * x 0] = x := by ext i; fin_cases i <;> simp
  have hy : ![y 0, y 1 + 0 * y 0] = y := by ext j; fin_cases j <;> simp
  rw [hx, hy]

lemma shearFun_c00 (a b : ℂ) (p : F1) (hp : p ∈ c00.source) :
    shearFun a b p = c00.symm (eC2 ((eC2.symm (c00 p)).1 + a, (eC2.symm (c00 p)).2 + b)) := by
  conv_lhs => rw [← c00.left_inv hp]
  ext1
  change (shearFun a b (c00Inv (c00 p))).val = _
  unfold c00Inv
  dsimp only
  refine (shearFun_mkF1 a b _ _ _ _ _).trans ?_
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply, mul_one]
  rfl

lemma shearFun_c11 (a b : ℂ) (p : F1) (hp : p ∈ c11.source)
    (hd : 1 + a * (eC2.symm (c11 p)).1 ≠ 0) :
    shearFun a b p = c11.symm (eC2 ((eC2.symm (c11 p)).1 / (1 + a * (eC2.symm (c11 p)).1),
      ((eC2.symm (c11 p)).2 + b * (eC2.symm (c11 p)).1) / (1 + a * (eC2.symm (c11 p)).1))) := by
  conv_lhs => rw [← c11.left_inv hp]
  ext1
  change (shearFun a b (c11Inv (c11 p))).val = _
  unfold c11Inv
  dsimp only
  refine (shearFun_mkF1 a b _ _ _ _ _).trans ?_
  set u := (eC2.symm (c11 p)).1
  set v := (eC2.symm (c11 p)).2
  set d := 1 + a * u
  have hx : ![u / d, 1, (v + b * u) / d] = d⁻¹ • ![u, 1 + a * u, v + b * u] := by
    ext i; fin_cases i <;> simp [div_eq_inv_mul, d, inv_mul_cancel₀ hd]
  have hy : ![u / d, 1] = d⁻¹ • ![u, 1 + a * u] := by
    ext j; fin_cases j <;> simp [div_eq_inv_mul, d, inv_mul_cancel₀ hd]
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx, hy]
  simp only [mkAmb, proj3_smul (inv_ne_zero hd), proj2_smul (inv_ne_zero hd)]
  rfl

lemma shearFun_c20 (a b : ℂ) (p : F1) (hp : p ∈ c20.source)
    (hd : 1 + b * (eC2.symm (c20 p)).1 ≠ 0) :
    shearFun a b p = c20.symm (eC2 ((eC2.symm (c20 p)).1 / (1 + b * (eC2.symm (c20 p)).1),
      (eC2.symm (c20 p)).2 + a)) := by
  conv_lhs => rw [← c20.left_inv hp]
  ext1
  change (shearFun a b (c20Inv (c20 p))).val = _
  unfold c20Inv
  dsimp only
  refine (shearFun_mkF1 a b _ _ _ _ _).trans ?_
  set u := (eC2.symm (c20 p)).1
  set v := (eC2.symm (c20 p)).2
  set d := 1 + b * u
  have hx : ![u / d, (u / d) * (v + a), 1] = d⁻¹ • ![u, u * v + a * u, 1 + b * u] := by
    ext i; fin_cases i
    · simp [div_eq_inv_mul]
    · change u / d * (v + a) = d⁻¹ * (u * v + a * u); ring
    · simp [d, inv_mul_cancel₀ hd]
  have hy : ![1, v + a] = ![1, v + a * 1] := by ext j; fin_cases j <;> simp
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx, hy]
  simp only [mkAmb, proj3_smul (inv_ne_zero hd)]
  rfl

lemma shearFun_c21 (a b : ℂ) (p : F1) (hp : p ∈ c21.source)
    (hd1 : 1 + b * ((eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2) ≠ 0)
    (hd2 : 1 + a * (eC2.symm (c21 p)).2 ≠ 0) :
    shearFun a b p = c21.symm (eC2 (
      (eC2.symm (c21 p)).1 * (1 + a * (eC2.symm (c21 p)).2) /
        (1 + b * ((eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2)),
      (eC2.symm (c21 p)).2 / (1 + a * (eC2.symm (c21 p)).2))) := by
  conv_lhs => rw [← c21.left_inv hp]
  ext1
  change (shearFun a b (c21Inv (c21 p))).val = _
  unfold c21Inv
  dsimp only
  refine (shearFun_mkF1 a b _ _ _ _ _).trans ?_
  set u := (eC2.symm (c21 p)).1
  set v := (eC2.symm (c21 p)).2
  set d1 := 1 + b * (u * v)
  set d2 := 1 + a * v
  have hx : ![(u * d2 / d1) * (v / d2), u * d2 / d1, 1] =
      d1⁻¹ • ![u * v, u + a * (u * v), 1 + b * (u * v)] := by
    ext i; fin_cases i
    · change u * d2 / d1 * (v / d2) = d1⁻¹ * (u * v)
      field_simp [hd1, hd2]
    · change u * d2 / d1 = d1⁻¹ * (u + a * (u * v))
      simp only [d2]; ring
    · simp [d1, inv_mul_cancel₀ hd1]
  have hy : ![v / d2, 1] = d2⁻¹ • ![v, 1 + a * v] := by
    ext j; fin_cases j <;> simp [div_eq_inv_mul, d2, inv_mul_cancel₀ hd2]
  change mkAmb _ _ = mkAmb _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [hx, hy]
  simp only [mkAmb, proj3_smul (inv_ne_zero hd1), proj2_smul (inv_ne_zero hd2)]
  rfl

lemma shearFun_smooth_and_J (a b : ℂ) (p : F1) :
    ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ (shearFun a b) p ∧
    ∀ v : TangentSpace (𝓡 (2 * 2)) p, mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (shearFun a b) p (J_F1.J p v) =
      J_F1.J (shearFun a b p) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (shearFun a b) p v) := by
  by_cases h00 : p ∈ c00.source
  · exact contMDiffAt_and_J_of_chart (e := c00) (e' := c00) c00_mem_atlas c00_mem_atlas
      rfl h00 isOpen_univ trivial (g := fun uv ↦ (uv.1 + a, uv.2 + b))
      ((contDiffOn_fst.add contDiffOn_const).prodMk (contDiffOn_snd.add contDiffOn_const))
      (fun y hy _ ↦ shearFun_c00 a b y hy)
  · by_cases h11 : p ∈ c11.source
    · have hu0 : (eC2.symm (c11 p)).1 = 0 := by
        have h1 : proj3 ![(eC2.symm (c11 p)).1, 1, (eC2.symm (c11 p)).2] 0 0 = 0 := by
          have := c11.left_inv h11
          rw [← this] at h00
          exact not_not.mp h00
        by_contra hne
        exact ((proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 1) (by simp)) 0).mpr
          (by simpa using hne)) h1
      let U : Set C2 := { uv | 1 + a * uv.1 ≠ 0 }
      exact contMDiffAt_and_J_of_chart (e := c11) (e' := c11) c11_mem_atlas c11_mem_atlas
        rfl h11 (U := U) (isOpen_ne.preimage (by fun_prop)) (by simp [U, hu0])
        (g := fun uv ↦ (uv.1 / (1 + a * uv.1), (uv.2 + b * uv.1) / (1 + a * uv.1)))
        ((contDiffOn_fst.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst))
          (fun uv huv ↦ huv)).prodMk
          ((contDiffOn_snd.add (contDiffOn_const.mul contDiffOn_fst)).div
            (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)) (fun uv huv ↦ huv)))
        (fun y hy hyU ↦ shearFun_c11 a b y hy hyU)
    · by_cases h20 : p ∈ c20.source
      · have hu0 : (eC2.symm (c20 p)).1 = 0 := by
          have h1 : proj3 ![(eC2.symm (c20 p)).1, (eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2, 1] 0 0 = 0 := by
            have := c20.left_inv h20
            rw [← this] at h00
            exact not_not.mp h00
          by_contra hne
          exact ((proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 0).mpr
            (by simpa using hne)) h1
        let U : Set C2 := { uv | 1 + b * uv.1 ≠ 0 }
        exact contMDiffAt_and_J_of_chart (e := c20) (e' := c20) c20_mem_atlas c20_mem_atlas
          rfl h20 (U := U) (isOpen_ne.preimage (by fun_prop)) (by simp [U, hu0])
          (g := fun uv ↦ (uv.1 / (1 + b * uv.1), uv.2 + a))
          ((contDiffOn_fst.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst))
            (fun uv huv ↦ huv)).prodMk (contDiffOn_snd.add contDiffOn_const))
          (fun y hy hyU ↦ shearFun_c20 a b y hy hyU)
      · have h21 : p ∈ c21.source := by
          rcases mem_charts_cover p with h | h | h | h
          · exact absurd h h00
          · exact absurd h h11
          · exact absurd h h20
          · exact h
        have hv0 : (eC2.symm (c21 p)).2 = 0 := by
          have hp2 : p.val.1 2 2 ≠ 0 := h21.1
          have hy0 : p.val.2 0 0 = 0 := by
            by_contra hne
            exact h20 ⟨hp2, hne⟩
          have h1 : proj2 ![(eC2.symm (c21 p)).2, 1] 0 0 = 0 := by
            have := c21.left_inv h21
            rw [← this] at hy0
            exact hy0
          by_contra hne
          exact ((proj2_diag_ne_zero_iff (normSq2_pos_of_ne (j := 1) (by simp)) 0).mpr
            (by simpa using hne)) h1
        let U : Set C2 := { uv | 1 + b * (uv.1 * uv.2) ≠ 0 ∧ 1 + a * uv.2 ≠ 0 }
        exact contMDiffAt_and_J_of_chart (e := c21) (e' := c21) c21_mem_atlas c21_mem_atlas
          rfl h21 (U := U)
          ((isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop)))
          (by simp [U, hv0])
          (g := fun uv ↦ (uv.1 * (1 + a * uv.2) / (1 + b * (uv.1 * uv.2)), uv.2 / (1 + a * uv.2)))
          (((contDiffOn_fst.mul (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_snd))).div
            (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_fst.mul contDiffOn_snd)))
            (fun uv huv ↦ huv.1)).prodMk
            (contDiffOn_snd.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_snd))
              (fun uv huv ↦ huv.2)))
          (fun y hy hyU ↦ shearFun_c21 a b y hy hyU.1 hyU.2)

noncomputable def shear (a b : ℂ) : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1 where
  toFun := shearFun a b
  invFun := shearFun (-a) (-b)
  left_inv p := by rw [shearFun_comp]; simp [shearFun_zero]
  right_inv p := by rw [shearFun_comp]; simp [shearFun_zero]
  contMDiff_toFun p := (shearFun_smooth_and_J a b p).1
  contMDiff_invFun p := (shearFun_smooth_and_J (-a) (-b) p).1

lemma shear_preservesJ (a b : ℂ) : OMA.S_mo_504715.PreservesAlmostComplex J_F1 (shear a b) :=
  fun x v ↦ (shearFun_smooth_and_J a b x).2 v

theorem hasPointwiseU1Action_F1 : OMA.S_mo_504715.HasPointwiseU1Action 2 F1 J_F1 := by
  intro p
  by_cases h00 : p ∈ c00.source
  · set a := (eC2.symm (c00 p)).1
    set b := (eC2.symm (c00 p)).2
    have hT : shear a b (c00.symm 0) = p := by
      change shearFun a b (c00.symm 0) = p
      rw [shearFun_c00 a b _ (c00.map_target trivial)]
      simp [a, b, c00.left_inv h00]
    rw [← hT]
    exact u1Action_conj φOut_contMDiff φOut_one φOut_mul φOut_preservesJ φOut_fix φOut_deriv
      (shear a b) (shear_preservesJ a b)
  · by_cases h11 : p ∈ c11.source
    · set a := (eC2.symm (c11 p)).1
      set b := (eC2.symm (c11 p)).2
      let T : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1 := (shear a b).trans swap01
      have hT : T (c00.symm 0) = p := by
        change swap01Fun (shearFun a b (c00.symm 0)) = p
        rw [shearFun_c00 a b _ (c00.map_target trivial), swap01Fun_c00 _ (c00.map_target trivial)]
        simp [a, b, c11.left_inv h11]
      have hTJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 T := by
        intro x v
        change mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (swap01 ∘ shear a b) x (J_F1.J x v) =
          J_F1.J (swap01 (shear a b x)) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (swap01 ∘ shear a b) x v)
        rw [mfderiv_comp x (swap01.contMDiff.mdifferentiable (by simp) _)
            ((shear a b).contMDiff.mdifferentiable (by simp) _)]
        simp only [ContinuousLinearMap.comp_apply]
        rw [shear_preservesJ a b, swap01_preservesJ]
      rw [← hT]
      exact u1Action_conj φOut_contMDiff φOut_one φOut_mul φOut_preservesJ φOut_fix φOut_deriv T hTJ
    · by_cases h20 : p ∈ c20.source
      · have hu0 : (eC2.symm (c20 p)).1 = 0 := by
          have h1 : proj3 ![(eC2.symm (c20 p)).1, (eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2, 1] 0 0 = 0 := by
            have := c20.left_inv h20; rw [← this] at h00; exact not_not.mp h00
          by_contra hne
          exact ((proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 0).mpr
            (by simpa using hne)) h1
        set a := (eC2.symm (c20 p)).2
        have hT : shear a 0 (c20.symm 0) = p := by
          change shearFun a 0 (c20.symm 0) = p
          rw [shearFun_c20 a 0 _ (c20.map_target trivial) (by simp)]
          have hpair : ((0 : ℂ), a) = eC2.symm (c20 p) := Prod.ext hu0.symm rfl
          simp [hpair, c20.left_inv h20]
        rw [← hT]
        exact u1Action_conj φExc_contMDiff φExc_one φExc_mul φExc_preservesJ φExc_fix φExc_deriv
          (shear a 0) (shear_preservesJ a 0)
      · have h21 : p ∈ c21.source := by
          rcases mem_charts_cover p with h | h | h | h
          · exact absurd h h00
          · exact absurd h h11
          · exact absurd h h20
          · exact h
        have hu0 : (eC2.symm (c21 p)).1 = 0 := by
          have h1 : proj3 ![(eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2, (eC2.symm (c21 p)).1, 1] 1 1 = 0 := by
            have := c21.left_inv h21; rw [← this] at h11; exact not_not.mp h11
          by_contra hne
          exact ((proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 1).mpr
            (by simpa using hne)) h1
        set a := (eC2.symm (c21 p)).2
        let T : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1 := (shear a 0).trans swap01
        have hT : T (c20.symm 0) = p := by
          change swap01Fun (shearFun a 0 (c20.symm 0)) = p
          rw [shearFun_c20 a 0 _ (c20.map_target trivial) (by simp),
              swap01Fun_c20 _ (c20.map_target trivial)]
          have hpair : ((0 : ℂ), a) = eC2.symm (c21 p) := Prod.ext hu0.symm rfl
          simp [hpair, c21.left_inv h21]
        have hTJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 T := by
          intro x v
          change mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (swap01 ∘ shear a 0) x (J_F1.J x v) =
            J_F1.J (swap01 (shear a 0 x)) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (swap01 ∘ shear a 0) x v)
          rw [mfderiv_comp x (swap01.contMDiff.mdifferentiable (by simp) _)
              ((shear a 0).contMDiff.mdifferentiable (by simp) _)]
          simp only [ContinuousLinearMap.comp_apply]
          rw [shear_preservesJ a 0, swap01_preservesJ]
        rw [← hT]
        exact u1Action_conj φExc_contMDiff φExc_one φExc_mul φExc_preservesJ φExc_fix φExc_deriv T hTJ

/-! ### Section 4: Every biholomorphism of `F1` preserves the exceptional divisor `ExcDiv` -/

def ExcDiv : Set F1 := { p : F1 | p ∉ c00.source ∧ p ∉ c11.source }

lemma mem_ExcDiv_c20 (v : ℂ) : c20.symm (eC2 (0, v)) ∈ ExcDiv := by
  constructor
  · change ¬ (proj3 ![0, 0 * v, 1] 0 0 ≠ 0); simp [proj3]
  · change ¬ (proj3 ![0, 0 * v, 1] 1 1 ≠ 0); simp [proj3]

lemma mem_ExcDiv_c21 (v : ℂ) : c21.symm (eC2 (0, v)) ∈ ExcDiv := by
  constructor
  · change ¬ (proj3 ![0 * v, 0, 1] 0 0 ≠ 0); simp [proj3]
  · change ¬ (proj3 ![0 * v, 0, 1] 1 1 ≠ 0); simp [proj3]

lemma c20_fst_eq_zero_of_mem_ExcDiv {p : F1} (hp : p ∈ c20.source) (hE : p ∈ ExcDiv) :
    (eC2.symm (c20 p)).1 = 0 := by
  have h1 : proj3 ![(eC2.symm (c20 p)).1, (eC2.symm (c20 p)).1 * (eC2.symm (c20 p)).2, 1] 0 0 = 0 := by
    have := c20.left_inv hp; rw [← this] at hE; exact not_not.mp hE.1
  by_contra hne
  exact ((proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 0).mpr
    (by simpa using hne)) h1

lemma c21_fst_eq_zero_of_mem_ExcDiv {p : F1} (hp : p ∈ c21.source) (hE : p ∈ ExcDiv) :
    (eC2.symm (c21 p)).1 = 0 := by
  have h1 : proj3 ![(eC2.symm (c21 p)).1 * (eC2.symm (c21 p)).2, (eC2.symm (c21 p)).1, 1] 1 1 = 0 := by
    have := c21.left_inv hp; rw [← this] at hE; exact not_not.mp hE.2
  by_contra hne
  exact ((proj3_diag_ne_zero_iff (normSq3_pos_of_ne (i := 2) (by simp)) 1).mpr
    (by simpa using hne)) h1

lemma c20_symm_eq_c21_symm_on_ExcDiv {v : ℂ} (hv : v ≠ 0) :
    c20.symm (eC2 (0, v)) = c21.symm (eC2 (0, 1 / v)) := by
  ext1
  change mkAmb ![0, 0 * v, 1] ![1, v] = mkAmb ![0 * (1 / v), 0, 1] ![1 / v, 1]
  have hx : ![0, 0 * v, 1] = ![0 * (1 / v), 0, 1] := by ext i; fin_cases i <;> simp
  have hy : ![1 / v, 1] = v⁻¹ • ![1, v] := by
    ext j; fin_cases j <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hv]
  rw [hx, hy]
  simp only [mkAmb, proj2_smul (inv_ne_zero hv)]

lemma preservesJ_symm (f : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1)
    (hfJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 f) :
    OMA.S_mo_504715.PreservesAlmostComplex J_F1 f.symm := by
  intro x v
  have hf_md : ∀ y, MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) f y :=
    fun y ↦ f.contMDiff.mdifferentiable (by simp) y
  have hfs_md : ∀ y, MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) f.symm y :=
    fun y ↦ f.symm.contMDiff.mdifferentiable (by simp) y
  have hffs : ∀ y (w : TangentSpace (𝓡 (2 * 2)) y),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f (f.symm y) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f.symm y w) = w := by
    intro y w
    have h := mfderiv_comp y (hf_md (f.symm y)) (hfs_md y)
    have hid : (f ∘ f.symm) = id := funext f.apply_symm_apply
    rw [hid, mfderiv_id] at h
    exact congrArg (fun L ↦ L w) h.symm
  have hfsf : ∀ y (w : TangentSpace (𝓡 (2 * 2)) y),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f.symm (f y) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f y w) = w := by
    intro y w
    have h := mfderiv_comp y (hfs_md (f y)) (hf_md y)
    have hid : (f.symm ∘ f) = id := funext f.symm_apply_apply
    rw [hid, mfderiv_id] at h
    exact congrArg (fun L ↦ L w) h.symm
  have h1 : mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f (f.symm x)
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f.symm x (J_F1.J x v)) =
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f (f.symm x)
      (J_F1.J (f.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f.symm x v)) := by
    rw [hffs, hfJ (f.symm x), hffs]
    rfl
  have := congrArg (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f.symm (f (f.symm x))) h1
  rw [hfsf, hfsf] at this
  exact this

lemma preservesJ_trans (f g : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1)
    (hfJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 f)
    (hgJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 g) :
    OMA.S_mo_504715.PreservesAlmostComplex J_F1 (f.trans g) := by
  intro x v
  change mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (g ∘ f) x (J_F1.J x v) =
    J_F1.J (g (f x)) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (g ∘ f) x v)
  rw [mfderiv_comp x (g.contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) _)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hfJ, hgJ]

/-- If `f : F1 → F1` is smooth and preserves `J_F1`, then in any pair of charts `e, e'` from the
atlas, `eC2.symm ∘ e' ∘ f ∘ e.symm ∘ eC2` is `ℂ`-differentiable wherever `f (e.symm (eC2 z)) ∈ e'.source`. -/
lemma chart_rep_differentiableAt_complex {f : F1 → F1}
    (hf : ContMDiff (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ f)
    (hfJ : ∀ (x : F1) (v : TangentSpace (𝓡 (2 * 2)) x),
      mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f x (J_F1.J x v) =
        J_F1.J (f x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f x v))
    {e e' : OpenPartialHomeomorph F1 E4} (he : e ∈ atlas E4 F1) (he' : e' ∈ atlas E4 F1)
    (ht : e.target = univ) {z : C2} (hz : f (e.symm (eC2 z)) ∈ e'.source) :
    DifferentiableAt ℂ (fun w : C2 ↦ eC2.symm (e' (f (e.symm (eC2 w))))) z := by
  let F : E4 → E4 := fun x ↦ e' (f (e.symm x))
  have h1 : ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ e.symm (eC2 z) :=
    contMDiffAt_chart_symm_of_atlas he ht (eC2 z)
  have h2 : ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ f (e.symm (eC2 z)) :=
    (hf (e.symm (eC2 z)))
  have h3 : ContMDiffAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ e' (f (e.symm (eC2 z))) :=
    contMDiffAt_chart_of_atlas he' hz
  have hF_md : MDifferentiableAt (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (eC2 z) :=
    (h3.comp (eC2 z) (h2.comp (eC2 z) h1)).mdifferentiableAt (by simp)
  have hF_diff : DifferentiableAt ℝ F (eC2 z) :=
    mdifferentiableAt_iff_differentiableAt.mp hF_md
  refine differentiableAt_complex_of_comm_J0 hF_diff fun v ↦ ?_
  have hmfF : ∀ w : E4, fderiv ℝ F (eC2 z) w = (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) F (eC2 z) w : E4) := by
    intro w
    exact (congrArg (fun L ↦ L w) (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E4) (E' := E4) (f := F) (x := eC2 z))).symm
  rw [hmfF (J0 v), hmfF v]
  have hd1 := h1.mdifferentiableAt (by simp)
  have hd2 := h2.mdifferentiableAt (by simp)
  have hd3 := h3.mdifferentiableAt (by simp)
  have hchain : mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (e' ∘ (f ∘ e.symm)) (eC2 z) =
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e' (f (e.symm (eC2 z)))).comp
        ((mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f (e.symm (eC2 z))).comp
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm (eC2 z))) := by
    rw [mfderiv_comp (eC2 z) hd3 (hd2.comp (eC2 z) hd1), mfderiv_comp (eC2 z) hd2 hd1]; rfl
  change ((mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (e' ∘ (f ∘ e.symm)) (eC2 z)) (J0 v) : E4) =
    J0 ((mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (e' ∘ (f ∘ e.symm)) (eC2 z)) v : E4)
  have h1' := congrArg (fun L ↦ (L (J0 v) : E4)) hchain
  have h2' := congrArg (fun L ↦ (L v : E4)) hchain
  rw [h1', h2']
  change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e' (f (e.symm (eC2 z)))
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f (e.symm (eC2 z))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm (eC2 z) (J0 v))) : E4) =
    J0 (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e' (f (e.symm (eC2 z)))
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) f (e.symm (eC2 z))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) e.symm (eC2 z) v)) : E4)
  rw [mfderiv_chart_symm_comm_J0 he ht (eC2 z) v, hfJ, mfderiv_chart_comm_J0 he' hz]

/-- If `H : ℝ × ℂ → ℂ` is `C^2` over `ℝ` at `(0, v₀)` and `v ↦ H (t, v)` is `ℂ`-differentiable
near `(0, v₀)`, then `v ↦ deriv (fun t : ℝ ↦ H (t, v)) 0` is `ℂ`-differentiable at `v₀`. -/
lemma differentiableAt_complex_deriv_param {H : ℝ × ℂ → ℂ} {v₀ : ℂ}
    (hH : ContDiffAt ℝ 2 H (0, v₀))
    (hhol : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, v₀), DifferentiableAt ℂ (fun v : ℂ ↦ H (q.1, v)) q.2) :
    DifferentiableAt ℂ (fun v : ℂ ↦ deriv (fun t : ℝ ↦ H (t, v)) 0) v₀ := by
  have hH_c1 : ContDiffAt ℝ 1 (fderiv ℝ H) (0, v₀) :=
    hH.fderiv_right (m := 1) (by norm_num)
  have hH_d2 : DifferentiableAt ℝ (fderiv ℝ H) (0, v₀) :=
    hH_c1.differentiableAt (by norm_num)
  have hH_diff_nhds : ∀ᶠ q in 𝓝 (0, v₀), DifferentiableAt ℝ H q :=
    hH.eventually (by norm_num) |>.mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hsymm := hH.isSymmSndFDerivAt (by norm_num)
  -- Express `A v = deriv (fun t ↦ H (t, v)) 0` as `fderiv ℝ H (0, v) (1, 0)` near `v₀`
  let A : ℂ → ℂ := fun v ↦ deriv (fun t : ℝ ↦ H (t, v)) 0
  have hA_eq : A =ᶠ[𝓝 v₀] (fun v : ℂ ↦ fderiv ℝ H (0, v) (1, 0)) := by
    have hcont : ContinuousAt (fun v : ℂ ↦ ((0 : ℝ), v)) v₀ := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hH_diff_nhds] with v hv
    have hcomp : HasDerivAt (fun t : ℝ ↦ H (t, v)) (fderiv ℝ H (0, v) (1, 0)) 0 := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ (t, v)) (ContinuousLinearMap.inl ℝ ℝ ℂ) 0 :=
        (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const v (0 : ℝ))
      have h2 := hv.hasFDerivAt.comp (0 : ℝ) h1
      exact h2.hasDerivAt
    exact hcomp.deriv
  -- Compute real fderiv of `A` at `v₀`
  let ev1 : ((ℝ × ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))
  have hA_fderiv : HasFDerivAt A
      ((ev1.comp (fderiv ℝ (fderiv ℝ H) (0, v₀))).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) v₀ := by
    have h1 : HasFDerivAt (fun v : ℂ ↦ ((0 : ℝ), v)) (ContinuousLinearMap.inr ℝ ℝ ℂ) v₀ :=
      (hasFDerivAt_const (0 : ℝ) v₀).prodMk (hasFDerivAt_id v₀)
    have h2 : HasFDerivAt (fun v : ℂ ↦ fderiv ℝ H (0, v))
        ((fderiv ℝ (fderiv ℝ H) (0, v₀)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) v₀ :=
      hH_d2.hasFDerivAt.comp v₀ h1
    have h3 : HasFDerivAt (fun v : ℂ ↦ ev1 (fderiv ℝ H (0, v)))
        (ev1.comp ((fderiv ℝ (fderiv ℝ H) (0, v₀)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) v₀ :=
      ev1.hasFDerivAt.comp v₀ h2
    rw [← ContinuousLinearMap.comp_assoc] at h3
    exact h3.congr_of_eventuallyEq hA_eq
  -- For `q` near `(0, v₀)`, `fderiv ℝ H q (0, I * w) = I * fderiv ℝ H q (0, w)`
  have hCR : ∀ w : ℂ,
      (fun q : ℝ × ℂ ↦ fderiv ℝ H q (0, Complex.I * w)) =ᶠ[𝓝 (0, v₀)]
      (fun q : ℝ × ℂ ↦ Complex.I * fderiv ℝ H q (0, w)) := by
    intro w
    filter_upwards [hH_diff_nhds, hhol] with q hqR hqC
    have hlin : ∀ u : ℂ, fderiv ℝ H q (0, u) = fderiv ℝ (fun v : ℂ ↦ H (q.1, v)) q.2 u := by
      intro u
      have h1 : HasFDerivAt (fun v : ℂ ↦ (q.1, v)) (ContinuousLinearMap.inr ℝ ℝ ℂ) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      have h2 := hqR.hasFDerivAt.comp q.2 h1
      exact congrArg (fun L ↦ L u) h2.fderiv.symm
    rw [hlin (Complex.I * w), hlin w]
    have hC := (hqC.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hC]
    change (fderiv ℂ (fun v : ℂ ↦ H (q.1, v)) q.2) (Complex.I • w) =
      Complex.I • (fderiv ℂ (fun v : ℂ ↦ H (q.1, v)) q.2) w
    rw [map_smul]
  -- Differentiate the CR identity along `(1, 0)` at `(0, v₀)`
  have hCR_snd : ∀ w : ℂ,
      fderiv ℝ (fderiv ℝ H) (0, v₀) (1, 0) (0, Complex.I * w) =
        Complex.I * fderiv ℝ (fderiv ℝ H) (0, v₀) (1, 0) (0, w) := by
    intro w
    let evIw : ((ℝ × ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), Complex.I * w)
    let evw : ((ℝ × ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), w)
    let mulI : ℂ →L[ℝ] ℂ := (LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ |>.toContinuousLinearMap
    have hL : HasFDerivAt (fun q : ℝ × ℂ ↦ fderiv ℝ H q (0, Complex.I * w))
        (evIw.comp (fderiv ℝ (fderiv ℝ H) (0, v₀))) (0, v₀) :=
      evIw.hasFDerivAt.comp (0, v₀) hH_d2.hasFDerivAt
    have hR : HasFDerivAt (fun q : ℝ × ℂ ↦ Complex.I * fderiv ℝ H q (0, w))
        ((mulI.comp evw).comp (fderiv ℝ (fderiv ℝ H) (0, v₀))) (0, v₀) := by
      have h1 := evw.hasFDerivAt.comp (0, v₀) hH_d2.hasFDerivAt
      have h2 := mulI.hasFDerivAt.comp (0, v₀) h1
      rw [← ContinuousLinearMap.comp_assoc] at h2
      exact h2
    have heq := (hL.congr_of_eventuallyEq (hCR w).symm).unique hR
    exact congrArg (fun L ↦ L ((1 : ℝ), (0 : ℂ))) heq
  -- Combine with symmetry of second derivative to get `ℂ`-linearity of `fderiv ℝ A v₀`
  let L : ℂ →L[ℝ] ℂ := (ev1.comp (fderiv ℝ (fderiv ℝ H) (0, v₀))).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hLI : ∀ w : ℂ, L (Complex.I * w) = Complex.I * L w := by
    intro w
    simp only [L, ev1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.apply_apply]
    have hs1 : fderiv ℝ (fderiv ℝ H) (0, v₀) (0, Complex.I * w) (1, 0) =
        fderiv ℝ (fderiv ℝ H) (0, v₀) (1, 0) (0, Complex.I * w) :=
      hsymm.eq ((0 : ℝ), Complex.I * w) ((1 : ℝ), (0 : ℂ))
    have hs2 : fderiv ℝ (fderiv ℝ H) (0, v₀) (0, w) (1, 0) =
        fderiv ℝ (fderiv ℝ H) (0, v₀) (1, 0) (0, w) :=
      hsymm.eq ((0 : ℝ), w) ((1 : ℝ), (0 : ℂ))
    rw [hs1, hs2, hCR_snd w]
  let Lc : ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := L
          map_add' := L.map_add
          map_smul' := fun c w ↦ by
            have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
            rw [hc, add_smul, map_add, mul_smul, Complex.coe_smul, Complex.coe_smul,
              map_smul, map_smul]
            simp only [smul_eq_mul, Complex.real_smul, RingHom.id_apply]
            rw [hLI w]
            ring }
      cont := L.continuous }
  have hAc : HasFDerivAt A Lc v₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hA_fderiv ⊢
    simpa [Lc, L] using hA_fderiv
  exact hAc.differentiableAt

lemma contMDiffAt_shear_param (w : C2) (x₀ : F1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞
      (fun q : ℝ × F1 ↦ shear ((q.1 : ℂ) * w.1) ((q.1 : ℂ) * w.2) q.2) (0, x₀) := by
  have helper : ∀ (e : OpenPartialHomeomorph F1 E4) (he : e ∈ atlas E4 F1) (ht : e.target = univ)
      (hx₀ : x₀ ∈ e.source) (U : Set (ℝ × C2)) (hU : IsOpen U) (h0U : ((0 : ℝ), eC2.symm (e x₀)) ∈ U)
      (g : ℝ × C2 → C2) (hg : ContDiffOn ℝ ∞ g U)
      (hmap : ∀ (t : ℝ) (x : F1), x ∈ e.source → (t, eC2.symm (e x)) ∈ U →
        shearFun ((t : ℂ) * w.1) ((t : ℂ) * w.2) x = e.symm (eC2 (g (t, eC2.symm (e x))))),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞
        (fun q : ℝ × F1 ↦ shear ((q.1 : ℂ) * w.1) ((q.1 : ℂ) * w.2) q.2) (0, x₀) := by
    intro e he ht hx₀ U hU h0U g hg hmap
    let ψ : ℝ × F1 → ℝ × C2 := fun q ↦ (q.1, eC2.symm (e q.2))
    have hψ_cont : ContinuousAt ψ (0, x₀) :=
      continuousAt_fst.prodMk (eC2.symm.continuous.continuousAt.comp
        ((e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hx₀)).comp continuousAt_snd))
    have hmem : (univ : Set ℝ) ×ˢ e.source ∩ ψ ⁻¹' U ∈ 𝓝 (0, x₀) :=
      Filter.inter_mem (prod_mem_nhds Filter.univ_mem (e.open_source.mem_nhds hx₀))
        (hψ_cont.preimage_mem_nhds (hU.mem_nhds h0U))
    have hEq : (fun q : ℝ × F1 ↦ shear ((q.1 : ℂ) * w.1) ((q.1 : ℂ) * w.2) q.2) =ᶠ[𝓝 (0, x₀)]
        (fun q : ℝ × F1 ↦ e.symm (eC2 (g (q.1, eC2.symm (e q.2))))) := by
      filter_upwards [hmem] with q hq
      exact hmap q.1 q.2 hq.1.2 hq.2
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hEq
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × F1 → ℝ) ((0 : ℝ), x₀) :=
      contMDiffAt_fst
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) 𝓘(ℝ, C2) ∞
        (fun q : ℝ × F1 ↦ eC2.symm (e q.2)) ((0 : ℝ), x₀) :=
      eC2.symm.contDiff.contMDiff.contMDiffAt.comp ((0 : ℝ), x₀)
        ((contMDiffAt_chart_of_atlas he hx₀).comp ((0 : ℝ), x₀) contMDiffAt_snd)
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) 𝓘(ℝ, C2) ∞
        (fun q : ℝ × F1 ↦ g (q.1, eC2.symm (e q.2))) ((0 : ℝ), x₀) :=
      (hg.contDiffAt (hU.mem_nhds h0U)).contMDiffAt.comp ((0 : ℝ), x₀) (h1.prodMk_space h2)
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞
        (fun q : ℝ × F1 ↦ eC2 (g (q.1, eC2.symm (e q.2)))) ((0 : ℝ), x₀) :=
      eC2.contDiff.contMDiff.contMDiffAt.comp ((0 : ℝ), x₀) h3
    exact (contMDiffAt_chart_symm_of_atlas he ht _).comp ((0 : ℝ), x₀) h4
  have hofR : ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  by_cases h00 : x₀ ∈ c00.source
  · refine helper c00 c00_mem_atlas rfl h00 univ isOpen_univ trivial
      (fun p ↦ (p.2.1 + (p.1 : ℂ) * w.1, p.2.2 + (p.1 : ℂ) * w.2)) ?_
      (fun t x hx _ ↦ shearFun_c00 _ _ x hx)
    refine ContDiff.contDiffOn ?_
    exact ((contDiff_fst.comp contDiff_snd).add ((hofR.comp contDiff_fst).mul contDiff_const)).prodMk
      ((contDiff_snd.comp contDiff_snd).add ((hofR.comp contDiff_fst).mul contDiff_const))
  · by_cases h11 : x₀ ∈ c11.source
    · let U : Set (ℝ × C2) := { p | 1 + ((p.1 : ℂ) * w.1) * p.2.1 ≠ 0 }
      refine helper c11 c11_mem_atlas rfl h11 U (isOpen_ne.preimage (by fun_prop)) (by simp [U])
        (fun p ↦ (p.2.1 / (1 + ((p.1 : ℂ) * w.1) * p.2.1),
          (p.2.2 + ((p.1 : ℂ) * w.2) * p.2.1) / (1 + ((p.1 : ℂ) * w.1) * p.2.1))) ?_
        (fun t x hx hU ↦ shearFun_c11 _ _ x hx hU)
      have hd : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ 1 + ((p.1 : ℂ) * w.1) * p.2.1) U :=
        (contDiff_const.add (((hofR.comp contDiff_fst).mul contDiff_const).mul
          (contDiff_fst.comp contDiff_snd))).contDiffOn
      have hnum1 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ p.2.1) U :=
        (contDiff_fst.comp contDiff_snd).contDiffOn
      have hnum2 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ p.2.2 + ((p.1 : ℂ) * w.2) * p.2.1) U :=
        ((contDiff_snd.comp contDiff_snd).add (((hofR.comp contDiff_fst).mul contDiff_const).mul
          (contDiff_fst.comp contDiff_snd))).contDiffOn
      have hdivC : ∀ {V : Set (ℝ × C2)} {f g : ℝ × C2 → ℂ},
          ContDiffOn ℝ ∞ f V → ContDiffOn ℝ ∞ g V → (∀ p ∈ V, g p ≠ 0) →
          ContDiffOn ℝ ∞ (fun p ↦ f p / g p) V := by
        intro V f g hf hg hne
        have hinv : ContDiffOn ℝ ∞ (fun p ↦ (g p)⁻¹) V :=
          ((contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp hg (fun p hp ↦ hne p hp)
        simpa only [div_eq_mul_inv] using hf.mul hinv
      exact (hdivC hnum1 hd fun p hp ↦ hp).prodMk (hdivC hnum2 hd fun p hp ↦ hp)
    · by_cases h20 : x₀ ∈ c20.source
      · let U : Set (ℝ × C2) := { p | 1 + ((p.1 : ℂ) * w.2) * p.2.1 ≠ 0 }
        refine helper c20 c20_mem_atlas rfl h20 U (isOpen_ne.preimage (by fun_prop)) (by simp [U])
          (fun p ↦ (p.2.1 / (1 + ((p.1 : ℂ) * w.2) * p.2.1), p.2.2 + (p.1 : ℂ) * w.1)) ?_
          (fun t x hx hU ↦ shearFun_c20 _ _ x hx hU)
        have hd : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ 1 + ((p.1 : ℂ) * w.2) * p.2.1) U :=
          (contDiff_const.add (((hofR.comp contDiff_fst).mul contDiff_const).mul
            (contDiff_fst.comp contDiff_snd))).contDiffOn
        have hnum1 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ p.2.1) U :=
          (contDiff_fst.comp contDiff_snd).contDiffOn
        have hinv : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ (1 + ((p.1 : ℂ) * w.2) * p.2.1)⁻¹) U :=
          ((contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp hd (fun p hp ↦ hp)
        have hc1 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ p.2.1 / (1 + ((p.1 : ℂ) * w.2) * p.2.1)) U := by
          simpa only [div_eq_mul_inv] using hnum1.mul hinv
        exact hc1.prodMk
          ((contDiff_snd.comp contDiff_snd).add ((hofR.comp contDiff_fst).mul contDiff_const)).contDiffOn
      · have h21 : x₀ ∈ c21.source := by
          rcases mem_charts_cover x₀ with h | h | h | h
          · exact absurd h h00
          · exact absurd h h11
          · exact absurd h h20
          · exact h
        let U : Set (ℝ × C2) :=
          { p | 1 + ((p.1 : ℂ) * w.2) * (p.2.1 * p.2.2) ≠ 0 ∧ 1 + ((p.1 : ℂ) * w.1) * p.2.2 ≠ 0 }
        refine helper c21 c21_mem_atlas rfl h21 U
          ((isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))) (by simp [U])
          (fun p ↦ (p.2.1 * (1 + ((p.1 : ℂ) * w.1) * p.2.2) /
              (1 + ((p.1 : ℂ) * w.2) * (p.2.1 * p.2.2)),
            p.2.2 / (1 + ((p.1 : ℂ) * w.1) * p.2.2))) ?_
          (fun t x hx hU ↦ shearFun_c21 _ _ x hx hU.1 hU.2)
        have hd1 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ 1 + ((p.1 : ℂ) * w.2) * (p.2.1 * p.2.2)) U :=
          (contDiff_const.add (((hofR.comp contDiff_fst).mul contDiff_const).mul
            ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)))).contDiffOn
        have hd2 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ 1 + ((p.1 : ℂ) * w.1) * p.2.2) U :=
          (contDiff_const.add (((hofR.comp contDiff_fst).mul contDiff_const).mul
            (contDiff_snd.comp contDiff_snd))).contDiffOn
        have hnum1 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ p.2.1) U :=
          (contDiff_fst.comp contDiff_snd).contDiffOn
        have hnum2 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ p.2.2) U :=
          (contDiff_snd.comp contDiff_snd).contDiffOn
        have hinv1 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ (1 + ((p.1 : ℂ) * w.2) * (p.2.1 * p.2.2))⁻¹) U :=
          ((contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp hd1 (fun p hp ↦ hp.1)
        have hinv2 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ (1 + ((p.1 : ℂ) * w.1) * p.2.2)⁻¹) U :=
          ((contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp hd2 (fun p hp ↦ hp.2)
        have hc1 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦
            p.2.1 * (1 + ((p.1 : ℂ) * w.1) * p.2.2) / (1 + ((p.1 : ℂ) * w.2) * (p.2.1 * p.2.2))) U := by
          simpa only [div_eq_mul_inv] using (hnum1.mul hd2).mul hinv1
        have hc2 : ContDiffOn ℝ ∞ (fun p : ℝ × C2 ↦ p.2.2 / (1 + ((p.1 : ℂ) * w.1) * p.2.2)) U := by
          simpa only [div_eq_mul_inv] using hnum2.mul hinv2
        exact hc1.prodMk hc2

/-- No `J_F1`-preserving diffeomorphism maps a point in `c00.source` to a point in `ExcDiv ∩ c20.source`. -/
lemma bihol_not_c00_to_ExcDiv_c20 (f : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1)
    (hfJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 f)
    {p : F1} (hp00 : p ∈ c00.source) (hqE : f p ∈ ExcDiv) (hq20 : f p ∈ c20.source) : False := by
  have hfsJ := preservesJ_symm f hfJ
  -- For any `w : C2`, the normal velocity at `f p` along `c20` of `f ∘ shear(t*w) ∘ f⁻¹` vanishes
  have hzero : ∀ w : C2,
      deriv (fun t : ℝ ↦ (eC2.symm (c20 (f (shear ((t : ℂ) * w.1) ((t : ℂ) * w.2) p)))).1) 0 = 0 := by
    intro w
    let Ψ : ℝ → F1 → F1 := fun t x ↦ f (shear ((t : ℂ) * w.1) ((t : ℂ) * w.2) (f.symm x))
    have hΨ0 : ∀ x : F1, Ψ 0 x = x := by
      intro x
      change f (shearFun ((0 : ℝ) * w.1) ((0 : ℝ) * w.2) (f.symm x)) = x
      simp only [Complex.ofReal_zero, zero_mul, shearFun_zero, f.apply_symm_apply]
    have hΨ_cont : ∀ x₀ : F1,
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) (𝓡 (2 * 2)) ∞ (Function.uncurry Ψ) (0, x₀) := by
      intro x₀
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) ∞
          (fun q : ℝ × F1 ↦ (q.1, f.symm q.2)) (0, x₀) :=
        contMDiffAt_fst.prodMk (f.symm.contMDiff.contMDiffAt.comp (0, x₀) contMDiffAt_snd)
      have h2 := (contMDiffAt_shear_param w (f.symm x₀)).comp (0, x₀) h1
      exact (f.contMDiff.contMDiffAt).comp (0, x₀) h2
    have hΨ_J : ∀ (t : ℝ) (x : F1) (v : TangentSpace (𝓡 (2 * 2)) x),
        mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (Ψ t) x (J_F1.J x v) =
          J_F1.J (Ψ t x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (Ψ t) x v) := by
      intro t x v
      let T : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1 :=
        (f.symm.trans (shear ((t : ℂ) * w.1) ((t : ℂ) * w.2))).trans f
      have hTJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 T :=
        preservesJ_trans _ _ (preservesJ_trans _ _ hfsJ (shear_preservesJ _ _)) hfJ
      exact hTJ x v
    have hΨ_smooth : ∀ t : ℝ, ContMDiff (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ (Ψ t) := by
      intro t
      exact f.contMDiff.comp ((shear _ _).contMDiff.comp f.symm.contMDiff)
    let H : ℝ × ℂ → ℂ := fun q ↦ (eC2.symm (c20 (Ψ q.1 (c20.symm (eC2 (0, q.2)))))).1
    let H' : ℝ × ℂ → ℂ := fun q ↦ (eC2.symm (c21 (Ψ q.1 (c21.symm (eC2 (0, q.2)))))).1
    let A : ℂ → ℂ := fun v ↦ deriv (fun t : ℝ ↦ H (t, v)) 0
    let A' : ℂ → ℂ := fun v ↦ deriv (fun t : ℝ ↦ H' (t, v)) 0
    -- Helper: smoothness and holomorphicity of `H` and `H'`
    have hA_diff : Differentiable ℂ A := by
      intro v₀
      have hH_c2 : ContDiffAt ℝ 2 H (0, v₀) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) ∞
            (fun q : ℝ × ℂ ↦ (q.1, c20.symm (eC2 (0, q.2)))) (0, v₀) := by
          refine contDiff_fst.contMDiff.contMDiffAt.prodMk ?_
          have hpair : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ eC2 ((0 : ℂ), q.2)) :=
            eC2.contDiff.comp (contDiff_const.prodMk contDiff_snd)
          exact (contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl _).comp (0, v₀)
            hpair.contMDiff.contMDiffAt
        have h2 := (hΨ_cont (c20.symm (eC2 (0, v₀)))).comp (0, v₀) h1
        have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 (2 * 2)) ∞
            (fun q : ℝ × ℂ ↦ c20 (Ψ q.1 (c20.symm (eC2 (0, q.2))))) (0, v₀) :=
          (contMDiffAt_chart_of_atlas c20_mem_atlas
            (by rw [hΨ0]; exact c20.map_target trivial)).comp (0, v₀) h2
        have h4 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ H (0, v₀) :=
          (contDiff_fst.comp eC2.symm.contDiff).contMDiff.contMDiffAt.comp (0, v₀) h3
        have h5 : ContDiffAt ℝ ∞ H (0, v₀) := contMDiffAt_iff_contDiffAt.mp h4
        exact h5.of_le (WithTop.coe_le_coe.mpr le_top)
      have hH_hol : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, v₀), DifferentiableAt ℂ (fun v : ℂ ↦ H (q.1, v)) q.2 := by
        have hcont : ContinuousAt (fun q : ℝ × ℂ ↦ Ψ q.1 (c20.symm (eC2 (0, q.2)))) (0, v₀) := by
          have h1 : ContinuousAt (fun q : ℝ × ℂ ↦ (q.1, c20.symm (eC2 (0, q.2)))) (0, v₀) :=
            continuousAt_fst.prodMk ((c20.continuousOn_invFun.continuousAt Filter.univ_mem).comp
              ((eC2.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.comp continuousAt_snd))
          have hcΨ : ContinuousAt (Function.uncurry Ψ) (0, c20.symm (eC2 (0, v₀))) :=
            (hΨ_cont (c20.symm (eC2 (0, v₀)))).continuousAt
          exact ContinuousAt.comp (g := Function.uncurry Ψ)
            (f := fun q : ℝ × ℂ ↦ (q.1, c20.symm (eC2 (0, q.2)))) hcΨ h1
        have hmem : Ψ 0 (c20.symm (eC2 (0, v₀))) ∈ c20.source := by
          rw [hΨ0]; exact c20.map_target trivial
        filter_upwards [hcont.preimage_mem_nhds (c20.open_source.mem_nhds hmem)] with q hq
        have hd2 := chart_rep_differentiableAt_complex (hΨ_smooth q.1) (hΨ_J q.1)
          c20_mem_atlas c20_mem_atlas rfl (z := (0, q.2)) hq
        have h1 : DifferentiableAt ℂ (fun v : ℂ ↦ ((0 : ℂ), v)) q.2 :=
          (differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id
        exact differentiableAt_fst.comp q.2 (hd2.comp q.2 h1)
      exact differentiableAt_complex_deriv_param hH_c2 hH_hol
    have hA'_cont : ContinuousAt A' 0 := by
      have hH'_c2 : ContDiffAt ℝ 2 H' (0, (0 : ℂ)) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2))) ∞
            (fun q : ℝ × ℂ ↦ (q.1, c21.symm (eC2 (0, q.2)))) (0, (0 : ℂ)) := by
          refine contDiff_fst.contMDiff.contMDiffAt.prodMk ?_
          have hpair : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ eC2 ((0 : ℂ), q.2)) :=
            eC2.contDiff.comp (contDiff_const.prodMk contDiff_snd)
          exact (contMDiffAt_chart_symm_of_atlas c21_mem_atlas rfl _).comp (0, (0 : ℂ))
            hpair.contMDiff.contMDiffAt
        have h2 := (hΨ_cont (c21.symm (eC2 (0, 0)))).comp (0, (0 : ℂ)) h1
        have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 (2 * 2)) ∞
            (fun q : ℝ × ℂ ↦ c21 (Ψ q.1 (c21.symm (eC2 (0, q.2))))) (0, (0 : ℂ)) :=
          (contMDiffAt_chart_of_atlas c21_mem_atlas
            (by rw [hΨ0]; exact c21.map_target trivial)).comp (0, (0 : ℂ)) h2
        have h4 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ H' (0, (0 : ℂ)) :=
          (contDiff_fst.comp eC2.symm.contDiff).contMDiff.contMDiffAt.comp (0, (0 : ℂ)) h3
        exact (contMDiffAt_iff_contDiffAt.mp h4).of_le (WithTop.coe_le_coe.mpr le_top)
      have hH'_hol : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, (0 : ℂ)), DifferentiableAt ℂ (fun v : ℂ ↦ H' (q.1, v)) q.2 := by
        have hcont : ContinuousAt (fun q : ℝ × ℂ ↦ Ψ q.1 (c21.symm (eC2 (0, q.2)))) (0, (0 : ℂ)) := by
          have h1 : ContinuousAt (fun q : ℝ × ℂ ↦ (q.1, c21.symm (eC2 (0, q.2)))) (0, (0 : ℂ)) :=
            continuousAt_fst.prodMk ((c21.continuousOn_invFun.continuousAt Filter.univ_mem).comp
              ((eC2.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.comp continuousAt_snd))
          have hcΨ : ContinuousAt (Function.uncurry Ψ) (0, c21.symm (eC2 (0, 0))) :=
            (hΨ_cont (c21.symm (eC2 (0, 0)))).continuousAt
          exact ContinuousAt.comp (g := Function.uncurry Ψ)
            (f := fun q : ℝ × ℂ ↦ (q.1, c21.symm (eC2 (0, q.2)))) hcΨ h1
        have hmem : Ψ 0 (c21.symm (eC2 (0, 0))) ∈ c21.source := by
          rw [hΨ0]; exact c21.map_target trivial
        filter_upwards [hcont.preimage_mem_nhds (c21.open_source.mem_nhds hmem)] with q hq
        have hd2 := chart_rep_differentiableAt_complex (hΨ_smooth q.1) (hΨ_J q.1)
          c21_mem_atlas c21_mem_atlas rfl (z := (0, q.2)) hq
        have h1 : DifferentiableAt ℂ (fun v : ℂ ↦ ((0 : ℂ), v)) q.2 :=
          (differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id
        exact differentiableAt_fst.comp q.2 (hd2.comp q.2 h1)
      exact (differentiableAt_complex_deriv_param hH'_c2 hH'_hol).continuousAt
    -- Key relation: for `v ≠ 0`, `A' (1 / v) = v * A v`
    have hrel : ∀ v : ℂ, v ≠ 0 → A' (1 / v) = v * A v := by
      intro v hv
      let x₀ : F1 := c20.symm (eC2 (0, v))
      have hx₀_eq : c21.symm (eC2 (0, 1 / v)) = x₀ := (c20_symm_eq_c21_symm_on_ExcDiv hv).symm
      have hx₀_20 : x₀ ∈ c20.source := c20.map_target trivial
      have hx₀_21 : x₀ ∈ c21.source := by rw [← hx₀_eq]; exact c21.map_target trivial
      have hcont_t : ContinuousAt (fun t : ℝ ↦ Ψ t x₀) 0 := by
        have hcΨ : ContinuousAt (Function.uncurry Ψ) (0, x₀) := (hΨ_cont x₀).continuousAt
        exact ContinuousAt.comp (g := Function.uncurry Ψ) (f := fun t : ℝ ↦ (t, x₀))
          hcΨ (continuousAt_id.prodMk continuousAt_const)
      have hmem20 : Ψ 0 x₀ ∈ c20.source := by rw [hΨ0]; exact hx₀_20
      have hmem21 : Ψ 0 x₀ ∈ c21.source := by rw [hΨ0]; exact hx₀_21
      let K : ℝ → ℂ := fun t ↦ (eC2.symm (c20 (Ψ t x₀))).2
      have hEq_t : (fun t : ℝ ↦ H' (t, 1 / v)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ H (t, v) * K t) := by
        filter_upwards [hcont_t.preimage_mem_nhds (c20.open_source.mem_nhds hmem20),
            hcont_t.preimage_mem_nhds (c21.open_source.mem_nhds hmem21)] with t ht20 ht21
        have hpt : Ψ t x₀ = c20.symm (c20 (Ψ t x₀)) := (c20.left_inv ht20).symm
        change (eC2.symm (c21 (Ψ t (c21.symm (eC2 (0, 1 / v)))))).1 = _
        rw [hx₀_eq]
        have h21_eq : (eC2.symm (c21 (Ψ t x₀))).1 =
            (eC2.symm (c20 (Ψ t x₀))).1 * (eC2.symm (c20 (Ψ t x₀))).2 := by
          conv_lhs => rw [hpt]
          change (eC2.symm (eC2 (proj3 ![(eC2.symm (c20 (Ψ t x₀))).1,
              (eC2.symm (c20 (Ψ t x₀))).1 * (eC2.symm (c20 (Ψ t x₀))).2, 1] 1 2 /
              proj3 ![(eC2.symm (c20 (Ψ t x₀))).1,
              (eC2.symm (c20 (Ψ t x₀))).1 * (eC2.symm (c20 (Ψ t x₀))).2, 1] 2 2,
            _))).1 = _
          rw [ContinuousLinearEquiv.symm_apply_apply, proj3_div_diag (by simp)]
          simp
        exact h21_eq
      have hH_diff_t : DifferentiableAt ℝ (fun t : ℝ ↦ H (t, v)) 0 := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ (fun t : ℝ ↦ Ψ t x₀) 0 := by
          change ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ (Function.uncurry Ψ ∘ fun t : ℝ ↦ (t, x₀)) 0
          exact (hΨ_cont x₀).comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ (fun t : ℝ ↦ c20 (Ψ t x₀)) 0 :=
          (contMDiffAt_chart_of_atlas c20_mem_atlas hmem20).comp 0 h1
        have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ ↦ H (t, v)) 0 :=
          (contDiff_fst.comp eC2.symm.contDiff).contMDiff.contMDiffAt.comp 0 h2
        exact (contMDiffAt_iff_contDiffAt.mp h3).differentiableAt (by simp)
      have hK_diff_t : DifferentiableAt ℝ K 0 := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ (fun t : ℝ ↦ Ψ t x₀) 0 := by
          change ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ (Function.uncurry Ψ ∘ fun t : ℝ ↦ (t, x₀)) 0
          exact (hΨ_cont x₀).comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ (fun t : ℝ ↦ c20 (Ψ t x₀)) 0 :=
          (contMDiffAt_chart_of_atlas c20_mem_atlas hmem20).comp 0 h1
        have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ K 0 :=
          (contDiff_snd.comp eC2.symm.contDiff).contMDiff.contMDiffAt.comp 0 h2
        exact (contMDiffAt_iff_contDiffAt.mp h3).differentiableAt (by simp)
      have hH0 : H (0, v) = 0 := by simp [H, hΨ0]
      have hK0 : K 0 = v := by simp [K, x₀, hΨ0]
      have hmul_d : HasDerivAt (fun t : ℝ ↦ H (t, v) * K t) (A v * K 0 + H (0, v) * deriv K 0) 0 :=
        hH_diff_t.hasDerivAt.mul hK_diff_t.hasDerivAt
      rw [hH0, hK0, zero_mul, add_zero, mul_comm] at hmul_d
      exact (hmul_d.congr_of_eventuallyEq hEq_t).deriv
    -- By Liouville's theorem, `v ↦ v * A v` is constant `0`, so `A ≡ 0`
    let h : ℂ → ℂ := fun v ↦ v * A v
    have hh_diff : Differentiable ℂ h := differentiable_id.mul hA_diff
    have hh_bdd : ∃ C : ℝ, ∀ v : ℂ, ‖h v‖ ≤ C := by
      have hball : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → ‖A' z‖ ≤ ‖A' 0‖ + 1 := by
        rw [Metric.continuousAt_iff] at hA'_cont
        obtain ⟨δ, hδ, hδ'⟩ := hA'_cont 1 zero_lt_one
        refine ⟨δ, hδ, fun z hz ↦ ?_⟩
        have h1 : dist (A' z) (A' 0) < 1 := hδ' (by simpa [dist_zero_right] using hz)
        rw [dist_eq_norm] at h1
        have := norm_sub_norm_le (A' z) (A' 0)
        linarith
      obtain ⟨δ, hδ, hδ'⟩ := hball
      have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (2 / δ)) := isCompact_closedBall _ _
      obtain ⟨C₁, hC₁⟩ := hcomp.exists_bound_of_continuousOn hh_diff.continuous.continuousOn
      refine ⟨max C₁ (‖A' 0‖ + 1), fun v ↦ ?_⟩
      by_cases hv : ‖v‖ ≤ 2 / δ
      · exact le_trans (hC₁ v (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)) (le_max_left _ _)
      · push Not at hv
        have hv0 : v ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hv; linarith [div_pos two_pos hδ]
        have hinv : ‖1 / v‖ < δ := by
          rw [one_div, norm_inv]
          have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          rw [inv_lt_comm₀ hpos hδ]
          have : 1 / δ < 2 / δ := by
            apply div_lt_div_of_pos_right (by norm_num) hδ
          linarith [one_div δ]
        have heq : h v = A' (1 / v) := (hrel v hv0).symm
        rw [heq]
        exact le_trans (hδ' (1 / v) hinv) (le_max_right _ _)
    obtain ⟨C, hC⟩ := hh_bdd
    have hA_zero : ∀ v : ℂ, A v = 0 := by
      have hconst : ∀ v : ℂ, h v = h 0 := fun v ↦
        hh_diff.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩) v 0
      have hnz : ∀ v : ℂ, v ≠ 0 → A v = 0 := by
        intro v hv
        have := hconst v
        simp only [h, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left hv
      intro v
      by_cases hv : v = 0
      · subst hv
        have hlim : Tendsto A (𝓝[≠] (0 : ℂ)) (𝓝 (A 0)) :=
          hA_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Tendsto A (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
          tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ (hnz z hz).symm)
        exact tendsto_nhds_unique hlim hlim0
      · exact hnz v hv
    -- Evaluate at `v₀ = (eC2.symm (c20 (f p))).2`
    have hu0 : (eC2.symm (c20 (f p))).1 = 0 := c20_fst_eq_zero_of_mem_ExcDiv hq20 hqE
    set v₀ : ℂ := (eC2.symm (c20 (f p))).2
    have hfp : c20.symm (eC2 (0, v₀)) = f p := by
      have hpair : ((0 : ℂ), v₀) = eC2.symm (c20 (f p)) := Prod.ext hu0.symm rfl
      rw [hpair, ContinuousLinearEquiv.apply_symm_apply, c20.left_inv hq20]
    have hAv0 := hA_zero v₀
    simpa [A, H, Ψ, hfp] using hAv0
  -- Now choose `w` so that the derivative is `1`, contradiction!
  let G : E4 → E4 := fun x ↦ c20 (f (c00.symm x))
  let Ginv : E4 → E4 := fun y ↦ c00 (f.symm (c20.symm y))
  have hG_diff : DifferentiableAt ℝ G (c00 p) := by
    have h1 := contMDiffAt_chart_symm_of_atlas c00_mem_atlas rfl (c00 p)
    have h2 := f.contMDiff (c00.symm (c00 p))
    have h3 : f (c00.symm (c00 p)) ∈ c20.source := by rwa [c00.left_inv hp00]
    have h4 := contMDiffAt_chart_of_atlas c20_mem_atlas h3
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((h4.comp (c00 p) (h2.comp (c00 p) h1)).mdifferentiableAt (by simp))
  have hGinv_diff : DifferentiableAt ℝ Ginv (c20 (f p)) := by
    have h1 := contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl (c20 (f p))
    have h2 := f.symm.contMDiff (c20.symm (c20 (f p)))
    have h3 : f.symm (c20.symm (c20 (f p))) ∈ c00.source := by
      rw [c20.left_inv hq20, f.symm_apply_apply]; exact hp00
    have h4 := contMDiffAt_chart_of_atlas c00_mem_atlas h3
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((h4.comp (c20 (f p)) (h2.comp (c20 (f p)) h1)).mdifferentiableAt (by simp))
  have hGGinv : (G ∘ Ginv) =ᶠ[𝓝 (c20 (f p))] id := by
    have hcont1 : ContinuousAt (fun y : E4 ↦ f.symm (c20.symm y)) (c20 (f p)) :=
      f.symm.continuous.continuousAt.comp (c20.continuousOn_invFun.continuousAt Filter.univ_mem)
    have hmem1 : f.symm (c20.symm (c20 (f p))) ∈ c00.source := by
      rw [c20.left_inv hq20, f.symm_apply_apply]; exact hp00
    filter_upwards [hcont1.preimage_mem_nhds (c00.open_source.mem_nhds hmem1)] with y hy
    simp only [Function.comp_apply, G, Ginv, id_eq]
    rw [c00.left_inv hy, f.apply_symm_apply, c20_apply_symm]
  have hcomp_id : (fderiv ℝ G (c00 p)).comp (fderiv ℝ Ginv (c20 (f p))) = ContinuousLinearMap.id ℝ E4 := by
    have hGinv_pt : Ginv (c20 (f p)) = c00 p := by
      simp [Ginv, c20.left_inv hq20]
    have hG_diff' : HasFDerivAt G (fderiv ℝ G (c00 p)) (Ginv (c20 (f p))) := by
      rw [hGinv_pt]; exact hG_diff.hasFDerivAt
    have h1 : HasFDerivAt (G ∘ Ginv)
        ((fderiv ℝ G (c00 p)).comp (fderiv ℝ Ginv (c20 (f p)))) (c20 (f p)) :=
      hG_diff'.comp (c20 (f p)) hGinv_diff.hasFDerivAt
    exact (h1.congr_of_eventuallyEq hGGinv.symm).unique (hasFDerivAt_id (c20 (f p)))
  let w : C2 := eC2.symm (fderiv ℝ Ginv (c20 (f p)) (eC2 (1, 0)))
  have hGw : fderiv ℝ G (c00 p) (eC2 w) = eC2 (1, 0) := by
    simp only [w, ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fun L ↦ L (eC2 (1, 0))) hcomp_id
  -- Compute the derivative at `t = 0` for this `w`
  have hcurve : ∀ t : ℝ, c20 (f (shear ((t : ℂ) * w.1) ((t : ℂ) * w.2) p)) =
      G (c00 p + t • eC2 w) := by
    intro t
    change c20 (f (shearFun ((t : ℂ) * w.1) ((t : ℂ) * w.2) p)) = c20 (f (c00.symm (c00 p + t • eC2 w)))
    rw [shearFun_c00 _ _ p hp00]
    have hsum : eC2 ((eC2.symm (c00 p)).1 + (t : ℂ) * w.1, (eC2.symm (c00 p)).2 + (t : ℂ) * w.2) =
        c00 p + t • eC2 w := by
      rw [← eC2.apply_symm_apply (c00 p), ← map_smul, ← map_add]
      congr 1
    rw [hsum]
  have hderiv1 : HasDerivAt
      (fun t : ℝ ↦ (eC2.symm (c20 (f (shear ((t : ℂ) * w.1) ((t : ℂ) * w.2) p)))).1) 1 0 := by
    have hlin0 : HasDerivAt (fun t : ℝ ↦ c00 p + t • eC2 w) (0 + (1 : ℝ) • eC2 w) 0 :=
      (hasDerivAt_const (0 : ℝ) (c00 p)).add ((hasDerivAt_id (0 : ℝ)).smul_const (eC2 w))
    rw [zero_add, one_smul] at hlin0
    have hG_diff0 : HasFDerivAt G (fderiv ℝ G (c00 p)) ((fun t : ℝ ↦ c00 p + t • eC2 w) 0) := by
      simpa using hG_diff.hasFDerivAt
    have hG_d : HasDerivAt (fun t : ℝ ↦ G (c00 p + t • eC2 w)) (fderiv ℝ G (c00 p) (eC2 w)) 0 := by
      simpa [Function.comp_def] using hG_diff0.comp_hasDerivAt (0 : ℝ) hlin0
    rw [hGw] at hG_d
    let proj1 : E4 →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp eC2.symm.toContinuousLinearMap
    have hproj : HasDerivAt (fun t : ℝ ↦ proj1 (G (c00 p + t • eC2 w))) (proj1 (eC2 (1, 0))) 0 :=
      proj1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG_d
    have hfun : (fun t : ℝ ↦ (eC2.symm (c20 (f (shear ((t : ℂ) * w.1) ((t : ℂ) * w.2) p)))).1) =
        (fun t : ℝ ↦ proj1 (G (c00 p + t • eC2 w))) := by
      funext t; simp [proj1, hcurve t]
    rw [hfun]
    simpa [proj1] using hproj
  have h01 : (1 : ℂ) = 0 := hderiv1.deriv.symm.trans (hzero w)
  exact one_ne_zero h01

/-- Every `J_F1`-preserving diffeomorphism of `F1` preserves `ExcDiv`. -/
lemma bihol_preserves_ExcDiv (f : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1)
    (hfJ : OMA.S_mo_504715.PreservesAlmostComplex J_F1 f)
    {q : F1} (hq : q ∈ ExcDiv) : f q ∈ ExcDiv := by
  by_contra hnot
  -- Apply `bihol_not_c00_to_ExcDiv_c20` to `f.symm` (conjugated by `swap01` if needed)
  let g := f.symm
  have hgJ := preservesJ_symm f hfJ
  have hgp : g (f q) = q := f.symm_apply_apply q
  have hfp_not : f q ∈ c00.source ∨ f q ∈ c11.source := by
    by_contra h; push Not at h; exact hnot h
  have hq_20_21 : q ∈ c20.source ∨ q ∈ c21.source := by
    rcases mem_charts_cover q with h | h | h | h
    · exact absurd h hq.1
    · exact absurd h hq.2
    · exact Or.inl h
    · exact Or.inr h
  have hswap_invol : ∀ x : F1, swap01 (swap01 x) = x := swap01Fun_invol
  have hswap_Exc : ∀ x ∈ ExcDiv, swap01 x ∈ ExcDiv := by
    intro x hx
    constructor
    · intro h00
      have : swap01 (swap01 x) ∈ c11.source := by
        change swap01Fun (swap01 x) ∈ c11.source
        rw [swap01Fun_c00 _ h00]; exact c11.map_target trivial
      rw [hswap_invol] at this
      exact hx.2 this
    · intro h11
      have : swap01 (swap01 x) ∈ c00.source := by
        change swap01Fun (swap01 x) ∈ c00.source
        rw [swap01Fun_c11 _ h11]; exact c00.map_target trivial
      rw [hswap_invol] at this
      exact hx.1 this
  rcases hfp_not with hp00 | hp11
  · rcases hq_20_21 with hq20 | hq21
    · exact bihol_not_c00_to_ExcDiv_c20 g hgJ hp00 (by rw [hgp]; exact hq) (by rw [hgp]; exact hq20)
    · exact bihol_not_c00_to_ExcDiv_c20 (g.trans swap01) (preservesJ_trans g swap01 hgJ swap01_preservesJ)
        hp00 (by change swap01 (g (f q)) ∈ ExcDiv; rw [hgp]; exact hswap_Exc q hq)
        (by
          change swap01Fun (g (f q)) ∈ c20.source
          rw [hgp, swap01Fun_c21 _ hq21]; exact c20.map_target trivial)
  · have hp00' : swap01 (f q) ∈ c00.source := by
      change swap01Fun (f q) ∈ c00.source
      rw [swap01Fun_c11 _ hp11]; exact c00.map_target trivial
    have hg_swap : (swap01.trans g) (swap01 (f q)) = q := by
      change g (swap01 (swap01 (f q))) = q
      rw [hswap_invol, hgp]
    rcases hq_20_21 with hq20 | hq21
    · exact bihol_not_c00_to_ExcDiv_c20 (swap01.trans g) (preservesJ_trans swap01 g swap01_preservesJ hgJ)
        hp00' (by rw [hg_swap]; exact hq) (by rw [hg_swap]; exact hq20)
    · exact bihol_not_c00_to_ExcDiv_c20 ((swap01.trans g).trans swap01)
        (preservesJ_trans _ swap01 (preservesJ_trans swap01 g swap01_preservesJ hgJ) swap01_preservesJ)
        hp00' (by change swap01 ((swap01.trans g) (swap01 (f q))) ∈ ExcDiv; rw [hg_swap]; exact hswap_Exc q hq)
        (by
          change swap01Fun ((swap01.trans g) (swap01 (f q))) ∈ c20.source
          rw [hg_swap, swap01Fun_c21 _ hq21]; exact c20.map_target trivial)

/-! ### Section 5: Cauchy-MVT estimate + Riemannian metric bounds → `¬ IsHermitianSymmetric` -/

lemma complex_taylor2_bound {f : ℂ → ℂ} {R M ε : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hε0 : 0 < ε) (hεR : ε < R / 4)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hbd : ∀ z ∈ Metric.ball 0 R, ‖f z‖ ≤ M)
    (hf0 : f 0 = (ε : ℂ)) (hf'0 : deriv f 0 = 1) :
    ‖f (ε : ℂ) - (2 * ε : ℂ)‖ ≤ (8 * M / R ^ 2) * ε ^ 2 := by
  have hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 4),
      Metric.closedBall z (R / 2) ⊆ Metric.ball (0 : ℂ) R := by
    intro z hz w hw
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_zero] at hz hw ⊢
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R / 2 + R / 4 := add_le_add hw hz
      _ < R := by linarith
  have hd2_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 4),
      ‖deriv (deriv f) z‖ ≤ 8 * M / R ^ 2 := by
    intro z hz
    have hball : Metric.closedBall z (R / 2) ⊆ Metric.ball (0 : ℂ) R := hsub z hz
    have hdiff : DiffContOnCl ℂ f (Metric.ball z (R / 2)) :=
      ⟨hf.mono (Metric.ball_subset_closedBall.trans hball),
        hf.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hball)⟩
    have hsphere : ∀ w ∈ Metric.sphere z (R / 2), ‖f w‖ ≤ M := fun w hw ↦
      hbd w (hball (Metric.sphere_subset_closedBall hw))
    have hcit := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by linarith : 0 < R / 2)
      hdiff hsphere
    have hit2 : iteratedDeriv 2 f z = deriv (deriv f) z := by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hit2] at hcit
    have hcalc : (Nat.factorial 2 : ℝ) * M / (R / 2) ^ 2 = 8 * M / R ^ 2 := by
      norm_num [Nat.factorial]; ring
    linarith
  have hf'_diff : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) R) :=
    hf.deriv Metric.isOpen_ball
  have hf'_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) ε, ‖deriv f z - 1‖ ≤ (8 * M / R ^ 2) * ε := by
    intro z hz
    have hsub1 : Metric.closedBall (0 : ℂ) (R / 4) ⊆ Metric.ball (0 : ℂ) R := fun w hw ↦ by
      simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hw ⊢; linarith
    have hz4 : z ∈ Metric.closedBall (0 : ℂ) (R / 4) := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢; linarith
    have h04 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (R / 4) := by
      simp [Metric.mem_closedBall]; linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall (0 : ℂ) (R / 4))
      (f := deriv f) (C := 8 * M / R ^ 2)
      (fun w hw ↦ (hf'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub1 hw))))
      hd2_bd (convex_closedBall 0 (R / 4)) h04 hz4
    rw [hf'0, sub_zero] at hmvt
    have hzle : ‖z‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hC0 : 0 ≤ 8 * M / R ^ 2 := div_nonneg (by linarith) (sq_nonneg R)
    calc ‖deriv f z - 1‖ ≤ (8 * M / R ^ 2) * ‖z‖ := hmvt
      _ ≤ (8 * M / R ^ 2) * ε := mul_le_mul_of_nonneg_left hzle hC0
  -- Apply MVT to `g z = f z - (ε + z)` on `closedBall 0 ε`
  let g : ℂ → ℂ := fun z ↦ f z - ((ε : ℂ) + z)
  have hg_sub : Metric.closedBall (0 : ℂ) ε ⊆ Metric.ball (0 : ℂ) R := fun w hw ↦ by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hw ⊢; linarith
  have hg_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) ε, DifferentiableAt ℂ g z := fun z hz ↦
    (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hg_sub hz))).sub
      ((differentiableAt_const _).add differentiableAt_id)
  have hg_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) ε, ‖deriv g z‖ ≤ (8 * M / R ^ 2) * ε := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hg_sub hz))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ (ε : ℂ) + w) 1 z := by
      have := (hasDerivAt_const z (ε : ℂ)).add (hasDerivAt_id z)
      rw [zero_add] at this
      exact this
    have h3 : deriv g z = deriv f z - 1 := (h1.sub h2).deriv
    rw [h3]
    exact hf'_bd z hz
  have h0ε : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ε := by simp [Metric.mem_closedBall, hε0.le]
  have hεε : (ε : ℂ) ∈ Metric.closedBall (0 : ℂ) ε := by
    simp [Metric.mem_closedBall, dist_zero_right, abs_of_pos hε0]
  have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall (0 : ℂ) ε)
    (f := g) (C := (8 * M / R ^ 2) * ε) hg_diff hg_deriv (convex_closedBall 0 ε) h0ε hεε
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgε : g (ε : ℂ) = f (ε : ℂ) - (2 * ε : ℂ) := by simp [g]; ring
  rw [hg0, hgε, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0] at hmvt2
  linarith [show ((8 * M / R ^ 2) * ε) * ε = (8 * M / R ^ 2) * ε ^ 2 by ring]

lemma continuous_mk_tangentBundle_E4 :
    Continuous (fun p : E4 × E4 ↦ (Bundle.TotalSpace.mk' E4 p.1 p.2 : TangentBundle (𝓡 (2 * 2)) E4)) := by
  let e := trivializationAt E4 (TangentSpace (𝓡 (2 * 2))) (0 : E4)
  have hEq : (fun p : E4 × E4 ↦ (Bundle.TotalSpace.mk' E4 p.1 p.2 : TangentBundle (𝓡 (2 * 2)) E4)) =
      (fun p : E4 × E4 ↦ (⟨p.1, e.symm p.1 p.2⟩ : TangentBundle (𝓡 (2 * 2)) E4)) := by
    funext p
    have hsym : e.symm p.1 p.2 = p.2 := by
      rw [← e.symmL_apply (R := ℝ) (by simp [e, chartAt_self_eq])]
      have hp : p.1 ∈ (chartAt E4 (0 : E4)).source := trivial
      rw [TangentBundle.symmL_trivializationAt_eq_core hp]
      simp
      rfl
    congr 1
    exact hsym.symm
  rw [hEq]
  exact continuousOn_univ.mp (e.continuousOn_symm.mono (by simp [e, chartAt_self_eq]))

/-- Continuity of a smooth Riemannian metric pulled back to `c20`. -/
lemma metric_c20_cont
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 (2 * 2)) ∞ E4
      (fun x : F1 ↦ TangentSpace (𝓡 (2 * 2)) x)) :
    Continuous (fun p : E4 × E4 ↦
      g.inner (c20.symm p.1) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p.1 p.2)
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p.1 p.2)) := by
  let _ : Bundle.RiemannianBundle (fun x : F1 ↦ TangentSpace (𝓡 (2 * 2)) x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E4 (fun x : F1 ↦ TangentSpace (𝓡 (2 * 2)) x) :=
    inferInstance
  have h1 : ContMDiff (𝓡 (2 * 2)) (𝓡 (2 * 2)) ∞ c20.symm := fun x ↦
    contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl x
  have hsec : Continuous (fun p : E4 × E4 ↦
      tangentMap (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (Bundle.TotalSpace.mk' E4 p.1 p.2)) :=
    (h1.contMDiff_tangentMap (m := ∞) (by simp)).continuous.comp continuous_mk_tangentBundle_E4
  exact Continuous.inner_bundle (F := E4) (E := fun x : F1 ↦ TangentSpace (𝓡 (2 * 2)) x) hsec hsec

/-- Positive definite continuity bounds for a smooth Riemannian metric pulled back to `c20`. -/
lemma metric_c20_bounds
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 (2 * 2)) ∞ E4
      (fun x : F1 ↦ TangentSpace (𝓡 (2 * 2)) x)) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : E4) 1, ∀ v : E4,
        m ^ 2 * ‖v‖ ^ 2 ≤
          g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v)
            (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v) ∧
        g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v)
            (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v) ≤ M ^ 2 * ‖v‖ ^ 2 := by
  let q : E4 × E4 → ℝ := fun p ↦
    g.inner (c20.symm p.1) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p.1 p.2)
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p.1 p.2)
  have hq_cont : Continuous q := metric_c20_cont g
  have hq_pos : ∀ x : E4, ∀ v : E4, v ≠ 0 → 0 < q (x, v) := by
    intro x v hv
    apply g.pos
    intro h0
    have hcomp := mfderiv_comp x
      ((contMDiffAt_chart_of_atlas c20_mem_atlas (c20.map_target trivial)).mdifferentiableAt (by simp))
      ((contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl x).mdifferentiableAt (by simp))
    have hid : (c20 ∘ c20.symm) = id := funext c20_apply_symm
    rw [hid, mfderiv_id] at hcomp
    have hv0 : v = 0 := by
      have h1 := congrArg (fun L ↦ (L v : E4)) hcomp
      change v = (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20 (c20.symm x)
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v) : E4) at h1
      rw [h0, map_zero] at h1
      exact h1
    exact hv hv0
  let KS : Set (E4 × E4) := Metric.closedBall (0 : E4) 1 ×ˢ Metric.sphere (0 : E4) 1
  have hKS_comp : IsCompact KS := (isCompact_closedBall 0 1).prod (isCompact_sphere 0 1)
  have hKS_ne : KS.Nonempty := by
    let e0 : E4 := WithLp.toLp 2 ![1, 0, 0, 0]
    have he0 : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Fin.sum_univ_four]
    exact ⟨(0, e0), by simp [KS, Metric.mem_closedBall, he0]⟩
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := hKS_comp.exists_isMinOn hKS_ne hq_cont.continuousOn
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := hKS_comp.exists_isMaxOn hKS_ne hq_cont.continuousOn
  have hpmin_v : pmin.2 ≠ 0 := by
    have h1 : ‖pmin.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hpmin_mem.2
    intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  have hmin_pos : 0 < q pmin := hq_pos pmin.1 pmin.2 hpmin_v
  have hmin_le_max : q pmin ≤ q pmax := hpmin hpmax_mem
  refine ⟨Real.sqrt (q pmin), Real.sqrt (q pmax), Real.sqrt_pos.mpr hmin_pos,
    Real.sqrt_le_sqrt hmin_le_max, fun x hx v ↦ ?_⟩
  rw [Real.sq_sqrt hmin_pos.le, Real.sq_sqrt (le_trans hmin_pos.le hmin_le_max)]
  change q pmin * ‖v‖ ^ 2 ≤ q (x, v) ∧ q (x, v) ≤ q pmax * ‖v‖ ^ 2
  by_cases hv : v = 0
  · subst hv
    have hq0 : q (x, 0) = 0 := by
      change g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x (0 : TangentSpace (𝓡 (2 * 2)) x))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x (0 : TangentSpace (𝓡 (2 * 2)) x)) = 0
      rw [map_zero, map_zero]
    simp [hq0]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E4 := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : E4) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
    have hscale : q (x, v) = ‖v‖ ^ 2 * q (x, u) := by
      have h1 : q (x, v) = q (x, ‖v‖ • u) := by rw [← hv_eq]
      rw [h1]
      let uT : TangentSpace (𝓡 (2 * 2)) x := u
      have hsm : mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x (‖v‖ • uT) =
          ‖v‖ • mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x uT :=
        map_smul (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x) ‖v‖ uT
      change g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x (‖v‖ • uT))
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x (‖v‖ • uT)) = _
      rw [hsm, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [hscale]
    have hle1 : q pmin ≤ q (x, u) := hpmin ⟨hx, hu⟩
    have hle2 : q (x, u) ≤ q pmax := hpmax ⟨hx, hu⟩
    exact ⟨by nlinarith [sq_nonneg ‖v‖], by nlinarith [sq_nonneg ‖v‖]⟩

/-- Derivative bound along a straight segment under a `g`-isometry in the `c20` chart. -/
lemma isometry_deriv_bound
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 (2 * 2)) ∞ E4
      (fun x : F1 ↦ TangentSpace (𝓡 (2 * 2)) x)}
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hg_bd : ∀ x ∈ Metric.closedBall (0 : E4) 1, ∀ v : E4,
      m ^ 2 * ‖v‖ ^ 2 ≤
        g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v)
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v) ∧
      g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v)
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v) ≤ M ^ 2 * ‖v‖ ^ 2)
    {p₀ h : E4} (hh2 : ‖h‖ < m / (4 * M))
    {s : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1}
    (hs_iso : ∀ (x : F1) (u v : TangentSpace (𝓡 (2 * 2)) x),
      g.inner (s x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s x u)
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s x v) = g.inner x u v)
    {u : ℝ} (hγu : p₀ + u • h ∈ Metric.closedBall (0 : E4) 1)
    (hσu : s (c20.symm (p₀ + u • h)) ∈ c20.source)
    (hηu : ‖c20 (s (c20.symm (p₀ + u • h)))‖ ≤ 1) :
    DifferentiableAt ℝ (fun t : ℝ ↦ c20 (s (c20.symm (p₀ + t • h)))) u ∧
      ‖deriv (fun t : ℝ ↦ c20 (s (c20.symm (p₀ + t • h)))) u‖ ≤ 1 / 4 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  let γ : ℝ → E4 := fun t ↦ p₀ + t • h
  let σ : ℝ → F1 := fun t ↦ s (c20.symm (γ t))
  let η : ℝ → E4 := fun t ↦ c20 (σ t)
  have hσ_cont : Continuous σ :=
    s.continuous.comp (c20.continuousOn_invFun.comp_continuous (by fun_prop) (fun _ ↦ trivial))
  have hγ_d : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ γ u :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
  have hσ_md : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ σ u :=
    (s.contMDiff (c20.symm (γ u))).comp u ((contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl _).comp u hγ_d)
  have hη_md : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞ η u :=
    (contMDiffAt_chart_of_atlas c20_mem_atlas hσu).comp u hσ_md
  have hη_diff : DifferentiableAt ℝ η u :=
    mdifferentiableAt_iff_differentiableAt.mp (hη_md.mdifferentiableAt (by simp))
  refine ⟨hη_diff, ?_⟩
  have hγ_eq : HasDerivAt γ h u := by
    have h0 : HasDerivAt (fun t : ℝ ↦ p₀ + t • h) (0 + (1 : ℝ) • h) u :=
      (hasDerivAt_const u p₀).add ((hasDerivAt_id u).smul_const h)
    rw [zero_add, one_smul] at h0
    exact h0
  have hσ_eq1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) σ u (1 : ℝ) : E4) =
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s (c20.symm (γ u))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (γ u) h) : E4) := by
    have hd1 := (s.contMDiff (c20.symm (γ u))).mdifferentiableAt (by simp)
    have hd2 := (contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl (γ u)).mdifferentiableAt (by simp)
    have hd3 := hγ_d.mdifferentiableAt (by simp)
    have hch := mfderiv_comp u hd1 (hd2.comp u hd3)
    rw [mfderiv_comp u hd2 hd3] at hch
    have h1 := congrArg (fun L ↦ (L (1 : ℝ) : E4)) hch
    have hmfγ : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) γ u (1 : ℝ) : E4) = h := by
      have hfd := congrArg (fun L ↦ L (1 : ℝ)) (mfderiv_eq_fderiv (𝕜 := ℝ) (E := ℝ) (E' := E4) (f := γ) (x := u))
      rw [hγ_eq.hasFDerivAt.fderiv] at hfd
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) γ u (1 : ℝ) : E4) = (1 : ℝ) • h at hfd
      simpa using hfd
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) (s ∘ (c20.symm ∘ γ)) u (1 : ℝ) : E4) = _
    rw [h1]
    change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s (c20.symm (γ u))
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) γ u (1 : ℝ))) : E4) = _
    rw [hmfγ]
  have hσ_eq2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) σ u (1 : ℝ) : E4) =
      (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (η u) (deriv η u) : E4) := by
    have hEq : σ =ᶠ[𝓝 u] (c20.symm ∘ η) := by
      filter_upwards [hσ_cont.continuousAt.preimage_mem_nhds (c20.open_source.mem_nhds hσu)] with t ht
      exact (c20.left_inv ht).symm
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) σ u (1 : ℝ) : E4) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) (c20.symm ∘ η) u (1 : ℝ) : E4) :=
      congrArg (fun L ↦ (L (1 : ℝ) : E4)) (hEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 (2 * 2)))
    have hd1 := (contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl (η u)).mdifferentiableAt (by simp)
    have hd2 := hη_md.mdifferentiableAt (by simp)
    have hch : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) (c20.symm ∘ η) u (1 : ℝ) : E4) =
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (η u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) η u (1 : ℝ)) : E4) :=
      congrArg (fun L ↦ (L (1 : ℝ) : E4)) (mfderiv_comp u hd1 hd2)
    have hmfη : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) η u (1 : ℝ) : E4) = deriv η u := by
      have hfd := congrArg (fun L ↦ L (1 : ℝ)) (mfderiv_eq_fderiv (𝕜 := ℝ) (E := ℝ) (E' := E4) (f := η) (x := u))
      rw [hη_diff.hasDerivAt.hasFDerivAt.fderiv] at hfd
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) η u (1 : ℝ) : E4) = (1 : ℝ) • deriv η u at hfd
      simpa using hfd
    exact h1.trans (hch.trans (by rw [hmfη]; rfl))
  have hinner_eq :
      g.inner (c20.symm (η u)) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (η u) (deriv η u))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (η u) (deriv η u)) =
      g.inner (c20.symm (γ u)) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (γ u) h)
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (γ u) h) := by
    have h1 : c20.symm (η u) = σ u := c20.left_inv hσu
    have haux : ∀ (y : F1) (hy : y = σ u) (a b : TangentSpace (𝓡 (2 * 2)) y)
        (a' b' : TangentSpace (𝓡 (2 * 2)) (σ u)),
        (a : E4) = (a' : E4) → (b : E4) = (b' : E4) →
        g.inner y a b = g.inner (σ u) a' b' := by
      rintro _ rfl a b a' b' ha hb
      have ha' : a = a' := ha
      have hb' : b = b' := hb
      rw [ha', hb']
    let oneT : TangentSpace 𝓘(ℝ, ℝ) u := (1 : ℝ)
    rw [haux (c20.symm (η u)) h1 _ _ (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) σ u oneT)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) σ u oneT) hσ_eq2.symm hσ_eq2.symm]
    have haux2 : g.inner (σ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) σ u oneT)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) σ u oneT) =
        g.inner (s (c20.symm (γ u)))
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s (c20.symm (γ u))
            (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (γ u) h))
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s (c20.symm (γ u))
            (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm (γ u) h)) :=
      haux (σ u) rfl _ _ _ _ hσ_eq1 hσ_eq1
    rw [haux2, hs_iso]
  have hlow := (hg_bd (η u) (by simpa [Metric.mem_closedBall, dist_zero_right] using hηu) (deriv η u)).1
  have hhigh := (hg_bd (γ u) hγu h).2
  have hsq : m ^ 2 * ‖deriv η u‖ ^ 2 ≤ M ^ 2 * ‖h‖ ^ 2 :=
    le_trans (hlow.trans_eq hinner_eq) hhigh
  have hMh : M * ‖h‖ < m / 4 := by
    have := mul_lt_mul_of_pos_left hh2 hM
    have hsimp : M * (m / (4 * M)) = m / 4 := by field_simp [hM.ne']
    linarith
  have hle : (m * ‖deriv η u‖) ^ 2 ≤ (m / 4) ^ 2 := by
    calc (m * ‖deriv η u‖) ^ 2 = m ^ 2 * ‖deriv η u‖ ^ 2 := by ring
      _ ≤ M ^ 2 * ‖h‖ ^ 2 := hsq
      _ = (M * ‖h‖) ^ 2 := by ring
      _ ≤ (m / 4) ^ 2 := by nlinarith [mul_nonneg hM.le (norm_nonneg h)]
  have hle2 : m * ‖deriv η u‖ ≤ m / 4 := by nlinarith [mul_nonneg hm.le (norm_nonneg (deriv η u))]
  nlinarith

/-- A `g`-isometry fixing `c20.symm p₀` (with `‖p₀‖ < 1/4`) maps `c20.symm (p₀ + h)` into
`c20.symm '' ball 0 1` whenever `‖h‖ < min (1/4) (m / (4 * M))`. -/
lemma isometry_stays_in_c20_ball
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 (2 * 2)) ∞ E4
      (fun x : F1 ↦ TangentSpace (𝓡 (2 * 2)) x)}
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hg_bd : ∀ x ∈ Metric.closedBall (0 : E4) 1, ∀ v : E4,
      m ^ 2 * ‖v‖ ^ 2 ≤
        g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v)
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v) ∧
      g.inner (c20.symm x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v)
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm x v) ≤ M ^ 2 * ‖v‖ ^ 2)
    {p₀ h : E4} (hp₀ : ‖p₀‖ < 1 / 4) (hh : ‖h‖ < min (1 / 4) (m / (4 * M)))
    {s : F1 ≃ₘ⟮𝓡 (2 * 2), 𝓡 (2 * 2)⟯ F1}
    (hs_iso : ∀ (x : F1) (u v : TangentSpace (𝓡 (2 * 2)) x),
      g.inner (s x) (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s x u)
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s x v) = g.inner x u v)
    (hs_fix : s (c20.symm p₀) = c20.symm p₀) :
    s (c20.symm (p₀ + h)) ∈ c20.source ∧ ‖c20 (s (c20.symm (p₀ + h)))‖ < 1 := by
  let γ : ℝ → E4 := fun t ↦ p₀ + t • h
  let σ : ℝ → F1 := fun t ↦ s (c20.symm (γ t))
  let η : ℝ → E4 := fun t ↦ c20 (σ t)
  have hσ_cont : Continuous σ :=
    s.continuous.comp (c20.continuousOn_invFun.comp_continuous (by fun_prop) (fun _ ↦ trivial))
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : E4) 1 := by
    intro t ht
    simp only [Metric.mem_closedBall, dist_zero_right, γ]
    have h1 : ‖t • h‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hh1 : ‖h‖ < 1 / 4 := lt_of_lt_of_le hh (min_le_left _ _)
      nlinarith [ht.2, norm_nonneg h]
    calc ‖p₀ + t • h‖ ≤ ‖p₀‖ + ‖t • h‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := by linarith
      _ ≤ 1 := by norm_num
  have hη_deriv_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, σ u ∈ c20.source → ‖η u‖ ≤ 1 →
      DifferentiableAt ℝ η u ∧ ‖deriv η u‖ ≤ 1 / 4 := fun u hu hσu hηu ↦
    isometry_deriv_bound hm hmM hg_bd (lt_of_lt_of_le hh (min_le_right _ _)) hs_iso
      (hγ_ball u hu) hσu hηu
  -- Connectedness / supremum argument on `[0, 1]`
  let U : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) t, σ u ∈ c20.source ∧ ‖η u‖ < 1 }
  have h0U : (0 : ℝ) ∈ U := by
    refine ⟨⟨le_refl 0, zero_le_one⟩, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    have hσ0 : σ 0 = c20.symm p₀ := by simp [σ, γ, hs_fix]
    refine ⟨by rw [hσ0]; exact c20.map_target trivial, ?_⟩
    have hη0 : η 0 = p₀ := by simp [η, hσ0]
    rw [hη0]; linarith
  have hU_tight : ∀ t ∈ U, ‖η t‖ ≤ 1 / 2 := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) t)
      (f := η) (C := 1 / 4)
      (fun u hu ↦ (hη_deriv_bd u ⟨hu.1, le_trans hu.2 ht.1.2⟩ (ht.2 u hu).1 (ht.2 u hu).2.le).1)
      (fun u hu ↦ (hη_deriv_bd u ⟨hu.1, le_trans hu.2 ht.1.2⟩ (ht.2 u hu).1 (ht.2 u hu).2.le).2)
      (convex_Icc 0 t) ⟨le_refl 0, ht.1.1⟩ ⟨ht.1.1, le_refl t⟩
    have hη0 : η 0 = p₀ := by simp [η, σ, γ, hs_fix]
    rw [hη0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1.1] at hmvt
    have htri : ‖η t‖ - ‖p₀‖ ≤ ‖η t - p₀‖ := norm_sub_norm_le _ _
    linarith [ht.1.2]
  have hU_bdd : BddAbove U := ⟨1, fun t ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup U
  have ht₀_ge0 : 0 ≤ t₀ := le_csSup hU_bdd h0U
  have ht₀_le1 : t₀ ≤ 1 := csSup_le ⟨0, h0U⟩ fun t ht ↦ ht.1.2
  -- Show `t₀ ∈ U`
  have ht₀_mem : t₀ ∈ U := by
    -- First show `σ t₀ ∈ c20.source ∧ ‖η t₀‖ ≤ 1 / 2`
    have hK_closed : IsClosed (c20.symm '' Metric.closedBall (0 : E4) (1 / 2)) :=
      ((isCompact_closedBall (0 : E4) (1 / 2)).image_of_continuousOn
        (c20.continuousOn_invFun.mono (subset_univ _))).isClosed
    have hσt₀_K : σ t₀ ∈ c20.symm '' Metric.closedBall (0 : E4) (1 / 2) := by
      by_cases h0 : t₀ = 0
      · rw [h0]
        refine ⟨p₀, by simp [Metric.mem_closedBall, dist_zero_right]; linarith, by simp [σ, γ, hs_fix]⟩
      · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge0 (Ne.symm h0)
        have hmem_cl : t₀ ∈ closure (σ ⁻¹' (c20.symm '' Metric.closedBall (0 : E4) (1 / 2))) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨t, htU, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0U⟩ (show t₀ - ε < t₀ by linarith)
          refine ⟨t, ?_, ?_⟩
          · refine ⟨η t, by simpa [Metric.mem_closedBall, dist_zero_right] using hU_tight t htU,
              c20.left_inv (htU.2 t ⟨htU.1.1, le_refl t⟩).1⟩
          · rw [Real.dist_eq, abs_lt]
            have htle : t ≤ t₀ := le_csSup hU_bdd htU
            constructor <;> linarith
        have hcl : closure (σ ⁻¹' (c20.symm '' Metric.closedBall (0 : E4) (1 / 2))) =
            σ ⁻¹' (c20.symm '' Metric.closedBall (0 : E4) (1 / 2)) :=
          (hK_closed.preimage hσ_cont).closure_eq
        rw [hcl] at hmem_cl
        exact hmem_cl
    rcases hσt₀_K with ⟨y₀, hy₀_ball, hy₀_eq⟩
    have hσt₀_src : σ t₀ ∈ c20.source := by rw [← hy₀_eq]; exact c20.map_target trivial
    have hηt₀_lt1 : ‖η t₀‖ < 1 := by
      have h1 : η t₀ = y₀ := by simp [η, ← hy₀_eq]
      rw [h1]
      have h2 : ‖y₀‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₀_ball
      linarith
    refine ⟨⟨ht₀_ge0, ht₀_le1⟩, fun u hu ↦ ?_⟩
    by_cases hut : u = t₀
    · rw [hut]; exact ⟨hσt₀_src, hηt₀_lt1⟩
    · have hult : u < t₀ := lt_of_le_of_ne hu.2 hut
      obtain ⟨t, htU, hut'⟩ := exists_lt_of_lt_csSup ⟨0, h0U⟩ hult
      exact htU.2 u ⟨hu.1, hut'.le⟩
  -- If `t₀ < 1`, openness contradicts `t₀ = sSup U`
  have ht₀_eq1 : t₀ = 1 := by
    by_contra hne
    have hlt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le1 hne
    have hopen_ball : IsOpen (c20.source ∩ c20 ⁻¹' Metric.ball (0 : E4) 1) :=
      c20.continuousOn_toFun.isOpen_inter_preimage c20.open_source Metric.isOpen_ball
    have hσt₀_in : σ t₀ ∈ c20.source ∩ c20 ⁻¹' Metric.ball (0 : E4) 1 := by
      have h := ht₀_mem.2 t₀ ⟨ht₀_ge0, le_refl t₀⟩
      exact ⟨h.1, by simpa [Metric.mem_ball, dist_zero_right, η] using h.2⟩
    have hnhds : σ ⁻¹' (c20.source ∩ c20 ⁻¹' Metric.ball (0 : E4) 1) ∈ 𝓝 t₀ :=
      hσ_cont.continuousAt.preimage_mem_nhds (hopen_ball.mem_nhds hσt₀_in)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hδ'⟩ := hnhds
    let t₁ := min 1 (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min hlt1 (by linarith)
    have ht₁_U : t₁ ∈ U := by
      refine ⟨⟨by linarith, min_le_left _ _⟩, fun u hu ↦ ?_⟩
      by_cases hut : u ≤ t₀
      · exact ht₀_mem.2 u ⟨hu.1, hut⟩
      · push Not at hut
        have hdist : dist u t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hut)]
          have : u ≤ t₀ + δ / 2 := le_trans hu.2 (min_le_right _ _)
          linarith
        have hmem := hδ' hdist
        exact ⟨hmem.1, by simpa [Metric.mem_ball, dist_zero_right, η] using hmem.2⟩
    have := le_csSup hU_bdd ht₁_U
    linarith
  have h1 := ht₀_mem.2 1 ⟨zero_le_one, ht₀_eq1.ge⟩
  simpa [σ, η, γ] using h1

/-- `F1` does NOT admit a Hermitian symmetric space structure compatible with `J_F1`. -/
theorem not_isHermitianSymmetric_F1 : ¬ OMA.S_mo_504715.IsHermitianSymmetric 2 F1 J_F1 := by
  rintro ⟨g, _, hsym⟩
  obtain ⟨m, M, hm, hmM, hg_bd⟩ := metric_c20_bounds g
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  let R : ℝ := min (1 / 4) (m / (4 * M))
  have hR : 0 < R := lt_min (by norm_num) (div_pos hm (by positivity))
  have hR_le : R ≤ 1 / 4 := min_le_left _ _
  let ε : ℝ := min (R / 8) (R ^ 2 / 16)
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos (sq_pos_of_pos hR) (by norm_num))
  have hεR : ε < R / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_small : (8 * 1 / R ^ 2) * ε < 1 := by
    have h1 : ε ≤ R ^ 2 / 16 := min_le_right _ _
    have h2 : (8 * 1 / R ^ 2) * (R ^ 2 / 16) = 1 / 2 := by field_simp [hR.ne']; norm_num
    nlinarith [div_pos (show (0 : ℝ) < 8 * 1 by norm_num) (sq_pos_of_pos hR)]
  let p₀ : E4 := eC2 ((ε : ℂ), 0)
  have hp₀_norm : ‖p₀‖ = ε := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4, ‖p₀ i‖ ^ 2 = ε ^ 2 := by
      simp [p₀, eC2, eC2Linear, Fin.sum_univ_four]
    rw [hsum, Real.sqrt_sq hε0.le]
  have hp₀_lt : ‖p₀‖ < 1 / 4 := by rw [hp₀_norm]; linarith
  let p : F1 := c20.symm p₀
  obtain ⟨s, hsJ, hs_iso, hs_fix, _, hs_deriv⟩ := hsym p
  -- Define `f : ℂ → ℂ` on `ball 0 R`
  let f : ℂ → ℂ := fun z ↦ (eC2.symm (c20 (s (c20.symm (eC2 ((ε : ℂ) - z, 0)))))).1
  have hnorm_eC2 : ∀ z : ℂ, ‖eC2 (z, (0 : ℂ))‖ = ‖z‖ := by
    intro z
    rw [EuclideanSpace.norm_eq]
    have h1 : ∑ i : Fin 4, ‖(eC2 (z, (0 : ℂ))) i‖ ^ 2 = z.re * z.re + z.im * z.im := by
      simp [eC2, eC2Linear, Fin.sum_univ_four, sq]
    rw [h1, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have hstays : ∀ z ∈ Metric.ball (0 : ℂ) R,
      s (c20.symm (eC2 ((ε : ℂ) - z, 0))) ∈ c20.source ∧
      ‖c20 (s (c20.symm (eC2 ((ε : ℂ) - z, 0))))‖ < 1 := by
    intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    let h : E4 := eC2 (-z, 0)
    have hh : ‖h‖ < R := by rw [hnorm_eC2, norm_neg]; exact hzR
    have hsum : p₀ + h = eC2 ((ε : ℂ) - z, 0) := by
      simp only [p₀, h, ← map_add]
      congr 1; apply Prod.ext <;> simp [sub_eq_add_neg]
    rw [← hsum]
    exact isometry_stays_in_c20_ball hm hmM hg_bd hp₀_lt hh hs_iso hs_fix
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := by
    intro z hz
    have hsrc := (hstays z hz).1
    have hd2 := chart_rep_differentiableAt_complex s.contMDiff hsJ c20_mem_atlas c20_mem_atlas rfl
      (z := ((ε : ℂ) - z, 0)) hsrc
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ ((ε : ℂ) - w, (0 : ℂ))) z :=
      ((differentiableAt_const _).sub differentiableAt_id).prodMk (differentiableAt_const _)
    exact (differentiableAt_fst.comp z (hd2.comp z hlin)).differentiableWithinAt
  have hf_bd : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ 1 := by
    intro z hz
    have hlt := (hstays z hz).2
    let y : E4 := c20 (s (c20.symm (eC2 ((ε : ℂ) - z, 0))))
    have hle : ‖(eC2.symm y).1‖ ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ‖(eC2.symm y).1‖ ^ 2 ≤ ∑ i : Fin 4, ‖y i‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (eC2.symm y).1.re = y 0 := rfl
        have him : (eC2.symm y).1.im = y 1 := rfl
        rw [hre, him, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
      exact Real.le_sqrt_of_sq_le hsq
    exact le_trans hle hlt.le
  have hf0 : f 0 = (ε : ℂ) := by
    change (eC2.symm (c20 (s (c20.symm (eC2 ((ε : ℂ) - 0, 0)))))).1 = (ε : ℂ)
    rw [sub_zero]
    change (eC2.symm (c20 (s p))).1 = (ε : ℂ)
    rw [hs_fix]
    simp [p, p₀]
  have hf'0 : deriv f 0 = 1 := by
    have hf_d0 : DifferentiableAt ℂ f 0 :=
      hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [hR]))
    have hcomp_real : HasDerivAt (fun t : ℝ ↦ f (t : ℂ)) (deriv f 0) 0 := by
      have h0 : HasDerivAt f (deriv f 0) ((0 : ℝ) : ℂ) := by simpa using hf_d0.hasDerivAt
      exact h0.comp_ofReal
    let γ : ℝ → E4 := fun t ↦ eC2 ((ε : ℂ) - (t : ℂ), 0)
    have hγ0 : γ 0 = p₀ := by simp [γ, p₀]
    have hγ_d : HasDerivAt γ (eC2 (-1, 0)) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ (ε : ℂ) - (t : ℂ)) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (ε : ℂ)).sub Complex.ofRealCLM.hasDerivAt
      rw [zero_sub] at ha
      have h1 : HasDerivAt (fun t : ℝ ↦ ((ε : ℂ) - (t : ℂ), (0 : ℂ))) (-1, 0) 0 :=
        ha.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
      exact eC2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    let G : E4 → E4 := fun x ↦ c20 (s (c20.symm x))
    have hsp_src : s p ∈ c20.source := by rw [hs_fix]; exact c20.map_target trivial
    have hG_mf : ∀ v : E4, (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) G p₀ v : E4) = -v := by
      intro v
      have hd1 := (contMDiffAt_chart_of_atlas c20_mem_atlas hsp_src).mdifferentiableAt (by simp)
      have hd2 := (s.contMDiff p).mdifferentiableAt (by simp)
      have hd3 := (contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl p₀).mdifferentiableAt (by simp)
      have hch := mfderiv_comp p₀ hd1 (hd2.comp p₀ hd3)
      rw [mfderiv_comp p₀ hd2 hd3] at hch
      have h1 := congrArg (fun L ↦ (L v : E4)) hch
      change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) (c20 ∘ (s ∘ c20.symm)) p₀ v : E4) = -v
      rw [h1]
      have hds : mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s (c20.symm p₀)
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p₀ v) =
          -(mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p₀ v) := hs_deriv _
      have haux : ∀ (q : F1) (hq : q = p) (a : TangentSpace (𝓡 (2 * 2)) q) (b : TangentSpace (𝓡 (2 * 2)) p),
          (a : E4) = (b : E4) →
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20 q a : E4) =
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20 p b : E4) := by
        rintro _ rfl a b h; have : a = b := h; rw [this]
      change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20 (s (c20.symm p₀))
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) s (c20.symm p₀)
          (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p₀ v)) : E4) = -v
      rw [haux (s (c20.symm p₀)) hs_fix _ _ hds, map_neg]
      have hcomp_id := mfderiv_comp p₀
        ((contMDiffAt_chart_of_atlas c20_mem_atlas (c20.map_target trivial)).mdifferentiableAt (by simp))
        hd3
      have hid : (c20 ∘ c20.symm) = id := funext c20_apply_symm
      rw [hid, mfderiv_id] at hcomp_id
      have hv := congrArg (fun L ↦ (L v : E4)) hcomp_id.symm
      change (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20 p
        (mfderiv (𝓡 (2 * 2)) (𝓡 (2 * 2)) c20.symm p₀ v) : E4) = v at hv
      rw [hv]
      rfl
    have hG_diff : DifferentiableAt ℝ G p₀ := by
      have h1 := contMDiffAt_chart_symm_of_atlas c20_mem_atlas rfl p₀
      have h2 := s.contMDiff p
      have h3 := contMDiffAt_chart_of_atlas c20_mem_atlas hsp_src
      exact mdifferentiableAt_iff_differentiableAt.mp ((h3.comp p₀ (h2.comp p₀ h1)).mdifferentiableAt (by simp))
    have hG_fderiv : ∀ v : E4, fderiv ℝ G p₀ v = -v := by
      intro v
      have := congrArg (fun L ↦ L v) (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E4) (E' := E4) (f := G) (x := p₀))
      exact this.symm.trans (hG_mf v)
    have hcomp_G : HasDerivAt (fun t : ℝ ↦ G (γ t)) (eC2 (1, 0)) 0 := by
      have hG_at0 : HasFDerivAt G (fderiv ℝ G p₀) (γ 0) := by rw [hγ0]; exact hG_diff.hasFDerivAt
      have h1 := hG_at0.comp_hasDerivAt (0 : ℝ) hγ_d
      rw [hG_fderiv, ← map_neg] at h1
      have hneg : -((-1 : ℂ), (0 : ℂ)) = ((1 : ℂ), (0 : ℂ)) := by apply Prod.ext <;> simp
      rw [hneg] at h1
      exact h1
    let proj1 : E4 →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp eC2.symm.toContinuousLinearMap
    have hcomp_1 : HasDerivAt (fun t : ℝ ↦ f (t : ℂ)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ proj1 (G (γ t))) (proj1 (eC2 (1, 0))) 0 :=
        proj1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp_G
      have hp1 : proj1 (eC2 (1, 0)) = 1 := by simp [proj1]
      rw [hp1] at h1
      exact h1
    exact hcomp_real.unique hcomp_1
  -- Apply Cauchy-MVT bound
  have hbd_ε := complex_taylor2_bound hR zero_le_one hε0 hεR hf_diff hf_bd hf0 hf'0
  have hf_ne : f (ε : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, show (2 * ε : ℂ) = ((2 * ε : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hbd_ε
    nlinarith [hε0, hε_small]
  -- On the other hand, `q = c20.symm (eC2 (0, 0)) ∈ ExcDiv`, so `s q ∈ ExcDiv`, hence `f ε = 0`!
  have hqE : c20.symm (eC2 (0, 0)) ∈ ExcDiv := mem_ExcDiv_c20 0
  have hsqE : s (c20.symm (eC2 (0, 0))) ∈ ExcDiv := bihol_preserves_ExcDiv s hsJ hqE
  have hε_in_ball : (ε : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    linarith
  have hsq20 : s (c20.symm (eC2 (0, 0))) ∈ c20.source := by
    have := (hstays (ε : ℂ) hε_in_ball).1
    simpa [sub_self] using this
  have hf_eq0 : f (ε : ℂ) = 0 := by
    have := c20_fst_eq_zero_of_mem_ExcDiv hsq20 hsqE
    simpa [f, sub_self] using this
  exact hf_ne hf_eq0

end F1Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504715.main) := by
  intro hmain
  have hiff := hmain 2 F1Disproof.F1 F1Disproof.J_F1
  have hsym := (hiff.mp F1Disproof.hasPointwiseU1Action_F1).2
  exact F1Disproof.not_isHermitianSymmetric_F1 hsym
