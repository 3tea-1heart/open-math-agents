import OMAReductions.R_DeGiorgi_DeGiorgi_le_eight_R1_H2_R1
import Mathlib

-- Step DeGiorgi.DeGiorgi_le_eight.R1.H2.R1.H1: hypothesis H1 of reduction DeGiorgi.DeGiorgi_le_eight.R1.H2.R1
-- Credit: @benfavre
-- Alberti-Ambrosio-Cabre (2001) foliation calibration proof for monotone Allen-Cahn solutions.

namespace OMA.P_DeGiorgi_DeGiorgi_le_eight_R1_H2_R1_H1

open Filter Topology MeasureTheory Set Metric InnerProductSpace
open scoped Laplacian Classical

noncomputable section

abbrev E8 := EuclideanSpace ℝ (Fin 8)

private def e (i : Fin 8) : E8 := EuclideanSpace.single i 1

private def partDeriv (f : E8 → ℝ) (i : Fin 8) (x : E8) : ℝ := fderiv ℝ f x (e i)

private def W (s : ℝ) : ℝ := (1 - s ^ 2) ^ 2 / 4

private def energyDens (f : E8 → ℝ) (x : E8) : ℝ :=
  ‖fderiv ℝ f x‖ ^ 2 / 2 + W (f x)

/-! ### Section 1: Norm of a continuous linear functional and coordinate calculus on E8 -/

private lemma e_apply (i j : Fin 8) : (e i) j = if j = i then 1 else 0 := by
  simp [e, EuclideanSpace.single_apply]

private lemma e_norm (i : Fin 8) : ‖e i‖ = 1 := by
  simp [e]

private lemma sum_coord_smul (v : E8) : ∑ i : Fin 8, v i • e i = v := by
  ext j
  simp [e_apply]

private lemma norm_sq_eq_sum_coords (v : E8) : ‖v‖ ^ 2 = ∑ i : Fin 8, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  congr 1; ext i; exact Real.norm_eq_abs _ ▸ sq_abs (v i)

private lemma inner_eq_sum (v w : E8) : inner ℝ v w = ∑ i : Fin 8, v i * w i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma norm_clm_sq_eq_sum (L : E8 →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin 8, (L (e i)) ^ 2 := by
  let w : E8 := WithLp.toLp 2 (fun i => L (e i))
  have hw_eq : ∀ v : E8, L v = inner ℝ w v := by
    intro v
    conv_lhs => rw [← sum_coord_smul v]
    rw [map_sum, inner_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [w, mul_comm]
  have hle1 : ‖L‖ ≤ ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg w) (fun v => ?_)
    rw [hw_eq v]
    exact abs_real_inner_le_norm w v
  have hle2 : ‖w‖ ≤ ‖L‖ := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; exact norm_nonneg L
    · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have h1 : ‖w‖ ^ 2 ≤ ‖L‖ * ‖w‖ := by
        calc ‖w‖ ^ 2 = inner ℝ w w := (real_inner_self_eq_norm_sq w).symm
          _ = L w := (hw_eq w).symm
          _ ≤ |L w| := le_abs_self _
          _ = ‖L w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
      nlinarith
  have heq : ‖L‖ = ‖w‖ := le_antisymm hle1 hle2
  rw [heq, norm_sq_eq_sum_coords]

private lemma hasDerivAt_shift {f : E8 → ℝ} {x : E8} {i : Fin 8} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • e i)) :
    HasDerivAt (fun s : ℝ => f (x + s • e i)) (partDeriv f i (x + t • e i)) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • e i) (e i) t := by
    have := (hasDerivAt_id t).smul_const (e i)
    simpa using this.const_add x
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hlin
  simpa [partDeriv, Function.comp_def] using hcomp

private lemma hasDerivAt_partDeriv {u : E8 → ℝ} (hu : ContDiff ℝ 2 u) (x : E8) (i j : Fin 8) (t : ℝ) :
    HasDerivAt (fun s : ℝ => partDeriv u j (x + s • e i))
      (fderiv ℝ (fderiv ℝ u) (x + t • e i) (e i) (e j)) t := by
  have hf1 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hlin : HasDerivAt (fun s : ℝ => x + s • e i) (e i) t := by
    simpa using ((hasDerivAt_id t).smul_const (e i)).const_add x
  have hcomp := (hf1 (x + t • e i)).hasFDerivAt.comp_hasDerivAt t hlin
  have heval : HasFDerivAt (fun L : E8 →L[ℝ] ℝ => L (e j))
      (ContinuousLinearMap.apply ℝ ℝ (e j)) (fderiv ℝ u (x + t • e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt
  simpa [partDeriv, Function.comp_def] using heval.comp_hasDerivAt t hcomp

private lemma sndFDeriv_symm {u : E8 → ℝ} (hu : ContDiff ℝ 2 u) (x : E8) (v w : E8) :
    fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
  (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private lemma laplacian_eq_sum_snd {u : E8 → ℝ} (x : E8) :
    Δ u x = ∑ i : Fin 8, fderiv ℝ (fderiv ℝ u) x (e i) (e i) := by
  have hL := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 8) ℝ)) x
  rw [hL]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hbi : EuclideanSpace.basisFun (Fin 8) ℝ i = e i := by
    ext j; simp [EuclideanSpace.basisFun_apply, e_apply]
  simp [hbi]

private lemma lineDeriv_eq_partDeriv {u : E8 → ℝ} (hu : Differentiable ℝ u) (x : E8) :
    lineDeriv ℝ u x (EuclideanSpace.single 0 1) = partDeriv u 0 x :=
  (hu x).lineDeriv_eq_fderiv

/-! ### Section 2: Global C^2 diffeomorphism Phi(z) = (u(z), z_1, ..., z_7) and its inverse Psi -/

private def sliceStrip : Set E8 := {w : E8 | -1 < w 0 ∧ w 0 < 1}

private lemma isOpen_sliceStrip : IsOpen sliceStrip := by
  have hc : Continuous (fun w : E8 => w 0) := EuclideanSpace.proj 0 |>.continuous
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

private def Phi (u : E8 → ℝ) (z : E8) : E8 :=
  WithLp.toLp 2 (fun i : Fin 8 => if i = 0 then u z else z i)

private def putY (x : E8) (y : ℝ) : E8 :=
  WithLp.toLp 2 (fun i : Fin 8 => if i = 0 then y else x i)

private lemma putY_apply_zero (x : E8) (y : ℝ) : (putY x y) 0 = y := by
  simp [putY]

private lemma putY_apply_ne (x : E8) (y : ℝ) {i : Fin 8} (hi : i ≠ 0) : (putY x y) i = x i := by
  simp [putY, hi]

private lemma putY_mem_strip {x : E8} {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    putY x y ∈ sliceStrip := ⟨by simpa [putY_apply_zero] using hy1, by simpa [putY_apply_zero] using hy2⟩

private lemma putY_u_eq_Phi (u : E8 → ℝ) (x : E8) : putY x (u x) = Phi u x := by
  ext i; by_cases hi : i = 0 <;> simp [putY, Phi, hi]

private lemma putY_shift_zero (x : E8) (t y : ℝ) : putY (x + t • e 0) y = putY x y := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp [putY]
  · simp [putY, hj, e_apply]

private lemma putY_shift_ne (x : E8) (t y : ℝ) {i : Fin 8} (hi : i ≠ 0) :
    putY (x + t • e i) y = putY x y + t • e i := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp [putY, e_apply, hi.symm]
  · simp [putY, hj, e_apply]

private lemma putY_add_y (x : E8) (y s : ℝ) : putY x (y + s) = putY x y + s • e 0 := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp [putY, e_apply]
  · simp [putY, hj, e_apply]

private lemma u_strictMono_line {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : E8) :
    StrictMono (fun t : ℝ => u (x + t • e 0)) := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  refine strictMono_of_deriv_pos (fun t => ?_)
  have h1 := hasDerivAt_shift (f := u) (x := x) (i := 0) (t := t) (hd _)
  rw [h1.deriv]
  have hp := hpos (x + t • e 0)
  rwa [lineDeriv_eq_partDeriv hd] at hp

private lemma u_bounds {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    (x : E8) : -1 < u x ∧ u x < 1 := by
  have hmono := u_strictMono_line hu hpos x
  have h0 : u (x + (0 : ℝ) • e 0) = u x := by simp
  constructor
  · have hlt : u (x + (-1 : ℝ) • e 0) < u x := h0 ▸ hmono (by norm_num : (-1 : ℝ) < 0)
    have hge : (-1 : ℝ) ≤ u (x + (-1 : ℝ) • e 0) :=
      le_of_tendsto (hlim x).2 (Filter.eventually_atBot.mpr ⟨-1, fun t ht => hmono.monotone ht⟩)
    linarith
  · have hlt : u x < u (x + (1 : ℝ) • e 0) := h0 ▸ hmono (by norm_num : (0 : ℝ) < 1)
    have hle : u (x + (1 : ℝ) • e 0) ≤ 1 :=
      ge_of_tendsto (hlim x).1 (Filter.eventually_atTop.mpr ⟨1, fun t ht => hmono.monotone ht⟩)
    linarith

private lemma Phi_inj {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u) : Function.Injective (Phi u) := by
  intro x y hxy
  have h0 : u x = u y := by
    have := congrArg (fun w : E8 => w 0) hxy
    simpa [Phi] using this
  have hother : ∀ i : Fin 8, i ≠ 0 → x i = y i := by
    intro i hi
    have := congrArg (fun w : E8 => w i) hxy
    simpa [Phi, hi] using this
  have hy_eq : y = x + (y 0 - x 0) • e 0 := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [e_apply]
    · simp [e_apply, hi, hother i hi]
  have hmono := u_strictMono_line hu hpos x
  have heq : (0 : ℝ) = y 0 - x 0 := hmono.injective (by simpa [← hy_eq] using h0)
  rw [hy_eq, ← heq]; simp

private lemma Phi_surj_strip {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    {w : E8} (hw : w ∈ sliceStrip) : ∃ z : E8, Phi u z = w := by
  let g : ℝ → ℝ := fun t => u (w + t • e 0)
  have hg_cont : Continuous g :=
    (hu.continuous).comp (continuous_const.add (continuous_id.smul continuous_const))
  have htop := (hlim w).1
  have hbot := (hlim w).2
  have hex_hi : ∃ b : ℝ, w 0 < g b := by
    have h1 := (htop.eventually (Ioi_mem_nhds hw.2)).exists
    exact h1
  have hex_lo : ∃ a : ℝ, g a < w 0 := by
    have h1 := (hbot.eventually (Iio_mem_nhds hw.1)).exists
    exact h1
  obtain ⟨a, ha⟩ := hex_lo
  obtain ⟨b, hb⟩ := hex_hi
  have hab : a ≤ b := by
    by_contra h
    have hlt : b < a := lt_of_not_ge h
    have := u_strictMono_line hu hpos w hlt
    linarith
  have hmem : w 0 ∈ Set.Icc (g a) (g b) := ⟨ha.le, hb.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hg_cont.continuousOn hmem
  refine ⟨w + t • e 0, ?_⟩
  ext i
  by_cases hi : i = 0
  · subst hi; simpa [Phi, g] using ht
  · simp [Phi, hi, e_apply]

private lemma Phi_contDiff {u : E8 → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (Phi u) := by
  have h1 : ContDiff ℝ 2 (fun z : E8 => fun i : Fin 8 => if i = 0 then u z else z i) := by
    rw [contDiff_pi]
    intro i
    by_cases hi : i = 0
    · simpa [hi] using hu
    · simpa [hi] using (EuclideanSpace.proj i : E8 →L[ℝ] ℝ).contDiff
  exact (EuclideanSpace.equiv (Fin 8) ℝ).symm.toContinuousLinearEquiv.contDiff.comp h1

private noncomputable def dPhiEquiv (u : E8 → ℝ) (z : E8) (hz : partDeriv u 0 z ≠ 0) :
    E8 ≃L[ℝ] E8 :=
  let toF : E8 →ₗ[ℝ] E8 :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 8 => if i = 0 then fderiv ℝ u z v else v i)
      map_add' := fun v w => by ext i; by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c v => by ext i; by_cases hi : i = 0 <;> simp [hi] }
  let invF : E8 →ₗ[ℝ] E8 :=
    { toFun := fun w => WithLp.toLp 2 (fun i : Fin 8 =>
        if i = 0 then (w 0 - ∑ j ∈ Finset.univ.erase 0, partDeriv u j z * w j) / partDeriv u 0 z
        else w i)
      map_add' := fun v w => by
        ext i; by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte, PiLp.add_apply]
          have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 8), partDeriv u j z * (v j + w j) =
              (∑ j ∈ Finset.univ.erase 0, partDeriv u j z * v j) +
              (∑ j ∈ Finset.univ.erase 0, partDeriv u j z * w j) := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
          rw [hsum]; ring
        · simp [hi]
      map_smul' := fun c v => by
        ext i; by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 8), partDeriv u j z * (c * v j) =
              c * ∑ j ∈ Finset.univ.erase 0, partDeriv u j z * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          rw [hsum]; ring
        · simp [hi] }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toF
      invFun := invF
      left_inv := fun v => by
        ext i; by_cases hi : i = 0
        · subst hi
          simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, PiLp.toLp_apply]
          have hexp : fderiv ℝ u z v = v 0 * partDeriv u 0 z +
              ∑ j ∈ Finset.univ.erase 0, partDeriv u j z * v j := by
            conv_lhs => rw [← sum_coord_smul v]
            rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8))]
            congr 1
            · simp [partDeriv]
            · apply Finset.sum_congr rfl; intro j _; simp [partDeriv, mul_comm]
          have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 8), partDeriv u j z *
              (if j = 0 then fderiv ℝ u z v else v j) =
              ∑ j ∈ Finset.univ.erase 0, partDeriv u j z * v j := by
            apply Finset.sum_congr rfl; intro j hj
            simp [Finset.ne_of_mem_erase hj]
          rw [hsum, hexp]
          field_simp [hz]; ring
        · simp [toF, invF, hi]
      right_inv := fun w => by
        ext i; by_cases hi : i = 0
        · subst hi
          simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, PiLp.toLp_apply]
          let v : E8 := WithLp.toLp 2 (fun j : Fin 8 =>
            if j = 0 then (w 0 - ∑ k ∈ Finset.univ.erase 0, partDeriv u k z * w k) / partDeriv u 0 z
            else w j)
          change fderiv ℝ u z v = w 0
          conv_lhs => rw [← sum_coord_smul v]
          rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8))]
          have h0 : fderiv ℝ u z (v 0 • e 0) = w 0 - ∑ k ∈ Finset.univ.erase 0, partDeriv u k z * w k := by
            simp only [map_smul, smul_eq_mul, v, PiLp.toLp_apply, ↓reduceIte]
            change ((w 0 - ∑ k ∈ Finset.univ.erase 0, partDeriv u k z * w k) / partDeriv u 0 z) *
              partDeriv u 0 z = _
            exact div_mul_cancel₀ _ hz
          have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin 8), fderiv ℝ u z (v j • e j) =
              ∑ k ∈ Finset.univ.erase 0, partDeriv u k z * w k := by
            apply Finset.sum_congr rfl; intro j hj
            have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
            simp only [map_smul, smul_eq_mul, v, PiLp.toLp_apply, if_neg hj0]
            change w j * partDeriv u j z = _; ring
          rw [h0, hrest]; ring
        · simp [toF, invF, hi] }

private lemma Phi_hasFDerivAt {u : E8 → ℝ} (hu : ContDiff ℝ 2 u) (z : E8)
    (hz : partDeriv u 0 z ≠ 0) :
    HasFDerivAt (Phi u) (dPhiEquiv u z hz : E8 →L[ℝ] E8) z := by
  have hd : HasFDerivAt u (fderiv ℝ u z) z := (hu.differentiable (by norm_num) z).hasFDerivAt
  have hpi : HasFDerivAt (fun x : E8 => fun i : Fin 8 => if i = 0 then u x else x i)
      (ContinuousLinearMap.pi fun i : Fin 8 =>
        if i = 0 then fderiv ℝ u z else (EuclideanSpace.proj i : E8 →L[ℝ] ℝ)) z := by
    rw [hasFDerivAt_pi]
    intro i
    by_cases hi : i = 0
    · simpa [hi] using hd
    · simpa [hi] using (EuclideanSpace.proj i : E8 →L[ℝ] ℝ).hasFDerivAt
  have hcomp := (EuclideanSpace.equiv (Fin 8) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp z hpi
  have hL : ((EuclideanSpace.equiv (Fin 8) ℝ).symm.toContinuousLinearEquiv : (Fin 8 → ℝ) →L[ℝ] E8).comp
      (ContinuousLinearMap.pi fun i : Fin 8 =>
        if i = 0 then fderiv ℝ u z else (EuclideanSpace.proj i : E8 →L[ℝ] ℝ)) =
      (dPhiEquiv u z hz : E8 →L[ℝ] E8) := by
    ext v i
    by_cases hi : i = 0 <;> simp [dPhiEquiv, hi]
  rw [hL] at hcomp
  exact hcomp

private lemma dPhiEquiv_symm_e0 (u : E8 → ℝ) (z : E8) (hz : partDeriv u 0 z ≠ 0) :
    (dPhiEquiv u z hz).symm (e 0) = (1 / partDeriv u 0 z) • e 0 := by
  apply (dPhiEquiv u z hz).injective
  rw [(dPhiEquiv u z hz).apply_symm_apply]
  ext i
  by_cases hi : i = 0
  · subst hi
    change (e 0) 0 = fderiv ℝ u z ((1 / partDeriv u 0 z) • e 0)
    rw [map_smul, smul_eq_mul, e_apply, if_pos rfl]
    change 1 = (1 / partDeriv u 0 z) * partDeriv u 0 z
    field_simp [hz]
  · simp [dPhiEquiv, hi, e_apply]

private lemma dPhiEquiv_symm_ei (u : E8 → ℝ) (z : E8) (hz : partDeriv u 0 z ≠ 0)
    {i : Fin 8} (hi : i ≠ 0) :
    (dPhiEquiv u z hz).symm (e i) = e i - (partDeriv u i z / partDeriv u 0 z) • e 0 := by
  apply (dPhiEquiv u z hz).injective
  rw [(dPhiEquiv u z hz).apply_symm_apply]
  ext j
  by_cases hj : j = 0
  · subst hj
    change (e i) 0 = fderiv ℝ u z (e i - (partDeriv u i z / partDeriv u 0 z) • e 0)
    rw [map_sub, map_smul, smul_eq_mul, e_apply, if_neg hi.symm]
    change 0 = partDeriv u i z - (partDeriv u i z / partDeriv u 0 z) * partDeriv u 0 z
    rw [div_mul_cancel₀ _ hz, sub_self]
  · simp [dPhiEquiv, hj, e_apply]

private noncomputable def Psi (u : E8 → ℝ) (w : E8) : E8 :=
  if h : ∃ z : E8, Phi u z = w then Classical.choose h else 0

private lemma Phi_Psi {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    {w : E8} (hw : w ∈ sliceStrip) : Phi u (Psi u w) = w := by
  have hex := Phi_surj_strip hu hpos hlim hw
  simp only [Psi, dif_pos hex]
  exact Classical.choose_spec hex

private lemma Psi_Phi {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (z : E8) : Psi u (Phi u z) = z := by
  have hex : ∃ z' : E8, Phi u z' = Phi u z := ⟨z, rfl⟩
  simp only [Psi, dif_pos hex]
  exact Phi_inj hu hpos (Classical.choose_spec hex)

private lemma u_Psi {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    {w : E8} (hw : w ∈ sliceStrip) : u (Psi u w) = w 0 := by
  have h := congrArg (fun v : E8 => v 0) (Phi_Psi hu hpos hlim hw)
  simpa [Phi] using h

private lemma Psi_hasFDerivAt_and_contDiffAt {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    {w : E8} (hw : w ∈ sliceStrip) :
    let z := Psi u w
    have hz : partDeriv u 0 z ≠ 0 := by
      have hp := hpos z
      rw [lineDeriv_eq_partDeriv (hu.differentiable (by norm_num))] at hp
      exact hp.ne'
    ContDiffAt ℝ 2 (Psi u) w ∧ HasFDerivAt (Psi u) ((dPhiEquiv u z hz).symm : E8 →L[ℝ] E8) w := by
  intro z hz
  have hΦz : Phi u z = w := Phi_Psi hu hpos hlim hw
  have hΦ_cd : ContDiffAt ℝ 2 (Phi u) z := (Phi_contDiff hu).contDiffAt
  have hΦ_fd : HasFDerivAt (Phi u) (dPhiEquiv u z hz : E8 →L[ℝ] E8) z := Phi_hasFDerivAt hu z hz
  let locInv := hΦ_cd.localInverse hΦ_fd (by norm_num)
  have hloc_cd : ContDiffAt ℝ 2 locInv w := hΦz ▸ hΦ_cd.to_localInverse hΦ_fd (by norm_num)
  have hPhi_strict : HasStrictFDerivAt (Phi u) (dPhiEquiv u z hz : E8 →L[ℝ] E8) z :=
    hΦ_cd.hasStrictFDerivAt' hΦ_fd (by norm_num)
  have hloc_right : ∀ᶠ y in 𝓝 w, Phi u (locInv y) = y :=
    hΦz ▸ hPhi_strict.eventually_right_inverse
  have heq_ev : Psi u =ᶠ[𝓝 w] locInv := by
    filter_upwards [hloc_right] with y hy
    have := Psi_Phi hu hpos (locInv y)
    rwa [hy] at this
  have hPsi_cd : ContDiffAt ℝ 2 (Psi u) w := hloc_cd.congr_of_eventuallyEq heq_ev
  have hloc_fd : HasFDerivAt locInv ((dPhiEquiv u z hz).symm : E8 →L[ℝ] E8) w := by
    have h1 := hPhi_strict.to_localInverse
    rw [hΦz] at h1
    exact h1.hasFDerivAt
  exact ⟨hPsi_cd, hloc_fd.congr_of_eventuallyEq heq_ev⟩

/-! ### Section 3: Calibration vector field A(x, y), scalar B(x, y), and pointwise PDE identity -/

private noncomputable def Z (u : E8 → ℝ) (x : E8) (y : ℝ) : E8 := Psi u (putY x y)

private noncomputable def calA (u : E8 → ℝ) (i : Fin 8) (x : E8) (y : ℝ) : ℝ :=
  partDeriv u i (Z u x y)

private noncomputable def calB (u : E8 → ℝ) (x : E8) (y : ℝ) : ℝ :=
  W y - (∑ j : Fin 8, (partDeriv u j (Z u x y)) ^ 2) / 2

private noncomputable def dCalA (u : E8 → ℝ) (i : Fin 8) (x : E8) (y : ℝ) : ℝ :=
  if i = 0 then 0
  else
    let z := Z u x y
    fderiv ℝ (fderiv ℝ u) z (e i) (e i) -
      (partDeriv u i z / partDeriv u 0 z) * fderiv ℝ (fderiv ℝ u) z (e 0) (e i)

private noncomputable def dCalB (u : E8 → ℝ) (x : E8) (y : ℝ) : ℝ :=
  let z := Z u x y
  (y ^ 3 - y) -
    (∑ j : Fin 8, partDeriv u j z * fderiv ℝ (fderiv ℝ u) z (e 0) (e j)) / partDeriv u 0 z

private lemma calA_hasDerivAt_axis {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    (i : Fin 8) (x : E8) (t : ℝ) {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    HasDerivAt (fun s : ℝ => calA u i (x + s • e i) y) (dCalA u i (x + t • e i) y) t := by
  by_cases hi : i = 0
  · subst hi
    simp only [dCalA, ↓reduceIte, calA, Z, putY_shift_zero]
    exact hasDerivAt_const t _
  · simp only [dCalA, if_neg hi]
    let x' := x + t • e i
    let w := putY x' y
    have hw : w ∈ sliceStrip := putY_mem_strip hy1 hy2
    have hΨ := Psi_hasFDerivAt_and_contDiffAt hu hpos hlim hw
    have hlin : HasDerivAt (fun s : ℝ => putY (x + s • e i) y) (e i) t := by
      have heq : (fun s : ℝ => putY (x + s • e i) y) = fun s => putY x y + s • e i := by
        funext s; exact putY_shift_ne x s y hi
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const (e i)).const_add (putY x y)
    have hZ_d : HasDerivAt (fun s : ℝ => Z u (x + s • e i) y)
        (e i - (partDeriv u i (Z u x' y) / partDeriv u 0 (Z u x' y)) • e 0) t := by
      have h1 := hΨ.2.comp_hasDerivAt t hlin
      refine h1.congr_deriv ?_
      exact dPhiEquiv_symm_ei u (Z u x' y) _ hi
    have hpart_fd : HasFDerivAt (partDeriv u i)
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ u) (Z u x' y))) (Z u x' y) := by
      have hf1 : Differentiable ℝ (fderiv ℝ u) :=
        (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp (Z u x' y) (hf1 _).hasFDerivAt
    have hcomp := hpart_fd.comp_hasDerivAt t hZ_d
    simpa [calA, x', Function.comp_def, map_sub, map_smul, smul_eq_mul] using hcomp

private lemma calB_hasDerivAt_y {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    (x : E8) {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    HasDerivAt (fun s : ℝ => calB u x s) (dCalB u x y) y := by
  have hw : putY x y ∈ sliceStrip := putY_mem_strip hy1 hy2
  have hΨ := Psi_hasFDerivAt_and_contDiffAt hu hpos hlim hw
  have hlin : HasDerivAt (fun s : ℝ => putY x s) (e 0) y := by
    have heq : (fun s : ℝ => putY x s) = fun s => putY x 0 + s • e 0 := by
      funext s; simpa using putY_add_y x 0 s
    rw [heq]
    simpa using ((hasDerivAt_id y).smul_const (e 0)).const_add (putY x 0)
  have hZ_d : HasDerivAt (fun s : ℝ => Z u x s) ((1 / partDeriv u 0 (Z u x y)) • e 0) y := by
    have h1 := hΨ.2.comp_hasDerivAt y hlin
    simpa [Z, Function.comp_def, dPhiEquiv_symm_e0] using h1
  have hW : HasDerivAt W (y ^ 3 - y) y := by
    have h1 := (((hasDerivAt_pow 2 y).const_sub 1).pow 2).div_const 4
    refine h1.congr_deriv ?_
    ring
  have hterm : ∀ j : Fin 8, HasDerivAt (fun s : ℝ => (partDeriv u j (Z u x s)) ^ 2)
      (2 * partDeriv u j (Z u x y) * ((1 / partDeriv u 0 (Z u x y)) *
        fderiv ℝ (fderiv ℝ u) (Z u x y) (e 0) (e j))) y := by
    intro j
    have hf1 : Differentiable ℝ (fderiv ℝ u) :=
      (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
    have hp : HasFDerivAt (partDeriv u j)
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ u) (Z u x y))) (Z u x y) :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp _ (hf1 _).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ => partDeriv u j (Z u x s))
        (((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ u) (Z u x y)))
          ((1 / partDeriv u 0 (Z u x y)) • e 0)) y :=
      hp.comp_hasDerivAt y hZ_d
    have h1 := hc.pow 2
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, pow_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      map_smul, smul_eq_mul]
    ring
  have hsum := (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) => hterm j).div_const 2
  have hsub := hW.sub hsum
  refine hsub.congr_deriv ?_
  unfold dCalB
  dsimp only
  congr 1
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma sum_dCalA_eq_dCalB {u : E8 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    (x : E8) {y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    ∑ i : Fin 8, dCalA u i x y = dCalB u x y := by
  let z := Z u x y
  have huzu : u z = y := by
    have h := u_Psi hu.regular hpos hlim (putY_mem_strip (x := x) hy1 hy2)
    simpa [z, Z, putY_apply_zero] using h
  have hp0 : partDeriv u 0 z ≠ 0 := by
    have hp := hpos z
    rw [lineDeriv_eq_partDeriv (hu.regular.differentiable (by norm_num))] at hp
    exact hp.ne'
  have hsol : (∑ i : Fin 8, fderiv ℝ (fderiv ℝ u) z (e i) (e i)) + y - y ^ 3 = 0 := by
    have := hu.solution z
    rwa [laplacian_eq_sum_snd z, huzu] at this
  have hlhs : ∑ i : Fin 8, dCalA u i x y =
      (∑ i ∈ Finset.univ.erase (0 : Fin 8), fderiv ℝ (fderiv ℝ u) z (e i) (e i)) -
      (∑ i ∈ Finset.univ.erase (0 : Fin 8),
        partDeriv u i z * fderiv ℝ (fderiv ℝ u) z (e 0) (e i)) / partDeriv u 0 z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8))]
    have h0 : dCalA u 0 x y = 0 := by simp [dCalA]
    rw [h0, zero_add]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 8), dCalA u i x y =
        ∑ i ∈ Finset.univ.erase (0 : Fin 8), (fderiv ℝ (fderiv ℝ u) z (e i) (e i) -
          (partDeriv u i z * fderiv ℝ (fderiv ℝ u) z (e 0) (e i)) / partDeriv u 0 z) := by
      apply Finset.sum_congr rfl; intro i hi
      simp only [dCalA, if_neg (Finset.ne_of_mem_erase hi), z]
      ring
    rw [hrest, Finset.sum_sub_distrib, Finset.sum_div]
  have hrhs : dCalB u x y = (y ^ 3 - y) -
      fderiv ℝ (fderiv ℝ u) z (e 0) (e 0) -
      (∑ j ∈ Finset.univ.erase (0 : Fin 8),
        partDeriv u j z * fderiv ℝ (fderiv ℝ u) z (e 0) (e j)) / partDeriv u 0 z := by
    dsimp [dCalB]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8)), add_div,
      mul_div_cancel_left₀ _ hp0]
    ring
  have hlap : ∑ i : Fin 8, fderiv ℝ (fderiv ℝ u) z (e i) (e i) =
      fderiv ℝ (fderiv ℝ u) z (e 0) (e 0) +
      ∑ i ∈ Finset.univ.erase (0 : Fin 8), fderiv ℝ (fderiv ℝ u) z (e i) (e i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8))).symm
  rw [hlhs, hrhs]
  linarith

/-! ### Section 4: Continuity of Z, calA, dCalA, and 1D Leibniz rule for variable-limit integrals -/

private lemma Z_continuousOn {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1))) :
    ContinuousOn (fun p : E8 × ℝ => Z u p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  intro ⟨x, y⟩ ⟨_, hy1, hy2⟩
  have hw := putY_mem_strip (x := x) hy1 hy2
  have hΨ := (Psi_hasFDerivAt_and_contDiffAt hu hpos hlim hw).1.continuousAt
  have hput : Continuous (fun p : E8 × ℝ => putY p.1 p.2) := by
    have h1 : Continuous (fun p : E8 × ℝ => fun i : Fin 8 => if i = 0 then p.2 else p.1 i) :=
      continuous_pi fun i => by
        by_cases hi : i = 0
        · simp only [if_pos hi]; exact continuous_snd
        · simp only [if_neg hi]; exact (EuclideanSpace.proj i : E8 →L[ℝ] ℝ).continuous.comp continuous_fst
    exact (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous.comp h1
  exact (hΨ.comp (f := fun p : E8 × ℝ => putY p.1 p.2) (hput.continuousAt (x := (x, y)))).continuousWithinAt

private lemma calA_continuousOn {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1))) (i : Fin 8) :
    ContinuousOn (fun p : E8 × ℝ => calA u i p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  have hpart : Continuous (partDeriv u i) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      ((hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous)
  exact hpart.comp_continuousOn (Z_continuousOn hu hpos hlim)

private lemma dCalA_continuousOn {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1))) (i : Fin 8) :
    ContinuousOn (fun p : E8 × ℝ => dCalA u i p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  by_cases hi : i = 0
  · subst hi; simp only [dCalA, ↓reduceIte]; exact continuousOn_const
  · have hZ := Z_continuousOn hu hpos hlim
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ u)) := by
      have hcd1 : ContDiff ℝ 1 (fderiv ℝ u) :=
        hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact (hcd1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have hH : ∀ a b : Fin 8, Continuous (fun z : E8 => fderiv ℝ (fderiv ℝ u) z (e a) (e b)) := fun a b =>
      (ContinuousLinearMap.apply ℝ ℝ (e b)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E8 →L[ℝ] ℝ) (e a)).continuous.comp hfd2)
    have hp : ∀ a : Fin 8, Continuous (partDeriv u a) := fun a =>
      (ContinuousLinearMap.apply ℝ ℝ (e a)).continuous.comp
        ((hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous)
    have hne : ∀ p ∈ (Set.univ : Set E8) ×ˢ Set.Ioo (-1 : ℝ) 1, partDeriv u 0 (Z u p.1 p.2) ≠ 0 := by
      intro p _
      have h1 := hpos (Z u p.1 p.2)
      rw [lineDeriv_eq_partDeriv (hu.differentiable (by norm_num))] at h1
      exact h1.ne'
    have h1 := (hH i i).comp_continuousOn hZ
    have h2 := ((hp i).comp_continuousOn hZ).div ((hp 0).comp_continuousOn hZ) hne
    have h3 := (hH 0 i).comp_continuousOn hZ
    have h4 : ContinuousOn (fun p : E8 × ℝ =>
        fderiv ℝ (fderiv ℝ u) (Z u p.1 p.2) (e i) (e i) -
          (partDeriv u i (Z u p.1 p.2) / partDeriv u 0 (Z u p.1 p.2)) *
            fderiv ℝ (fderiv ℝ u) (Z u p.1 p.2) (e 0) (e i)) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      h1.sub (h2.mul h3)
    simpa only [dCalA, if_neg hi] using h4

private lemma dCalB_continuousOn {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1))) :
    ContinuousOn (fun p : E8 × ℝ => dCalB u p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  have hZ := Z_continuousOn hu hpos hlim
  have hfd2 : Continuous (fderiv ℝ (fderiv ℝ u)) := by
    have hcd1 : ContDiff ℝ 1 (fderiv ℝ u) :=
      hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (hcd1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hH : ∀ a b : Fin 8, Continuous (fun z : E8 => fderiv ℝ (fderiv ℝ u) z (e a) (e b)) := fun a b =>
    (ContinuousLinearMap.apply ℝ ℝ (e b)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E8 →L[ℝ] ℝ) (e a)).continuous.comp hfd2)
  have hp : ∀ a : Fin 8, Continuous (partDeriv u a) := fun a =>
    (ContinuousLinearMap.apply ℝ ℝ (e a)).continuous.comp
      ((hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous)
  have hne : ∀ p ∈ (Set.univ : Set E8) ×ˢ Set.Ioo (-1 : ℝ) 1, partDeriv u 0 (Z u p.1 p.2) ≠ 0 := by
    intro p _
    have h1 := hpos (Z u p.1 p.2)
    rw [lineDeriv_eq_partDeriv (hu.differentiable (by norm_num))] at h1
    exact h1.ne'
  have hpoly : ContinuousOn (fun p : E8 × ℝ => p.2 ^ 3 - p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
    ((continuous_snd.pow 3).sub continuous_snd).continuousOn
  have hsum : ContinuousOn (fun p : E8 × ℝ => ∑ j : Fin 8,
      partDeriv u j (Z u p.1 p.2) * fderiv ℝ (fderiv ℝ u) (Z u p.1 p.2) (e 0) (e j))
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
    continuousOn_finset_sum _ fun j _ =>
      ((hp j).comp_continuousOn hZ).mul ((hH 0 j).comp_continuousOn hZ)
  exact hpoly.sub (hsum.div ((hp 0).comp_continuousOn hZ) hne)

/-- 1D Leibniz rule for `s ↦ ∫ y in 0..b s, G s y` when `G, ∂_s G` are continuous on `ℝ × (-1, 1)`. -/
private lemma hasDerivAt_integral_upper {G G' : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {s₀ b' : ℝ}
    (hb : HasDerivAt b b' s₀) (hb_range : ∀ s, -1 < b s ∧ b s < 1)
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
    (hG'_cont : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
    (hG_deriv : ∀ s y, -1 < y → y < 1 → HasDerivAt (fun r => G r y) (G' s y) s) :
    HasDerivAt (fun s => ∫ y in (0 : ℝ)..b s, G s y)
      (G s₀ (b s₀) * b' + ∫ y in (0 : ℝ)..b s₀, G' s₀ y) s₀ := by
  let b₀ := b s₀
  have hb₀1 : -1 < b₀ := (hb_range s₀).1
  have hb₀2 : b₀ < 1 := (hb_range s₀).2
  -- Pick a compact subinterval [c₁, c₂] ⊂ (-1, 1) containing 0 and a neighborhood of b₀
  let δ : ℝ := min ((b₀ + 1) / 2) ((1 - b₀) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let c₁ : ℝ := min 0 (b₀ - δ)
  let c₂ : ℝ := max 0 (b₀ + δ)
  have hc₁ : -1 < c₁ := lt_min (by norm_num) (by have := min_le_left ((b₀ + 1) / 2) ((1 - b₀) / 2); linarith)
  have hc₂ : c₂ < 1 := max_lt (by norm_num) (by have := min_le_right ((b₀ + 1) / 2) ((1 - b₀) / 2); linarith)
  have hsub_K : Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc c₁ c₂ ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨_, hy1, hy2⟩
    exact ⟨trivial, lt_of_lt_of_le hc₁ hy1, lt_of_le_of_lt hy2 hc₂⟩
  have hK_comp : IsCompact (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc c₁ c₂) :=
    isCompact_Icc.prod isCompact_Icc
  have hG'_on_K : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc c₁ c₂) :=
    hG'_cont.mono hsub_K
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG'_on_K
  -- Part 1: fixed upper limit b₀
  have hpart1 : HasDerivAt (fun s => ∫ y in (0 : ℝ)..b₀, G s y) (∫ y in (0 : ℝ)..b₀, G' s₀ y) s₀ := by
    have hmem_nhds : Set.Ioo (s₀ - 1) (s₀ + 1) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hsub_uIcc : Set.uIcc (0 : ℝ) b₀ ⊆ Set.Icc c₁ c₂ := by
      intro y hy
      rw [Set.mem_uIcc] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_trans (by linarith) (le_max_right _ _))⟩
      · exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans h2 (le_max_left _ _)⟩
    have hsub_uIoc : Set.uIoc (0 : ℝ) b₀ ⊆ Set.Icc c₁ c₂ := Set.uIoc_subset_uIcc.trans hsub_uIcc
    have hG_cont_s : ∀ s ∈ Set.Ioo (s₀ - 1) (s₀ + 1), ContinuousOn (G s) (Set.uIcc 0 b₀) := fun s hs y hy => by
      have hp : (s, y) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := hsub_K ⟨⟨hs.1.le, hs.2.le⟩, hsub_uIcc hy⟩
      have h1 : ContinuousAt (fun r => (s, r)) y := (continuous_const.prodMk continuous_id).continuousAt
      exact (hG_cont.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)).comp h1 |>.continuousWithinAt
    have hG_int : ∀ s ∈ Set.Ioo (s₀ - 1) (s₀ + 1), IntervalIntegrable (G s) volume 0 b₀ := fun s hs =>
      (hG_cont_s s hs).intervalIntegrable
    have hG'_int : ContinuousOn (G' s₀) (Set.uIcc 0 b₀) := fun y hy => by
      have hp : (s₀, y) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
        hsub_K ⟨⟨by linarith, by linarith⟩, hsub_uIcc hy⟩
      have h1 : ContinuousAt (fun r => (s₀, r)) y := (continuous_const.prodMk continuous_id).continuousAt
      exact (hG'_cont.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)).comp h1 |>.continuousWithinAt
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := 0) (b := b₀) (bound := fun _ => max M 0)
      (F := G) (F' := G') (x₀ := s₀) (s := Set.Ioo (s₀ - 1) (s₀ + 1)) hmem_nhds
      (by
        filter_upwards [hmem_nhds] with s hs
        exact ((hG_cont_s s hs).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (hG_int s₀ ⟨by linarith, by linarith⟩)
      ((hG'_int.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun y hy s hs => by
        have h1 := hM (s, y) ⟨⟨hs.1.le, hs.2.le⟩, hsub_uIoc hy⟩
        exact le_trans h1 (le_max_left _ _))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun y hy s _ => by
        have hyc := hsub_uIoc hy
        exact hG_deriv s y (lt_of_lt_of_le hc₁ hyc.1) (lt_of_le_of_lt hyc.2 hc₂))
    exact hres.2
  -- Part 2: variable limit part (∫ y in b₀..b s, G s₀ y)
  have hG0_cont : ContinuousOn (G s₀) (Set.Icc c₁ c₂) := fun y hy => by
    have hp : (s₀, y) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := hsub_K ⟨⟨by linarith, by linarith⟩, hy⟩
    have h1 : ContinuousAt (fun r => (s₀, r)) y := (continuous_const.prodMk continuous_id).continuousAt
    exact (hG_cont.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)).comp h1 |>.continuousWithinAt
  have hpart2 : HasDerivAt (fun s => ∫ y in b₀..b s, G s₀ y) (G s₀ b₀ * b') s₀ := by
    have hright : HasDerivAt (fun t => ∫ y in b₀..t, G s₀ y) (G s₀ b₀) b₀ := by
      have hc1_lt : c₁ < b₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hb0_lt : b₀ < c₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hG0_at : ContinuousAt (G s₀) b₀ := hG0_cont.continuousAt (Icc_mem_nhds hc1_lt hb0_lt)
      exact intervalIntegral.integral_hasDerivAt_right (by simp)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun y hy => hG0_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)) b₀ ⟨hc1_lt, hb0_lt⟩) hG0_at
    exact hright.comp s₀ hb
  -- Part 3: remainder R(s) = ∫ y in b₀..b s, (G s y - G s₀ y) has derivative 0 at s₀
  have hpart3 : HasDerivAt (fun s => ∫ y in b₀..b s, (G s y - G s₀ y)) 0 s₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hG_at : ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (s₀, b₀) :=
      hG_cont.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hb₀1, hb₀2⟩)
    -- Choose ε' > 0 so that ε' * (|b'| + 1) ≤ c
    let ε' : ℝ := c / (|b'| + 1)
    have hε' : 0 < ε' := div_pos hc (by positivity)
    have hcont_ball : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, b₀), |G p.1 p.2 - G s₀ b₀| < ε' / 2 := by
      have := hG_at.eventually (Metric.ball_mem_nhds (G s₀ b₀) (half_pos hε'))
      filter_upwards [this] with p hp
      simpa [Real.dist_eq] using hp
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hcont_ball
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hcont_ball
    have hp1' : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), p1 (s₀ + h) :=
      (show ContinuousAt (fun h : ℝ => s₀ + h) 0 from continuousAt_const.add continuousAt_id).tendsto.eventually
        (by simpa using hp1)
    have hb_cont : ContinuousAt b s₀ := hb.continuousAt
    have hp2_mem : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), Set.uIcc b₀ (b (s₀ + h)) ⊆ {y | p2 y ∧ y ∈ Set.Ioo (-1 : ℝ) 1} := by
      have hp2_nhds : {y | p2 y ∧ y ∈ Set.Ioo (-1 : ℝ) 1} ∈ 𝓝 b₀ :=
        Filter.inter_mem hp2 (isOpen_Ioo.mem_nhds ⟨hb₀1, hb₀2⟩)
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hp2_nhds
      have hclose : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |b (s₀ + h) - b₀| < η := by
        have hcomp_c : ContinuousAt (fun h : ℝ => b (s₀ + h)) 0 :=
          (by simpa using hb_cont : ContinuousAt b (s₀ + 0)).comp
            (continuousAt_const.add continuousAt_id)
        have := hcomp_c.tendsto (by simpa [b₀] using Metric.ball_mem_nhds b₀ hη)
        filter_upwards [this] with h hh
        simpa [Real.dist_eq] using hh
      filter_upwards [hclose] with h hh y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Set.mem_uIcc] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self (b (s₀ + h) - b₀)]
      · rw [abs_of_nonpos (by linarith)]; linarith [neg_le_abs (b (s₀ + h) - b₀)]
    have hb_lip : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |b (s₀ + h) - b₀| ≤ (|b'| + 1) * |h| := by
      have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hb)
      have h1 := Asymptotics.isLittleO_iff.mp hlo (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [h1] with h hh
      simp only [Real.norm_eq_abs, one_mul, smul_eq_mul, b₀] at hh ⊢
      have htri : |b (s₀ + h) - b s₀| ≤ |b (s₀ + h) - b s₀ - h * b'| + |h * b'| := by
        have := abs_add_le (b (s₀ + h) - b s₀ - h * b') (h * b')
        simpa using this
      rw [abs_mul, mul_comm |h| |b'|] at htri
      linarith
    have hp1_zero : p1 s₀ := mem_of_mem_nhds hp1
    filter_upwards [hp1', hp2_mem, hb_lip] with h hp1h hp2h hbl
    simp only [add_zero, b₀, intervalIntegral.integral_same, sub_zero, smul_zero, Real.norm_eq_abs]
    have hbound : ∀ y ∈ Set.uIoc b₀ (b (s₀ + h)), ‖G (s₀ + h) y - G s₀ y‖ ≤ ε' := by
      intro y hy
      have hy' := hp2h (Set.uIoc_subset_uIcc hy)
      have h1 : |G (s₀ + h) y - G s₀ b₀| < ε' / 2 := hp12 hp1h hy'.1
      have h2 : |G s₀ y - G s₀ b₀| < ε' / 2 := hp12 hp1_zero hy'.1
      rw [Real.norm_eq_abs]
      have htri := abs_sub_le (G (s₀ + h) y) (G s₀ b₀) (G s₀ y)
      rw [abs_sub_comm (G s₀ b₀)] at htri
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ y in b s₀..b (s₀ + h), (G (s₀ + h) y - G s₀ y)|
        ≤ ε' * |b (s₀ + h) - b s₀| := hnorm
      _ ≤ ε' * ((|b'| + 1) * |h|) := mul_le_mul_of_nonneg_left hbl hε'.le
      _ = c * |h| := by dsimp [ε']; field_simp [show |b'| + 1 ≠ 0 by positivity]
  -- Combine Parts 1, 2, 3
  have hsum := (hpart2.add hpart1).add hpart3
  have heq : (fun s => (∫ y in b₀..b s, G s₀ y) + (∫ y in (0 : ℝ)..b₀, G s y) +
      (∫ y in b₀..b s, (G s y - G s₀ y))) =ᶠ[𝓝 s₀] (fun s => ∫ y in (0 : ℝ)..b s, G s y) := by
    filter_upwards with s
    have hGs_int : ∀ a₁ a₂, -1 < a₁ → a₁ < 1 → -1 < a₂ → a₂ < 1 →
        IntervalIntegrable (G s) volume a₁ a₂ := fun a₁ a₂ ha1 ha1' ha2 ha2' => by
      have hcont : ContinuousOn (G s) (Set.uIcc a₁ a₂) := fun y hy => by
        rw [Set.mem_uIcc] at hy
        have hy1 : -1 < y := by rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hy2 : y < 1 := by rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        have h1 : ContinuousAt (fun r => (s, r)) y := (continuous_const.prodMk continuous_id).continuousAt
        exact (hG_cont.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy1, hy2⟩)).comp h1
          |>.continuousWithinAt
      exact hcont.intervalIntegrable
    have hG0_int : ∀ a₁ a₂, -1 < a₁ → a₁ < 1 → -1 < a₂ → a₂ < 1 →
        IntervalIntegrable (G s₀) volume a₁ a₂ := fun a₁ a₂ ha1 ha1' ha2 ha2' => by
      have hcont : ContinuousOn (G s₀) (Set.uIcc a₁ a₂) := fun y hy => by
        rw [Set.mem_uIcc] at hy
        have hy1 : -1 < y := by rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hy2 : y < 1 := by rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        have h1 : ContinuousAt (fun r => (s₀, r)) y := (continuous_const.prodMk continuous_id).continuousAt
        exact (hG_cont.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy1, hy2⟩)).comp h1
          |>.continuousWithinAt
      exact hcont.intervalIntegrable
    have h1 := intervalIntegral.integral_sub
      (hGs_int b₀ (b s) hb₀1 hb₀2 (hb_range s).1 (hb_range s).2)
      (hG0_int b₀ (b s) hb₀1 hb₀2 (hb_range s).1 (hb_range s).2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hGs_int 0 b₀ (by norm_num) (by norm_num) hb₀1 hb₀2)
      (hGs_int b₀ (b s) hb₀1 hb₀2 (hb_range s).1 (hb_range s).2)
    linarith
  simpa using hsum.congr_of_eventuallyEq heq.symm

/-! ### Section 5: Fubini + 1D FTC on the cube [-R, R]^8 => integral of div F is 0 -/

private def cube (R : ℝ) : Set E8 := {x : E8 | ∀ j : Fin 8, x j ∈ Set.Icc (-R) R}

private lemma ball_subset_cube {R : ℝ} (hR : 0 < R) : Metric.ball (0 : E8) R ⊆ cube R := by
  intro x hx j
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h1 : |x j| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  exact ⟨by linarith [neg_le_abs (x j)], by linarith [le_abs_self (x j)]⟩

private lemma cube_subset_closedBall {R : ℝ} (hR : 0 < R) :
    cube R ⊆ Metric.closedBall (0 : E8) (3 * R) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (3 * R) ^ 2 := by
    rw [norm_sq_eq_sum_coords]
    have hle : ∀ j : Fin 8, (x j) ^ 2 ≤ R ^ 2 := fun j => by
      have ⟨h1, h2⟩ := hx j
      nlinarith
    calc ∑ j : Fin 8, (x j) ^ 2 ≤ ∑ _j : Fin 8, R ^ 2 := Finset.sum_le_sum fun j _ => hle j
      _ = 8 * R ^ 2 := by simp
      _ ≤ (3 * R) ^ 2 := by nlinarith
  nlinarith [norm_nonneg x]

private lemma cube_measurableSet (R : ℝ) : MeasurableSet (cube R) := by
  have heq : cube R = ⋂ j : Fin 8, (fun x : E8 => x j) ⁻¹' Set.Icc (-R) R := by
    ext x; simp [cube]
  rw [heq]
  exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (EuclideanSpace.proj j).continuous.measurable

private lemma integral_cube_partial_eq_zero {R : ℝ} (hR : 0 < R) (i : Fin 8)
    {F dF : E8 → ℝ}
    (hdF_cont : Continuous dF)
    (hderiv : ∀ x : E8, HasDerivAt (fun t : ℝ => F (x + t • e i)) (dF x) 0)
    (hzero : ∀ x ∈ cube R, R ≤ ‖x‖ → F x = 0) :
    ∫ x in cube R, dF x = 0 := by
  -- Transport from E8 to (Fin 8 → ℝ) via WithLp.toLp 2, then split off coordinate i
  let mpLp : MeasurePreserving (WithLp.toLp 2 : (Fin 8 → ℝ) → E8) volume volume :=
    PiLp.volume_preserving_toLp (Fin 8)
  let eqLp : (Fin 8 → ℝ) ≃ᵐ E8 := MeasurableEquiv.toLp 2 (Fin 8 → ℝ)
  have hmpLp : MeasurePreserving eqLp volume volume := mpLp
  let cubePi : Set (Fin 8 → ℝ) := Set.univ.pi (fun _ : Fin 8 => Set.Icc (-R) R)
  have hind : (cube R).indicator dF ∘ eqLp = cubePi.indicator (dF ∘ eqLp) := by
    funext y
    by_cases hy : y ∈ cubePi
    · have hmem : eqLp y ∈ cube R := fun j => hy j trivial
      simp [Set.indicator_of_mem, hy, hmem]
    · have hmem : eqLp y ∉ cube R := fun h => hy (fun j _ => h j)
      simp [Set.indicator_of_notMem, hy, hmem]
  rw [← MeasureTheory.integral_indicator (cube_measurableSet R)]
  rw [← hmpLp.integral_comp' ((cube R).indicator dF)]
  change ∫ y : Fin 8 → ℝ, ((cube R).indicator dF ∘ eqLp) y = 0
  rw [hind]
  -- Split off coordinate i using volume_preserving_piFinSuccAbove
  let eSplit : (Fin 8 → ℝ) ≃ᵐ ℝ × (Fin 7 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) i
  have hmpSplit : MeasurePreserving eSplit volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 8 => ℝ) i
  have hmpSymm : MeasurePreserving eSplit.symm volume volume := hmpSplit.symm
  rw [← hmpSymm.integral_comp' (cubePi.indicator (dF ∘ eqLp))]
  -- Apply Fubini
  have hint_prod : Integrable (fun p : ℝ × (Fin 7 → ℝ) =>
      cubePi.indicator (dF ∘ eqLp) (eSplit.symm p)) (volume.prod volume) := by
    have hcomp_set : IsCompact (cubePi) := isCompact_univ_pi fun _ => isCompact_Icc
    have hcont : Continuous (dF ∘ eqLp) := hdF_cont.comp (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous
    have hint_pi : Integrable (cubePi.indicator (dF ∘ eqLp)) volume :=
      (hcont.continuousOn.integrableOn_compact hcomp_set).integrable_indicator
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    exact hmpSymm.integrable_comp_emb eSplit.symm.measurableEmbedding |>.mpr hint_pi
  rw [show (volume : Measure (ℝ × (Fin 7 → ℝ))) = volume.prod volume from rfl]
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  -- Inner integral in t ∈ [-R, R] is 0 by 1D FTC!
  apply MeasureTheory.integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun y' => ?_
  dsimp only [Pi.zero_apply]
  by_cases hy' : ∀ k : Fin 7, y' k ∈ Set.Icc (-R) R
  · have hinner_eq : (fun t : ℝ => cubePi.indicator (dF ∘ eqLp) (eSplit.symm (t, y'))) =
        (Set.Icc (-R) R).indicator (fun t => dF (eqLp (eSplit.symm (t, y')))) := by
      funext t
      by_cases ht : t ∈ Set.Icc (-R) R
      · have hmem : eSplit.symm (t, y') ∈ cubePi := by
          intro j _
          change Fin.insertNth (α := fun _ => ℝ) i t y' j ∈ Set.Icc (-R) R
          by_cases hj : j = i
          · subst hj; simpa using ht
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using hy' k
        simp [Set.indicator_of_mem, ht, hmem]
      · have hnot : eSplit.symm (t, y') ∉ cubePi := fun h => by
          have := h i trivial
          change Fin.insertNth (α := fun _ => ℝ) i t y' i ∈ Set.Icc (-R) R at this
          simp only [Fin.insertNth_apply_same] at this
          exact ht this
        simp [Set.indicator_of_notMem, ht, hnot]
    rw [hinner_eq, MeasureTheory.integral_indicator measurableSet_Icc]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    let x0 : E8 := eqLp (eSplit.symm (0, y'))
    have hshift : ∀ t : ℝ, eqLp (eSplit.symm (t, y')) = x0 + t • e i := by
      intro t; ext j
      change Fin.insertNth (α := fun _ => ℝ) i t y' j = Fin.insertNth (α := fun _ => ℝ) i 0 y' j + t * (e i) j
      by_cases hj : j = i
      · subst hj; simp [e_apply]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e_apply, (i.succAbove_ne k)]
    have hftc : ∀ t ∈ Set.uIcc (-R) R,
        HasDerivAt (fun s => F (x0 + s • e i)) (dF (x0 + t • e i)) t := fun t _ => by
      have h1 : HasDerivAt (fun r : ℝ => F ((x0 + t • e i) + r • e i)) (dF (x0 + t • e i)) (t - t) := by
        simpa using hderiv (x0 + t • e i)
      have heq : (fun s : ℝ => F (x0 + s • e i)) = (fun s : ℝ => F ((x0 + t • e i) + (s - t) • e i)) := by
        funext s; congr 1; rw [sub_smul]; abel
      rw [heq]
      exact h1.comp_sub_const t t
    have hcont_t : Continuous (fun t : ℝ => dF (x0 + t • e i)) :=
      hdF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hEqInt : ∫ t in (-R)..R, dF (eqLp (eSplit.symm (t, y'))) =
        ∫ t in (-R)..R, dF (x0 + t • e i) := by
      apply intervalIntegral.integral_congr; intro t _; dsimp only; rw [hshift t]
    rw [hEqInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hcont_t.intervalIntegrable (-R) R)]
    have hF_R : F (x0 + R • e i) = 0 := by
      have hmemR : x0 + R • e i ∈ cube R := by
        rw [← hshift R]
        intro j
        change Fin.insertNth (α := fun _ => ℝ) i R y' j ∈ Set.Icc (-R) R
        by_cases hj : j = i
        · subst hj; simp [show -R ≤ R by linarith]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using hy' k
      apply hzero _ hmemR
      have hcoord : (x0 + R • e i) i = R := by
        rw [← hshift R]; change Fin.insertNth (α := fun _ => ℝ) i R y' i = R; simp
      have h1 : |(x0 + R • e i) i| ≤ ‖x0 + R • e i‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x0 + R • e i) i
      rw [hcoord] at h1
      linarith [le_abs_self R]
    have hF_negR : F (x0 + (-R) • e i) = 0 := by
      have hmemNegR : x0 + (-R) • e i ∈ cube R := by
        rw [← hshift (-R)]
        intro j
        change Fin.insertNth (α := fun _ => ℝ) i (-R) y' j ∈ Set.Icc (-R) R
        by_cases hj : j = i
        · subst hj; simp [show -R ≤ R by linarith]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using hy' k
      apply hzero _ hmemNegR
      have hcoord : (x0 + (-R) • e i) i = -R := by
        rw [← hshift (-R)]; change Fin.insertNth (α := fun _ => ℝ) i (-R) y' i = -R; simp
      have h1 : |(x0 + (-R) • e i) i| ≤ ‖x0 + (-R) • e i‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x0 + (-R) • e i) i
      rw [hcoord, abs_neg] at h1
      linarith [le_abs_self R]
    rw [hF_R, hF_negR, sub_self]
  · push_neg at hy'
    obtain ⟨k, hk⟩ := hy'
    have h0 : ∀ t : ℝ, cubePi.indicator (dF ∘ eqLp) (eSplit.symm (t, y')) = 0 := by
      intro t
      have hnot : eSplit.symm (t, y') ∉ cubePi := fun h => by
        have := h (i.succAbove k) trivial
        change Fin.insertNth (α := fun _ => ℝ) i t y' (i.succAbove k) ∈ Set.Icc (-R) R at this
        simp only [Fin.insertNth_apply_succAbove] at this
        exact hk this
      simp [Set.indicator_of_notMem, hnot]
    simp [h0]

/-! ### Section 6: Calibration inequality for any C^1 perturbation taking values strictly in (-1, 1) -/

set_option maxHeartbeats 800000 in
private lemma energy_le_of_in_strip {u : E8 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : E8,
      Tendsto (fun t : ℝ => u (x + t • e 0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e 0)) atBot (𝓝 (-1)))
    {R : ℝ} (hR : 0 < R) {v : E8 → ℝ} (hv_cd : ContDiff ℝ 1 v)
    (hv_range : ∀ x : E8, -1 < v x ∧ v x < 1)
    (hv_eq : ∀ x : E8, R ≤ ‖x‖ → ‖x‖ < 4 * R → v x = u x) :
    ∫ x in Metric.ball (0 : E8) R, energyDens u x ≤
      ∫ x in Metric.ball (0 : E8) R, energyDens v x := by
  have hu_r := u_bounds hu.regular hpos hlim
  have hu_diff : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ v := hv_cd.differentiable (by norm_num)
  let F (i : Fin 8) (x : E8) : ℝ := ∫ y in u x..v x, calA u i x y
  let dF (i : Fin 8) (x : E8) : ℝ :=
    calA u i x (v x) * partDeriv v i x - calA u i x (u x) * partDeriv u i x +
      ∫ y in u x..v x, dCalA u i x y
  -- Helper: interval integrability of calA and dCalA on [a, b] ⊂ (-1, 1)
  have hcalA_int : ∀ i x a b, -1 < a → a < 1 → -1 < b → b < 1 →
      IntervalIntegrable (calA u i x) volume a b := fun i x a b ha1 ha2 hb1 hb2 => by
    have hcont : ContinuousOn (calA u i x) (Set.uIcc a b) := fun y hy => by
      rw [Set.mem_uIcc] at hy
      have hy1 : -1 < y := by rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hy2 : y < 1 := by rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      have h1 : ContinuousAt (fun r : ℝ => (x, r)) y := (continuous_const.prodMk continuous_id).continuousAt
      exact ((calA_continuousOn hu.regular hpos hlim i).continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy1, hy2⟩)).comp h1 |>.continuousWithinAt
    exact hcont.intervalIntegrable
  have hdCalA_int : ∀ i x a b, -1 < a → a < 1 → -1 < b → b < 1 →
      IntervalIntegrable (dCalA u i x) volume a b := fun i x a b ha1 ha2 hb1 hb2 => by
    have hcont : ContinuousOn (dCalA u i x) (Set.uIcc a b) := fun y hy => by
      rw [Set.mem_uIcc] at hy
      have hy1 : -1 < y := by rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hy2 : y < 1 := by rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      have h1 : ContinuousAt (fun r : ℝ => (x, r)) y := (continuous_const.prodMk continuous_id).continuousAt
      exact ((dCalA_continuousOn hu.regular hpos hlim i).continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy1, hy2⟩)).comp h1 |>.continuousWithinAt
    exact hcont.intervalIntegrable
  -- Step 1: Differentiate F i along axis i
  have hF_deriv : ∀ (i : Fin 8) (x : E8),
      HasDerivAt (fun t : ℝ => F i (x + t • e i)) (dF i x) 0 := by
    intro i x
    have hshift_cont : ContinuousOn (fun p : ℝ × ℝ => (x + p.1 • e i, p.2))
        (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd).continuousOn
    have hG_cont : ContinuousOn (fun p : ℝ × ℝ => calA u i (x + p.1 • e i) p.2)
        (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      ContinuousOn.comp (g := fun p : E8 × ℝ => calA u i p.1 p.2)
        (f := fun p : ℝ × ℝ => (x + p.1 • e i, p.2))
        (calA_continuousOn hu.regular hpos hlim i) hshift_cont
        (fun p hp => ⟨trivial, hp.2⟩)
    have hG'_cont : ContinuousOn (fun p : ℝ × ℝ => dCalA u i (x + p.1 • e i) p.2)
        (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      ContinuousOn.comp (g := fun p : E8 × ℝ => dCalA u i p.1 p.2)
        (f := fun p : ℝ × ℝ => (x + p.1 • e i, p.2))
        (dCalA_continuousOn hu.regular hpos hlim i) hshift_cont
        (fun p hp => ⟨trivial, hp.2⟩)
    have hG_deriv : ∀ s y, -1 < y → y < 1 →
        HasDerivAt (fun r => calA u i (x + r • e i) y) (dCalA u i (x + s • e i) y) s :=
      fun s y hy1 hy2 => calA_hasDerivAt_axis hu.regular hpos hlim i x s hy1 hy2
    have hbv : HasDerivAt (fun s : ℝ => v (x + s • e i)) (partDeriv v i x) 0 :=
      (hasDerivAt_shift (f := v) (x := x) (i := i) (t := 0) (by simpa using hv_diff x)).congr_deriv (by simp)
    have hbu : HasDerivAt (fun s : ℝ => u (x + s • e i)) (partDeriv u i x) 0 :=
      (hasDerivAt_shift (f := u) (x := x) (i := i) (t := 0) (by simpa using hu_diff x)).congr_deriv (by simp)
    have h1 := hasDerivAt_integral_upper (G := fun s y => calA u i (x + s • e i) y)
      (G' := fun s y => dCalA u i (x + s • e i) y) hbv (fun s => hv_range (x + s • e i))
      hG_cont hG'_cont hG_deriv
    have h2 := hasDerivAt_integral_upper (G := fun s y => calA u i (x + s • e i) y)
      (G' := fun s y => dCalA u i (x + s • e i) y) hbu (fun s => hu_r (x + s • e i))
      hG_cont hG'_cont hG_deriv
    have hsub := h1.sub h2
    have hF_eq : (fun s : ℝ => (∫ y in (0 : ℝ)..v (x + s • e i), calA u i (x + s • e i) y) -
        (∫ y in (0 : ℝ)..u (x + s • e i), calA u i (x + s • e i) y)) = fun s : ℝ => F i (x + s • e i) := by
      funext s
      dsimp [F]
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hcalA_int i (x + s • e i) 0 (u (x + s • e i)) (by norm_num) (by norm_num)
          (hu_r _).1 (hu_r _).2)
        (hcalA_int i (x + s • e i) (u (x + s • e i)) (v (x + s • e i))
          (hu_r _).1 (hu_r _).2 (hv_range _).1 (hv_range _).2)
      linarith
    have hd_eq : (calA u i (x + (0 : ℝ) • e i) (v (x + (0 : ℝ) • e i)) * partDeriv v i x +
          ∫ y in (0 : ℝ)..v (x + (0 : ℝ) • e i), dCalA u i (x + (0 : ℝ) • e i) y) -
        (calA u i (x + (0 : ℝ) • e i) (u (x + (0 : ℝ) • e i)) * partDeriv u i x +
          ∫ y in (0 : ℝ)..u (x + (0 : ℝ) • e i), dCalA u i (x + (0 : ℝ) • e i) y) =
        dF i x := by
      simp only [zero_smul, add_zero, dF]
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hdCalA_int i x 0 (u x) (by norm_num) (by norm_num) (hu_r x).1 (hu_r x).2)
        (hdCalA_int i x (u x) (v x) (hu_r x).1 (hu_r x).2 (hv_range x).1 (hv_range x).2)
      linarith
    have hsub' : HasDerivAt (fun s : ℝ =>
        (∫ y in (0 : ℝ)..v (x + s • e i), calA u i (x + s • e i) y) -
        (∫ y in (0 : ℝ)..u (x + s • e i), calA u i (x + s • e i) y)) (dF i x) 0 :=
      hsub.congr_deriv hd_eq
    rw [hF_eq] at hsub'
    exact hsub'
  -- Step 2: Pointwise identity for ∑ i, dF i x
  have hsum_dF : ∀ x : E8, ∑ i : Fin 8, dF i x =
      (∑ i : Fin 8, calA u i x (v x) * partDeriv v i x + calB u x (v x)) -
      (∑ i : Fin 8, calA u i x (u x) * partDeriv u i x + calB u x (u x)) := by
    intro x
    have hInt : ∑ i : Fin 8, ∫ y in u x..v x, dCalA u i x y = calB u x (v x) - calB u x (u x) := by
      rw [← intervalIntegral.integral_finset_sum (fun i _ =>
        hdCalA_int i x (u x) (v x) (hu_r x).1 (hu_r x).2 (hv_range x).1 (hv_range x).2)]
      have hcongr : ∫ y in u x..v x, ∑ i : Fin 8, dCalA u i x y = ∫ y in u x..v x, dCalB u x y := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.mem_uIcc] at hy
        have hy1 : -1 < y := by rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [(hu_r x).1, (hv_range x).1]
        have hy2 : y < 1 := by rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [(hu_r x).2, (hv_range x).2]
        exact sum_dCalA_eq_dCalB hu hpos hlim x hy1 hy2
      rw [hcongr]
      have hftc : ∀ y ∈ Set.uIcc (u x) (v x), HasDerivAt (calB u x) (dCalB u x y) y := by
        intro y hy
        rw [Set.mem_uIcc] at hy
        have hy1 : -1 < y := by rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [(hu_r x).1, (hv_range x).1]
        have hy2 : y < 1 := by rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [(hu_r x).2, (hv_range x).2]
        exact calB_hasDerivAt_y hu.regular hpos hlim x hy1 hy2
      have hcontB : ContinuousOn (dCalB u x) (Set.uIcc (u x) (v x)) := fun y hy => by
        rw [Set.mem_uIcc] at hy
        have hy1 : -1 < y := by rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [(hu_r x).1, (hv_range x).1]
        have hy2 : y < 1 := by rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [(hu_r x).2, (hv_range x).2]
        have h1 : ContinuousAt (fun r : ℝ => (x, r)) y := (continuous_const.prodMk continuous_id).continuousAt
        exact ((dCalB_continuousOn hu.regular hpos hlim).continuousAt
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy1, hy2⟩)).comp h1 |>.continuousWithinAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcontB.intervalIntegrable
    simp only [dF, Finset.sum_add_distrib, Finset.sum_sub_distrib, hInt]
    ring
  -- Step 3: Continuity of each dF i
  have hdF_cont : ∀ i : Fin 8, Continuous (dF i) := by
    intro i
    have hcontA : Continuous (fun x : E8 => calA u i x (v x)) := by
      have h1 : Continuous (fun x : E8 => (x, v x)) := continuous_id.prodMk hv_cd.continuous
      exact (calA_continuousOn hu.regular hpos hlim i).comp_continuous h1 (fun x => ⟨trivial, hv_range x⟩)
    have hcontAu : Continuous (fun x : E8 => calA u i x (u x)) := by
      have h1 : Continuous (fun x : E8 => (x, u x)) := continuous_id.prodMk hu.regular.continuous
      exact (calA_continuousOn hu.regular hpos hlim i).comp_continuous h1 (fun x => ⟨trivial, hu_r x⟩)
    have hpv : Continuous (partDeriv v i) :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
        ((hv_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous)
    have hpu : Continuous (partDeriv u i) :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
        ((hu.regular.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous)
    -- Continuity of x ↦ ∫ y in u x..v x, dCalA u i x y via continuity of dCalA on compact boxes
    have hcontInt : Continuous (fun x : E8 => ∫ y in u x..v x, dCalA u i x y) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      -- Split at 0 and prove continuity at x₀ directly using ε-δ on compact box around (x₀, [c₁, c₂])
      let m₀ : ℝ := max |u x₀| |v x₀|
      have hm₀ : m₀ < 1 := max_lt (abs_lt.mpr (hu_r x₀)) (abs_lt.mpr (hv_range x₀))
      let M₀ : ℝ := (m₀ + 1) / 2
      have hM₀_gt : m₀ < M₀ := by dsimp [M₀]; linarith
      have hM₀_lt : M₀ < 1 := by dsimp [M₀]; linarith
      have hK_sub : Metric.closedBall x₀ 1 ×ˢ Set.Icc (-M₀) M₀ ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
        rintro ⟨x, y⟩ ⟨_, hy1, hy2⟩
        exact ⟨trivial, by linarith, by linarith⟩
      have hK_comp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (-M₀) M₀) :=
        (isCompact_closedBall x₀ 1).prod isCompact_Icc
      have hdA_K : ContinuousOn (fun p : E8 × ℝ => dCalA u i p.1 p.2)
          (Metric.closedBall x₀ 1 ×ˢ Set.Icc (-M₀) M₀) :=
        (dCalA_continuousOn hu.regular hpos hlim i).mono hK_sub
      obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hdA_K
      have hC' : 0 ≤ max C 0 := le_max_right _ _
      have hunif := hK_comp.uniformContinuousOn_of_continuous hdA_K
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hε3 : 0 < ε / 3 := by linarith
      -- Uniform continuity gives η₁ so |dCalA x y - dCalA x₀ y| < ε / (6 * (M₀ + 1))
      have hε_u : 0 < ε / (6 * (M₀ + 1)) := div_pos hε (by positivity)
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨η₁, hη₁, hη₁_spec⟩ := hunif (ε / (6 * (M₀ + 1))) hε_u
      let δ_uv : ℝ := ε / (3 * (max C 0 + 1))
      have hδ_uv : 0 < δ_uv := div_pos hε (by positivity)
      have hu_ev : ∀ᶠ x in 𝓝 x₀, |u x - u x₀| < min (M₀ - m₀) δ_uv := by
        have := hu.regular.continuous.continuousAt.eventually
          (Metric.ball_mem_nhds (u x₀) (lt_min (show 0 < M₀ - m₀ by linarith) hδ_uv))
        filter_upwards [this] with x hx; simpa [Real.dist_eq] using hx
      have hv_ev : ∀ᶠ x in 𝓝 x₀, |v x - v x₀| < min (M₀ - m₀) δ_uv := by
        have := hv_cd.continuous.continuousAt.eventually
          (Metric.ball_mem_nhds (v x₀) (lt_min (show 0 < M₀ - m₀ by linarith) hδ_uv))
        filter_upwards [this] with x hx; simpa [Real.dist_eq] using hx
      have hball_ev : ∀ᶠ x in 𝓝 x₀, dist x x₀ < min 1 η₁ :=
        Metric.ball_mem_nhds x₀ (lt_min (by norm_num) hη₁)
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hball_ev (Filter.inter_mem hu_ev hv_ev))
      refine ⟨δ, hδ, fun x hx => ?_⟩
      obtain ⟨hx_dist, hx_u, hx_v⟩ := hδ_ball hx
      have hx_cb : x ∈ Metric.closedBall x₀ 1 := by
        rw [Metric.mem_closedBall]; exact le_of_lt (lt_of_lt_of_le hx_dist (min_le_left _ _))
      have hu_in : u x ∈ Set.Icc (-M₀) M₀ := by
        have h1 : |u x₀| ≤ m₀ := le_max_left _ _
        have h2 : |u x - u x₀| < M₀ - m₀ := lt_of_lt_of_le hx_u (min_le_left _ _)
        rw [abs_lt] at h2; rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
      have hv_in : v x ∈ Set.Icc (-M₀) M₀ := by
        have h1 : |v x₀| ≤ m₀ := le_max_right _ _
        have h2 : |v x - v x₀| < M₀ - m₀ := lt_of_lt_of_le hx_v (min_le_left _ _)
        rw [abs_lt] at h2; rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
      have hu0_in : u x₀ ∈ Set.Icc (-M₀) M₀ := by
        have h1 : |u x₀| ≤ m₀ := le_max_left _ _; rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
      have hv0_in : v x₀ ∈ Set.Icc (-M₀) M₀ := by
        have h1 : |v x₀| ≤ m₀ := le_max_right _ _; rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
      -- Decompose ∫_{u x}^{v x} f x - ∫_{u x₀}^{v x₀} f x₀
      -- = (∫_{u x}^{u x₀} f x) + (∫_{u x₀}^{v x₀} (f x - f x₀)) + (∫_{v x₀}^{v x} f x)
      have hdecomp : (∫ y in u x..v x, dCalA u i x y) - (∫ y in u x₀..v x₀, dCalA u i x₀ y) =
          (∫ y in u x..u x₀, dCalA u i x y) +
          (∫ y in u x₀..v x₀, (dCalA u i x y - dCalA u i x₀ y)) +
          (∫ y in v x₀..v x, dCalA u i x y) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hdCalA_int i x (u x) (u x₀) (hu_r x).1 (hu_r x).2 (hu_r x₀).1 (hu_r x₀).2)
          (hdCalA_int i x (u x₀) (v x₀) (hu_r x₀).1 (hu_r x₀).2 (hv_range x₀).1 (hv_range x₀).2)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hdCalA_int i x (u x) (v x₀) (hu_r x).1 (hu_r x).2 (hv_range x₀).1 (hv_range x₀).2)
          (hdCalA_int i x (v x₀) (v x) (hv_range x₀).1 (hv_range x₀).2 (hv_range x).1 (hv_range x).2)
        have h3 := intervalIntegral.integral_sub
          (hdCalA_int i x (u x₀) (v x₀) (hu_r x₀).1 (hu_r x₀).2 (hv_range x₀).1 (hv_range x₀).2)
          (hdCalA_int i x₀ (u x₀) (v x₀) (hu_r x₀).1 (hu_r x₀).2 (hv_range x₀).1 (hv_range x₀).2)
        linarith
      rw [Real.dist_eq, hdecomp]
      have hsub_Icc : ∀ a b, a ∈ Set.Icc (-M₀) M₀ → b ∈ Set.Icc (-M₀) M₀ →
          Set.uIoc a b ⊆ Set.Icc (-M₀) M₀ := fun a b ha hb y hy => by
        have hy' := Set.uIoc_subset_uIcc hy
        rw [Set.mem_uIcc] at hy'
        rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
      have ht1 : |∫ y in u x..u x₀, dCalA u i x y| < ε / 3 := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0) fun y hy =>
          le_trans (hC (x, y) ⟨hx_cb, hsub_Icc _ _ hu_in hu0_in hy⟩) (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_sub_comm] at hb
        have hlt : |u x - u x₀| < ε / (3 * (max C 0 + 1)) := lt_of_lt_of_le hx_u (min_le_right _ _)
        calc |∫ y in u x..u x₀, dCalA u i x y|
            ≤ max C 0 * |u x - u x₀| := hb
          _ ≤ (max C 0 + 1) * |u x - u x₀| := by nlinarith [abs_nonneg (u x - u x₀)]
          _ < (max C 0 + 1) * (ε / (3 * (max C 0 + 1))) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε / 3 := by field_simp [show max C 0 + 1 ≠ 0 by positivity]
      have ht3 : |∫ y in v x₀..v x, dCalA u i x y| < ε / 3 := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0) fun y hy =>
          le_trans (hC (x, y) ⟨hx_cb, hsub_Icc _ _ hv0_in hv_in hy⟩) (le_max_left _ _)
        rw [Real.norm_eq_abs] at hb
        have hlt : |v x - v x₀| < ε / (3 * (max C 0 + 1)) := lt_of_lt_of_le hx_v (min_le_right _ _)
        calc |∫ y in v x₀..v x, dCalA u i x y|
            ≤ max C 0 * |v x - v x₀| := hb
          _ ≤ (max C 0 + 1) * |v x - v x₀| := by nlinarith [abs_nonneg (v x - v x₀)]
          _ < (max C 0 + 1) * (ε / (3 * (max C 0 + 1))) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε / 3 := by field_simp [show max C 0 + 1 ≠ 0 by positivity]
      have ht2 : |∫ y in u x₀..v x₀, (dCalA u i x y - dCalA u i x₀ y)| < ε / 3 := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (6 * (M₀ + 1))) fun y hy => by
          have hyI := hsub_Icc _ _ hu0_in hv0_in hy
          have hdist_p : dist (x, y) (x₀, y) < η₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact lt_of_lt_of_le hx_dist (min_le_right _ _)
          have := hη₁_spec (x, y) ⟨hx_cb, hyI⟩ (x₀, y) ⟨Metric.mem_closedBall_self (by norm_num), hyI⟩ hdist_p
          rw [Real.dist_eq] at this
          exact (Real.norm_eq_abs _).symm ▸ this.le
        rw [Real.norm_eq_abs] at hb
        have hlen : |v x₀ - u x₀| ≤ 2 * M₀ := by
          rw [abs_le]; constructor <;> linarith [hu0_in.1, hu0_in.2, hv0_in.1, hv0_in.2]
        have hlen2 : 2 * M₀ < 2 * (M₀ + 1) := by linarith
        calc |∫ y in u x₀..v x₀, (dCalA u i x y - dCalA u i x₀ y)|
            ≤ ε / (6 * (M₀ + 1)) * |v x₀ - u x₀| := hb
          _ < ε / (6 * (M₀ + 1)) * (2 * (M₀ + 1)) :=
              mul_lt_mul_of_pos_left (lt_of_le_of_lt hlen hlen2) hε_u
          _ = ε / 3 := by field_simp [show M₀ + 1 ≠ 0 by positivity]; ring
      have htri1 := abs_add_le ((∫ y in u x..u x₀, dCalA u i x y) +
        ∫ y in u x₀..v x₀, (dCalA u i x y - dCalA u i x₀ y)) (∫ y in v x₀..v x, dCalA u i x y)
      have htri2 := abs_add_le (∫ y in u x..u x₀, dCalA u i x y)
        (∫ y in u x₀..v x₀, (dCalA u i x y - dCalA u i x₀ y))
      linarith
    exact ((hcontA.mul hpv).sub (hcontAu.mul hpu)).add hcontInt
  -- Step 4: Integrate ∑ i, dF i over cube R = 0
  have hint_cube_each : ∀ i : Fin 8, ∫ x in cube R, dF i x = 0 := fun i =>
    integral_cube_partial_eq_zero hR i (hdF_cont i) (hF_deriv i) (fun x hx hRle => by
      have hlt4 : ‖x‖ < 4 * R := by
        have hcb := cube_subset_closedBall hR hx
        rw [Metric.mem_closedBall, dist_zero_right] at hcb
        linarith
      simp [F, hv_eq x hRle hlt4])
  have hcube_comp : IsCompact (cube R) := by
    have heq : cube R = (EuclideanSpace.equiv (Fin 8) ℝ).symm '' Set.univ.pi (fun _ : Fin 8 => Set.Icc (-R) R) := by
      ext x; constructor
      · intro hx; exact ⟨fun j => x j, fun j _ => hx j, by ext j; simp⟩
      · rintro ⟨y, hy, rfl⟩ j; exact hy j trivial
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous
  have hint_cube_sum : ∫ x in cube R, ∑ i : Fin 8, dF i x = 0 := by
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      (hdF_cont i).continuousOn.integrableOn_compact hcube_comp]
    simp [hint_cube_each]
  -- Step 5: Outside ball 0 R (within cube R), ∑ i, dF i x = 0
  have hzero_outside : ∀ x ∈ cube R \ Metric.ball (0 : E8) R, ∑ i : Fin 8, dF i x = 0 := by
    intro x ⟨hxc, hxb⟩
    have hRle : R ≤ ‖x‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hxb; exact le_of_not_gt hxb
    have hlt4 : ‖x‖ < 4 * R := by
      have hcb := cube_subset_closedBall hR hxc
      rw [Metric.mem_closedBall, dist_zero_right] at hcb; linarith
    have hvx : v x = u x := hv_eq x hRle hlt4
    -- Show fderiv ℝ (v - u) x = 0 by taking limit along rays (1 + t) • x (t > 0)!
    have hfd_eq : fderiv ℝ v x = fderiv ℝ u x := by
      have hdiff_sub : Continuous (fderiv ℝ (fun y => v y - u y)) :=
        ((hv_cd.sub (hu.regular.of_le (by norm_num))).fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      have hzero_open : ∀ y : E8, R < ‖y‖ → ‖y‖ < 4 * R → fderiv ℝ (fun z => v z - u z) y = 0 := by
        intro y hy1 hy2
        have hev : (fun z => v z - u z) =ᶠ[𝓝 y] 0 := by
          have hopen : IsOpen {z : E8 | R < ‖z‖ ∧ ‖z‖ < 4 * R} :=
            (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hy1, hy2⟩] with z hz
          simp [hv_eq z hz.1.le hz.2]
        simpa using hev.fderiv_eq
      -- Sequence y_n = (1 + 1/(n+4)) • x converges to x with R < ‖y_n‖ < 4 * R
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hRle
      let seq : ℕ → E8 := fun n => (1 + 1 / ((n : ℝ) + 4)) • x
      have hseq_lim : Tendsto seq atTop (𝓝 x) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine (h0.comp (tendsto_add_atTop_nat 3)).congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
          ring
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 4)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hinv
        simpa [seq] using h1.smul (tendsto_const_nhds (x := x))
      have hseq_zero : ∀ᶠ n : ℕ in atTop, fderiv ℝ (fun z => v z - u z) (seq n) = 0 := by
        have hlt4_ev : ∀ᶠ n : ℕ in atTop, ‖seq n‖ < 4 * R :=
          (continuous_norm.continuousAt.tendsto.comp hseq_lim).eventually (Iio_mem_nhds hlt4)
        filter_upwards [hlt4_ev] with n hn
        apply hzero_open (seq n) _ hn
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hpos_eps : 0 < 1 / ((n : ℝ) + 4) := by positivity
        nlinarith
      have hfd_sub_zero : fderiv ℝ (fun z => v z - u z) x = 0 :=
        tendsto_nhds_unique (hdiff_sub.continuousAt.tendsto.comp hseq_lim)
          (tendsto_const_nhds.congr' (by filter_upwards [hseq_zero] with n hn; exact hn.symm))
      have hsub_fd : fderiv ℝ (fun z => v z - u z) x = fderiv ℝ v x - fderiv ℝ u x :=
        fderiv_sub (hv_diff x) (hu_diff x)
      exact sub_eq_zero.mp (hsub_fd ▸ hfd_sub_zero)
    rw [hsum_dF x, hvx]
    have hpart_eq : ∀ i : Fin 8, partDeriv v i x = partDeriv u i x := fun i => by
      simp [partDeriv, hfd_eq]
    simp [hpart_eq]
  have hint_ball_zero : ∫ x in Metric.ball (0 : E8) R, ∑ i : Fin 8, dF i x = 0 := by
    have hsum_int : IntegrableOn (fun x => ∑ i : Fin 8, dF i x) (cube R) volume :=
      (continuous_finset_sum _ fun i _ => hdF_cont i).continuousOn.integrableOn_compact hcube_comp
    have hsplit := MeasureTheory.setIntegral_union (μ := volume) (s := Metric.ball (0 : E8) R)
      (t := cube R \ Metric.ball (0 : E8) R) disjoint_sdiff_self_right
      ((cube_measurableSet R).diff measurableSet_ball)
      (hsum_int.mono_set (ball_subset_cube hR))
      (hsum_int.mono_set diff_subset)
    rw [Set.union_diff_cancel (ball_subset_cube hR)] at hsplit
    have hzero_int : ∫ x in cube R \ Metric.ball (0 : E8) R, ∑ i : Fin 8, dF i x = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero_outside
    linarith [hsplit, hint_cube_sum, hzero_int]
  -- Step 6: Pointwise calibration inequality ∑ i, dF i x ≤ energyDens v x - energyDens u x
  have hpointwise : ∀ x : E8, ∑ i : Fin 8, dF i x ≤ energyDens v x - energyDens u x := by
    intro x
    rw [hsum_dF x]
    have hZux : Z u x (u x) = x := by
      dsimp [Z]; rw [putY_u_eq_Phi u x, Psi_Phi hu.regular hpos x]
    have hEu : ∑ i : Fin 8, calA u i x (u x) * partDeriv u i x + calB u x (u x) = energyDens u x := by
      have h1 : ∀ i : Fin 8, calA u i x (u x) = partDeriv u i x := fun i => by simp [calA, hZux]
      simp only [h1, calB, hZux, energyDens, norm_clm_sq_eq_sum, partDeriv]
      have hsq : ∑ i : Fin 8, fderiv ℝ u x (e i) * fderiv ℝ u x (e i) =
          ∑ i : Fin 8, (fderiv ℝ u x (e i)) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsq]; ring
    have hEv : ∑ i : Fin 8, calA u i x (v x) * partDeriv v i x + calB u x (v x) ≤ energyDens v x := by
      simp only [calB, calA, energyDens, norm_clm_sq_eq_sum, partDeriv]
      have hsum_le : ∑ i : Fin 8, (fderiv ℝ u (Z u x (v x)) (e i) * fderiv ℝ v x (e i) -
          (fderiv ℝ u (Z u x (v x)) (e i)) ^ 2 / 2) ≤ ∑ i : Fin 8, (fderiv ℝ v x (e i)) ^ 2 / 2 := by
        apply Finset.sum_le_sum; intro i _
        nlinarith [sq_nonneg (fderiv ℝ u (Z u x (v x)) (e i) - fderiv ℝ v x (e i))]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum_le
      linarith
    linarith
  -- Integrate over Metric.ball 0 R
  have hEu_cont : Continuous (energyDens u) := by
    have h1 : Continuous (fderiv ℝ u) :=
      (hu.regular.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
    exact ((h1.norm.pow 2).div_const 2).add
      ((((continuous_const.sub (hu.regular.continuous.pow 2)).pow 2)).div_const 4)
  have hEv_cont : Continuous (energyDens v) := by
    have h1 : Continuous (fderiv ℝ v) :=
      (hv_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    exact ((h1.norm.pow 2).div_const 2).add
      ((((continuous_const.sub (hv_cd.continuous.pow 2)).pow 2)).div_const 4)
  have hEu_int : IntegrableOn (energyDens u) (Metric.ball (0 : E8) R) volume :=
    (hEu_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hEv_int : IntegrableOn (energyDens v) (Metric.ball (0 : E8) R) volume :=
    (hEv_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hdF_int : IntegrableOn (fun x => ∑ i : Fin 8, dF i x) (Metric.ball (0 : E8) R) volume :=
    ((continuous_finset_sum _ fun i _ => hdF_cont i).continuousOn.integrableOn_compact hcube_comp).mono_set
      (ball_subset_cube hR)
  have hle_int := MeasureTheory.setIntegral_mono_on hdF_int (hEv_int.sub hEu_int)
    measurableSet_ball (fun x _ => hpointwise x)
  rw [hint_ball_zero] at hle_int
  change 0 ≤ ∫ x in Metric.ball (0 : E8) R, (energyDens v x - energyDens u x) at hle_int
  rw [MeasureTheory.integral_sub hEv_int hEu_int] at hle_int
  linarith

/-! ### Section 7: Explicit rational C^1 clamp psi and passage to arbitrary C^1 perturbations -/

private noncomputable def clamp (a δ t : ℝ) : ℝ :=
  if a < t then a + δ * (1 - δ / (t - a + δ))
  else if t < -a then -(a + δ * (1 - δ / (-t - a + δ)))
  else t

private noncomputable def clampDeriv (a δ t : ℝ) : ℝ :=
  if a < t then (δ / (t - a + δ)) ^ 2
  else if t < -a then (δ / (-t - a + δ)) ^ 2
  else 1

private lemma clamp_neg {a : ℝ} (ha : 0 < a) (δ t : ℝ) : clamp a δ (-t) = -clamp a δ t := by
  by_cases h1 : a < -t
  · have h2 : ¬ a < t := by linarith
    have h3 : t < -a := by linarith
    simp [clamp, h1, h2, h3]
  · by_cases h2 : -t < -a
    · have h3 : a < t := by linarith
      simp [clamp, h1, h2, h3]
    · have h3 : ¬ a < t := by linarith
      have h4 : ¬ t < -a := by linarith
      simp [clamp, h1, h2, h3, h4]

private lemma clamp_hasDerivAt_a {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    HasDerivAt (clamp a δ) 1 a := by
  have hval : clamp a δ a = a := by simp [clamp, show ¬ (a < -a) by linarith]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun h : ℝ => if 0 < h then δ / (h + δ) else 1) (𝓝[≠] 0) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hopen : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |h| < δ / 2 ∧ |h| < ε * δ / 2 := by
      refine nhdsWithin_le_nhds ?_
      have := Metric.ball_mem_nhds (0 : ℝ) (lt_min (show 0 < δ / 2 by positivity) (show 0 < ε * δ / 2 by positivity))
      filter_upwards [this] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at hh
      exact hh
    filter_upwards [hopen] with h hh
    have h1' : |h| < δ / 2 := hh.1
    have h2' : |h| < ε * δ / 2 := hh.2
    split_ifs with hp
    · rw [Real.dist_eq]
      have hne_d : h + δ ≠ 0 := by linarith
      have heq : δ / (h + δ) - 1 = -h / (h + δ) := by field_simp [hne_d]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hp, abs_of_pos (by linarith : 0 < h + δ)]
      rw [div_lt_iff₀ (by linarith : 0 < h + δ)]
      have : h < ε * δ / 2 := by rw [abs_of_pos hp] at h2'; exact h2'
      nlinarith
    · simp [hε]
  refine hlim.congr' ?_
  have hnhds : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), -a < a + h := by
    refine nhdsWithin_le_nhds ?_
    have := Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < a by linarith)
    filter_upwards [this] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hh; linarith
  filter_upwards [hnhds, self_mem_nhdsWithin] with h hh hne0
  simp only [smul_eq_mul, hval]
  by_cases hp : 0 < h
  · have ha_lt : a < a + h := by linarith
    simp only [clamp, if_pos ha_lt, if_pos hp]
    have hden : h + δ ≠ 0 := by linarith
    have hne0' : h ≠ 0 := hne0
    field_simp [hden, hne0']; ring
  · have ha_nlt : ¬ a < a + h := by linarith
    have hna_nlt : ¬ a + h < -a := by linarith
    simp only [clamp, if_neg ha_nlt, if_neg hna_nlt, if_neg hp]
    have hne0' : h ≠ 0 := hne0
    field_simp [hne0']; ring

private lemma clamp_hasDerivAt {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (clamp a δ) (clampDeriv a δ t) t := by
  by_cases h1 : a < t
  · have hne : t - a + δ ≠ 0 := by linarith
    have hev : clamp a δ =ᶠ[𝓝 t] fun s => a + δ * (1 - δ / (s - a + δ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds h1] with s hs
      have hs' : a < s := Set.mem_Ioi.mp hs
      simp [clamp, hs']
    have hd : HasDerivAt (fun s => a + δ * (1 - δ / (s - a + δ))) ((δ / (t - a + δ)) ^ 2) t := by
      have hlin : HasDerivAt (fun s => s - a + δ) 1 t := ((hasDerivAt_id t).sub_const a).add_const δ
      have hdiv := (hasDerivAt_const t δ).div hlin hne
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub hdiv
      have hmul := hsub.const_mul δ
      have hadd := hmul.const_add a
      refine hadd.congr_deriv ?_
      field_simp [hne]; ring
    simpa [clampDeriv, h1] using hd.congr_of_eventuallyEq hev
  · by_cases h2 : t < -a
    · have hne : -t - a + δ ≠ 0 := by linarith
      have hev : clamp a δ =ᶠ[𝓝 t] fun s => -(a + δ * (1 - δ / (-s - a + δ))) := by
        filter_upwards [isOpen_Iio.mem_nhds h2] with s hs
        have hs' : s < -a := Set.mem_Iio.mp hs
        have hns : ¬ a < s := by linarith
        simp [clamp, hns, hs']
      have hd : HasDerivAt (fun s => -(a + δ * (1 - δ / (-s - a + δ)))) ((δ / (-t - a + δ)) ^ 2) t := by
        have hlin : HasDerivAt (fun s => -s - a + δ) (-1) t :=
          (((hasDerivAt_id t).neg).sub_const a).add_const δ
        have hdiv := (hasDerivAt_const t δ).div hlin hne
        have hsub := (hasDerivAt_const t (1 : ℝ)).sub hdiv
        have hmul := hsub.const_mul δ
        have hadd := (hmul.const_add a).neg
        refine hadd.congr_deriv ?_
        field_simp [hne]; ring
      simpa [clampDeriv, h1, h2] using hd.congr_of_eventuallyEq hev
    · by_cases h3 : t = a
      · rcases h3.symm with rfl
        simpa [clampDeriv, show ¬ (a < -a) by linarith] using clamp_hasDerivAt_a ha hδ
      · by_cases h4 : t = -a
        · rcases h4.symm with rfl
          simp only [clampDeriv, lt_irrefl, ↓reduceIte, show ¬ (a < -a) by linarith]
          have h_at_a : HasDerivAt (clamp a δ) 1 (-(-a)) := by simpa using clamp_hasDerivAt_a ha hδ
          have hcomp : HasDerivAt (fun s => -clamp a δ (-s)) 1 (-a) := by
            have hneg : HasDerivAt (fun s : ℝ => -s) (-1) (-a) := (hasDerivAt_id (-a)).neg
            have h1 := (h_at_a.comp (-a) hneg).neg
            exact h1.congr_deriv (by ring)
          have heq : (fun s => -clamp a δ (-s)) = clamp a δ := by
            funext s; rw [clamp_neg ha, neg_neg]
          rwa [heq] at hcomp
        · have hopen : -a < t ∧ t < a := ⟨lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h4),
            lt_of_le_of_ne (not_lt.mp h1) h3⟩
          have hev : clamp a δ =ᶠ[𝓝 t] id := by
            filter_upwards [isOpen_Ioo.mem_nhds hopen] with s hs
            simp [clamp, not_lt.mpr hs.2.le, not_lt.mpr hs.1.le]
          simpa [clampDeriv, h1, h2] using (hasDerivAt_id t).congr_of_eventuallyEq hev

private lemma clamp_contDiff {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) : ContDiff ℝ 1 (clamp a δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (clamp_hasDerivAt ha hδ t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (clamp a δ) = clampDeriv a δ := by
    funext t; exact (clamp_hasDerivAt ha hδ t).deriv
  rw [hderiv_eq]
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h1 : a < t
  · have hev : clampDeriv a δ =ᶠ[𝓝 t] fun s => (δ / (s - a + δ)) ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds h1] with s hs
      have hs' : a < s := Set.mem_Ioi.mp hs
      simp [clampDeriv, hs']
    have hc : ContinuousAt (fun s => (δ / (s - a + δ)) ^ 2) t :=
      (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).add continuousAt_const)
        (show t - a + δ ≠ 0 by linarith)).pow 2
    exact hc.congr hev.symm
  · by_cases h2 : t < -a
    · have hev : clampDeriv a δ =ᶠ[𝓝 t] fun s => (δ / (-s - a + δ)) ^ 2 := by
        filter_upwards [isOpen_Iio.mem_nhds h2] with s hs
        have hs' : s < -a := Set.mem_Iio.mp hs
        simp [clampDeriv, show ¬ a < s by linarith, hs']
      have hc : ContinuousAt (fun s => (δ / (-s - a + δ)) ^ 2) t :=
        (continuousAt_const.div (((continuousAt_id.neg).sub continuousAt_const).add continuousAt_const)
          (show -t - a + δ ≠ 0 by linarith)).pow 2
      exact hc.congr hev.symm
    · by_cases h3 : t = a
      · rcases h3.symm with rfl
        have hval : clampDeriv a δ a = 1 := by simp [clampDeriv, show ¬ (a < -a) by linarith]
        rw [ContinuousAt, hval]
        have h1' : Tendsto (fun s => (δ / (s - a + δ)) ^ 2) (𝓝 a) (𝓝 1) := by
          have hc : ContinuousAt (fun s => (δ / (s - a + δ)) ^ 2) a :=
            (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).add continuousAt_const)
              (show a - a + δ ≠ 0 by linarith)).pow 2
          simpa [div_self hδ.ne'] using hc.tendsto
        rw [Metric.tendsto_nhds] at h1' ⊢
        intro ε hε
        have hlo : ∀ᶠ s in 𝓝 a, -a < s := isOpen_Ioi.mem_nhds (show (-a : ℝ) < a by linarith)
        filter_upwards [h1' ε hε, hlo] with s hs hslo
        have hslo' : -a < s := Set.mem_Ioi.mp hslo
        by_cases hgt : a < s
        · simpa [clampDeriv, hgt] using hs
        · simp [clampDeriv, hgt, show ¬ s < -a by linarith, hε]
      · by_cases h4 : t = -a
        · rcases h4.symm with rfl
          have hval : clampDeriv a δ (-a) = 1 := by simp [clampDeriv, show ¬ (a < -a) by linarith]
          rw [ContinuousAt, hval]
          have h1' : Tendsto (fun s => (δ / (-s - a + δ)) ^ 2) (𝓝 (-a)) (𝓝 1) := by
            have hc : ContinuousAt (fun s => (δ / (-s - a + δ)) ^ 2) (-a) :=
              (continuousAt_const.div (((continuousAt_id.neg).sub continuousAt_const).add continuousAt_const)
                (show -(-a) - a + δ ≠ 0 by linarith)).pow 2
            simpa [div_self hδ.ne'] using hc.tendsto
          rw [Metric.tendsto_nhds] at h1' ⊢
          intro ε hε
          have hhi : ∀ᶠ s in 𝓝 (-a), s < a := isOpen_Iio.mem_nhds (show (-a : ℝ) < a by linarith)
          filter_upwards [h1' ε hε, hhi] with s hs hshi
          have hshi' : s < a := Set.mem_Iio.mp hshi
          by_cases hlt : s < -a
          · simpa [clampDeriv, show ¬ a < s by linarith, hlt] using hs
          · simp [clampDeriv, show ¬ a < s by linarith, hlt, hε]
        · have hev : clampDeriv a δ =ᶠ[𝓝 t] fun _ => 1 := by
            have hopen : -a < t ∧ t < a := ⟨lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h4),
              lt_of_le_of_ne (not_lt.mp h1) h3⟩
            filter_upwards [isOpen_Ioo.mem_nhds hopen] with s hs
            simp [clampDeriv, not_lt.mpr hs.2.le, not_lt.mpr hs.1.le]
          exact continuousAt_const.congr hev.symm

private lemma clamp_props {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (had : a + δ < 1) :
    (∀ t : ℝ, -1 < clamp a δ t ∧ clamp a δ t < 1) ∧
    (∀ t : ℝ, |t| ≤ a → clamp a δ t = t) ∧
    (∀ t : ℝ, |clampDeriv a δ t| ≤ 1) ∧
    (∀ t : ℝ, W (clamp a δ t) ≤ W t + (1 - a ^ 2) ^ 2 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    by_cases h1 : a < t
    · simp only [clamp, if_pos h1]
      have hpos_d : 0 < t - a + δ := by linarith
      have hlt1 : δ / (t - a + δ) < 1 := (div_lt_one hpos_d).mpr (by linarith)
      have hpos2 : 0 < δ / (t - a + δ) := div_pos hδ hpos_d
      constructor <;> nlinarith
    · by_cases h2 : t < -a
      · simp only [clamp, if_neg h1, if_pos h2]
        have hpos_d : 0 < -t - a + δ := by linarith
        have hlt1 : δ / (-t - a + δ) < 1 := (div_lt_one hpos_d).mpr (by linarith)
        have hpos2 : 0 < δ / (-t - a + δ) := div_pos hδ hpos_d
        constructor <;> nlinarith
      · simp only [clamp, if_neg h1, if_neg h2]
        constructor <;> linarith
  · intro t ht
    rw [abs_le] at ht
    simp [clamp, not_lt.mpr ht.2, not_lt.mpr ht.1]
  · intro t
    by_cases h1 : a < t
    · simp only [clampDeriv, if_pos h1]
      have hpos_d : 0 < t - a + δ := by linarith
      have hle1 : δ / (t - a + δ) ≤ 1 := (div_le_one hpos_d).mpr (by linarith)
      have hnn : 0 ≤ δ / (t - a + δ) := div_nonneg hδ.le hpos_d.le
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    · by_cases h2 : t < -a
      · simp only [clampDeriv, if_neg h1, if_pos h2]
        have hpos_d : 0 < -t - a + δ := by linarith
        have hle1 : δ / (-t - a + δ) ≤ 1 := (div_le_one hpos_d).mpr (by linarith)
        have hnn : 0 ≤ δ / (-t - a + δ) := div_nonneg hδ.le hpos_d.le
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
      · simp [clampDeriv, h1, h2]
  · intro t
    by_cases hle : |t| ≤ a
    · have hEq : clamp a δ t = t := by
        rw [abs_le] at hle; simp [clamp, not_lt.mpr hle.2, not_lt.mpr hle.1]
      rw [hEq]
      have hnn : 0 ≤ (1 - a ^ 2) ^ 2 / 4 := by positivity
      linarith
    · have hWt : 0 ≤ W t := by unfold W; positivity
      have habs : a ≤ |clamp a δ t| ∧ |clamp a δ t| ≤ 1 := by
        by_cases h1 : a < t
        · simp only [clamp, if_pos h1]
          have hpos_d : 0 < t - a + δ := by linarith
          have hle1 : δ / (t - a + δ) ≤ 1 := (div_le_one hpos_d).mpr (by linarith)
          have hnn : 0 ≤ δ / (t - a + δ) := div_nonneg hδ.le hpos_d.le
          have hge_a : a ≤ a + δ * (1 - δ / (t - a + δ)) := by nlinarith
          have hle_1 : a + δ * (1 - δ / (t - a + δ)) ≤ 1 := by nlinarith [had]
          rw [abs_of_nonneg (by linarith)]; exact ⟨hge_a, hle_1⟩
        · have h2 : t < -a := by
            rw [not_le, lt_abs] at hle
            rcases hle with h | h
            · exact absurd h h1
            · linarith
          simp only [clamp, if_neg h1, if_pos h2]
          have hpos_d : 0 < -t - a + δ := by linarith
          have hle1 : δ / (-t - a + δ) ≤ 1 := (div_le_one hpos_d).mpr (by linarith)
          have hnn : 0 ≤ δ / (-t - a + δ) := div_nonneg hδ.le hpos_d.le
          have hge_a : a ≤ a + δ * (1 - δ / (-t - a + δ)) := by nlinarith
          have hle_1 : a + δ * (1 - δ / (-t - a + δ)) ≤ 1 := by nlinarith
          rw [abs_neg, abs_of_nonneg (by linarith)]; exact ⟨hge_a, hle_1⟩
      have hsq1 : a ^ 2 ≤ (clamp a δ t) ^ 2 := by
        rw [← sq_abs (clamp a δ t)]; nlinarith [habs.1]
      have hsq2 : (clamp a δ t) ^ 2 ≤ 1 := by
        rw [← sq_abs (clamp a δ t)]; nlinarith [habs.2]
      have hW_le : W (clamp a δ t) ≤ (1 - a ^ 2) ^ 2 / 4 := by
        unfold W
        have h1 : 0 ≤ 1 - (clamp a δ t) ^ 2 := by linarith
        have h2 : 1 - (clamp a δ t) ^ 2 ≤ 1 - a ^ 2 := by linarith
        nlinarith
      linarith

end

end OMA.P_DeGiorgi_DeGiorgi_le_eight_R1_H2_R1_H1

open Filter Topology MeasureTheory Set Metric
open OMA.P_DeGiorgi_DeGiorgi_le_eight_R1_H2_R1_H1

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_le_eight_R1_H2_R1.H1 := by
  intro u hu hpos hlim R φ hφ hφ_supp
  by_cases hR : R ≤ 0
  · have hempty : Metric.ball (0 : E8) R = ∅ := Metric.ball_eq_empty.mpr hR
    simp [hempty]
  · push_neg at hR
    let w : E8 → ℝ := fun y => u y + φ y
    have hw_cd : ContDiff ℝ 1 w := (hu.regular.of_le (by norm_num)).add hφ
    -- Maximum of |u| on closedBall 0 (4 * R) is strictly less than 1
    have hu_r := u_bounds hu.regular hpos hlim
    have hcomp : IsCompact (Metric.closedBall (0 : E8) (4 * R)) := isCompact_closedBall 0 (4 * R)
    have hne : (Metric.closedBall (0 : E8) (4 * R)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨x_max, hx_mem, hx_max⟩ :=
      hcomp.exists_isMaxOn hne (hu.regular.continuous.abs.continuousOn)
    let m : ℝ := |u x_max|
    have hm_lt : m < 1 := abs_lt.mpr (hu_r x_max)
    have hm_nn : 0 ≤ m := abs_nonneg _
    have hu_le_m : ∀ x ∈ Metric.closedBall (0 : E8) (4 * R), |u x| ≤ m := fun x hx => hx_max hx
    -- Show ∫ E(u) ≤ ∫ E(w) + ε for every ε > 0!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let volB : ℝ := (volume (Metric.ball (0 : E8) R)).toReal
    have hvol_nn : 0 ≤ volB := ENNReal.toReal_nonneg
    -- Choose δ > 0 small enough that 1 - 2δ > max m (1/2) and 4 δ^2 * volB ≤ ε
    let δ : ℝ := min ((1 - max m (1 / 2)) / 4) (min (1 / 8) (Real.sqrt (ε / (4 * (volB + 1)))))
    have hδ_pos : 0 < δ := by
      refine lt_min ?_ (lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hε (by positivity))))
      have : max m (1 / 2) < 1 := max_lt hm_lt (by norm_num)
      linarith
    have hδ_1 : 4 * δ ≤ 1 - max m (1 / 2) := by
      have := min_le_left ((1 - max m (1 / 2)) / 4) (min (1 / 8) (Real.sqrt (ε / (4 * (volB + 1)))))
      linarith
    have hδ_sq : δ ^ 2 ≤ ε / (4 * (volB + 1)) := by
      have h1 : δ ≤ Real.sqrt (ε / (4 * (volB + 1))) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := mul_self_le_mul_self hδ_pos.le h1
      rw [← sq, Real.mul_self_sqrt (div_nonneg hε.le (by positivity))] at h2
      exact h2
    let a : ℝ := 1 - 2 * δ
    have ha_gt_m : m < a := by
      have : m ≤ max m (1 / 2) := le_max_left _ _
      linarith
    have ha_pos : 0 < a := by
      have : (1 / 2 : ℝ) ≤ max m (1 / 2) := le_max_right _ _
      linarith
    have had_lt : a + δ < 1 := by linarith
    obtain ⟨hcr, hcid, hcd_le, hcW⟩ := clamp_props ha_pos hδ_pos had_lt
    let v : E8 → ℝ := fun x => clamp a δ (w x)
    have hv_cd : ContDiff ℝ 1 v := (clamp_contDiff ha_pos hδ_pos).comp hw_cd
    have hv_eq : ∀ x : E8, R ≤ ‖x‖ → ‖x‖ < 4 * R → v x = u x := by
      intro x hx1 hx2
      have hφ0 : φ x = 0 := hφ_supp x hx1
      have hux_le : |u x| ≤ a := le_trans (hu_le_m x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx2.le)) ha_gt_m.le
      simp only [v, w, hφ0, add_zero]
      exact hcid (u x) hux_le
    -- Apply calibration inequality to v
    have hcal := energy_le_of_in_strip hu hpos hlim hR hv_cd (fun x => hcr (w x)) hv_eq
    -- Compare energyDens v x ≤ energyDens w x + 4 δ^2
    have hpt : ∀ x : E8, energyDens v x ≤ energyDens w x + 4 * δ ^ 2 := by
      intro x
      have hchain : fderiv ℝ v x = (clampDeriv a δ (w x)) • fderiv ℝ w x := by
        have h1 := (clamp_hasDerivAt ha_pos hδ_pos (w x)).hasFDerivAt.comp x
          (hw_cd.differentiable (by norm_num) x).hasFDerivAt
        change fderiv ℝ (clamp a δ ∘ w) x = _
        rw [h1.fderiv]
        ext y; simp [ContinuousLinearMap.smulRight_apply, mul_comm]
      have hnorm : ‖fderiv ℝ v x‖ ≤ ‖fderiv ℝ w x‖ := by
        rw [hchain, norm_smul, Real.norm_eq_abs]
        calc |clampDeriv a δ (w x)| * ‖fderiv ℝ w x‖
            ≤ 1 * ‖fderiv ℝ w x‖ := mul_le_mul_of_nonneg_right (hcd_le (w x)) (norm_nonneg _)
          _ = ‖fderiv ℝ w x‖ := one_mul _
      have hnorm_sq : ‖fderiv ℝ v x‖ ^ 2 ≤ ‖fderiv ℝ w x‖ ^ 2 := by
        nlinarith [norm_nonneg (fderiv ℝ v x), norm_nonneg (fderiv ℝ w x)]
      have hW_gap : (1 - a ^ 2) ^ 2 / 4 ≤ 4 * δ ^ 2 := by
        have h1 : (1 - a ^ 2) ^ 2 / 4 = 4 * δ ^ 2 * (1 - δ) ^ 2 := by dsimp [a]; ring
        rw [h1]
        have h2 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg δ]
      have hW_le := hcW (w x)
      unfold energyDens
      linarith
    have hEv_cont : Continuous (energyDens v) := by
      have h1 : Continuous (fderiv ℝ v) :=
        (hv_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      exact ((h1.norm.pow 2).div_const 2).add
        ((((continuous_const.sub (hv_cd.continuous.pow 2)).pow 2)).div_const 4)
    have hEw_cont : Continuous (energyDens w) := by
      have h1 : Continuous (fderiv ℝ w) :=
        (hw_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      exact ((h1.norm.pow 2).div_const 2).add
        ((((continuous_const.sub (hw_cd.continuous.pow 2)).pow 2)).div_const 4)
    have hEv_int : IntegrableOn (energyDens v) (Metric.ball (0 : E8) R) volume :=
      (hEv_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    have hEw_int : IntegrableOn (energyDens w) (Metric.ball (0 : E8) R) volume :=
      (hEw_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    have hconst_int : IntegrableOn (fun _ : E8 => 4 * δ ^ 2) (Metric.ball (0 : E8) R) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hle2 := MeasureTheory.setIntegral_mono_on hEv_int (hEw_int.add hconst_int)
      measurableSet_ball (fun x _ => hpt x)
    change ∫ x in Metric.ball (0 : E8) R, energyDens v x ≤
      ∫ x in Metric.ball (0 : E8) R, (energyDens w x + 4 * δ ^ 2) at hle2
    rw [MeasureTheory.integral_add hEw_int hconst_int, MeasureTheory.setIntegral_const, smul_eq_mul] at hle2
    have hterm_le : volB * (4 * δ ^ 2) ≤ ε := by
      calc volB * (4 * δ ^ 2)
          ≤ (volB + 1) * (4 * δ ^ 2) := by nlinarith [sq_nonneg δ]
        _ ≤ (volB + 1) * (4 * (ε / (4 * (volB + 1)))) := by nlinarith [hδ_sq]
        _ = ε := by field_simp [show volB + 1 ≠ 0 by positivity]
    change ∫ x in Metric.ball (0 : E8) R, energyDens u x ≤
      (∫ x in Metric.ball (0 : E8) R, energyDens w x) + ε
    have hreal : (volume.real (Metric.ball (0 : E8) R)) = volB := rfl
    rw [hreal] at hle2
    linarith

