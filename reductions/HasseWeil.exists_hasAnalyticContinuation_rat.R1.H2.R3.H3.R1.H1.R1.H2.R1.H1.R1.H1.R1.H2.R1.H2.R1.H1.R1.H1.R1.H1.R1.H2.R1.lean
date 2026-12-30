import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/drdedge/open-math-agents/blob/1959982e0489a087b2ebc4aac27f2b11d92fdf9b/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/1deb5052715f09f8c13cf6eaab430d3a527170fd/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean
namespace Sprint13
open Filter UpperHalfPlane Function.Periodic
open scoped Classical Manifold Topology NNReal
noncomputable section

theorem analytic (a : ℕ → ℂ) (h0 : a 0 = 0) (h : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ)^2) :
    let F := fun z : ℍ => ∑' n : ℕ, a n * qParam 1 z ^ n
    MDiff F ∧ IsZeroAtImInfty F ∧
      ∀ z : ℍ, HasSum (fun n : ℕ => a n • qParam 1 z ^ n) (F z) := by
  intro F
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have hr : 1 ≤ P.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    lift r to NNReal using hr.ne_top
    have hr' : ‖(r : ℝ)‖ < 1 := by simpa using hr
    apply FormalMultilinearSeries.le_radius_of_summable
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr')
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity)
  have hp := (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).mono zero_lt_one hr
  have he : F = fun z : ℍ => P.sum (qParam 1 z) := by
    funext z
    change _ = FormalMultilinearSeries.ofScalarsSum a (qParam 1 z)
    simp only [F, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
  have hmem (z : ℍ) : qParam 1 z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    exact Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    intro z
    have hd := (hp.analyticAt_of_mem (hmem z)).differentiableAt.comp (z : ℂ)
      (Function.Periodic.differentiable_qParam (h := 1) (z : ℂ))
    exact hd.mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
  · have hp0 : P.sum 0 = 0 := by
      change FormalMultilinearSeries.ofScalarsSum a (0 : ℂ) = 0
      simp [h0]
    rw [he, IsZeroAtImInfty, Filter.ZeroAtFilter]
    have ht := hp.analyticAt.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
    rw [hp0] at ht
    exact ht
  · intro z
    rw [he]
    simpa only [P, zero_add, FormalMultilinearSeries.ofScalars_apply_eq] using
      hp.hasSum (hmem z)

end
end Sprint13

namespace Sprint13
namespace RationalCusp

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups Manifold

private theorem vertical {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (x : ℝ)
    (h : ∀ z : ℍ, z.re = x → F z = G z) : F = G := by
  let p : ℂ := (x : ℂ) + Complex.I
  have hp : p ∈ {w : ℂ | 0 < w.im} := by simp [p]
  have acc : p ∈ closure ({w : ℂ | (F ∘ ofComplex) w = (G ∘ ofComplex) w} \ {p}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := ε / 2
    have ht : 0 < t := half_pos hε
    let q := p + (t : ℂ) * Complex.I
    have hq : 0 < q.im := by
      simp only [q, p, Complex.add_im, Complex.ofReal_im, Complex.I_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      exact add_pos one_pos ht
    have hd : dist q p = t := by
      simp [q, dist_eq_norm, abs_of_pos ht]
    refine ⟨q, ⟨?_, ?_⟩, ((dist_comm p q).trans hd).trans_lt (half_lt_self hε)⟩
    · change F (ofComplex q) = G (ofComplex q)
      apply h
      rw [ofComplex_apply_of_im_pos hq]
      simp [q, p]
    · change q ≠ p
      exact dist_pos.mp (hd.symm ▸ ht)
  have u := (UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upperHalfPlaneSet
  have v := (UpperHalfPlane.mdifferentiable_iff.mp hG).analyticOnNhd isOpen_upperHalfPlaneSet
  have eq := u.eqOn_of_preconnected_of_mem_closure v
    (convex_halfSpace_im_gt 0).isPreconnected hp acc
  funext z
  simpa only [Function.comp_apply, ofComplex_apply] using eq (show (z : ℂ) ∈
    {w : ℂ | 0 < w.im} from z.im_pos)

private theorem strip {M : ℕ} (hM : 0 < M) (F : ℍ → ℂ)
    (hF : ∀ δ ∈ Gamma1 M, F ∣[(1 : ℤ)] δ = F) (γ : SL(2, ℤ)) (z : ℍ) :
    ∃ w : ℍ, |w.re| ≤ (M : ℝ) ∧ w.im = z.im ∧ (F ∣[(1 : ℤ)] γ) w = (F ∣[(1 : ℤ)] γ) z := by
  let g : SlashInvariantForm ((Gamma M).map (mapGL ℝ)) 1 :=
    { toFun := F ∣[(1 : ℤ)] γ
      slash_action_eq' := by
        rintro _ ⟨δ, hδ, rfl⟩
        have hm := (Gamma_normal M).conj_mem δ hδ γ
        obtain ⟨ha, _, hc, hd⟩ := Gamma_mem.mp hm
        have hu := hF (γ * δ * γ⁻¹) ((Gamma1_mem M _).mpr ⟨ha, hd, hc⟩)
        change (F ∣[(1 : ℤ)] γ) ∣[(1 : ℤ)] δ = F ∣[(1 : ℤ)] γ
        rw [← SlashAction.slash_mul, show γ * δ = γ * δ * γ⁻¹ * γ by group,
          SlashAction.slash_mul, hu] }
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico (Nat.cast_pos.mpr hM : (0 : ℝ) < M)
    z.re 0
  let w := ((M : ℝ) * (n : ℝ)) +ᵥ z
  have hwr : w.re ∈ Set.Ico 0 (M : ℝ) := by
    simpa [w, zsmul_eq_mul, mul_comm, add_comm] using hn
  refine ⟨w, ?_, by simp [w], ?_⟩
  · rw [abs_of_nonneg hwr.1]
    exact hwr.2.le
  · exact SlashInvariantForm.vAdd_width_periodic M 1 n g z

private theorem distance (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) (z : ℍ) :
    ‖((γ • z : ℍ) : ℂ) - (((γ 0 0 : ℚ) / (γ 1 0 : ℚ) : ℚ) : ℂ)‖ =
      1 / (|(γ 1 0 : ℝ)| * ‖denom γ z‖) := by
  have det : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have det' : (γ 0 0 : ℂ) * γ 1 1 - (γ 0 1 : ℂ) * γ 1 0 = 1 := by exact_mod_cast det
  have hc' : (γ 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hD : denom γ z ≠ 0 := denom_ne_zero _ _
  have hnum : num γ z = (γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ) := by simp [num]
  have hden : denom γ z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
    simp [ModularGroup.denom_apply]
  have he : ((γ • z : ℍ) : ℂ) - (((γ 0 0 : ℚ) / (γ 1 0 : ℚ) : ℚ) : ℂ) =
      -1 / ((γ 1 0 : ℂ) * denom γ z) := by
    have hpos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
    rw [ModularGroup.sl_moeb, coe_smul_of_det_pos hpos, hnum]
    push_cast
    field_simp
    rw [hden]
    linear_combination -det'
  rw [he, norm_div, norm_neg, norm_one, norm_mul]
  rw [Complex.norm_intCast]

private theorem height {M : ℕ} (hM : 0 < M) (F : ℍ → ℂ)
    (hF : ∀ δ ∈ Gamma1 M, F ∣[(1 : ℤ)] δ = F)
    (hi : IsZeroAtImInfty F)
    (hb : ∀ r : ℚ, ∀ ε : ℝ, 0 < ε → ∃ «η» : ℝ, 0 < «η» ∧
      ∀ z : ℍ, z.im ≤ «η» → ‖(z : ℂ) - (r : ℂ)‖ ≤ 2 * z.im → z.im * ‖F z‖ ≤ ε)
    (γ : SL(2, ℤ)) : IsZeroAtImInfty (F ∣[(1 : ℤ)] γ) := by
  by_cases hc : γ 1 0 = 0
  · rw [ModularForm.SL_slash]
    exact hi.slash 1 (by simp [hc])
  let c : ℝ := γ 1 0
  let d : ℝ := γ 1 1
  let r := (γ 0 0 : ℚ) / (γ 1 0 : ℚ)
  have hc' : c ≠ 0 := Int.cast_ne_zero.mpr hc
  have hc0 : 0 < |c| := abs_pos.mpr hc'
  rw [isZeroAtImInfty_iff]
  intro ε hε
  obtain ⟨«η», hη, hbound⟩ := hb r (ε / (2 * |c|)) (by positivity)
  refine ⟨max ((|c| * M + |d|) / |c|) (1 / («η» * |c| ^ 2)), ?_⟩
  intro τ hτ
  obtain ⟨z, hzr, hzi, he⟩ := strip hM F hF γ τ
  rw [← he]
  rw [← hzi, max_le_iff] at hτ
  have hpos := z.im_pos
  have hD : 0 < ‖denom γ z‖ := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hDi : |(denom γ z).im| = |c| * z.im := by
    simp [ModularGroup.denom_apply, Complex.mul_im, c, abs_mul, abs_of_pos hpos]
  have hlow : |c| * z.im ≤ ‖denom γ z‖ :=
    hDi ▸ Complex.abs_im_le_norm (denom γ z)
  have hupp : ‖denom γ z‖ ≤ 2 * |c| * z.im := by
    have hDr : (denom γ z).re = c * z.re + d := by
      simp [ModularGroup.denom_apply, Complex.mul_re, c, d]
    calc
      _ ≤ |(denom γ z).re| + |(denom γ z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |c * z.re + d| + |c| * z.im := by rw [hDi, hDr]
      _ ≤ (|c * z.re| + |d|) + |c| * z.im := by
        exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|c| * M + |d|) + |c| * z.im := by
        rw [abs_mul]
        gcongr
      _ ≤ _ := by linarith only [(div_le_iff₀ hc0).mp hτ.1]
  have hsmall : (γ • z).im ≤ «η» := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, div_le_iff₀ (by positivity)]
    have hx := (div_le_iff₀ (show 0 < «η» * |c| ^ 2 by positivity)).mp hτ.2
    calc
      z.im ≤ «η» * (|c| * z.im) ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_right hx hpos.le]
      _ ≤ _ := by gcongr
  have hcone : ‖((γ • z : ℍ) : ℂ) - (r : ℂ)‖ ≤ 2 * (γ • z).im := by
    dsimp only [r]
    rw [distance γ hc z, ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
    change 1 / (|c| * ‖denom γ z‖) ≤ 2 * (z.im / ‖denom γ z‖ ^ 2)
    field_simp <;> linarith only [hupp]
  have huse := hbound (γ • z) hsmall hcone
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq] at huse
  rw [ModularForm.SL_slash_apply, zpow_neg, zpow_one, norm_mul, norm_inv, ← div_eq_mul_inv]
  calc
    _ = (z.im / ‖denom γ z‖ ^ 2 * ‖F (γ • z)‖) * (‖denom γ z‖ / z.im) := by
      field_simp <;> ring
    _ ≤ (ε / (2 * |c|)) * (2 * |c|) := by
      exact mul_le_mul huse ((div_le_iff₀ hpos).mpr hupp) (by positivity) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

set_option maxHeartbeats 1000000 in
theorem criterion :
  ∀ (M : ℕ), 0 < M → 3 ∣ M → ∀ F : ℍ → ℂ, MDiff F → IsZeroAtImInfty F →
    (∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
        (F ∣[(1 : ℤ)] (mapGL ℝ γ)) z =
          (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * F z) →
    (∀ r : ℚ, ∀ ε : ℝ, 0 < ε → ∃ «η» : ℝ, 0 < «η» ∧
      ∀ z : ℍ, z.im ≤ «η» → ‖(z : ℂ) - (r : ℂ)‖ ≤ 2 * z.im → z.im * ‖F z‖ ≤ ε) →
    ∃ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
      (f : ℍ → ℂ) = F ∧
      ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ) := by
  intro M hM h3 F hd hi hline hb
  letI : NeZero M := ⟨hM.ne'⟩
  have he (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) :
      F ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • F := by
    let u := if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1
    have hv : MDiff (u • F) := by
      change MDiff (fun z : ℍ => u * F z)
      exact MDifferentiable.mul mdifferentiable_const hd
    exact vertical (hd.slash 1 _) hv (-(γ 1 1 : ℝ) / (γ 1 0 : ℝ)) (hline γ hγ)
  have inv (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma1 M) : F ∣[(1 : ℤ)] δ = F := by
    have hv := ((Gamma1_mem M δ).mp hδ).2.1
    have hm : (δ 1 1 : ZMod 3) = 1 := by
      simpa only [map_intCast, map_one] using congrArg (ZMod.castHom h3 (ZMod 3)) hv
    rw [ModularForm.SL_slash]
    change F ∣[(1 : ℤ)] (mapGL ℝ δ) = F
    rw [he δ (Gamma1_in_Gamma0 M hδ), if_pos hm, one_smul]
  refine ⟨{ toFun := F, slash_action_eq' := ?_, holo' := hd, zero_at_cusps' := ?_ }, rfl, he⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    exact inv δ hδ
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    exact height hM F inv hi hb γ

end RationalCusp
end Sprint13




namespace LinearBound

open Ideal (absNorm span)
open scoped NumberField Classical

private noncomputable def fibre (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset

section

variable {K : Type} [Field K] [NumberField K]

private theorem mem_fibre {I : Ideal (𝓞 K)} {n : ℕ} :
    I ∈ fibre K n ↔ absNorm I = n := by
  simp [fibre]

private noncomputable def coeff (ψ : Ideal (𝓞 K) →* ℝ) (n : ℕ) : ℝ :=
  ∑ I ∈ fibre K n, ψ I

private theorem coeff_one (ψ : Ideal (𝓞 K) →* ℝ) : coeff ψ 1 = 1 := by
  have he : fibre K 1 = {1} := by
    apply Finset.ext
    intro I
    rw [mem_fibre, Ideal.absNorm_eq_one_iff, Finset.mem_singleton, Ideal.one_eq_top]
  rw [coeff, he, Finset.sum_singleton, map_one]

private noncomputable def multiples (C : Ideal (𝓞 K)) (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (fibre K n).filter fun I => C ∣ I

private theorem mem_multiples {C I : Ideal (𝓞 K)} {n : ℕ} :
    I ∈ multiples C n ↔ absNorm I = n ∧ C ∣ I := by
  rw [multiples, Finset.mem_filter, mem_fibre]

-- Multiplication by C bijects the smaller norm fibre with the multiples of C.
private theorem sum_multiples (ψ : Ideal (𝓞 K) →* ℝ) (C : Ideal (𝓞 K))
    (hC : absNorm C ≠ 0) (m : ℕ) :
    (∑ I ∈ multiples C m, ψ I) =
      ψ C * (if absNorm C ∣ m then coeff ψ (m / absNorm C) else 0) := by
  have hc : C ≠ 0 := by
    intro he
    apply hC
    rw [he, map_zero]
  by_cases h : absNorm C ∣ m
  · rw [if_pos h, coeff, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun I _ => C * I) ?_ ?_ ?_ ?_
    · intro I hI
      refine mem_multiples.mpr ⟨?_, dvd_mul_right _ _⟩
      rw [map_mul, mem_fibre.mp hI, Nat.mul_div_cancel' h]
    · intro I _ J _ hIJ
      exact mul_left_cancel₀ hc hIJ
    · intro I hI
      obtain ⟨he, J, rfl⟩ := mem_multiples.mp hI
      rw [map_mul] at he
      exact ⟨J, mem_fibre.mpr (mul_left_cancel₀ hC (he.trans (Nat.mul_div_cancel' h).symm)), rfl⟩
    · intro I _
      exact (map_mul ψ C I).symm
  · rw [if_neg h, mul_zero]
    apply Finset.sum_eq_zero
    intro I hI
    obtain ⟨he, hd⟩ := mem_multiples.mp hI
    have hd' := map_dvd absNorm hd
    rw [he] at hd'
    exact (h hd').elim

private theorem maximal_of_norm_prime {A : Ideal (𝓞 K)} {p : ℕ}
    (hp : p.Prime) (ha : absNorm A = p) : A.IsMaximal := by
  have h : A.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [ha, Nat.irreducible_iff_prime, ← Nat.prime_iff]
    exact hp)
  apply h.isMaximal
  intro he
  exact hp.ne_zero (ha.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he))

set_option maxHeartbeats 800000 in
private theorem step (hdeg : Module.finrank ℚ K = 2) (χ : Ideal (𝓞 K) →* ℂ)
    (ψ : Ideal (𝓞 K) →* ℝ) (hupper : ∀ I, ψ I ≤ 1) (hp0 : ∀ I, 0 ≤ ψ I)
    (p : ℕ) (hp : p.Prime) (d : ℂ) :
    let D := span {(p : 𝓞 K)}
    ((D.IsPrime ∧ χ D = -d) ∨
      (χ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)) →
    ∀ n : ℕ, (∀ k ≤ n, coeff ψ k ≤ (k : ℝ)) → coeff ψ (p*n) ≤ ((p*n : ℕ) : ℝ) := by
  intro D casesP n ih
  have nonneg (k : ℕ) : 0 ≤ coeff ψ k := Finset.sum_nonneg fun I _ => hp0 I
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hbound : (2 : ℝ) * n ≤ ((p*n : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg _)
  have hD : absNorm D = p * p := by
    change absNorm (span {(p : 𝓞 K)}) = p * p
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg, pow_two]
  have hD0 : absNorm D ≠ 0 := by
    rw [hD]
    exact mul_ne_zero hp.ne_zero hp.ne_zero
  have sumD (n : ℕ) : (∑ I ∈ multiples D (p*n), ψ I) =
      ψ D * (if p ∣ n then coeff ψ (n/p) else 0) := by
    rw [sum_multiples ψ D hD0, hD, Nat.mul_div_mul_left _ _ hp.pos]
    simp only [Nat.mul_dvd_mul_iff_left hp.pos]
  have cover {I : Ideal (𝓞 K)} {n : ℕ} (hi : absNorm I = p * n) :
      ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ D ≤ Q ∧ Q ∣ I := by
    have hpi : p ∣ absNorm I := ⟨n, hi⟩
    obtain ⟨Q, hQ, hu, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpi
    have hm : (p : ℤ) ∈ Q.under ℤ := by
      rw [hu]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at hm
    refine ⟨Q, hQ, ?_, hd⟩
    change span {(p : 𝓞 K)} ≤ Q
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [map_natCast] using hm
  rcases casesP with ⟨hprime, hs⟩ | ⟨hs, A, B, hne, ha, hb, hab⟩
  · -- Inert primes contribute only in pairs of rational norm factors.
    have hmax := hprime.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp hD0)

    have hu : multiples D (p*n) = fibre K (p*n) := by
      apply Finset.ext
      intro I
      rw [mem_multiples, mem_fibre]
      refine ⟨And.left, fun hi => ⟨hi, ?_⟩⟩
      obtain ⟨Q, hQ, hle, hd⟩ := cover hi
      rw [hmax.eq_of_le hQ.ne_top hle]
      exact hd
    have he := sumD n
    rw [hu] at he
    change coeff ψ (p*n) = _ at he
    rw [he]
    apply le_trans _ hbound
    split_ifs
    · have h := ih (n/p) (Nat.div_le_self _ _)
      have hle : ((n/p : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n p
      have hh := mul_le_mul_of_nonneg_right (hupper D) (nonneg (n/p))
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [mul_zero]
      positivity
  ·
    have ma := maximal_of_norm_prime hp ha
    have mb := maximal_of_norm_prime hp hb
    have hu : multiples A (p*n) ∪ multiples B (p*n) = fibre K (p*n) := by
      apply Finset.ext
      intro I
      rw [Finset.mem_union, mem_multiples, mem_multiples, mem_fibre]
      refine ⟨fun h => h.elim And.left And.left, ?_⟩
      intro hi
      obtain ⟨Q, hQ, hle, hd⟩ := cover hi
      rw [← hab] at hle
      rcases hQ.isPrime.mul_le.mp hle with h | h
      · left
        rw [ma.eq_of_le hQ.ne_top h]
        exact ⟨hi, hd⟩
      · right
        rw [mb.eq_of_le hQ.ne_top h]
        exact ⟨hi, hd⟩
    have sumP (C : Ideal (𝓞 K)) (hC : absNorm C = p) :
        (∑ I ∈ multiples C (p*n), ψ I) = ψ C * coeff ψ n := by
      have hc : absNorm C ≠ 0 := by
        rw [hC]
        exact hp.ne_zero
      rw [sum_multiples ψ C hc, hC, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp.pos]
    have he := Finset.sum_union_inter (s₁ := multiples A (p*n)) (s₂ := multiples B (p*n))
      (f := fun I => ψ I)
    rw [hu, sumP A ha, sumP B hb] at he
    have h0 : 0 ≤ ∑ I ∈ multiples A (p*n) ∩ multiples B (p*n), ψ I :=
      Finset.sum_nonneg fun I _ => hp0 I
    unfold coeff at *
    apply le_trans _ hbound
    have h1 := mul_le_mul_of_nonneg_right (hupper A) (nonneg n)
    have h2 := mul_le_mul_of_nonneg_right (hupper B) (nonneg n)
    linarith [ih n le_rfl]

end

theorem bound (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ) (hN : 1 < N)
    (hz : ∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N)
    (ho : ∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1)
    (hs : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)) :
    ∀ n : ℕ, ‖∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I‖ ≤ (n : ℝ) := by
  let w : Ideal (𝓞 K) →* ℝ := {
    toFun := fun I => ‖ψ I‖
    map_one' := by rw [map_one, norm_one]
    map_mul' := fun I J => by rw [map_mul, norm_mul] }
  have hp0 (I) : 0 ≤ w I := norm_nonneg (ψ I)
  obtain ⟨m,hm,horder⟩ := ho
  have hb (I) : w I ≤ 1 := by
    change ‖ψ I‖ ≤ 1
    rcases horder I with he | he
    · simp [he]
    exact (Complex.norm_eq_one_of_pow_eq_one he hm.ne').le
  have estimate (n : ℕ) : coeff w n ≤ (n : ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hc : n.Coprime N
      · by_cases h1 : n = 1
        · simp [h1, coeff_one]
        have hn : n ≠ 0 := by
          intro e
          rw [e, Nat.coprime_zero_left] at hc
          omega
        obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h1
        have hpn := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (show p ∣ n from ⟨k,hk⟩))
        have hkn : k < n := by
          have hk0 : k ≠ 0 := fun e => hn (by rw [hk,e,mul_zero])
          rw [hk]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
        rw [hk]
        exact step hdeg ψ w hb hp0 p hp _ (hs p hp hpn) k
          (fun j hj => ih j (lt_of_le_of_lt hj hkn))
      · have he : coeff w n = 0 := by
          unfold coeff
          apply Finset.sum_eq_zero
          intro I hi
          have hi' := mem_fibre.mp hi
          change ‖ψ I‖ = 0
          rw [(hz I).mpr (by rwa [hi']), norm_zero]
        rw [he]
        positivity
  intro n
  rw [finsum_mem_eq_finite_toFinset_sum (fun I => ψ I)
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n)]
  change ‖∑ I ∈ fibre K n, ψ I‖ ≤ (n : ℝ)
  exact le_trans (norm_sum_le (fibre K n) (fun I => ψ I)) (estimate n)

end LinearBound
namespace Boundary
open Ideal (absNorm span)
open scoped NumberField Classical
private def Residues : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) ∧
      (∃ q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ ∃ A B : Ideal (𝓞 K),
        absNorm A = q ∧ absNorm B = q ∧ ψ A ≠ ψ B)) →
    ∀ d : ℕ, 0 < d → ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
      ∀ j : Fin d, ∀ n : ℕ,
        ‖∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J ≤ n ∧ absNorm J % d = j.val}, ψ I‖ ≤
          C + u * (n + 1 : ℝ)


namespace CoprimeRepresentatives

open NumberField
open Ideal (absNorm span)
open scoped NumberField Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private theorem coprimeNorm {m : ℕ} {J : Ideal (𝓞 K)}
    (h : span {(m : 𝓞 K)} ⊔ J = ⊤) : m.Coprime (absNorm J) := by
  by_contra hn
  obtain ⟨p, hp, hm, hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨P, hmax, he, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J hj
  have hmem : (p : 𝓞 K) ∈ P := by
    have h' : (p : ℤ) ∈ P.under ℤ := by
      rw [he]
      exact Ideal.mem_span_singleton_self _
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P at h'
    rwa [map_natCast] at h'
  have hle : span {(m : 𝓞 K)} ⊔ J ≤ P :=
    sup_le ((Ideal.span_singleton_le_iff_mem P).mpr
      (Ideal.mem_of_dvd P (Nat.cast_dvd_cast hm) hmem)) (Ideal.dvd_iff_le.mp hd)
  rw [h] at hle
  exact hmax.ne_top (top_unique hle)

set_option maxHeartbeats 800000 in
private theorem representative (D : ℕ) (hD : 0 < D) (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, D.Coprime (absNorm J.1) ∧ ClassGroup.mk0 J = C := by
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C⁻¹
  let L := span {((2 * D : ℕ) : 𝓞 K)}
  have hl : L ≠ 0 := by
    change span {((2 * D : ℕ) : 𝓞 K)} ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (by positivity)
  have hi : I.1 ≠ 0 := nonZeroDivisors.coe_ne_zero I
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq
    (show I.1 * L ≤ I.1 from Ideal.mul_le_left) (mul_ne_zero hi hl)
  have hs : span {x} ≤ I.1 := le_sup_right.trans hx.le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hs
  have he : L ⊔ J = ⊤ := by
    apply mul_left_cancel₀ hi
    rw [Ideal.mul_sup, ← hJ, hx, Ideal.mul_top]
  have hc : (2 * D).Coprime (absNorm J) := coprimeNorm he
  have hj : J ≠ 0 := by
    intro h
    change J = ⊥ at h
    rw [h, Ideal.absNorm_bot, Nat.coprime_zero_right] at hc
    omega
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero] at hJ
    exact mul_ne_zero hi hj hJ.symm
  let A : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
  refine ⟨A, hc.of_dvd_left (dvd_mul_left D 2), ?_⟩
  have hg : ClassGroup.mk0 A = (ClassGroup.mk0 I)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x, hx0, (mul_comm J I.1).trans hJ.symm⟩
  rwa [hI, inv_inv] at hg

theorem representatives :
  ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  ∃ (k : ℕ) (J : Fin k → Ideal (𝓞 K)),
    (∀ i, J i ≠ ⊥ ∧ D.Coprime (absNorm (J i))) ∧
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃! i, Submodule.IsPrincipal (J i * I) := by
  intro K _ _ D hD
  choose J hc he using representative (K := K) D hD
  let e := (Fintype.equivFin (ClassGroup (𝓞 K))).symm
  refine ⟨_, fun i => (J (e i)).1, fun i => ⟨nonZeroDivisors.coe_ne_zero _, hc _⟩, ?_⟩
  intro I hi
  let A : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
  have test (i) : Submodule.IsPrincipal ((J (e i)).1 * I) ↔ e i = (ClassGroup.mk0 A)⁻¹ := by
    conv_rhs => rw [← he (e i), eq_inv_iff_mul_eq_one, ← map_mul]
    exact (ClassGroup.mk0_eq_one_iff ((J (e i)) * A).2).symm
  refine ⟨e.symm ((ClassGroup.mk0 A)⁻¹), (test _).mpr (e.apply_symm_apply _), ?_⟩
  intro i hi'
  exact e.injective (((test i).mp hi').trans (e.apply_symm_apply _).symm)

end CoprimeRepresentatives


namespace CountGenerators

open NumberField NumberField.Units NumberField.mixedEmbedding.fundamentalCone
open Ideal (span)
open scoped NumberField Classical nonZeroDivisors

set_option maxHeartbeats 800000 in
theorem multiplicity :
  ∀ (K : Type) [Field K] [NumberField K], ∃ w : ℕ, 0 < w ∧
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → Submodule.IsPrincipal I →
    Nat.card {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
      span {x} = I} = w := by
  intro K _ _
  refine ⟨torsionOrder K, torsionOrder_pos K, ?_⟩
  intro I hi hp
  let p : {J : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal J.1} :=
    ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩, hp⟩
  let X := {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
    span {x} = I}
  let a (x : X) : integerSet K :=
    ⟨mixedEmbedding K (x.1 : K), mem_integerSet.mpr ⟨x.2.1, x.1, rfl⟩⟩
  have fst (x : X) : (integerSetEquiv K (a x)).1 = p := by
    apply Subtype.ext
    apply Subtype.ext
    change ((integerSetEquiv K (a x)).1 : Ideal (𝓞 K)) = I
    have he : (preimageOfMemIntegerSet (a x) : 𝓞 K) = x.1 :=
      preimageOfMemIntegerSet_mixedEmbedding (a x).2
    rw [integerSetEquiv_apply_fst, he]
    exact x.2.2
  let f (x : X) := (integerSetEquiv K (a x)).2
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have ha : a x = a y :=
        (integerSetEquiv K).injective (Prod.ext ((fst x).trans (fst y).symm) h)
      apply Subtype.ext
      exact RingOfIntegers.coe_injective
        ((mixedEmbedding_injective K) (congrArg Subtype.val ha))
    · intro u
      let b := (integerSetEquiv K).symm (p, u)
      have hb : integerSetEquiv K b = (p, u) := Equiv.apply_symm_apply _ _
      let y := (preimageOfMemIntegerSet b : 𝓞 K)
      have hy : mixedEmbedding K (y : K) = b.1 := mixedEmbedding_preimageOfMemIntegerSet b
      have hspan : span {y} = I := by
        unfold y
        rw [← integerSetEquiv_apply_fst, hb] <;> rfl
      let x : X := ⟨y, by rw [hy]; exact b.2.1, hspan⟩
      have hx : a x = b := Subtype.ext hy
      refine ⟨x, ?_⟩
      unfold f
      rw [hx, hb]
  exact Nat.card_congr (Equiv.ofBijective f hf)

end CountGenerators


namespace ArchimedeanSigns

open MeasureTheory Filter NumberField NumberField.InfinitePlace
open scoped NumberField Classical Topology

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
private theorem norm_nonnegative (x : 𝓞 K) (h : ∀ e : K →+* ℝ, 0 ≤ e (x : K)) :
    0 ≤ Algebra.norm ℤ x := by
  have fibre (w : InfinitePlace K) : ∃ t : ℝ, 0 ≤ t ∧
      (∏ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w), φ (x : K)) = (t : ℂ) := by
    have hs : (Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w)) =
        {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      calc
        InfinitePlace.mk φ = w ↔ InfinitePlace.mk w.embedding = InfinitePlace.mk φ := by
          rw [mk_embedding, eq_comm]
        _ ↔ _ := by
          rw [InfinitePlace.mk_eq_iff]
          exact or_congr eq_comm eq_comm
    rw [hs]
    by_cases hw : IsReal w
    · refine ⟨embedding_of_isReal hw (x : K), h _, ?_⟩
      rw [conjugate_embedding_eq_of_isReal hw, Finset.insert_eq_of_mem
        (Finset.mem_singleton_self _), Finset.prod_singleton, embedding_of_isReal_apply]
    · have he : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := by
        intro h'
        exact hw (InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h'.symm))
      refine ⟨Complex.normSq (w.embedding (x : K)), Complex.normSq_nonneg _, ?_⟩
      rw [Finset.prod_insert (by simpa using he), Finset.prod_singleton,
        ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]
  choose y hy hprod using fibre
  have hnorm : (∏ φ : K →+* ℂ, φ (x : K)) = ((Algebra.norm ℤ x : ℤ) : ℂ) := by
    calc
      _ = ∏ φ : K →ₐ[ℚ] ℂ, φ (x : K) :=
        Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)
      _ = algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) :=
        (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)).symm
      _ = _ := by rw [← Algebra.coe_norm_int, map_intCast]
  have hreal : ((Algebra.norm ℤ x : ℤ) : ℝ) = ∏ w, y w := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, ← hnorm, Complex.ofReal_prod,
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => φ (x : K))]
    exact Finset.prod_congr rfl fun w _ => hprod w
  have hnonneg : 0 ≤ ((Algebra.norm ℤ x : ℤ) : ℝ) := by
    rw [hreal]
    exact Finset.prod_nonneg fun w _ => hy w
  exact_mod_cast hnonneg

private theorem transfer (x y : 𝓞 K)
    (h : ∀ e : K →+* ℝ, e (x : K) < 0 ↔ e (y : K) < 0) (hx : Algebra.norm ℤ x < 0) :
    Algebra.norm ℤ y < 0 := by
  have hnz : y ≠ 0 := by
    intro hy
    apply hx.not_ge
    refine norm_nonnegative x fun e => le_of_not_gt ?_
    intro he
    have := (h e).mp he
    simp [hy] at this
  have hprod : 0 ≤ Algebra.norm ℤ x * Algebra.norm ℤ y := by
    rw [← map_mul]
    apply norm_nonnegative
    intro e
    change 0 ≤ e ((x : K) * (y : K))
    rw [map_mul]
    by_cases he : e (x : K) < 0
    · exact mul_nonneg_of_nonpos_of_nonpos he.le ((h e).mp he).le
    exact mul_nonneg (le_of_not_gt he) (le_of_not_gt (mt (h e).mpr he))
  have hny : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hnz
  exact (lt_or_gt_of_ne hny).resolve_right fun hy => (mul_neg_of_neg_of_pos hx hy).not_ge hprod

private theorem real_coordinate (e : K →+* ℝ) :
    ∃ w : {w : InfinitePlace K // IsReal w}, ∀ x : K, (mixedEmbedding K x).1 w = e x := by
  let φ := Complex.ofRealHom.comp e
  have hr : ComplexEmbedding.IsReal φ := by
    apply ComplexEmbedding.isReal_iff.mpr
    apply RingHom.ext
    intro x
    simp [φ]
  refine ⟨⟨InfinitePlace.mk φ, isReal_mk_iff.mpr hr⟩, fun x => ?_⟩
  apply Complex.ofReal_injective
  rw [mixedEmbedding.mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
  change (InfinitePlace.mk φ).embedding x = _
  rw [embedding_mk_eq_of_isReal hr] <;> rfl

set_option maxHeartbeats 1000000 in
theorem partition :
  ∀ (K : Type) [Field K] [NumberField K],
  ∃ (l : ℕ) (tag : mixedEmbedding.mixedSpace K → Fin l),
    (∀ i, volume (frontier {x | tag x = i}) = 0) ∧
    (∀ (c : ℝ), 0 < c → ∀ x, tag (c • x) = tag x) ∧
    ∀ x y : 𝓞 K, tag (mixedEmbedding K (x : K)) = tag (mixedEmbedding K (y : K)) →
      (∀ e : K →+* ℝ, e (x : K) < 0 ↔ e (y : K) < 0) ∧
      (Algebra.norm ℤ x < 0 ↔ Algebra.norm ℤ y < 0) := by
  intro K _ _
  let T := {w : InfinitePlace K // IsReal w}
  let M := mixedEmbedding.mixedSpace K
  let S (x : M) := {w : T | x.1 w < 0}
  let b := Fintype.equivFin (Set T)
  refine ⟨_, fun x => b (S x), ?_, ?_, ?_⟩
  · intro i
    have hz : volume (⋃ w : T, {x : M | x.1 w = 0}) = 0 :=
      measure_iUnion_null fun w => mixedEmbedding.volume_eq_zero w
    refine measure_mono_null ?_ hz
    intro x hx
    by_contra h
    have hn (w : T) : x.1 w ≠ 0 := fun hw => h (Set.mem_iUnion.mpr ⟨w, hw⟩)
    have he : ∀ᶠ y : M in 𝓝 x, ∀ w : T, y.1 w < 0 ↔ x.1 w < 0 := by
      apply Filter.eventually_all.mpr
      intro w
      have hf : Continuous (fun z : M => z.1 w) := (continuous_apply w).comp continuous_fst
      rcases lt_or_gt_of_ne (hn w) with hl | hg
      · have hl' : ∀ᶠ y : M in 𝓝 x, y.1 w < 0 := hf.tendsto x (gt_mem_nhds hl)
        exact hl'.mono fun _ h' => iff_of_true h' hl
      · have hg' : ∀ᶠ y : M in 𝓝 x, 0 < y.1 w := hf.tendsto x (lt_mem_nhds hg)
        exact hg'.mono fun _ h' => iff_of_false h'.not_gt hg.not_gt
    have he' : ∀ᶠ y : M in 𝓝 x, b (S y) = b (S x) :=
      he.mono fun y hy => congrArg b (Set.ext hy)
    obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually he').exists
    have hxi : b (S x) = i := hy'.symm.trans hy
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (he'.mono fun _ h' => h'.trans hxi))
  · intro c hc x
    apply congrArg b
    ext w
    change c * x.1 w < 0 ↔ x.1 w < 0
    conv_lhs => rw [← mul_zero c]
    exact mul_lt_mul_iff_right₀ hc
  · intro x y he
    have hs (e : K →+* ℝ) : e (x : K) < 0 ↔ e (y : K) < 0 := by
      obtain ⟨w, hw⟩ := real_coordinate e
      have hmem := Set.ext_iff.mp (b.injective he) w
      change (mixedEmbedding K (x : K)).1 w < 0 ↔ (mixedEmbedding K (y : K)).1 w < 0 at hmem
      rwa [hw, hw] at hmem
    exact ⟨hs, transfer x y hs, transfer y x (fun e => (hs e).symm)⟩

end ArchimedeanSigns


namespace MixedRegions

open MeasureTheory NumberField NumberField.mixedEmbedding.fundamentalCone
open Ideal (absNorm span)
open scoped NumberField Classical Pointwise

set_option maxHeartbeats 1000000 in
theorem regions :
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (l : ℕ) (tag : mixedEmbedding.mixedSpace K → Fin l),
      (∀ i, volume (frontier {x | tag x = i}) = 0) →
      (∀ (c : ℝ), 0 < c → ∀ x, tag (c • x) = tag x) →
    ∀ b : ℕ, 0 < b →
    let E := Fin 2 → ℝ
    ∀ e : E ≃L[ℝ] mixedEmbedding.mixedSpace K,
    ∃ s : Fin l → Set E, (∀ i, Bornology.IsBounded (s i) ∧ volume (frontier (s i)) = 0) ∧
      ∀ i (n : ℕ), 0 < n → ∀ (x : 𝓞 K) (y : E), e y = mixedEmbedding K (x : K) →
        ((Real.sqrt n)⁻¹ • y ∈ s i ↔ mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
          tag (mixedEmbedding K (x : K)) = i ∧ absNorm (span {x}) ≤ b * n) := by
  intro K _ _ hK l tag hfront hsmul b hb E e
  let M := mixedEmbedding.mixedSpace K
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hc : 0 < (Real.sqrt b)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hb')
  let f : E ≃L[ℝ] M := e.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc.ne'))
  let S (i : Fin l) := normLeOne K ∩ {z | tag z = i}
  refine ⟨fun i => f ⁻¹' S i, ?_, ?_⟩
  · intro i
    refine ⟨f.antilipschitz.isBounded_preimage
      ((isBounded_normLeOne K).subset Set.inter_subset_left), ?_⟩
    have hz : volume (frontier (S i)) = 0 :=
      measure_mono_null (frontier_inter_subset _ _)
        (measure_union_null (measure_mono_null Set.inter_subset_left (volume_frontier_normLeOne K))
          (measure_mono_null Set.inter_subset_right (hfront i)))
    haveI : SigmaFinite (volume.map f) := f.toHomeomorph.measurableEmbedding.sigmaFinite_map
    have hmap : (volume.map f) ≪ (volume : Measure M) :=
      Measure.absolutelyContinuous_isAddHaarMeasure _ _
    refine measure_mono_null (f.continuous.frontier_preimage_subset _) ?_
    rw [← Measure.map_apply f.continuous.measurable isClosed_frontier.measurableSet]
    exact hmap hz
  intro i n hn x y hy
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let c := (Real.sqrt b * Real.sqrt n)⁻¹
  have hc' : 0 < c := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hb') (Real.sqrt_pos.mpr hn'))
  have hf : f ((Real.sqrt n)⁻¹ • y) = c • mixedEmbedding K (x : K) := by
    change (Real.sqrt b)⁻¹ • e ((Real.sqrt n)⁻¹ • y) = _
    rw [map_smul, hy, smul_smul, ← mul_inv]
  have hx : (absNorm (span {x}) : ℝ) = mixedEmbedding.norm (mixedEmbedding K (x : K)) := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs,
      Algebra.coe_norm_int, mixedEmbedding.norm_eq_norm]
  have le : mixedEmbedding.norm (c • mixedEmbedding K (x : K)) ≤ 1 ↔
      absNorm (span {x}) ≤ b * n := by
    rw [mixedEmbedding.norm_smul, hK, abs_of_pos hc', ← hx]
    unfold c
    rw [inv_pow, mul_pow, Real.sq_sqrt hb'.le, Real.sq_sqrt hn'.le,
      inv_mul_le_iff₀ (mul_pos hb' hn'), mul_one, ← Nat.cast_mul, Nat.cast_le]
  change (f ((Real.sqrt n)⁻¹ • y) ∈ normLeOne K ∧ tag (f ((Real.sqrt n)⁻¹ • y)) = i) ↔ _
  rw [hf, mem_normLeOne, smul_mem_iff_mem hc'.ne', le, hsmul _ hc']
  tauto

end MixedRegions


namespace TranslatedLattices

open NumberField
open Ideal (absNorm span)
open scoped NumberField Classical Pointwise nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1100000 in
private theorem coordinates (hK : Module.finrank ℚ K = 2) (I : (Ideal (𝓞 K))⁰) :
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    ∃ e : E ≃L[ℝ] mixedEmbedding.mixedSpace K, ∀ y, y ∈ L ↔
      ∃ x : 𝓞 K, x ∈ I.1 ∧ e y = mixedEmbedding K (x : K) := by
  intro E L
  let A := FractionalIdeal.mk0 K I
  let a := Pi.basisFun ℝ (Fin 2)
  let b := mixedEmbedding.fractionalIdealLatticeBasis K A
  let u : Fin 2 ≃ Module.Free.ChooseBasisIndex ℤ A := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b, mixedEmbedding.finrank, hK])
  let e := (a.equiv b u).toContinuousLinearEquiv
  let g := e.toLinearEquiv.restrictScalars ℤ
  let Z := Submodule.span ℤ (Set.range a)
  have image : Z.map g.toLinearMap = Submodule.span ℤ (Set.range b) := by
    unfold Z
    rw [Submodule.map_span, ← Set.range_comp]
    have eq : g ∘ a = b ∘ u := by
      funext i
      change a.equiv b u (a i) = b (u i)
      rw [Module.Basis.equiv_apply]
    change Submodule.span ℤ (Set.range (g ∘ a)) = _
    rw [eq, u.surjective.range_comp]
  refine ⟨e, fun y => ?_⟩
  have hm : y ∈ L ↔ e y ∈ Submodule.span ℤ (Set.range b) := by
    change y ∈ Z ↔ g y ∈ _
    rw [← image, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rw [hm]
  unfold b
  rw [mixedEmbedding.mem_span_fractionalIdealLatticeBasis]
  constructor
  · rintro ⟨z, hz, he⟩
    change z ∈ (I.1 : FractionalIdeal (𝓞 K)⁰ K) at hz
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact ⟨x, hx, he.symm⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨(x : K), ?_, he.symm⟩
    change (x : K) ∈ (I.1 : FractionalIdeal (𝓞 K)⁰ K)
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩

set_option maxHeartbeats 1100000 in
theorem translates :
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ D : ℕ, 0 < D → ∀ J : Ideal (𝓞 K), J ≠ ⊥ → D.Coprime (absNorm J) →
    let R := 𝓞 K ⧸ span {(D : 𝓞 K)}
    let π := Ideal.Quotient.mk (span {(D : 𝓞 K)})
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    ∃ (e : E ≃L[ℝ] mixedEmbedding.mixedSpace K) (v : R → E),
      ∀ r y, y ∈ L ↔ ∃ x : 𝓞 K, x ∈ J ∧ π x = r ∧ e (y + v r) = mixedEmbedding K (x : K) := by
  intro K _ _ hK D hD J hJ hco R π E L
  let P := span {(D : 𝓞 K)}
  have hP : P ≠ 0 := by
    change span {(D : 𝓞 K)} ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hD.ne'
  have hc : IsCoprime P J :=
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr (hco.cast (R := 𝓞 K))).of_isCoprime_of_dvd_right
      (Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem J))
  have rep (r : R) : ∃ x : 𝓞 K, x ∈ J ∧ π x = r := by
    have h1 : (1 : 𝓞 K) ∈ P ⊔ J := by rw [hc.sup_eq]; trivial
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp h1
    have ha' : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hb' := congrArg π he
    rw [map_add, ha', zero_add, map_one] at hb'
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨b * z, J.mul_mem_right _ hb, ?_⟩
    rw [map_mul, hb', one_mul]
    exact hz
  choose a ha hπ using rep
  let I : (Ideal (𝓞 K))⁰ := ⟨P * J, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hP hJ)⟩
  have shift (r : R) (x : 𝓞 K) : x - a r ∈ I.1 ↔ x ∈ J ∧ π x = r := by
    change x - a r ∈ P * J ↔ _
    rw [Ideal.mul_eq_inf_of_isCoprime hc, Submodule.mem_inf]
    have hπ' : x - a r ∈ P ↔ π x = r := by
      have h : π x = π (a r) ↔ x - a r ∈ P := Ideal.Quotient.eq
      rw [hπ] at h
      exact h.symm
    rw [hπ', and_comm]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => J.sub_mem h (ha r)⟩
    simpa using J.add_mem h (ha r)
  obtain ⟨e, he⟩ := coordinates hK I
  let v (r : R) := e.symm (mixedEmbedding K (a r : K))
  have hv (r : R) : e (v r) = mixedEmbedding K (a r : K) := e.apply_symm_apply _
  refine ⟨e, v, fun r y => ?_⟩
  rw [he]
  constructor
  · rintro ⟨x, hx, hy⟩
    have hx' := (shift r (x + a r)).mp (by simpa using hx)
    refine ⟨x + a r, hx'.1, hx'.2, ?_⟩
    rw [map_add, hy, hv, ← map_add]; rfl
  · rintro ⟨x, hx, hr, hy⟩
    refine ⟨x - a r, (shift r x).mpr ⟨hx, hr⟩, ?_⟩
    change e y = mixedEmbedding K ((x : K) - (a r : K))
    rw [map_sub, ← hy, map_add, hv, add_sub_cancel_right]

end TranslatedLattices


namespace CancelClass

open Ideal (absNorm span)
open scoped NumberField Classical

theorem cancel :
  ∀ (K : Type) [Field K] [NumberField K] (q d : ℕ), q.Prime →
    ∀ P Q J I I' : Ideal (𝓞 K), absNorm P = q → absNorm Q = q →
    (q*d).Coprime (absNorm J) → ∀ x y : 𝓞 K,
    span {x} = J * I → span {y} = J * I' →
    (x ∈ P ↔ y ∈ Q) → (Algebra.norm ℤ x < 0 ↔ Algebra.norm ℤ y < 0) →
    ((q*d : ℕ) : ℤ) ∣ Algebra.norm ℤ x - Algebra.norm ℤ y →
    (P ∣ I ↔ Q ∣ I') ∧ absNorm I % (q*d) = absNorm I' % (q*d) := by
  intro K _ _ q d hq P Q J I I' hP hQ hj x y hx hy hmem hsign hm
  have equiv (L T : Ideal (𝓞 K)) (a : 𝓞 K) (hL : absNorm L = q)
      (ha : span {a} = J * T) : L ∣ T ↔ a ∈ L := by
    have hp : L.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
      rw [hL, Nat.irreducible_iff_prime, ← Nat.prime_iff]
      exact hq)
    have hL0 : L ≠ ⊥ := by
      intro h
      exact hq.ne_zero (hL.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))
    have hJ : ¬ L ∣ J := by
      intro hd
      have hm' := map_dvd absNorm hd
      rw [hL] at hm'
      exact (hq.coprime_iff_not_dvd.mp (hj.of_dvd_left (dvd_mul_right q d))) hm'
    rw [← Ideal.dvd_span_singleton, ha]
    exact ⟨fun h => dvd_mul_of_dvd_right h _,
      fun h => ((Ideal.prime_of_isPrime hL0 hp).dvd_or_dvd h).resolve_left hJ⟩
  refine ⟨(equiv P I x hP hx).trans (hmem.trans (equiv Q I' y hQ hy).symm), ?_⟩
  have hu : absNorm (span {x}) ≡ absNorm (span {y}) [MOD q*d] := by
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton, Nat.modEq_iff_dvd,
      Int.natCast_natAbs, Int.natCast_natAbs]
    by_cases hn : Algebra.norm ℤ x < 0
    · rw [abs_of_neg hn, abs_of_neg (hsign.mp hn), neg_sub_neg]
      exact hm
    rw [abs_of_nonneg (le_of_not_gt hn), abs_of_nonneg (le_of_not_gt (mt hsign.mpr hn))]
    exact dvd_sub_comm.mp hm
  rw [hx, hy, map_mul, map_mul] at hu
  exact Nat.ModEq.cancel_left_of_coprime hj hu

end CancelClass


namespace SectorCount

open Filter MeasureTheory Submodule Metric
open scoped Pointwise Topology Classical

private abbrev Plane := Fin 2 → ℝ

private noncomputable def grid (m : ℕ) : Set Plane :=
  (m : ℝ)⁻¹ • (↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) : Set Plane)

private noncomputable def scale (n : ℕ) : ℝ := Real.sqrt n
private noncomputable def mesh (n : ℕ) : ℕ := ⌈scale n⌉₊
private noncomputable def factor (n : ℕ) : ℝ := (mesh n : ℝ) / scale n
private noncomputable def shift (n : ℕ) (v : Plane) : Plane := (scale n)⁻¹ • v

private noncomputable def sample (s : Set Plane) (v : Plane) (n : ℕ) : Set Plane :=
  {x | x ∈ grid (mesh n) ∧ factor n • x + shift n v ∈ s}

private theorem scale_limit : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem mesh_limit : Tendsto mesh atTop atTop :=
  tendsto_nat_ceil_atTop.comp scale_limit

private theorem factor_limit : Tendsto factor atTop (𝓝 1) :=
  tendsto_nat_ceil_div_atTop.comp scale_limit

private theorem shift_limit (v : Plane) : Tendsto (fun n => shift n v) atTop (𝓝 0) := by
  simpa only [shift, Pi.inv_apply, zero_smul] using
    (scale_limit.inv_tendsto_atTop.smul (tendsto_const_nhds (x := v)))

private theorem grid_finite {s : Set Plane} (hs : Bornology.IsBounded s) {m : ℕ}
    (hm : 0 < m) : (s ∩ grid m).Finite := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold grid
  rw [← Submodule.coe_pointwise_smul, ZSpan.smul _ (inv_ne_zero hm')]
  exact ZSpan.setFinite_inter _ hs

private theorem grid_limit {s : Set Plane} (hs : Bornology.IsBounded s) (hm : MeasurableSet s)
    (hf : volume (frontier s) = 0) :
    Tendsto (fun n : ℕ => ((s ∩ grid (mesh n)).ncard : ℝ) / n) atTop (𝓝 (volume.real s)) := by
  have hg : Tendsto (fun k : ℕ => ((s ∩ grid k).ncard : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (volume.real s)) := by
    simpa only [Fintype.card_fin, Nat.card_coe_set_eq, grid] using
      tendsto_card_div_pow_atTop_volume s hs hm hf
  have ht := (hg.comp mesh_limit).mul (factor_limit.pow 2)
  rw [one_pow, mul_one] at ht
  apply ht.congr'
  filter_upwards [mesh_limit.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hn hn₀
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hne : (mesh n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Function.comp_apply, factor, scale, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp <;> ring

private theorem narrow {s : Set Plane} (hs : Bornology.IsBounded s)
    (hf : volume (frontier s) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ volume.real (thickening δ (frontier s)) < ε ∧
      volume (frontier (thickening δ (frontier s))) = 0 := by
  have hc : IsCompact (frontier s) := isCompact_of_isClosed_isBounded isClosed_frontier
    (hs.closure.subset frontier_subset_closure)
  obtain ⟨r, hr, hs'⟩ := exists_null_frontiers_thickening volume (frontier s)
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := volume) hc).comp hr
  rw [hf] at ht
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨r i, (hs' i).1, ?_, (hs' i).2⟩
  exact ENNReal.toReal_lt_of_lt_ofReal
    (lt_of_le_of_lt (measure_mono (thickening_subset_cthickening _ _)) hi)

private theorem crossing {s : Set Plane} {x y z : Plane} {δ : ℝ}
    (hy : y ∈ s) (hz : z ∉ s) (hy' : dist y x < δ) (hz' : dist z x < δ) :
    x ∈ thickening δ (frontier s) := by
  have hcover : ball x δ ⊆ closure s ∪ closure sᶜ := by
    intro p _
    by_cases hp : p ∈ s
    · exact Or.inl (subset_closure hp)
    · exact Or.inr (subset_closure (show p ∈ sᶜ from hp))
  obtain ⟨w, hw, hw'⟩ := isPreconnected_closed_iff.mp (convex_ball x δ).isPreconnected
    (closure s) (closure sᶜ) isClosed_closure isClosed_closure hcover
    ⟨y, mem_ball.mpr hy', subset_closure hy⟩
    ⟨z, mem_ball.mpr hz', subset_closure (show z ∈ sᶜ from hz)⟩
  rw [frontier_eq_closure_inter_closure]
  exact mem_thickening_iff.mpr ⟨w, hw', (dist_comm x w).trans_lt (mem_ball.mp hw)⟩

private theorem sample_bound {s : Set Plane} {R : ℝ} (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    {n : ℕ} (ha : 1 ≤ factor n) {v : Plane} (hv : ‖shift n v‖ ≤ 1)
    {x : Plane} (hx : x ∈ sample s v n) : ‖x‖ ≤ R + 1 := by
  calc
    ‖x‖ ≤ factor n * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) ha
    _ = ‖factor n • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ha)]
    _ = ‖factor n • x + shift n v - shift n v‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖factor n • x + shift n v‖ + ‖shift n v‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hs _ hx.2) hv

private theorem close_eventually (v : Plane) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : Plane, ‖x‖ ≤ R → dist (factor n • x + shift n v) x < δ := by
  have ht := (((factor_limit.sub (tendsto_const_nhds (x := (1 : ℝ)))).norm).mul_const R).add
    (shift_limit v).norm
  simp only [sub_self, norm_zero, zero_mul, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx
  rw [dist_eq_norm, show factor n • x + shift n v - x =
    (factor n - 1) • x + shift n v by rw [sub_smul, one_smul]; abel]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul]
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) le_rfl) hn

private theorem one_side {s : Set Plane} (hs : Bornology.IsBounded s) (v w : Plane)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (sample s v n).ncard ≤ (sample s w n).ncard +
      (thickening δ (frontier s) ∩ grid (mesh n)).ncard := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  have hv : ∀ᶠ n in atTop, ‖shift n v‖ < 1 :=
    (shift_limit v).norm.eventually (gt_mem_nhds (by simp))
  have hw : ∀ᶠ n in atTop, ‖shift n w‖ < 1 :=
    (shift_limit w).norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [scale_limit.eventually (eventually_gt_atTop 0),
    mesh_limit.eventually (eventually_gt_atTop 0), hv, hw,
    close_eventually v (R + 1) hδ, close_eventually w (R + 1) hδ]
      with n hn hm hv' hw' hvd hwd
  have ha : 1 ≤ factor n := (one_le_div hn).mpr (Nat.le_ceil _)
  have hf : (sample s w n).Finite := by
    have hc : Bornology.IsBounded (closedBall (0 : Plane) (R + 1)) := isBounded_closedBall
    apply (grid_finite hc hm).subset
    intro x hx
    exact ⟨mem_closedBall_zero_iff.mpr (sample_bound hR ha hw'.le hx), hx.1⟩
  have hb : Bornology.IsBounded (thickening δ (frontier s)) :=
    (hs.closure.subset frontier_subset_closure).thickening
  refine (Set.ncard_le_ncard ?_ (hf.union (grid_finite hb hm))).trans (Set.ncard_union_le _ _)
  intro x hx
  by_cases h : factor n • x + shift n w ∈ s
  · exact Or.inl ⟨hx.1, h⟩
  · have hx' := sample_bound hR ha hv'.le hx
    exact Or.inr ⟨crossing hx.2 h (hvd x hx') (hwd x hx'), hx.1⟩

private theorem negligible {s : Set Plane} (hs : Bornology.IsBounded s)
    (hf : volume (frontier s) = 0) (v w : Plane) :
    Tendsto (fun n : ℕ => (((sample s v n).ncard : ℂ) - ((sample s w n).ncard : ℂ)) / n)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hvol, hnull⟩ := narrow hs hf hε
  let U := thickening δ (frontier s)
  have hU : Bornology.IsBounded U := (hs.closure.subset frontier_subset_closure).thickening
  have ht := grid_limit hU isOpen_thickening.measurableSet hnull
  filter_upwards [ht.eventually (gt_mem_nhds hvol), one_side hs v w hδ, one_side hs w v hδ]
    with n hn h₁ h₂
  have he : ‖((sample s v n).ncard : ℂ) - ((sample s w n).ncard : ℂ)‖ ≤
      ((U ∩ grid (mesh n)).ncard : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ha : ((sample s v n).ncard : ℝ) ≤
        (sample s w n).ncard + ((U ∩ grid (mesh n)).ncard : ℝ) := by exact_mod_cast h₁
    have hb : ((sample s w n).ncard : ℝ) ≤
        (sample s v n).ncard + ((U ∩ grid (mesh n)).ncard : ℝ) := by exact_mod_cast h₂
    exact abs_le.mpr ⟨by linarith only [hb], by linarith only [ha]⟩
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right he (Nat.cast_nonneg n)) hn

theorem discrepancy :
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    let count := fun (s : Set E) (v : E) (n : ℕ) =>
      let t := Real.sqrt n
      let m : ℝ := ⌈t⌉₊
      Nat.card {x : E // x ∈ m⁻¹ • L ∧ (m/t) • x + t⁻¹ • v ∈ s}
    ∀ s : Set E, Bornology.IsBounded s → volume (frontier s) = 0 →
      ∀ v w : E, Tendsto (fun n : ℕ => ((count s v n : ℂ) - (count s w n : ℂ)) / n)
        atTop (𝓝 0) := by
  intro E L count s hs hf v w
  exact negligible hs hf v w

end SectorCount


namespace SignedPrincipal

open Ideal (absNorm span)
open scoped NumberField Classical

set_option maxHeartbeats 800000 in
theorem principal :
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    0 < N → (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) →
    (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) →
    ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → (N : 𝓞 K) ∣ x - y →
      (∀ e : K →+* ℝ, e (x : K) < 0 ↔ e (y : K) < 0) →
      ψ (span {x}) = ψ (span {y}) := by
  intro K _ _ N ψ _ hz hν x y hx hy hxy hsign
  obtain ⟨ν, _, hray⟩ := hν
  have oneSide (a b : 𝓞 K) (ha : a ≠ 0) (hb : b ≠ 0)
      (hab : (N : 𝓞 K) ∣ a - b)
      (hs : ∀ e : K →+* ℝ, e (a : K) < 0 ↔ e (b : K) < 0)
      (hp : ψ (span {a}) ≠ 0) : ψ (span {a}) = ψ (span {b}) := by
    have hc : (absNorm (span {a})).Coprime N := by
      by_contra h
      exact hp ((hz _).mpr h)
    have co : IsCoprime a (N : 𝓞 K) :=
      (hc.cast (R := 𝓞 K)).of_isCoprime_of_dvd_left
        (Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (span {a})))
    have inv : ∃ u : 𝓞 K, u ≠ 0 ∧ (N : 𝓞 K) ∣ a * u - 1 := by
      obtain ⟨u, v, he⟩ := co
      by_cases hu : u = 0
      · have h1 : (N : 𝓞 K) ∣ 1 := by
          simp only [hu, zero_mul, zero_add] at he
          exact ⟨v, he.symm.trans (mul_comm _ _)⟩
        exact ⟨1, one_ne_zero, h1.trans (one_dvd _)⟩
      exact ⟨u, hu, -v, by linear_combination he⟩
    obtain ⟨u, hu, hau⟩ := inv
    have hbu : (N : 𝓞 K) ∣ b * u - 1 := by
      rw [show b * u - 1 = (a * u - 1) - (a - b) * u by ring]
      exact dvd_sub hau (dvd_mul_of_dvd_left hab _)
    have hs' (e : K →+* ℝ) : 0 < e (a : K) ↔ 0 < e (b : K) := by
      have hea : e (a : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha)
      have heb : e (b : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hb)
      exact ⟨fun h => (lt_or_gt_of_ne heb).resolve_left
        (fun h' => h.not_ge ((hs e).mpr h').le),
        fun h => (lt_or_gt_of_ne hea).resolve_left
        (fun h' => h.not_ge ((hs e).mp h').le)⟩
    have signs : (∃ e : K →+* ℝ, ν e = true ∧ e ((a * u : 𝓞 K) : K) < 0) ↔
        (∃ e : K →+* ℝ, ν e = true ∧ e ((b * u : 𝓞 K) : K) < 0) := by
      apply exists_congr
      intro e
      change ν e = true ∧ e ((a : K) * (u : K)) < 0 ↔
        ν e = true ∧ e ((b : K) * (u : K)) < 0
      simp only [map_mul, mul_neg_iff, hs e, hs' e]
    have h1 := hray (a * u) (mul_ne_zero ha hu) hau
    have h2 := hray (b * u) (mul_ne_zero hb hu) hbu
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul] at h1
    simp only [signs] at h1
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul] at h2
    have nz : ψ (span {u}) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      split_ifs at h1 <;> norm_num at h1
    exact mul_right_cancel₀ nz (h1.trans h2.symm)
  by_cases px : ψ (span {x}) = 0
  · by_cases py : ψ (span {y}) = 0
    · exact px.trans py.symm
    exact (oneSide y x hy hx (dvd_sub_comm.mp hxy) (fun e => (hsign e).symm) py).symm
  exact oneSide x y hx hy hxy hsign px

end SignedPrincipal


namespace NormProgression

open Ideal (absNorm)
open scoped NumberField Classical

theorem scale :
  ∀ (K : Type) [Field K] [NumberField K] (ψ : Ideal (𝓞 K) →* ℂ),
    ∀ q : ℕ, 0 < q → ∀ P : Ideal (𝓞 K), absNorm P = q →
    ∀ d : ℕ, 0 < d → ∀ j : Fin d,
    let T := fun (P : Ideal (𝓞 K)) (n : ℕ) =>
      ∑ᶠ I ∈ {J : Ideal (𝓞 K) | P ∣ J ∧ absNorm J ≤ q*n ∧
        absNorm J % (q*d) = q*j.val}, ψ I
    ∀ n : ℕ, T P n = ψ P *
      ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J ≤ n ∧ absNorm J % d = j.val}, ψ I := by
  intro K _ _ ψ q hq P hP d _ j T n
  have hp : P ≠ 0 := by
    intro hh
    exact hq.ne' (by rw [← hP, hh, map_zero])
  have h₁ : {J : Ideal (𝓞 K) | absNorm J ≤ n ∧ absNorm J % d = j.val}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).subset fun _ hi => hi.1
  have h₂ : {J : Ideal (𝓞 K) | P ∣ J ∧ absNorm J ≤ q*n ∧
      absNorm J % (q*d) = q*j.val}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (q*n)).subset fun _ hi => hi.2.1
  dsimp only [T]
  rw [finsum_mem_eq_finite_toFinset_sum (fun I => ψ I) h₂,
    finsum_mem_eq_finite_toFinset_sum (fun I => ψ I) h₁, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun I _ => P * I) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hn, hr⟩ := h₁.mem_toFinset.mp hI
    rw [Set.Finite.mem_toFinset]
    refine ⟨dvd_mul_right _ _, ?_, ?_⟩
    · rw [map_mul, hP]
      exact Nat.mul_le_mul_left _ hn
    · rw [map_mul, hP, Nat.mul_mod_mul_left, hr]
  · intro I _ J _ he
    exact mul_left_cancel₀ hp he
  · intro J hJ
    obtain ⟨⟨I, rfl⟩, hn, hr⟩ := h₂.mem_toFinset.mp hJ
    rw [map_mul, hP] at hn hr
    rw [Nat.mul_mod_mul_left] at hr
    refine ⟨I, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨Nat.le_of_mul_le_mul_left hn hq, Nat.eq_of_mul_eq_mul_left hq hr⟩
  · intro I _
    exact (map_mul ψ P I).symm

end NormProgression


namespace SignedResidues

open Ideal (absNorm span)
open scoped NumberField Classical Pointwise

variable {K : Type} [Field K] [NumberField K]

private theorem normDiff (m : ℕ) (x y : 𝓞 K) (h : (m : 𝓞 K) ∣ x - y) :
    (m : ℤ) ∣ Algebra.norm ℤ x - Algebra.norm ℤ y := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let b := NumberField.RingOfIntegers.basis K
  let f := Int.castRingHom (ZMod m)
  have hm : (m : Matrix ι ι (ZMod m)) = 0 := by
    ext i j
    simp [Matrix.natCast_apply, ZMod.natCast_self]
  obtain ⟨z, hz⟩ := h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub, sub_eq_zero]
  change f (Algebra.norm ℤ x) = f (Algebra.norm ℤ y)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b,
    RingHom.map_det, RingHom.map_det]
  apply congrArg Matrix.det
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, hz, map_mul, map_natCast, map_mul, map_natCast, hm, zero_mul]

private theorem conjugate (hK : Module.finrank ℚ K = 2)
    (q : ℕ) (hq : q.Prime) (A B : Ideal (𝓞 K)) (hA : absNorm A = q) (hB : absNorm B = q) :
    ∃ τ : 𝓞 K ≃ₐ[ℤ] 𝓞 K, ∀ x : 𝓞 K, x ∈ B ↔ τ x ∈ A := by
  haveI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hK }
  have hp (P : Ideal (𝓞 K)) (h : absNorm P = q) :
      P.IsPrime ∧ P.LiesOver (span {(q : ℤ)}) := by
    have hp' : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
      rw [h, Nat.irreducible_iff_prime, ← Nat.prime_iff]
      exact hq)
    refine ⟨hp', (Ideal.liesOver_span_iff hp'.ne_top (Nat.prime_iff_prime_int.mp hq)).mpr ?_⟩
    rw [map_natCast, ← h]
    exact Ideal.absNorm_mem P
  obtain ⟨ha, ha'⟩ := hp A hA
  obtain ⟨hb, hb'⟩ := hp B hB
  obtain ⟨σ, hs⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (span {(q : ℤ)}) B A (K ≃ₐ[ℚ] K)
  refine ⟨MulSemiringAction.toAlgEquiv ℤ (𝓞 K) σ, fun x => ?_⟩
  change x ∈ B ↔ σ • x ∈ A
  rw [← hs, Ideal.smul_mem_pointwise_smul_iff]

set_option maxHeartbeats 800000 in
private theorem changeComponent {T : Type} [CommRing T] (D a c : ℕ)
    (h : D = a * c) (hc : a.Coprime c) (u : Bool → T ≃ₐ[ℤ] T) :
    let π := Ideal.Quotient.mk (span {(D : T)})
    ∃ σ : Bool → (T ⧸ span {(D : T)}) ≃ (T ⧸ span {(D : T)}),
      ∀ b b' : Bool, ∀ x y : T, σ b (π x) = σ b' (π y) →
        (a : T) ∣ u b x - u b' y ∧ (c : T) ∣ x - y := by
  intro π
  let I := span {(a : T)}
  let J := span {(c : T)}
  have hp : IsCoprime I J :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr hc.cast
  have he : span {(D : T)} = I * J := by
    rw [h, Nat.cast_mul]
    exact (Ideal.span_singleton_mul_span_singleton _ _).symm
  let e := ((Ideal.quotEquivOfEq he).trans
    (Ideal.quotientMulEquivQuotientProd I J hp)).toEquiv
  have hi (b : Bool) : I = I.map (u b : T →+* T) := by
    unfold I
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let g (b : Bool) := (Ideal.quotientEquivAlg I I (u b) (hi b)).toEquiv
  let F (b : Bool) := e.trans (Equiv.prodCongr (g b) (Equiv.refl (T ⧸ J)))
  have hf (b : Bool) (x : T) :
      F b (π x) = (Ideal.Quotient.mk I (u b x), Ideal.Quotient.mk J x) := rfl
  refine ⟨fun b => (F b).trans e.symm, ?_⟩
  intro b b' x y hxy
  have heq : F b (π x) = F b' (π y) := e.symm.injective hxy
  rw [hf, hf, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at heq
  exact ⟨Ideal.mem_span_singleton.mp heq.1, Ideal.mem_span_singleton.mp heq.2⟩

set_option maxHeartbeats 1000000 in
theorem matchResidues :
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ N q d : ℕ, 0 < N → q.Prime → ¬ q ∣ N → 0 < d →
    ∀ A B : Ideal (𝓞 K), absNorm A = q → absNorm B = q → A ≠ B →
    let D := N * (q*d)
    let R := 𝓞 K ⧸ span {(D : 𝓞 K)}
    let π := Ideal.Quotient.mk (span {(D : 𝓞 K)})
    let P := fun b : Bool => if b then A else B
    ∃ σ : Bool → R ≃ R, ∀ b b' : Bool, ∀ x y : 𝓞 K, σ b (π x) = σ b' (π y) →
      (N : 𝓞 K) ∣ x - y ∧ ((q*d : ℕ) : ℤ) ∣ Algebra.norm ℤ x - Algebra.norm ℤ y ∧
      (x ∈ P b ↔ y ∈ P b') := by
  intro K _ _ hK N q d _ hq hqN hd A B hA hB _ D R π P
  obtain ⟨k, t, ht, hd'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' q hq.ne_one
  let a := q ^ (k + 1)
  let c := N * t
  have hdq : D = a * c := by
    dsimp [D, a, c]
    rw [hd', pow_succ]
    ring
  have hac : a.Coprime c := by
    rw [show a = q ^ (k + 1) by rfl, Nat.coprime_pow_left_iff (Nat.succ_pos k)]
    exact Nat.coprime_mul_iff_right.mpr
      ⟨hq.coprime_iff_not_dvd.mpr hqN, hq.coprime_iff_not_dvd.mpr ht⟩
  obtain ⟨τ, htau⟩ := conjugate hK q hq A B hA hB
  let u (b : Bool) : 𝓞 K ≃ₐ[ℤ] 𝓞 K := if b then AlgEquiv.refl else τ
  have hu (b : Bool) (x : 𝓞 K) : x ∈ P b ↔ u b x ∈ A := by
    cases b
    · exact htau x
    · exact Iff.rfl
  obtain ⟨σ, hσ⟩ := changeComponent D a c hdq hac u
  refine ⟨σ, fun b b' x y heq => ?_⟩
  obtain ⟨ha, hc⟩ := hσ b b' x y heq
  refine ⟨(Nat.cast_dvd_cast (dvd_mul_right N t)).trans hc, ?_, ?_⟩
  · have hn := normDiff a _ _ ha
    rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_eq_of_algEquiv] at hn
    have hD := (hac.cast (R := ℤ)).mul_dvd hn (normDiff c _ _ hc)
    rw [← Nat.cast_mul, ← hdq] at hD
    exact (Nat.cast_dvd_cast (dvd_mul_left (q*d) N)).trans hD
  · have hqa : q ∣ a := by
      unfold a
      rw [pow_succ]
      exact dvd_mul_left _ _
    have hmem : u b x - u b' y ∈ A := by
      have hqA : (q : 𝓞 K) ∈ A := by
        rw [← hA]
        exact Ideal.absNorm_mem A
      exact ((Ideal.span_singleton_le_iff_mem A).mpr hqA)
        (Ideal.mem_span_singleton.mpr ((Nat.cast_dvd_cast hqa).trans ha))
    rw [hu, hu]
    exact ⟨fun hx => by simpa using A.sub_mem hx hmem,
      fun hy => by simpa using A.add_mem hmem hy⟩

end SignedResidues


namespace Sector

open Filter MeasureTheory
open Ideal (absNorm span)
open scoped NumberField Classical Pointwise Topology

private def Input1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    1 < N → (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) →
    (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) →
    ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ A B : Ideal (𝓞 K),
    absNorm A = q → absNorm B = q → A ≠ B →
    ∀ d : ℕ, 0 < d → ∀ j : Fin d,
    let T := fun (P : Ideal (𝓞 K)) (n : ℕ) =>
      ∑ᶠ I ∈ {J : Ideal (𝓞 K) | P ∣ J ∧ absNorm J ≤ q*n ∧
        absNorm J % (q*d) = q*j.val}, ψ I
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    let count := fun (s : Set E) (v : E) (n : ℕ) =>
      let t := Real.sqrt n
      let m : ℝ := ⌈t⌉₊
      Nat.card {x : E // x ∈ m⁻¹ • L ∧ (m/t) • x + t⁻¹ • v ∈ s}
    ∃ (k : ℕ) (s : Fin k → Set E) (v w : Fin k → E) (c : Fin k → ℂ),
      (∀ i, Bornology.IsBounded (s i) ∧ volume (frontier (s i)) = 0) ∧
      ∀ n : ℕ, 0 < n → T A n - T B n =
        ∑ i, c i * ((count (s i) (v i) n : ℂ) - (count (s i) (w i) n : ℂ))

private def Input2 : Prop :=
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    let count := fun (s : Set E) (v : E) (n : ℕ) =>
      let t := Real.sqrt n
      let m : ℝ := ⌈t⌉₊
      Nat.card {x : E // x ∈ m⁻¹ • L ∧ (m/t) • x + t⁻¹ • v ∈ s}
    ∀ s : Set E, Bornology.IsBounded s → volume (frontier s) = 0 →
      ∀ v w : E, Tendsto (fun n : ℕ => ((count s v n : ℂ) - (count s w n : ℂ)) / n)
        atTop (𝓝 0)

private def Input3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ψ : Ideal (𝓞 K) →* ℂ),
    ∀ q : ℕ, 0 < q → ∀ P : Ideal (𝓞 K), absNorm P = q →
    ∀ d : ℕ, 0 < d → ∀ j : Fin d,
    let T := fun (P : Ideal (𝓞 K)) (n : ℕ) =>
      ∑ᶠ I ∈ {J : Ideal (𝓞 K) | P ∣ J ∧ absNorm J ≤ q*n ∧
        absNorm J % (q*d) = q*j.val}, ψ I
    ∀ n : ℕ, T P n = ψ P *
      ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J ≤ n ∧ absNorm J % d = j.val}, ψ I

set_option maxHeartbeats 1000000 in
theorem assembleInputs : Input1 → Input2 → Input3 → Residues := by
  intro sectors lattice multiples K _ _ hK N ψ h d hd u hu
  obtain ⟨hN, _, hz, _, hν, q, hq, hqN, A, B, hA, hB, hab⟩ := h
  have hne : A ≠ B := fun he => hab (congrArg ψ he)
  have hdiff : ψ A - ψ B ≠ 0 := sub_ne_zero.mpr hab
  let S := fun (j : Fin d) (n : ℕ) =>
    ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J ≤ n ∧ absNorm J % d = j.val}, ψ I
  have ht (j : Fin d) : Tendsto (fun n : ℕ => S j n / n) atTop (𝓝 0) := by
    obtain ⟨k, s, v, w, c, hs, eq⟩ :=
      sectors K hK N ψ hN hz hν q hq hqN A B hA hB hne d hd j
    have ht' := (tendsto_finsetSum Finset.univ (fun i _ =>
      (lattice (s i) (hs i).1 (hs i).2 (v i) (w i)).const_mul (c i))).div_const (ψ A - ψ B)
    simp only [mul_zero, Finset.sum_const_zero, zero_div] at ht'
    apply ht'.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e := eq n hn
    rw [multiples K ψ q hq.pos A hA d hd j n, multiples K ψ q hq.pos B hB d hd j n,
      ← sub_mul] at e
    simp only [← mul_div_assoc, ← Finset.sum_div, ← e]
    change (ψ A - ψ B) * S j n / (n : ℂ) / (ψ A - ψ B) = S j n / (n : ℂ)
    rw [div_right_comm, mul_div_cancel_left₀ _ hdiff]
  have cutoff (j : Fin d) : ∃ m : ℕ, 0 < m ∧
      ∀ n : ℕ, m ≤ n → dist (S j n / n) 0 < u := by
    obtain ⟨t, ht'⟩ := Metric.tendsto_atTop.mp (ht j) u hu
    exact ⟨t + 1, Nat.succ_pos _, fun n hn => ht' n (Nat.le_of_succ_le hn)⟩
  choose m hm0 hm using cutoff
  let C := fun j : Fin d => ∑ n ∈ Finset.range (m j), ‖S j n‖
  have hC (j : Fin d) : 0 ≤ C j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpos : 0 < (∑ j, C j) + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hC j) one_pos
  refine ⟨(∑ j, C j) + 1, hpos, ?_⟩
  intro j n
  by_cases hn : n < m j
  · have h₁ : ‖S j n‖ ≤ C j :=
      Finset.single_le_sum (f := fun a => ‖S j a‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr hn)
    have h₂ : C j ≤ ∑ i, C i :=
      Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ j)
    exact (h₁.trans h₂).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_add_of_nonneg_right (by positivity)))
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr ((hm0 j).trans_le (le_of_not_gt hn))
    have hi := hm j n (le_of_not_gt hn)
    rw [dist_zero_right, norm_div, Complex.norm_natCast] at hi
    change ‖S j n‖ ≤ _
    linarith only [(div_lt_iff₀ hn').mp hi, hu, hpos]

end Sector

namespace Signs

open MeasureTheory
open Ideal (absNorm span)
open scoped NumberField Classical Pointwise

private def Input1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ N q d : ℕ, 0 < N → 0 < q → 0 < d →
    let D := N * (q*d)
    let R := 𝓞 K ⧸ span {(D : 𝓞 K)}
    let π := Ideal.Quotient.mk (span {(D : 𝓞 K)})
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    let count := fun (s : Set E) (v : E) (n : ℕ) =>
      let t := Real.sqrt n
      let m : ℝ := ⌈t⌉₊
      Nat.card {x : E // x ∈ m⁻¹ • L ∧ (m/t) • x + t⁻¹ • v ∈ s}
    ∀ [fR : Fintype R],
    ∃ (k : ℕ) (J : Fin k → Ideal (𝓞 K)) (X : Fin k → 𝓞 K → Prop)
      (s : Fin k → Set E) (v : Fin k → R → E) (c : ℂ),
    (∀ i, D.Coprime (absNorm (J i)) ∧ Bornology.IsBounded (s i) ∧
      volume (frontier (s i)) = 0) ∧
    (∀ i x, X i x → x ≠ 0) ∧
    (∀ i x y, X i x → X i y →
      (∀ e : K →+* ℝ, e (x : K) < 0 ↔ e (y : K) < 0) ∧
      (Algebra.norm ℤ x < 0 ↔ Algebra.norm ℤ y < 0)) ∧
    ∀ (P : Ideal (𝓞 K)) (j : Fin d) (ψ : Ideal (𝓞 K) → ℂ) (g : Fin k → R → ℂ),
    ψ ⊥ = 0 → (∀ i x I, X i x → span {x} = J i * I →
      (if P ∣ I ∧ absNorm I % (q*d) = q*j.val then ψ I else 0) = g i (π x)) →
    ∀ n : ℕ, 0 < n →
      (∑ᶠ I ∈ {T : Ideal (𝓞 K) | P ∣ T ∧ absNorm T ≤ q*n ∧
        absNorm T % (q*d) = q*j.val}, ψ I) =
      c * ∑ i, ∑ r : R, g i r * (count (s i) (v i r) n : ℂ)

private def Input2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ N q d : ℕ, 0 < N → q.Prime → ¬ q ∣ N → 0 < d →
    ∀ A B : Ideal (𝓞 K), absNorm A = q → absNorm B = q → A ≠ B →
    let D := N * (q*d)
    let R := 𝓞 K ⧸ span {(D : 𝓞 K)}
    let π := Ideal.Quotient.mk (span {(D : 𝓞 K)})
    let P := fun b : Bool => if b then A else B
    ∃ σ : Bool → R ≃ R, ∀ b b' : Bool, ∀ x y : 𝓞 K, σ b (π x) = σ b' (π y) →
      (N : 𝓞 K) ∣ x - y ∧ ((q*d : ℕ) : ℤ) ∣ Algebra.norm ℤ x - Algebra.norm ℤ y ∧
      (x ∈ P b ↔ y ∈ P b')

private def Input3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    0 < N → (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) →
    (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) →
    ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → (N : 𝓞 K) ∣ x - y →
      (∀ e : K →+* ℝ, e (x : K) < 0 ↔ e (y : K) < 0) →
      ψ (span {x}) = ψ (span {y})

private def Input4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (q d : ℕ), q.Prime →
    ∀ P Q J I I' : Ideal (𝓞 K), absNorm P = q → absNorm Q = q →
    (q*d).Coprime (absNorm J) → ∀ x y : 𝓞 K,
    span {x} = J * I → span {y} = J * I' →
    (x ∈ P ↔ y ∈ Q) → (Algebra.norm ℤ x < 0 ↔ Algebra.norm ℤ y < 0) →
    ((q*d : ℕ) : ℤ) ∣ Algebra.norm ℤ x - Algebra.norm ℤ y →
    (P ∣ I ↔ Q ∣ I') ∧ absNorm I % (q*d) = absNorm I' % (q*d)

set_option maxHeartbeats 1600000 in
theorem assembleInputs : Input1 → Input2 → Input3 → Input4 → Sector.Input1 := by
  intro sectors perm ray norm K _ _ hK N ψ hN hz hν q hq hqN A B hA hB hne d hd j T E L count
  let D := N * (q*d)
  let R := 𝓞 K ⧸ span {(D : 𝓞 K)}
  let π := Ideal.Quotient.mk (span {(D : 𝓞 K)})
  have hN' : 0 < N := zero_lt_one.trans hN
  have hD : 0 < D := Nat.mul_pos hN' (Nat.mul_pos hq.pos hd)
  haveI : Finite R := by
    change Finite (𝓞 K ⧸ span {(D : 𝓞 K)})
    rw [← Ideal.absNorm_ne_zero_iff, Ideal.absNorm_span_natCast]
    exact pow_ne_zero _ hD.ne'
  letI : Fintype R := Fintype.ofFinite R
  obtain ⟨k, J, X, s, v, c, hs, hnz, hsg, hcount⟩ :=
    sectors K hK N q d hN' hq.pos hd
  let P := fun b : Bool => if b then A else B
  have hp (b : Bool) : absNorm (P b) = q := by cases b <;> simp [P, hA, hB]
  obtain ⟨σ, hσ⟩ := perm K hK N q d hN' hq hqN hd A B hA hB hne
  let W := fun (b : Bool) (I : Ideal (𝓞 K)) =>
    if P b ∣ I ∧ absNorm I % (q*d) = q*j.val then ψ I else 0
  let rel := fun (i : Fin k) (r : R) (a : ℂ) =>
    ∃ (b : Bool) (x : 𝓞 K) (I : Ideal (𝓞 K)),
      X i x ∧ span {x} = J i * I ∧ σ b (π x) = r ∧ W b I = a
  have unique (i : Fin k) (r : R) (a a' : ℂ) (h : rel i r a) (h' : rel i r a') : a = a' := by
    obtain ⟨b, x, I, hx, hI, he, rfl⟩ := h
    obtain ⟨b', y, I', hy, hI', he', rfl⟩ := h'
    obtain ⟨hxy, hn, hm⟩ := hσ b b' x y (he.trans he'.symm)
    obtain ⟨hsign, hnorm⟩ := hsg i x y hx hy
    have hψ := ray K N ψ hN' hz hν x y (hnz i x hx) (hnz i y hy) hxy hsign
    rw [hI, hI', map_mul, map_mul] at hψ
    have hj : ψ (J i) ≠ 0 := by
      intro hzero
      exact (hz _ |>.mp hzero) ((hs i).1.of_dvd_left (dvd_mul_right _ _)).symm
    have hv := mul_left_cancel₀ hj hψ
    obtain ⟨hp', hmod⟩ := norm K q d hq (P b) (P b') (J i) I I' (hp b) (hp b')
      ((hs i).1.of_dvd_left (dvd_mul_left _ _)) x y hI hI' hm hnorm hn
    simp only [W, hp', hmod, hv]
  have common (i : Fin k) (r : R) : ∃ z : ℂ, ∀ a, rel i r a → a = z := by
    by_cases h : ∃ z, rel i r z
    · obtain ⟨z, hz'⟩ := h
      exact ⟨z, fun a ha => unique i r a z ha hz'⟩
    · exact ⟨0, fun a ha => (h ⟨a, ha⟩).elim⟩
  choose g hg using common
  have hzero : ψ ⊥ = 0 := by
    apply (hz ⊥).mpr
    simpa [Ideal.absNorm_bot] using hN.ne'
  let S := fun x : Fin k × R => s x.1
  let V := fun (b : Bool) (x : Fin k × R) => v x.1 ((σ b).symm x.2)
  let C := fun x : Fin k × R => c * g x.1 x.2
  have eq (b : Bool) (n : ℕ) (hn : 0 < n) :
      T (P b) n = ∑ x : Fin k × R, C x * (count (S x) (V b x) n : ℂ) := by
    have he := hcount (P b) j ψ (fun i r => g i (σ b r)) hzero
      (fun i x I hx hI => hg i (σ b (π x)) (W b I) ⟨b, x, I, hx, hI, rfl, rfl⟩) n hn
    refine he.trans ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (σ b) _ _ ?_
    intro r
    simp only [C, V, S, Equiv.symm_apply_apply, mul_assoc,count,L] <;> rfl
  let e := (Fintype.equivFin (Fin k × R)).symm
  refine ⟨_, S ∘ e, V true ∘ e, V false ∘ e, C ∘ e, fun i => (hs (e i).1).2, ?_⟩
  intro n hn
  change T (P true) n - T (P false) n = _
  rw [eq true n hn, eq false n hn, ← Finset.sum_sub_distrib]
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro x
  simp only [Function.comp_apply, Equiv.apply_symm_apply, mul_sub]

end Signs

namespace Gen

open MeasureTheory NumberField
open Ideal (absNorm span)
open scoped NumberField Classical Pointwise

private theorem byKey {α β : Type} [Fintype α] [Fintype β] (key : α → β) (g : β → ℂ) :
    (∑ x, g (key x)) = ∑ y, g y * (Nat.card {x : α // key x = y} : ℂ) := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv key) (fun x => g (key x)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro y _
  change (∑ x : {x : α // key x = y}, g (key x.1)) = _
  have h (x : {x : α // key x = y}) : g (key x.1) = g y := congrArg g x.2
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

private theorem cone_ne_zero {K : Type} [Field K] [NumberField K] {x : 𝓞 K}
    (h : mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K) : x ≠ 0 := by
  intro he
  have hpos := mixedEmbedding.fundamentalCone.norm_pos_of_mem h
  simp [he] at hpos

set_option maxHeartbeats 1800000 in
private theorem enumerate {K : Type} [Field K] [NumberField K] {k l : ℕ}
    {R : Type} [Fintype R] (J : Fin k → Ideal (𝓞 K)) (tag : 𝓞 K → Fin l)
    (π : 𝓞 K → R) (n w : ℕ) (hw : 0 < w) (hJ : ∀ i, J i ≠ ⊥)
    (classes : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃! i, Submodule.IsPrincipal (J i * I))
    (torsion : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → Submodule.IsPrincipal I →
      Nat.card {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
        span {x} = I} = w)
    (W : Ideal (𝓞 K) → ℂ) (G : (Fin k × Fin l) × R → ℂ)
    (hG : ∀ i (x : 𝓞 K) I, mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K →
      span {x} = J i * I → W I = G ((i, tag x), π x)) :
    (∑ᶠ I ∈ {T : Ideal (𝓞 K) | T ≠ ⊥ ∧ absNorm T ≤ n}, W I) =
      (w : ℂ)⁻¹ * ∑ t : (Fin k × Fin l) × R, G t *
        (Nat.card {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
          x ∈ J t.1.1 ∧ tag x = t.1.2 ∧ π x = t.2 ∧
          absNorm (span {x}) ≤ absNorm (J t.1.1) * n} : ℂ) := by
  let U := {T : Ideal (𝓞 K) | T ≠ ⊥ ∧ absNorm T ≤ n}
  have hU : U.Finite := (Ideal.finite_setOfPred_absNorm_le n).subset fun _ h => h.2
  letI : Fintype U := hU.fintype
  let idx (I : U) := (classes I.1 I.2.1).exists.choose
  have hidx (I : U) : Submodule.IsPrincipal (J (idx I) * I.1) :=
    (classes I.1 I.2.1).exists.choose_spec
  let F (I : U) := {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
    span {x} = J (idx I) * I.1}
  have hF (I : U) : Nat.card (F I) = w :=
    torsion _ (mul_ne_zero (hJ _) I.2.1) (hidx I)
  letI : ∀ I : U, Fintype (F I) := fun I => by
    haveI : Finite (F I) := Nat.finite_of_card_ne_zero ((hF I).trans_ne hw.ne')
    exact Fintype.ofFinite _
  let key (z : Sigma F) := ((idx z.1, tag z.2.1), π z.2.1)
  have hweight : (w : ℂ) * (∑ I : U, W I.1) = ∑ z : Sigma F, G (key z) := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro I _
    have eq (a : F I) : G (key ⟨I, a⟩) = W I.1 :=
      (hG (idx I) a.1 I.1 a.2.1 a.2.2).symm
    simp_rw [eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hF]
  rw [← finsum_set_coe_eq_finsum_mem U, finsum_eq_sum_of_fintype]
  have hw' : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  apply (eq_inv_mul_iff_mul_eq₀ hw').mpr
  rw [hweight, byKey]
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨i, j⟩, r⟩ _
  let Z := {z : Sigma F // key z = ((i, j), r)}
  let T := {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
    x ∈ J i ∧ tag x = j ∧ π x = r ∧ absNorm (span {x}) ≤ absNorm (J i) * n}
  have parts (z : Z) : idx z.1.1 = i ∧ tag z.1.2.1 = j ∧ π z.1.2.1 = r := by
    simpa only [key, Prod.mk.injEq, and_assoc] using z.2
  have gen (z : Z) : span {z.1.2.1} = J i * z.1.1.1 :=
    z.1.2.2.2.trans (congrArg (fun a => J a * z.1.1.1) (parts z).1)
  let f : Z → T := fun z =>
    ⟨z.1.2.1, z.1.2.2.1, Ideal.dvd_span_singleton.mp ⟨z.1.1.1, gen z⟩,
      (parts z).2.1, (parts z).2.2, by
        rw [gen z, map_mul]
        exact Nat.mul_le_mul_left _ z.1.1.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro z z' he
      have hxx : z.1.2.1 = z'.1.2.1 := congrArg Subtype.val he
      have heq : z.1.1 = z'.1.1 := Subtype.ext (mul_left_cancel₀ (hJ i)
        ((gen z).symm.trans ((congrArg (fun x => span {x}) hxx).trans (gen z'))))
      rcases z with ⟨⟨I, x, hx⟩, hi⟩
      rcases z' with ⟨⟨I', x', hx'⟩, hi'⟩
      change I = I' at heq
      change x = x' at hxx
      subst I'
      subst x'
      rfl
    · rintro ⟨x, hx, hxJ, htag, hr, hn⟩
      obtain ⟨I, hI⟩ := Ideal.dvd_span_singleton.mpr hxJ
      have hI0 : I ≠ ⊥ := by
        intro h
        rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
        exact cone_ne_zero hx hI
      have hj : 0 < absNorm (J i) :=
        Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (hJ i))
      rw [hI, map_mul] at hn
      let a : U := ⟨I, hI0, Nat.le_of_mul_le_mul_left hn hj⟩
      have hi : idx a = i :=
        (classes I hI0).unique (hidx a) ⟨x, hI.symm⟩
      let b : F a := ⟨x, hx, by rw [hi]; exact hI⟩
      have hb : key ⟨a, b⟩ = ((i, j), r) := by
        change ((idx a, tag x), π x) = _
        rw [hi, htag, hr]
      exact ⟨⟨⟨a, b⟩, hb⟩, rfl⟩
  exact congrArg (fun m : ℕ => G ((i, j), r) * (m : ℂ)) (Nat.card_congr (Equiv.ofBijective f hf))

private def Input1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  ∃ (k : ℕ) (J : Fin k → Ideal (𝓞 K)),
    (∀ i, J i ≠ ⊥ ∧ D.Coprime (absNorm (J i))) ∧
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃! i, Submodule.IsPrincipal (J i * I)

private def Input2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ w : ℕ, 0 < w ∧
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → Submodule.IsPrincipal I →
    Nat.card {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
      span {x} = I} = w

private def Input3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ D q : ℕ, 0 < D → 0 < q →
    let R := 𝓞 K ⧸ span {(D : 𝓞 K)}
    let π := Ideal.Quotient.mk (span {(D : 𝓞 K)})
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    let count := fun (s : Set E) (v : E) (n : ℕ) =>
      let t := Real.sqrt n
      let m : ℝ := ⌈t⌉₊
      Nat.card {x : E // x ∈ m⁻¹ • L ∧ (m/t) • x + t⁻¹ • v ∈ s}
    ∃ (l : ℕ) (tag : 𝓞 K → Fin l),
    (∀ x y : 𝓞 K, tag x = tag y →
      (∀ e : K →+* ℝ, e (x : K) < 0 ↔ e (y : K) < 0) ∧
      (Algebra.norm ℤ x < 0 ↔ Algebra.norm ℤ y < 0)) ∧
    ∀ J : Ideal (𝓞 K), J ≠ ⊥ → D.Coprime (absNorm J) →
    ∃ (s : Fin l → Set E) (v : Fin l → R → E),
      (∀ i, Bornology.IsBounded (s i) ∧ volume (frontier (s i)) = 0) ∧
      ∀ i r (n : ℕ), 0 < n →
        Nat.card {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
          x ∈ J ∧ tag x = i ∧ π x = r ∧ absNorm (span {x}) ≤ absNorm J * (q*n)} =
        count (s i) (v i r) n

set_option maxHeartbeats 1200000 in
theorem assembleInputs : Input1 → Input2 → Input3 → Signs.Input1 := by
  intro reps torsion regions K _ _ hK N q d hN hq hd D R π E L count fR
  have hD : 0 < D := Nat.mul_pos hN (Nat.mul_pos hq hd)
  obtain ⟨k, J, hJ, classes⟩ := reps K D hD
  obtain ⟨w, hw, htor⟩ := torsion K
  obtain ⟨l, tag, htag, hgeom⟩ := regions K hK D q hD hq
  choose s v hs hcount using fun i => hgeom (J i) (hJ i).1 (hJ i).2
  let e := (Fintype.equivFin (Fin k × Fin l)).symm
  let X (i : Fin (Fintype.card (Fin k × Fin l))) (x : 𝓞 K) :=
    mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧ tag x = (e i).2
  refine ⟨_, fun i => J (e i).1, X, fun i => s (e i).1 (e i).2, fun i => v (e i).1 (e i).2,
    (w : ℂ)⁻¹, fun i => ⟨(hJ _).2, hs _ _⟩, fun _ _ hx => cone_ne_zero hx.1,
    fun _ x y hx hy => htag x y (hx.2.trans hy.2.symm), ?_⟩
  intro P j ψ g hz hg n hn
  let W (I : Ideal (𝓞 K)) :=
    if P ∣ I ∧ absNorm I % (q*d) = q*j.val then ψ I else 0
  let G (t : (Fin k × Fin l) × R) := g (e.symm t.1) t.2
  have hweight (i : Fin k) (x : 𝓞 K) (I : Ideal (𝓞 K))
      (hx : mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K)
      (he : span {x} = J i * I) : W I = G ((i, tag x), π x) := by
    refine hg (e.symm (i, tag x)) x I ⟨hx, ?_⟩ ?_
    · rw [Equiv.apply_symm_apply]
    · simpa only [Equiv.apply_symm_apply] using he
  have hU : {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ absNorm I ≤ q*n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le _).subset fun _ h => h.2
  have first : (∑ᶠ I ∈ {T : Ideal (𝓞 K) | P ∣ T ∧ absNorm T ≤ q*n ∧
      absNorm T % (q*d) = q*j.val}, ψ I) =
      ∑ᶠ I ∈ {T : Ideal (𝓞 K) | T ≠ ⊥ ∧ absNorm T ≤ q*n}, W I := by
    rw [finsum_mem_eq_finite_toFinset_sum W hU]
    unfold W
    rw [← Finset.sum_filter]
    apply finsum_mem_eq_sum_of_subset
    · rintro I ⟨⟨hp, hle, hm⟩, hne⟩
      have hi : I ≠ ⊥ := fun h => hne (h ▸ hz)
      exact Finset.mem_filter.mpr ⟨hU.mem_toFinset.mpr ⟨hi, hle⟩, hp, hm⟩
    · intro I h
      obtain ⟨hi, hp, hm⟩ := Finset.mem_filter.mp h
      exact ⟨hp, (hU.mem_toFinset.mp hi).2, hm⟩
  rw [first, enumerate J tag π (q*n) w hw (fun i => (hJ i).1) classes htor W G hweight]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro t
  refine Finset.sum_congr rfl ?_
  intro r _
  simp only [G, Equiv.apply_symm_apply]
  rw [hcount t.1 t.2 r n hn]

end Gen

namespace Region

open MeasureTheory NumberField
open Ideal (absNorm span)
open scoped NumberField Classical Pointwise

private def Input1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
  ∃ (l : ℕ) (tag : mixedEmbedding.mixedSpace K → Fin l),
    (∀ i, volume (frontier {x | tag x = i}) = 0) ∧
    (∀ (c : ℝ), 0 < c → ∀ x, tag (c • x) = tag x) ∧
    ∀ x y : 𝓞 K, tag (mixedEmbedding K (x : K)) = tag (mixedEmbedding K (y : K)) →
      (∀ e : K →+* ℝ, e (x : K) < 0 ↔ e (y : K) < 0) ∧
      (Algebra.norm ℤ x < 0 ↔ Algebra.norm ℤ y < 0)

private def Input2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ D : ℕ, 0 < D → ∀ J : Ideal (𝓞 K), J ≠ ⊥ → D.Coprime (absNorm J) →
    let R := 𝓞 K ⧸ span {(D : 𝓞 K)}
    let π := Ideal.Quotient.mk (span {(D : 𝓞 K)})
    let E := Fin 2 → ℝ
    let L : Set E := ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
    ∃ (e : E ≃L[ℝ] mixedEmbedding.mixedSpace K) (v : R → E),
      ∀ r y, y ∈ L ↔ ∃ x : 𝓞 K, x ∈ J ∧ π x = r ∧ e (y + v r) = mixedEmbedding K (x : K)

private def Input3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (l : ℕ) (tag : mixedEmbedding.mixedSpace K → Fin l),
      (∀ i, volume (frontier {x | tag x = i}) = 0) →
      (∀ (c : ℝ), 0 < c → ∀ x, tag (c • x) = tag x) →
    ∀ b : ℕ, 0 < b →
    let E := Fin 2 → ℝ
    ∀ e : E ≃L[ℝ] mixedEmbedding.mixedSpace K,
    ∃ s : Fin l → Set E, (∀ i, Bornology.IsBounded (s i) ∧ volume (frontier (s i)) = 0) ∧
      ∀ i (n : ℕ), 0 < n → ∀ (x : 𝓞 K) (y : E), e y = mixedEmbedding K (x : K) →
        ((Real.sqrt n)⁻¹ • y ∈ s i ↔ mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
          tag (mixedEmbedding K (x : K)) = i ∧ absNorm (span {x}) ≤ b * n)

set_option maxHeartbeats 1200000 in
theorem assembleInputs : Input1 → Input2 → Input3 → Gen.Input3 := by
  intro signs lattice regions K _ _ hK D q hD hq R π E L count
  obtain ⟨l, tag, hfront, hsmul, hsign⟩ := signs K
  refine ⟨l, fun x => tag (mixedEmbedding K (x : K)), hsign, ?_⟩
  intro J hJ hco
  obtain ⟨e, v, hv⟩ := lattice K hK D hD J hJ hco
  have hj : 0 < absNorm J :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hJ)
  obtain ⟨s, hs, hreg⟩ :=
    regions K hK l tag hfront hsmul (absNorm J * q) (Nat.mul_pos hj hq) e
  refine ⟨s, fun _ => v, hs, ?_⟩
  intro i r n hn
  let t := Real.sqrt n
  let m : ℝ := ⌈t⌉₊
  have ht : 0 < t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm : m ≠ 0 := (Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne')
  let X := {x : 𝓞 K // mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K ∧
    x ∈ J ∧ tag (mixedEmbedding K (x : K)) = i ∧ π x = r ∧
      absNorm (span {x}) ≤ absNorm J * (q*n)}
  let Y := {z : E // z ∈ m⁻¹ • L ∧ (m/t) • z + t⁻¹ • v r ∈ s i}
  let y (x : 𝓞 K) := e.symm (mixedEmbedding K (x : K)) - v r
  have ey (x : 𝓞 K) : e (y x + v r) = mixedEmbedding K (x : K) := by
    unfold y
    rw [sub_add_cancel, ContinuousLinearEquiv.apply_symm_apply]
  have adjust (z : E) :
      (m/t) • (m⁻¹ • z) + t⁻¹ • v r = t⁻¹ • (z + v r) := by
    rw [smul_add, smul_smul, div_eq_mul_inv, mul_comm m, mul_assoc, mul_inv_cancel₀ hm, mul_one]
  let f : X → Y := fun x => ⟨m⁻¹ • y x.1, ⟨y x.1,
    (hv r _).mpr ⟨x.1, x.2.2.1, x.2.2.2.2.1, ey _⟩, rfl⟩, by
      rw [adjust]
      refine (hreg i n hn x.1 _ (ey _)).mpr ⟨x.2.1, x.2.2.2.1, ?_⟩
      rw [mul_assoc]
      exact x.2.2.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x x' he
      have h : m⁻¹ • y x.1 = m⁻¹ • y x'.1 := congrArg Subtype.val he
      have h' : y x.1 = y x'.1 := by
        simpa only [smul_inv_smul₀ hm] using congrArg (fun z : E => m • z) h
      apply Subtype.ext
      apply RingOfIntegers.coe_injective
      apply mixedEmbedding_injective K
      rw [← ey, ← ey, h']
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      obtain ⟨x, hxJ, hr, he⟩ := (hv r z).mp hz
      rw [adjust] at h
      obtain ⟨hx, htag, hn'⟩ := (hreg i n hn x _ he).mp h
      rw [mul_assoc] at hn'
      have hzx : y x = z := add_right_cancel (e.injective ((ey x).trans he.symm))
      refine ⟨⟨x, hx, hxJ, htag, hr, hn'⟩, Subtype.ext ?_⟩
      change m⁻¹ • y x = _
      rw [hzx]
  exact Nat.card_congr (Equiv.ofBijective f hf)

end Region


theorem residues : Residues :=
  Sector.assembleInputs
    (Signs.assembleInputs
      (Gen.assembleInputs CoprimeRepresentatives.representatives CountGenerators.multiplicity
        (Region.assembleInputs ArchimedeanSigns.partition TranslatedLattices.translates MixedRegions.regions))
      SignedResidues.matchResidues SignedPrincipal.principal CancelClass.cancel)
    SectorCount.discrepancy NormProgression.scale

end Boundary




namespace Weight18

open NumberField
open NumberField.Units

/-- A rank-one unit orbit with the expanding orientation. The finite
factor is the full torsion group, not a choice of totally positive units. -/
theorem orbit (K : Type) [Field K] [NumberField K]
    (hr : NumberField.Units.rank K = 1)
    (w : (𝓞 K)ˣ →* ℝ) (hw : ∀ u, 0 < w u)
    (hker : ∀ u, w u = 1 → u ^ 2 = 1) :
    ∃ (t : ℕ) (R : ℝ) (E : (Fin t × ℤ) ≃ (𝓞 K)ˣ),
      0 < t ∧ 1 < R ∧ ∀ j n, w (E (j,n)) = R ^ n := by
  classical
  letI := Fintype.ofFinite (torsion K)
  let A := Fin (NumberField.Units.rank K)
  have hc : Fintype.card A = 1 := by simp [A, hr]
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hc
  letI : Unique A := hU
  let U := fundSystem K (default : A)
  let F : torsion K × (A → ℤ) → (𝓞 K)ˣ :=
    fun z => z.1.val * ∏ i, fundSystem K i ^ z.2 i
  have hu (x : (𝓞 K)ˣ) : ∃! z, F z = x := by
    simpa only [F, eq_comm] using exist_unique_eq_mul_prod K x
  have hbij : Function.Bijective F := by
    refine ⟨fun a b h => (hu (F b)).unique h rfl, fun x => (hu x).exists⟩
  have ht (ζ : torsion K) : w ζ.val = 1 := by
    have hz : ζ.val ^ Fintype.card (torsion K) = 1 :=
      congrArg Subtype.val (pow_card_eq_one (x := ζ))
    apply (pow_eq_one_iff_of_nonneg (hw ζ.val).le
      (Fintype.card_pos (α := torsion K)).ne').mp
    rw [← map_pow, hz, map_one]
  have hf (z : torsion K × (A → ℤ)) : w (F z) = w U ^ z.2 default := by
    unfold F
    rw [Fintype.prod_unique, map_mul, ht, one_mul, map_zpow]
  have hU₁ : w U ≠ 1 := by
    intro h
    have hsq := hker U h
    have hsame : F (1, fun _ => (2 : ℤ)) = F (1, fun _ => (0 : ℤ)) := by
      simp only [F, Fintype.prod_unique, Subgroup.coe_one, one_mul, zpow_zero]
      change U ^ (2 : ℤ) = 1
      exact_mod_cast hsq
    have bad : (2 : ℤ) = 0 := congrArg (fun z : torsion K × (A → ℤ) =>
      z.2 default) (hbij.1 hsame)
    norm_num at bad
  have orient : ∃ (R : ℝ) (e : ℤ ≃ ℤ), 1 < R ∧ ∀ n, w U ^ e n = R ^ n := by
    rcases lt_or_gt_of_ne hU₁ with h | h
    · refine ⟨(w U)⁻¹, Equiv.neg ℤ, (one_lt_inv₀ (hw U)).mpr h, fun n => ?_⟩
      change w U ^ (-n) = (w U)⁻¹ ^ n
      rw [zpow_neg, inv_zpow]
    exact ⟨w U, Equiv.refl ℤ, h, fun _ => rfl⟩
  obtain ⟨R, e, hR, he⟩ := orient
  let c : ℤ ≃ (A → ℤ) :=
    { toFun := fun n _ => n
      invFun := fun f => f default
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => congrArg f (Subsingleton.elim default i) }
  let E := ((Fintype.equivFin (torsion K)).symm.prodCongr (e.trans c)).trans
    (Equiv.ofBijective F hbij)
  refine ⟨_, R, E, Fintype.card_pos, hR, fun j n => ?_⟩
  change w (F ((Fintype.equivFin (torsion K)).symm j, c (e n))) = _
  rw [hf]
  exact he n

open NumberField.InfinitePlace

theorem real_orbit (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (e : K →+* ℝ) :
    ∃ (t : ℕ) (R : ℝ) (E : (Fin t × ℤ) ≃ (𝓞 K)ˣ),
      0 < t ∧ 1 < R ∧ ∀ j n, |e ((E (j,n)).val : K)| = R ^ n := by
  have hr : NumberField.Units.rank K = 1 := by
    have he : ComplexEmbedding.IsReal (Complex.ofRealHom.comp e) := by
      apply ComplexEmbedding.isReal_iff.mpr
      apply RingHom.ext
      intro x
      simp [ComplexEmbedding.conjugate_coe_eq]
    have hpos : 0 < nrRealPlaces K := by
      classical
      exact Fintype.card_pos_iff.mpr ⟨mkReal ⟨_, he⟩⟩
    have hc := card_add_two_mul_card_eq_rank K
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  let w : (𝓞 K)ˣ →* ℝ :=
    { toFun := fun u => |e (u.val : K)|
      map_one' := by simp
      map_mul' := by intro a b; simp [abs_mul] }
  apply orbit K hr w
  · intro u
    have hu := congrArg w (mul_inv_cancel u)
    rw [map_mul, map_one] at hu
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm (left_ne_zero_of_mul_eq_one hu))
  · intro u hu
    change |e (u.val : K)| = 1 at hu
    rw [sq]
    apply _root_.Units.ext
    apply Subtype.ext
    apply e.injective
    have hs := congrArg (fun x : ℝ => x ^ 2) hu
    change e ((u.val : K) * (u.val : K)) = e 1
    rw [map_mul, map_one, ← sq]
    simpa only [sq_abs, one_pow] using hs

end Weight18

namespace RealUnitOrbits

open NumberField NumberField.InfinitePlace
open Ideal (absNorm span)
open scoped NumberField Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 800000 in
private theorem signature (hK : Module.finrank ℚ K = 2) (e f : K →+* ℝ) (hef : e ≠ f) :
    ∀ x : 𝓞 K, |e (x : K)| * |f (x : K)| = (absNorm (span {x}) : ℝ) := by
  let p := Complex.ofRealHom.comp e
  let q := Complex.ofRealHom.comp f
  have hpq : p ≠ q := by
    intro h
    apply hef
    apply RingHom.ext
    intro x
    exact Complex.ofReal_injective (DFunLike.congr_fun h x)
  have hc : Fintype.card (K →+* ℂ) = 2 := (Embeddings.card K ℂ).trans hK
  intro x
  have he : (Finset.univ : Finset (K →+* ℂ)) = {p,q} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hpq, hc])
  have hn : ((Algebra.norm ℤ x : ℤ) : ℝ) = e (x : K) * f (x : K) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, Complex.ofReal_mul]
    calc
      _ = algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) := by
        rw [← Algebra.coe_norm_int, map_intCast]
      _ = ∏ φ : K →ₐ[ℚ] ℂ, φ (x : K) := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
      _ = ∏ φ : K →+* ℂ, φ (x : K) :=
        (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
          (fun φ => φ (x : K)) (fun φ => φ (x : K)) (fun _ => rfl)).symm
      _ = _ := by
        rw [he, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] <;> rfl
  rw [← abs_mul, ← hn, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
private theorem coprimeNorm {m : ℕ} {J : Ideal (𝓞 K)}
    (h : span {(m : 𝓞 K)} ⊔ J = ⊤) : m.Coprime (absNorm J) := by
  by_contra hn
  obtain ⟨p, hp, hm, hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨P, hmax, he, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J hj
  have hmem : (p : 𝓞 K) ∈ P := by
    have h' : (p : ℤ) ∈ P.under ℤ := by
      rw [he]
      exact Ideal.mem_span_singleton_self _
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P at h'
    rwa [map_natCast] at h'
  have hle : span {(m : 𝓞 K)} ⊔ J ≤ P :=
    sup_le ((Ideal.span_singleton_le_iff_mem P).mpr
      (Ideal.mem_of_dvd P (Nat.cast_dvd_cast hm) hmem)) (Ideal.dvd_iff_le.mp hd)
  rw [h] at hle
  exact hmax.ne_top (top_unique hle)

set_option maxHeartbeats 800000 in
private theorem representative (D : ℕ) (hD : 0 < D) (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, D.Coprime (absNorm J.1) ∧ ClassGroup.mk0 J = C := by
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C⁻¹
  let L := span {((2 * D : ℕ) : 𝓞 K)}
  have hl : L ≠ 0 := by
    change span {((2 * D : ℕ) : 𝓞 K)} ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (by positivity)
  have hi : I.1 ≠ 0 := nonZeroDivisors.coe_ne_zero I
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq
    (show I.1 * L ≤ I.1 from Ideal.mul_le_left) (mul_ne_zero hi hl)
  have hs : span {x} ≤ I.1 := le_sup_right.trans hx.le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hs
  have he : L ⊔ J = ⊤ := by
    apply mul_left_cancel₀ hi
    rw [Ideal.mul_sup, ← hJ, hx, Ideal.mul_top]
  have hc : (2 * D).Coprime (absNorm J) := coprimeNorm he
  have hj : J ≠ 0 := by
    intro h
    change J = ⊥ at h
    rw [h, Ideal.absNorm_bot, Nat.coprime_zero_right] at hc
    omega
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero] at hJ
    exact mul_ne_zero hi hj hJ.symm
  let A : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
  refine ⟨A, hc.of_dvd_left (dvd_mul_left D 2), ?_⟩
  have hg : ClassGroup.mk0 A = (ClassGroup.mk0 I)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x, hx0, (mul_comm J I.1).trans hJ.symm⟩
  rwa [hI, inv_inv] at hg

private theorem representatives :
  ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  ∃ (k : ℕ) (J : Fin k → Ideal (𝓞 K)),
    (∀ i, J i ≠ ⊥ ∧ D.Coprime (absNorm (J i))) ∧
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃! i, Submodule.IsPrincipal (J i * I) := by
  intro K _ _ D hD
  choose J hc he using representative (K := K) D hD
  let e := (Fintype.equivFin (ClassGroup (𝓞 K))).symm
  refine ⟨_, fun i => (J (e i)).1, fun i => ⟨nonZeroDivisors.coe_ne_zero _, hc _⟩, ?_⟩
  intro I hi
  let A : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
  have test (i) : Submodule.IsPrincipal ((J (e i)).1 * I) ↔ e i = (ClassGroup.mk0 A)⁻¹ := by
    conv_rhs => rw [← he (e i), eq_inv_iff_mul_eq_one, ← map_mul]
    exact (ClassGroup.mk0_eq_one_iff ((J (e i)) * A).2).symm
  refine ⟨e.symm ((ClassGroup.mk0 A)⁻¹), (test _).mpr (e.apply_symm_apply _), ?_⟩
  intro i hi'
  exact e.injective (((test i).mp hi').trans (e.apply_symm_apply _).symm)

private theorem nz_generator {I J : Ideal (𝓞 K)} {x : 𝓞 K}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (he : span {x} = I * J) :
    x ≠ 0 := by
  intro hx
  rw [hx, Ideal.span_singleton_zero] at he
  exact mul_ne_zero (show I ≠ 0 from hI) (show J ≠ 0 from hJ) he.symm

set_option maxHeartbeats 2200000 in
private theorem generators {h t : ℕ}
    (J : Fin h → Ideal (𝓞 K)) (hj : ∀ i, J i ≠ ⊥)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃! i, Submodule.IsPrincipal (J i * I))
    (U : (Fin t × ℤ) ≃ (𝓞 K)ˣ) :
    ∃ (d : Ideal (𝓞 K) → Fin h) (x : Ideal (𝓞 K) → 𝓞 K)
      (E : (Fin t × {I : Ideal (𝓞 K) // I ≠ ⊥} × ℤ) ≃
           (Σ i : Fin h, {x : J i // x.1 ≠ 0})),
      (∀ I, span {x I} = I * J (d I)) ∧
      ∀ j I n, (E (j,I,n)).1 = d I.1 ∧
        (E (j,I,n)).2.1.1 = x I.1 * (U (j,n) : 𝓞 K) := by
  have pick (I : Ideal (𝓞 K)) : ∃ i, ∃ x : 𝓞 K, span {x} = I * J i := by
    by_cases hi : I = ⊥
    · obtain ⟨i, _⟩ := (hc ⊤ top_ne_bot).exists
      exact ⟨i, 0, by simp [hi]⟩
    obtain ⟨i, hp⟩ := (hc I hi).exists
    letI : Submodule.IsPrincipal (J i * I) := hp
    exact ⟨i, _, (Ideal.span_singleton_generator (J i * I)).trans (mul_comm _ _)⟩
  choose d x hx using pick
  let A := {I : Ideal (𝓞 K) // I ≠ ⊥}
  let X (i : Fin h) := {x : J i // x.1 ≠ 0}
  let p (w : Fin t × A × ℤ) := x w.2.1.1 * (U (w.1,w.2.2) : 𝓞 K)
  have hp (w : Fin t × A × ℤ) : span {p w} = w.2.1.1 * J (d w.2.1.1) := by
    unfold p
    rw [Ideal.span_singleton_mul_right_unit (U _).isUnit, hx]
  have hm (w : Fin t × A × ℤ) : p w ∈ J (d w.2.1.1) :=
    (Ideal.span_singleton_le_iff_mem _).mp ((hp w).le.trans Ideal.mul_le_right)
  let F (w : Fin t × A × ℤ) : Σ i : Fin h, X i :=
    ⟨d w.2.1.1, ⟨⟨p w, hm w⟩, nz_generator w.2.1.2 (hj _) (hp w)⟩⟩
  have hinj : Function.Injective F := by
    rintro ⟨j,I,n⟩ ⟨j',I',n'⟩ he
    have he₁ : d I.1 = d I'.1 := congrArg Sigma.fst he
    have he₂ : p (j,I,n) = p (j',I',n') :=
      congrArg (fun a : Σ i : Fin h, X i => a.2.1.1) he
    have hii : I = I' := by
      apply Subtype.ext
      apply mul_right_cancel₀ (show J (d I'.1) ≠ 0 from hj _)
      calc
        _ = I.1 * J (d I.1) := by rw [he₁]
        _ = span {p (j,I,n)} := (hp (j,I,n)).symm
        _ = span {p (j',I',n')} := by rw [he₂]
        _ = _ := hp (j',I',n')
    subst I'
    have hu : U (j,n) = U (j',n') := by
      apply _root_.Units.ext
      exact mul_left_cancel₀ (nz_generator I.2 (hj (d I.1)) (hx I.1)) he₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (U.injective hu)
    rfl
  have hsur : Function.Surjective F := by
    rintro ⟨i, ⟨⟨y, hy⟩, hy0⟩⟩
    obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (J i)).mpr hy)
    have hi : I ≠ ⊥ := by
      intro hi
      rw [hi, Ideal.mul_bot] at hI
      exact hy0 (Ideal.span_singleton_eq_bot.mp hI)
    have he : i = d I := (hc I hi).unique ⟨y, hI.symm⟩
      ⟨x I, (mul_comm (J (d I)) I).trans (hx I).symm⟩
    subst i
    have hxy : span {x I} = span {y} := by rw [hx, hI, mul_comm]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hxy
    obtain ⟨⟨j,n⟩, rfl⟩ := U.surjective u
    refine ⟨(j,⟨I,hi⟩,n), ?_⟩
    have hval : (F (j,⟨I,hi⟩,n)).2 = (⟨⟨y,hy⟩,hy0⟩ : X (d I)) :=
      Subtype.ext (Subtype.ext hu)
    exact congrArg (fun w : X (d I) => (⟨d I,w⟩ : Σ i, X i)) hval
  exact ⟨d, x, Equiv.ofBijective F ⟨hinj, hsur⟩, hx, fun _ _ _ => ⟨rfl, rfl⟩⟩

set_option maxHeartbeats 1350000 in
theorem coordinates :
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f → ∀ N : ℕ, 0 < N →
  ∃ (h t : ℕ) (R : ℝ) (J : Fin h → Ideal (𝓞 K))
    (u v : Ideal (𝓞 K) → ℝ) (C : Ideal (𝓞 K) → Ideal (𝓞 K)),
    0 < t ∧ 1 < R ∧ (∀ i, J i ≠ ⊥ ∧ (absNorm (J i)).Coprime N) ∧
    (Set.range C).Finite ∧
    (∀ I, I ≠ ⊥ → 0 < u I ∧ 0 < v I ∧ u I * v I = (absNorm I : ℝ) ∧
      C I ≠ ⊥ ∧ (absNorm (C I)).Coprime N ∧ ∃ x : 𝓞 K, span {x} = I * C I ∧
        u I * Real.sqrt (absNorm (C I)) = |e (x : K)| ∧
        v I * Real.sqrt (absNorm (C I)) = |f (x : K)|) ∧
    ∃ E : (Fin t × {I : Ideal (𝓞 K) // I ≠ ⊥} × ℤ) ≃
           (Σ i : Fin h, {x : J i // x.1 ≠ 0}),
    ∀ j I n, let y := E (j, I, n)
             let x := y.2.1.1
             span {x} = I.1 * J y.1 ∧
             |e (x : K)| = u I.1 * Real.sqrt (absNorm (J y.1)) * R^n ∧
             |f (x : K)| = v I.1 * Real.sqrt (absNorm (J y.1)) / R^n := by
  intro K _ _ hK e f hef N hN
  have norm := signature hK e f hef
  obtain ⟨t, R, U, ht, hR, hu⟩ := Weight18.real_orbit K hK e
  obtain ⟨h, J, hj, hc⟩ := representatives K N hN
  obtain ⟨d, x, E, hx, he⟩ := generators J (fun i => (hj i).1) hc U
  let C (I) := J (d I)
  let m (I) := Real.sqrt (absNorm (C I))
  let u (I) := |e (x I : K)| / m I
  let v (I) := |f (x I : K)| / m I
  have hm (I) : 0 < m I := by
    apply Real.sqrt_pos.mpr
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hj _).1))
  have hn (I) (hi : I ≠ ⊥) : (x I : K) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (nz_generator hi (hj _).1 (hx I))
  have hu' (I) : u I * m I = |e (x I : K)| := div_mul_cancel₀ _ (hm I).ne'
  have hv' (I) : v I * m I = |f (x I : K)| := div_mul_cancel₀ _ (hm I).ne'
  have hf : (Set.range C).Finite :=
    (Set.finite_range J).subset (by rintro _ ⟨I,rfl⟩; exact ⟨d I,rfl⟩)
  refine ⟨h,t,R,J,u,v,C,ht,hR,fun i => ⟨(hj i).1, (hj i).2.symm⟩,hf,?_,E,?_⟩
  · intro I hi
    refine ⟨div_pos (abs_pos.mpr ((map_ne_zero e).mpr (hn I hi))) (hm I),
      div_pos (abs_pos.mpr ((map_ne_zero f).mpr (hn I hi))) (hm I), ?_,
      (hj _).1, (hj _).2.symm, x I, hx I, hu' I, hv' I⟩
    apply mul_right_cancel₀ (mul_pos (hm I) (hm I)).ne'
    rw [mul_mul_mul_comm, hu', hv', norm, hx, map_mul, Nat.cast_mul,
      ← pow_two, show m I ^ 2 = (absNorm (C I) : ℝ) from Real.sq_sqrt (by positivity)] <;> rfl
  intro j I n
  obtain ⟨hidx,hval⟩ := he j I n
  dsimp only
  rw [hval, hidx]
  have hy : span {x I.1 * (U (j,n) : 𝓞 K)} = I.1 * J (d I.1) := by
    rw [Ideal.span_singleton_mul_right_unit (U _).isUnit, hx]
  have hsize : |e ((x I.1 * (U (j,n) : 𝓞 K) : 𝓞 K) : K)| =
      u I.1 * m I.1 * R^n := by
    change |e ((x I.1 : K) * (U (j,n) : K))| = _
    rw [map_mul, abs_mul, hu, hu']
  refine ⟨hy, hsize, ?_⟩
  have hnr := zpow_pos (zero_lt_one.trans hR) n
  have hap : 0 < u I.1 := div_pos (abs_pos.mpr ((map_ne_zero e).mpr (hn I.1 I.2))) (hm I.1)
  apply mul_left_cancel₀ (mul_pos (mul_pos hap (hm I.1)) hnr).ne'
  change u I.1 * m I.1 * R^n * _ = u I.1 * m I.1 * R^n * (v I.1 * m I.1 / R^n)
  calc
    _ = (absNorm (I.1 * J (d I.1)) : ℝ) := by rw [← hsize, norm, hy]
    _ = u I.1 * m I.1 * (v I.1 * m I.1) := by rw [hu', hv', norm, hx]
    _ = _ := by rw [mul_assoc _ (R^n), mul_div_cancel₀ _ hnr.ne']

end RealUnitOrbits

/-!
# Absolute bounds for the signed real moments

The positive moment majorises both signs. Substitute a*s - b/s in the
ordinary Gaussian integral. Its integral on the image is at most one,
which gives a bound uniform in the ratio of the two coordinates.
-/

namespace RealUnitDensity

open Set MeasureTheory
open scoped Classical

private theorem reciprocal_deriv {s : ℝ} (hs : 0 < s) (b : ℝ) :
    HasDerivAt (fun t => b / t) (-(b / s^2)) s := by
  simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hs.ne').const_mul b

private noncomputable def kernel (a b s : ℝ) :=
  (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))

set_option maxHeartbeats 900000 in
private theorem positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (kernel a b) (Ioi 0) ∧
    (∫ s in Ioi 0, kernel a b s) ≤ Real.exp (-2 * Real.pi * (a*b)) := by
  let f (s : ℝ) := a*s - b/s
  let g (y : ℝ) := Real.exp (-Real.pi * y^2)
  let C := Real.exp (-2 * Real.pi * (a*b))
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt f (a + b/s^2) (Ioi 0) s := by
    intro s hs
    have h := ((hasDerivAt_id' s).const_mul a).sub (reciprocal_deriv hs b)
    simpa only [f, Pi.sub_def, mul_one, sub_neg_eq_add] using h.hasDerivWithinAt (s := Ioi 0)
  have hm : StrictMonoOn f (Ioi 0) := by
    intro x hx y _ h
    exact sub_lt_sub (mul_lt_mul_of_pos_left h ha) (div_lt_div_of_pos_left hb hx h)
  have hg : Integrable g := integrable_exp_neg_mul_sq Real.pi_pos
  have hp : (∫ y in f '' Ioi 0, g y) ≤ 1 := by
    calc
      _ ≤ ∫ y, g y := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le) hg
      _ = 1 := by
        unfold g
        rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  have he : kernel a b =ᵐ[volume.restrict (Ioi 0)]
      fun s => C * (|a + b/s^2| • g (f s)) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    dsimp only [kernel, C, g]
    rw [abs_of_pos (show 0 < a + b/s^2 by positivity), smul_eq_mul,
      mul_left_comm (Real.exp _) (a + b/s^2), ← Real.exp_add]
    have hq : -2 * Real.pi * (a*b) + -Real.pi * (f s)^2 =
        -Real.pi * ((a*s)^2 + (b/s)^2) := by
      unfold f
      field_simp <;> ring
    rw [hq]
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := f) (f' := fun s => a + b/s^2)
    measurableSet_Ioi hd hm.injOn g).mp hg.integrableOn
  refine ⟨(Integrable.const_mul hi C).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul,
    ← integral_image_eq_integral_abs_deriv_smul (f := f) (f' := fun s => a + b/s^2) measurableSet_Ioi hd hm.injOn g]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hp

private theorem dominates {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    ‖kernel a (-b) s‖ ≤ kernel a b s := by
  have h : |a + -b/s^2| ≤ a + b/s^2 := by
    rw [neg_div]
    have ht := abs_add_le a (-(b/s^2))
    rwa [abs_of_pos ha, abs_neg, abs_of_nonneg (div_nonneg hb.le (sq_nonneg s))] at ht
  unfold kernel
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -b / s = -(b / s) by ring, neg_sq]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

set_option maxHeartbeats 950000 in
theorem bound :
  let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
  let H := fun a b : ℝ => ∫ s in Set.Ioi (0 : ℝ), k a b s
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ w α β : ℂ, ‖w‖ ≤ 1 → ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
    let F := fun s => w * (α * (k a b s : ℂ) + β * (k a (-b) s : ℂ))
    IntegrableOn F (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), F s) = w * (α * (H a b : ℂ) + β * (H a (-b) : ℂ)) ∧
    (∫ s in Set.Ioi (0 : ℝ), ‖F s‖) ≤ 2 * Real.exp (-2 * Real.pi * (a*b)) := by
  intro k H a b ha hb w α β hw hα hβ F
  have hi : IntegrableOn (k a b) (Ioi 0) := (positive ha hb).1
  have hp : (∫ s in Ioi 0, k a b s) ≤ Real.exp (-2 * Real.pi * (a*b)) :=
    (positive ha hb).2
  have hm : IntegrableOn (k a (-b)) (Ioi 0) := by
    refine Integrable.mono' hi ?_ (Filter.Eventually.of_forall (dominates ha hb))
    exact (show Measurable (k a (-b)) by dsimp only [k]; fun_prop).aestronglyMeasurable
  have hA : IntegrableOn (fun s => α * (k a b s : ℂ)) (Ioi 0) :=
    (Integrable.ofReal (𝕜 := ℂ) hi).const_mul _
  have hB : IntegrableOn (fun s => β * (k a (-b) s : ℂ)) (Ioi 0) :=
    (Integrable.ofReal (𝕜 := ℂ) hm).const_mul _
  have hF : IntegrableOn F (Ioi 0) := Integrable.const_mul (Integrable.add hA hB) w
  refine ⟨hF, ?_, ?_⟩
  · unfold F H
    rw [integral_const_mul, integral_add hA hB, integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
  have hbnd (c z : ℂ) (hc : ‖c‖ ≤ 1) : ‖c*z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  calc
    _ ≤ ∫ s in Ioi 0, 2 * k a b s := by
      refine integral_mono (Integrable.norm hF) (Integrable.const_mul hi 2) fun s => ?_
      have hk : 0 ≤ k a b s := by
        dsimp only [k]
        positivity
      unfold F
      calc
        _ ≤ _ := hbnd w _ hw
        _ ≤ _ := norm_add_le _ _
        _ ≤ ‖(k a b s : ℂ)‖ + ‖(k a (-b) s : ℂ)‖ :=
          add_le_add (hbnd α _ hα) (hbnd β _ hβ)
        _ ≤ _ := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk, two_mul]
          exact add_le_add le_rfl (dominates ha hb s)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hp (by norm_num)

end RealUnitDensity

/-!
# Interchanging the unit translates and the orbital integral

The images of [1,R) under multiplication by integer powers of R partition
the positive half-line. Apply the change of variables twice, to the
complex density and to its norm. The latter gives absolute summability
over all classes and justifies integrating the original lattice series.
-/

namespace RealUnitIntervals

open MeasureTheory Set
open scoped Classical

variable {R : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem tile (hR : 1 < R) (n : ℤ) (f : ℝ → V)
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun s => R^n • f (R^n * s)) (Ico 1 R) ∧
    (∫ s in Ico 1 R, R^n • f (R^n * s)) =
      ∫ s in Ico (R^n) (R^(n+1)), f s := by
  have hr : 0 < R := zero_lt_one.trans hR
  have hn : 0 < R^n := zpow_pos hr n
  let g (s : ℝ) := R^n * s
  have hd : ∀ s ∈ Ico 1 R, HasDerivWithinAt g (R^n) (Ico 1 R) s := by
    intro s _
    simpa only [g, mul_one] using
      ((hasDerivAt_id' s).const_mul (R^n)).hasDerivWithinAt (s := Ico 1 R)
  have hi : InjOn g (Ico 1 R) := fun _ _ _ _ h => mul_left_cancel₀ hn.ne' h
  have he : g '' Ico 1 R = Ico (R^n) (R^(n+1)) := by
    rw [zpow_add₀ hr.ne', zpow_one]
    ext x
    constructor
    · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
      exact ⟨by simpa only [g, mul_one] using mul_le_mul_of_nonneg_left hs hn.le,
        mul_lt_mul_of_pos_left hs' hn⟩
    · rintro ⟨hx, hx'⟩
      refine ⟨x / R^n, ⟨(one_le_div₀ hn).mpr hx, (div_lt_iff₀' hn).mpr hx'⟩, ?_⟩
      exact mul_div_cancel₀ x hn.ne'
  have hm := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := g) (f' := fun _ => R^n)
    measurableSet_Ico hd hi f
  have hh := integral_image_eq_integral_abs_deriv_smul (f := g) (f' := fun _ => R^n) measurableSet_Ico hd hi f
  rw [he] at hm hh
  simp only [abs_of_pos hn] at hm hh
  have hi' : IntegrableOn f (Ico (R^n) (R^(n+1))) :=
    hf.mono_set fun _ hx => hn.trans_le hx.1
  exact ⟨hm.mp hi', hh.symm⟩

private theorem partition (hR : 1 < R) (f : ℝ → V)
    (hf : IntegrableOn f (Ioi 0)) :
    HasSum (fun n : ℤ => ∫ s in Ico 1 R, R^n • f (R^n * s))
      (∫ s in Ioi 0, f s) := by
  let D (n : ℤ) := Ico (R^n) (R^(n+1))
  have hd : Pairwise (fun m n => Disjoint (D m) (D n)) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hx.2.not_ge ((zpow_le_zpow_right₀ hR.le (show m+1 ≤ n by omega)).trans hy.1)
    · exact hy.2.not_ge ((zpow_le_zpow_right₀ hR.le (show n+1 ≤ m by omega)).trans hx.1)
  have he : ⋃ n, D n = Ioi 0 := by
    ext x
    rw [mem_iUnion, mem_Ioi]
    exact ⟨fun ⟨n, h⟩ => (zpow_pos (zero_lt_one.trans hR) n).trans_le h.1,
      fun hx => exists_mem_Ico_zpow hx hR⟩
  have hi : IntegrableOn f (⋃ n, D n) := by rw [he]; exact hf
  have hg := hasSum_integral_iUnion (s := D) (fun _ => measurableSet_Ico) hd hi
  rw [he] at hg
  have hab : (fun n : ℤ => ∫ s in Ico 1 R, R^n • f (R^n * s)) =
      fun n : ℤ => ∫ s in D n, f s :=
    funext fun n => (tile hR n f hf).2
  rw [hab]
  exact hg

set_option maxHeartbeats 1500000 in
theorem interchange :
  ∀ (h t : ℕ) (R : ℝ), 1 < R →
  ∀ (A : Type) (X : Fin h → Type) [∀ i, Countable (X i)]
    (E : (Fin t × A × ℤ) ≃ (Σ i : Fin h, X i))
    (G : A → ℝ → ℂ) (T : (Σ i : Fin h, X i) → ℝ → ℂ),
    (∀ a, IntegrableOn (G a) (Set.Ioi 0)) →
    Summable (fun a => ∫ s in Set.Ioi (0 : ℝ), ‖G a s‖) →
    (∀ j a n s, T (E (j, a, n)) s = (R^n : ℝ) • G a (R^n * s)) →
    (∑ i, ∫ s in Set.Ico 1 R, ∑' x : X i, T ⟨i, x⟩ s) =
      (t : ℂ) * ∑' a, ∫ s in Set.Ioi (0 : ℝ), G a s := by
  intro h t R hR A X _ E G T hG hg hT
  let U (p : Σ i : Fin h, X i) := ∫ s in Ico 1 R, ‖T p s‖
  let L (p : Σ i : Fin h, X i) := ∫ s in Ico 1 R, T p s
  have hi : ∀ p, IntegrableOn (T p) (Ico 1 R) := by
    intro p
    obtain ⟨⟨j,a,n⟩, rfl⟩ := E.surjective p
    rw [show T (E (j,a,n)) = (fun s => (R^n : ℝ) • G a (R^n * s)) from
      funext (hT j a n)]
    exact (tile hR n (G a) (hG a)).1
  have hn : ∀ j a, HasSum (fun n => U (E (j,a,n))) (∫ s in Ioi 0, ‖G a s‖) := by
    intro j a
    have he : (fun n => U (E (j,a,n))) =
        fun n : ℤ => ∫ s in Ico 1 R, (R^n : ℝ) • ‖G a (R^n * s)‖ := by
      funext n
      have hp := zpow_pos (zero_lt_one.trans hR) n
      simp only [U, hT, norm_smul, Real.norm_of_nonneg hp.le, smul_eq_mul]
    rw [he]
    exact partition hR (fun s => ‖G a s‖) (Integrable.norm (hG a))
  have hp : 0 ≤ U := fun p => integral_nonneg fun s => norm_nonneg _
  have hu : Summable U := by
    apply E.summable_iff.mp
    refine (summable_prod_of_nonneg (f := U ∘ E) (fun p => hp (E p))).mpr ⟨?_, (hasSum_fintype _).summable⟩
    intro j
    refine (summable_prod_of_nonneg (f := fun p => U (E (j,p))) (fun p => hp (E (j,p)))).mpr
      ⟨fun a => (hn j a).summable, ?_⟩
    exact hg.congr fun a => (hn j a).tsum_eq.symm
  have hl : Summable L := hu.of_norm_bounded fun p => norm_integral_le_integral_norm _
  have hle : Summable (L ∘ E) := E.summable_iff.mpr hl
  calc
    _ = ∑ i, ∑' x : X i, L ⟨i,x⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_tsum_of_summable_integral_norm
        (F := fun x : X i => T ⟨i,x⟩) (fun x => hi ⟨i,x⟩) (hu.sigma_factor i)).symm
    _ = ∑' p, L p := by rw [hl.tsum_sigma, tsum_fintype]
    _ = ∑' p, (L ∘ E) p := (E.tsum_eq L).symm
    _ = ∑ j : Fin t, ∑' a, ∫ s in Ioi 0, G a s := by
      rw [hle.tsum_prod, tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hle.prod_factor j).tsum_prod]
      apply tsum_congr
      intro a
      simp only [Function.comp_apply, L, hT]
      exact (partition hR (G a) (hG a)).tsum_eq
    _ = _ := by simp [nsmul_eq_mul]

end RealUnitIntervals

/-!
# Summing an exponential over all integral ideals

The count of all ideals up to n bounds the cardinality of a single
fibre. The class number asymptotic gives the required linear bound.
-/

namespace IdealExponential

open Asymptotics Filter
open Ideal (absNorm)
open scoped NumberField Classical Topology

private noncomputable def count (K : Type) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ n}

theorem count_bound (K : Type) [Field K] [NumberField K] :
    (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ n} : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, Nat.cast_le] at h
  refine isBigO_of_div_tendsto_nhds ?_ _ h
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact fun he => (hn (Nat.cast_eq_zero.mp he)).elim

private theorem finite_sum {X Y : Type} [AddCommMonoid Y] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : s.Finite) (f : X → Y) :
    (∑' i : s, f i.1) = ∑ i ∈ hs.toFinset, f i := by
  rw [← Finset.tsum_subtype', hs.coe_toFinset]

private theorem geometric (K : Type) [Field K] [NumberField K] {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    Summable (fun I : Ideal (𝓞 K) => r ^ absNorm I) := by
  let S := fun n => {I : Ideal (𝓞 K) | absNorm I = n}
  have hs : ∀ n, (S n).Finite := fun n => Ideal.finite_setOfPred_absNorm_eq n
  have hcount := summable_norm_mul_geometric_of_norm_lt_one (u := count K) (k := 1)
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le]) (by simpa [count] using count_bound K)
  refine (summable_partition (s := S) (f := fun I : Ideal (𝓞 K) => r ^ absNorm I)
    (fun I => (pow_pos hr _).le) (fun I => ⟨absNorm I, rfl, fun n hn => Eq.symm hn⟩)).mpr ⟨?_, ?_⟩
  · intro n
    letI := (hs n).fintype
    exact (hasSum_fintype _).summable
  refine Summable.of_nonneg_of_le
    (fun n => tsum_nonneg fun I => (pow_pos hr _).le) (fun n => ?_) hcount
  have hsub : S n ⊆ {I : Ideal (𝓞 K) | absNorm I ≤ n} := fun _ hI => le_of_eq hI
  have hc : (hs n).toFinset.card ≤ count K n := by
    rw [← Set.ncard_eq_toFinset_card (S n) (hs n)]
    exact Set.ncard_le_ncard hsub (Ideal.finite_setOfPred_absNorm_le n)
  rw [finite_sum (hs n) (fun I => r^absNorm I),
    Real.norm_of_nonneg (show 0 ≤ (count K n : ℝ) * r^n by positivity)]
  calc
    _ = ∑ _ ∈ (hs n).toFinset, r^n :=
      Finset.sum_congr rfl fun I hI =>
        congrArg (fun a : ℕ => r^a) ((hs n).mem_toFinset.mp hI)
    _ = ((hs n).toFinset.card : ℝ) * r^n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_pos hr n).le

set_option maxHeartbeats 800000 in
theorem group_by_norm :
  ∀ (K : Type) [Field K] [NumberField K] (y : ℝ), 0 < y →
    Summable (fun I : Ideal (𝓞 K) => 2 * Real.exp (-2 * Real.pi * (y * absNorm I))) ∧
    ∀ F : Ideal (𝓞 K) → ℂ, F ⊥ = 0 →
      (∀ I, I ≠ ⊥ → ‖F I‖ ≤ 2 * Real.exp (-2 * Real.pi * (y * absNorm I))) →
      (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1) =
        ∑' n : ℕ, ∑ᶠ I ∈ {A : Ideal (𝓞 K) | absNorm A = n}, F I := by
  intro K _ _ y hy
  let B (I : Ideal (𝓞 K)) := 2 * Real.exp (-2 * Real.pi * (y * absNorm I))
  have hb : Summable B := by
    have hr : Real.exp (-2 * Real.pi * y) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hp := mul_pos Real.pi_pos hy
      linarith
    apply ((geometric K (Real.exp_pos _) hr).mul_left 2).congr
    intro I
    unfold B
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  refine ⟨hb, ?_⟩
  intro F h0 hF
  have hf : Summable F := by
    refine hb.of_norm_bounded fun I => ?_
    by_cases hi : I = ⊥
    · rw [hi, h0, norm_zero]
      unfold B
      positivity
    exact hF I hi
  have hs : Function.support F ⊆ {I : Ideal (𝓞 K) | I ≠ ⊥} := by
    intro I hi hI
    exact hi ((congrArg F hI).trans h0)
  calc
    _ = ∑' I, F I := tsum_subtype_eq_of_support_subset hs
    _ = ∑' n : ℕ, ∑' I : {A : Ideal (𝓞 K) | absNorm A = n}, F I.1 :=
      (hf.hasSum.tsum_fiberwise (fun I => absNorm I)).tsum_eq.symm
    _ = _ := by
      apply tsum_congr
      intro n
      have h := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
      rw [finsum_mem_eq_finite_toFinset_sum _ h]
      exact finite_sum h F

end IdealExponential

/-!
# Unfolding the real quadratic theta series

The signed sum of the two Gaussian moments is unchanged when either
embedding changes sign. Every unit therefore contributes the density
at a dilated scale, multiplied by the Jacobian of the dilation. This
works even for units of negative norm. Integrating a fundamental
interval recovers each ideal coefficient with the same multiplicity.
-/

namespace UnitIntegration

open MeasureTheory Function.Periodic UpperHalfPlane
open Ideal (absNorm span)
open scoped NumberField Classical

private noncomputable def kernel (a b s : ℝ) :=
  (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))

private noncomputable def phase (z : ℍ) (m : ℕ) (s p r : ℝ) : ℂ :=
  let t := Real.sqrt (z.im / m)
  qParam 1 (z.re * p * r / m) * kernel (t*p) (t*r) s

private theorem kernel_neg (a b s : ℝ) :
    kernel (-a) (-b) s = -kernel a b s := by
  simp only [kernel, neg_div, neg_mul, neg_sq, ← neg_add]

private theorem phase_neg (z : ℍ) (m : ℕ) (s p r : ℝ) :
    phase z m s (-p) (-r) = -phase z m s p r := by
  simp only [phase, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, kernel_neg]

private theorem signs (z : ℍ) (m : ℕ) (s p r : ℝ) :
    (if p < 0 then (-1 : ℂ) else 1) * (phase z m s p r + phase z m s p (-r)) =
      phase z m s |p| |r| + phase z m s |p| (-|r|) := by
  have hp :
      (if p < 0 then (-1 : ℂ) else 1) * (phase z m s p r + phase z m s p (-r)) =
        phase z m s |p| r + phase z m s |p| (-r) := by
    by_cases h : p < 0
    · have h' : phase z m s (-p) r = -phase z m s p (-r) := by
        simpa only [neg_neg] using phase_neg z m s p (-r)
      rw [if_pos h, abs_of_neg h, h', phase_neg]
      ring
    rw [if_neg h, abs_of_nonneg (le_of_not_gt h), one_mul]
  rw [hp]
  by_cases h : r < 0
  · rw [abs_of_neg h, neg_neg, add_comm]
  rw [abs_of_nonneg (le_of_not_gt h)]

private theorem kernel_scale {w : ℝ} (hw : 0 < w) (a b s : ℝ) :
    kernel (a*w) (b/w) s = w * kernel a b (w*s) := by
  have hi : b/w/s = b/(w*s) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hl : a*w + b/w/s^2 = w * (a + b/(w*s)^2) := by
    by_cases hs : s = 0
    · simp [hs, mul_comm]
    field_simp <;> ring
  unfold kernel
  rw [hi, hl, mul_assoc a w s, mul_assoc w]

private theorem powers {p r : ℝ} {m n : ℕ}
    (hm : 0 < m) (hp : p*r = (n : ℝ) * m) (x : ℝ) :
    qParam 1 (x * p * r / m) = qParam 1 x ^ n ∧
    qParam 1 (x * p * (-r) / m) = qParam 1 (-x) ^ n := by
  have h (y : ℝ) : qParam 1 (y * p * r / m) = qParam 1 y ^ n := by
    have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have h' : y * p * r / m = y * (n : ℝ) := by
      rw [mul_assoc, hp, ← mul_assoc, mul_div_cancel_right₀ _ hm']
    have h'' : (y : ℂ) * p * r / m = (y : ℂ) * n := by
      simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
        congrArg Complex.ofReal h'
    simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, h'']
    congr 1
    ring
  refine ⟨h x, ?_⟩
  simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, mul_neg, neg_mul, neg_div] using h (-x)

set_option maxHeartbeats 900000 in
private theorem scale (z : ℍ) (m n : ℕ) (u v p r w s : ℝ)
    (hm : 0 < m) (huv : u*v = (n : ℝ)) (hw : 0 < w)
    (he : |p| = u * Real.sqrt m * w) (hf : |r| = v * Real.sqrt m / w) :
    (if p < 0 then (-1 : ℂ) else 1) * (phase z m s p r + phase z m s p (-r)) =
      (w : ℂ) *
        (qParam 1 z.re ^ n * kernel (Real.sqrt z.im * u) (Real.sqrt z.im * v) (w*s) +
         qParam 1 (-z.re) ^ n * kernel (Real.sqrt z.im * u) (-(Real.sqrt z.im * v)) (w*s)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm'' : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm').ne'
  have hpr : |p| * |r| = (n : ℝ) * m := by
    rw [he, hf, mul_assoc _ w, mul_div_cancel₀ _ hw.ne',
      mul_mul_mul_comm, huv, ← pow_two, Real.sq_sqrt hm'.le]
  have ha : Real.sqrt (z.im / m) * |p| = Real.sqrt z.im * u * w := by
    rw [Real.sqrt_div z.im_pos.le, he]
    field_simp <;> ring
  have hb : Real.sqrt (z.im / m) * |r| = Real.sqrt z.im * v / w := by
    rw [Real.sqrt_div z.im_pos.le, hf]
    field_simp <;> ring
  have hneg : Real.sqrt (z.im / m) * (-|r|) = -(Real.sqrt z.im * v) / w := by
    rw [mul_neg, hb, neg_div]
  obtain ⟨hq, hq'⟩ := powers hm hpr z.re
  rw [signs]
  simp only [phase]
  rw [Complex.ofReal_neg, hq, hq', ha, hb, hneg, kernel_scale hw, kernel_scale hw]
  simp only [Complex.ofReal_mul]
  ring

private theorem remove_zero {D : Type} [CommRing D] (J : Ideal D)
    (g : J → ℂ) (hg : g 0 = 0) (w : ℂ) :
    (∑' x : {x : J // x.1 ≠ 0}, w * g x.1) = w * ∑' x : J, g x := by
  have hs : Function.support g ⊆ {x : J | x.1 ≠ 0} := by
    intro x hx h
    exact hx ((congrArg g (show x = 0 from Subtype.ext h)).trans hg)
  rw [tsum_mul_left]
  exact congrArg (w * ·) (tsum_subtype_eq_of_support_subset hs)

private theorem cancel (c w a b : ℂ) (hw : w ≠ 0) :
    w⁻¹ * (c*w*a*b) = c * (a*b) := by
  rw [mul_assoc (c*w), ← mul_assoc, mul_comm c w, ← mul_assoc w⁻¹ w c, inv_mul_cancel₀ hw, one_mul]

private noncomputable def atom {K : Type} [Field K] [NumberField K] (e f : K →+* ℝ)
    (ψ : Ideal (𝓞 K) →* ℂ) (J : Ideal (𝓞 K)) (x : 𝓞 K) (z : ℍ) (s : ℝ) : ℂ :=
  let p := e (x : K)
  let r := f (x : K)
  ψ (span {x}) * (if p < 0 then -1 else 1) *
    (phase z (absNorm J) s p r + phase z (absNorm J) s p (-r))

private def Target : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 →
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1)) →
    let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
    let T := fun (J : Ideal (𝓞 K)) (s : ℝ) (z : ℍ) => ∑' x : J,
      let p := e (x.1 : K)
      let r := f (x.1 : K)
      let t := Real.sqrt (z.im / absNorm J)
      let P := fun b : ℝ => qParam 1 (z.re * p * b / absNorm J) * k (t*p) (t*b) s
      ψ (span {x.1}) * (if p < 0 then -1 else 1) * (P r + P (-r))
    ∃ (u v : Ideal (𝓞 K) → ℝ) (C : Ideal (𝓞 K) → Ideal (𝓞 K)),
    (Set.range C).Finite ∧
    (∀ I, I ≠ ⊥ → 0 < u I ∧ 0 < v I ∧ u I * v I = (absNorm I : ℝ) ∧
      C I ≠ ⊥ ∧ (absNorm (C I)).Coprime N ∧ ∃ x : 𝓞 K, span {x} = I * C I ∧
        u I * Real.sqrt (absNorm (C I)) = |e (x : K)| ∧
        v I * Real.sqrt (absNorm (C I)) = |f (x : K)|) ∧
    let H := fun a b : ℝ => ∫ s in Set.Ioi (0 : ℝ), k a b s
    let F := fun z : ℍ => ∑' n : ℕ, ∑ᶠ I ∈ {A : Ideal (𝓞 K) | absNorm A = n},
      let a := Real.sqrt z.im * u I
      let b := Real.sqrt z.im * v I
      ψ I * (qParam 1 z.re ^ n * H a b + qParam 1 (-z.re) ^ n * H a (-b))
    ∀ z z' : ℍ, ∀ c : ℂ,
      (∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J).Coprime N → ∀ s : ℝ, 0 < s → T J s z' = c * T J s z) →
      F z' = c * F z

private def Input1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f → ∀ N : ℕ, 0 < N →
  ∃ (h t : ℕ) (R : ℝ) (J : Fin h → Ideal (𝓞 K))
    (u v : Ideal (𝓞 K) → ℝ) (C : Ideal (𝓞 K) → Ideal (𝓞 K)),
    0 < t ∧ 1 < R ∧ (∀ i, J i ≠ ⊥ ∧ (absNorm (J i)).Coprime N) ∧
    (Set.range C).Finite ∧
    (∀ I, I ≠ ⊥ → 0 < u I ∧ 0 < v I ∧ u I * v I = (absNorm I : ℝ) ∧
      C I ≠ ⊥ ∧ (absNorm (C I)).Coprime N ∧ ∃ x : 𝓞 K, span {x} = I * C I ∧
        u I * Real.sqrt (absNorm (C I)) = |e (x : K)| ∧
        v I * Real.sqrt (absNorm (C I)) = |f (x : K)|) ∧
    ∃ E : (Fin t × {I : Ideal (𝓞 K) // I ≠ ⊥} × ℤ) ≃
           (Σ i : Fin h, {x : J i // x.1 ≠ 0}),
    ∀ j I n, let y := E (j, I, n)
             let x := y.2.1.1
             span {x} = I.1 * J y.1 ∧
             |e (x : K)| = u I.1 * Real.sqrt (absNorm (J y.1)) * R^n ∧
             |f (x : K)| = v I.1 * Real.sqrt (absNorm (J y.1)) / R^n

private def Input2 : Prop :=
  let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
  let H := fun a b : ℝ => ∫ s in Set.Ioi (0 : ℝ), k a b s
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ w α β : ℂ, ‖w‖ ≤ 1 → ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
    let F := fun s => w * (α * (k a b s : ℂ) + β * (k a (-b) s : ℂ))
    IntegrableOn F (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), F s) = w * (α * (H a b : ℂ) + β * (H a (-b) : ℂ)) ∧
    (∫ s in Set.Ioi (0 : ℝ), ‖F s‖) ≤ 2 * Real.exp (-2 * Real.pi * (a*b))

private def Input3 : Prop :=
  ∀ (h t : ℕ) (R : ℝ), 1 < R →
  ∀ (A : Type) (X : Fin h → Type) [∀ i, Countable (X i)]
    (E : (Fin t × A × ℤ) ≃ (Σ i : Fin h, X i))
    (G : A → ℝ → ℂ) (T : (Σ i : Fin h, X i) → ℝ → ℂ),
    (∀ a, IntegrableOn (G a) (Set.Ioi 0)) →
    Summable (fun a => ∫ s in Set.Ioi (0 : ℝ), ‖G a s‖) →
    (∀ j a n s, T (E (j, a, n)) s = (R^n : ℝ) • G a (R^n * s)) →
    (∑ i, ∫ s in Set.Ico 1 R, ∑' x : X i, T ⟨i, x⟩ s) =
      (t : ℂ) * ∑' a, ∫ s in Set.Ioi (0 : ℝ), G a s

private def Input4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : ℝ), 0 < y →
    Summable (fun I : Ideal (𝓞 K) => 2 * Real.exp (-2 * Real.pi * (y * absNorm I))) ∧
    ∀ F : Ideal (𝓞 K) → ℂ, F ⊥ = 0 →
      (∀ I, I ≠ ⊥ → ‖F I‖ ≤ 2 * Real.exp (-2 * Real.pi * (y * absNorm I))) →
      (∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1) =
        ∑' n : ℕ, ∑ᶠ I ∈ {A : Ideal (𝓞 K) | absNorm A = n}, F I

set_option maxHeartbeats 2800000 in
theorem assembleInputs : Input1 → Input2 → Input3 → Input4 → Target := by
  intro units bound interchange series K _ _ hK e f hef N ψ h k T
  obtain ⟨hN, _, hz, ⟨l, hl, ho⟩, _⟩ := h
  have h0 : ψ ⊥ = 0 := by
    apply (hz _).mpr
    simpa [Ideal.absNorm_bot] using hN.ne'
  have hψ (I) : ‖ψ I‖ ≤ 1 := by
    rcases ho I with hi | hi
    · simp [hi]
    exact (Complex.norm_eq_one_of_pow_eq_one hi hl.ne').le
  obtain ⟨h,t,R,J,u,v,C,ht,hR,hJ,hC,huv,E,hE⟩ :=
    units K hK e f hef N (zero_lt_one.trans hN)
  refine ⟨u,v,C,hC,huv,?_⟩
  intro H F
  let A := {I : Ideal (𝓞 K) // I ≠ ⊥}
  let X (i : Fin h) := {x : J i // x.1 ≠ 0}
  letI : Countable (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).equivFun.injective.countable
  letI : ∀ i, Countable (X i) := fun i => by unfold X; infer_instance
  have identity (z : ℍ) :
      (∑ i, ∫ s in Set.Ico 1 R, (ψ (J i))⁻¹ * T (J i) s z) = (t : ℂ) * F z := by
    let L (p : Σ i, X i) (s : ℝ) :=
      (ψ (J p.1))⁻¹ * atom e f ψ (J p.1) p.2.1.1 z s
    let G (I : A) (s : ℝ) :=
      let a := Real.sqrt z.im * u I.1
      let b := Real.sqrt z.im * v I.1
      ψ I.1 * (qParam 1 z.re ^ absNorm I.1 * (k a b s : ℂ) +
        qParam 1 (-z.re) ^ absNorm I.1 * (k a (-b) s : ℂ))
    let g (I : Ideal (𝓞 K)) :=
      let a := Real.sqrt z.im * u I
      let b := Real.sqrt z.im * v I
      ψ I * (qParam 1 z.re ^ absNorm I * (H a b : ℂ) +
        qParam 1 (-z.re) ^ absNorm I * (H a (-b) : ℂ))
    have hq (x : ℝ) (n : ℕ) : ‖qParam 1 x ^ n‖ ≤ 1 := by
      simp [norm_pow, Function.Periodic.norm_qParam]
    have hG (I : A) :
        IntegrableOn (G I) (Set.Ioi 0) ∧
        (∫ s in Set.Ioi 0, G I s) = g I.1 ∧
        (∫ s in Set.Ioi 0, ‖G I s‖) ≤
          2 * Real.exp (-2 * Real.pi * (z.im * absNorm I.1)) := by
      obtain ⟨hu,hv,hm,_⟩ := huv I.1 I.2
      have hs := Real.sqrt_pos.mpr z.im_pos
      have hab : Real.sqrt z.im * u I.1 * (Real.sqrt z.im * v I.1) =
          z.im * absNorm I.1 := by
        rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt z.im_pos.le, hm]
      rw [← hab]
      exact bound _ _ (mul_pos hs hu) (mul_pos hs hv) (ψ I.1)
        (qParam 1 z.re ^ absNorm I.1) (qParam 1 (-z.re) ^ absNorm I.1) (hψ I.1)
        (hq z.re (absNorm I.1)) (by simpa using hq (-z.re) (absNorm I.1))
    obtain ⟨hB, regroup⟩ := series K z.im z.im_pos
    have hs : Summable (fun I : A => ∫ s in Set.Ioi 0, ‖G I s‖) :=
      Summable.of_nonneg_of_le (fun I => integral_nonneg fun _ => norm_nonneg _)
        (fun I => (hG I).2.2) (hB.subtype {I | I ≠ ⊥})
    have hg : (∑' I, ∫ s in Set.Ioi 0, G I s) = F z := by
      have hgb (I) (hi : I ≠ ⊥) :
          ‖g I‖ ≤ 2 * Real.exp (-2 * Real.pi * (z.im * absNorm I)) := by
        rw [← (hG ⟨I,hi⟩).2.1]
        exact (norm_integral_le_integral_norm _).trans (hG ⟨I,hi⟩).2.2
      calc
        _ = ∑' I : A, g I.1 := tsum_congr fun I => (hG I).2.1
        _ = ∑' n : ℕ, ∑ᶠ I ∈ {B : Ideal (𝓞 K) | absNorm B = n}, g I :=
          regroup g (by simp [g, h0]) hgb
        _ = _ := by
          unfold F
          apply tsum_congr
          intro n
          have hfin := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
          rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
            finsum_mem_eq_finite_toFinset_sum _ hfin]
          refine Finset.sum_congr rfl fun I hi => ?_
          have hn : absNorm I = n := hfin.mem_toFinset.mp hi
          simp only [g, hn]
    have hL (j : Fin t) (I : A) (n : ℤ) (s : ℝ) :
        L (E (j,I,n)) s = (R^n : ℝ) • G I (R^n * s) := by
      let P := E (j,I,n)
      let Y := J P.1
      let x := P.2.1.1
      have hY : ψ Y ≠ 0 := fun h' => (hz Y).mp h' (hJ P.1).2
      have hm : 0 < absNorm Y := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hJ P.1).1)
      obtain ⟨hspan,he,hf⟩ := hE j I n
      have hph := scale z (absNorm Y) (absNorm I.1) (u I.1) (v I.1)
        (e (x : K)) (f (x : K)) (R^n) s hm (huv I.1 I.2).2.2.1
        (zpow_pos (zero_lt_one.trans hR) n) he hf
      change (ψ Y)⁻¹ * (ψ (span {x}) * (if e (x : K) < 0 then -1 else 1) *
          (phase z (absNorm Y) s (e (x : K)) (f (x : K)) +
            phase z (absNorm Y) s (e (x : K)) (-f (x : K)))) = _
      change span {x} = I.1 * Y at hspan
      rw [hspan, map_mul, cancel _ _ _ _ hY, hph, Complex.real_smul, mul_left_comm (ψ I.1)] <;> rfl
    have ht' (i : Fin h) (s : ℝ) :
        (∑' x : X i, L ⟨i,x⟩ s) = (ψ (J i))⁻¹ * T (J i) s z := by
      exact remove_zero (J i) (fun x => atom e f ψ (J i) x.1 z s)
        (by simp [atom, h0]) (ψ (J i))⁻¹
    have hall := interchange h t R hR A X E G L (fun I => (hG I).1) hs hL
    simp only [ht', hg] at hall
    exact hall
  intro z z' c hc
  apply mul_left_cancel₀ (show (t : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr ht.ne')
  rw [← identity z', mul_left_comm (t : ℂ) c, ← identity z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ico
  intro s hs
  dsimp only
  rw [hc (J i) (hJ i).1 (hJ i).2 s (zero_lt_one.trans_le hs.1), mul_left_comm]

end UnitIntegration

/-!
# The two real Gaussian orbits

For matching signs the substitution is s ↦ a*s - b/s. For opposite
signs an involution preserves the Gaussian and reverses its moment.
-/

namespace RealOrbits

open Set MeasureTheory

private theorem reciprocal_deriv {s : ℝ} (hs : 0 < s) (b : ℝ) :
    HasDerivAt (fun t => b / t) (-(b / s^2)) s := by
  simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hs.ne').const_mul b

set_option maxHeartbeats 900000 in
private theorem positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Ioi (0 : ℝ), (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))) =
      Real.exp (-2 * Real.pi * (a*b)) := by
  let f (s : ℝ) := a*s - b/s
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt f (a + b/s^2) (Ioi 0) s := by
    intro s hs
    have h := ((hasDerivAt_id' s).const_mul a).sub (reciprocal_deriv hs b)
    simpa only [f, Pi.sub_def, mul_one, sub_neg_eq_add] using h.hasDerivWithinAt (s := Ioi 0)
  have hm : StrictMonoOn f (Ioi 0) := by
    intro x hx y _ h
    exact sub_lt_sub (mul_lt_mul_of_pos_left h ha) (div_lt_div_of_pos_left hb hx h)
  have hfull : f '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun r => ?_
    let v := Real.sqrt (r^2 + 4*a*b)
    have hv : v^2 = r^2 + 4*a*b := Real.sq_sqrt (by positivity)
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    have hrv : 0 < r+v := by
      by_contra! hrv
      have hineq := mul_nonpos_of_nonpos_of_nonneg hrv (show 0 ≤ v-r by linarith)
      nlinarith [mul_pos ha hb]
    let s := (r+v)/(2*a)
    have hs : 0 < s := div_pos hrv (by positivity)
    refine ⟨s, hs, ?_⟩
    have hquad : a*s^2 - b = r*s := by
      unfold s
      field_simp
      nlinarith [hv]
    unfold f
    field_simp
    nlinarith [hquad]
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hm.injOn
    (fun y : ℝ => Real.exp (-Real.pi * y^2))
  rw [hfull, setIntegral_univ, integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one] at h
  calc
    _ = ∫ s in Ioi (0 : ℝ), Real.exp (-2 * Real.pi * (a*b)) *
        (|a + b/s^2| • Real.exp (-Real.pi * (f s)^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 0 < s at hs
      try dsimp only
      rw [abs_of_pos (show 0 < a + b/s^2 by positivity), smul_eq_mul,
        mul_left_comm (Real.exp _) (a + b/s^2), ← Real.exp_add]
      have he : -2 * Real.pi * (a*b) + -Real.pi * (f s)^2 =
          -Real.pi * ((a*s)^2 + (b/s)^2) := by
        unfold f
        field_simp <;> ring
      rw [he]
    _ = _ := by rw [integral_const_mul, ← h, mul_one]

set_option maxHeartbeats 900000 in
private theorem opposite {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Ioi (0 : ℝ), (a + -b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (-b/s)^2))) = 0 := by
  let d := b/a
  have hd : 0 < d := div_pos hb ha
  let f (s : ℝ) := d/s
  let g (s : ℝ) := (a + -b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (-b/s)^2))
  have hf (s : ℝ) (_ : 0 < s) : f (f s) = s := by
    exact div_div_cancel₀ hd.ne'
  have him : f '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos hd ht
    · intro hs
      exact ⟨f s, div_pos hd hs, hf s hs⟩
  have hi : InjOn f (Ioi 0) := by
    intro s hs t ht he
    exact (hf s hs).symm.trans ((congrArg f he).trans (hf t ht))
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f := f) (f' := fun s => -(d/s^2))
    (fun _ hs => (reciprocal_deriv hs d).hasDerivWithinAt) hi g
  rw [him] at h
  have hneg : (∫ s in Ioi (0 : ℝ), g s) = -(∫ s in Ioi (0 : ℝ), g s) := by
    refine h.trans ?_
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    have he : (a*f s)^2 + (-b/f s)^2 = (a*s)^2 + (-b/s)^2 := by
      unfold f d
      field_simp <;> ring
    have hlin : d/s^2 * (a + -b/(f s)^2) = -(a + -b/s^2) := by
      unfold f d
      field_simp <;> ring
    dsimp only [g]
    rw [smul_eq_mul, abs_neg, abs_of_pos (show 0 < d/s^2 by positivity), he,
      ← mul_assoc, hlin, neg_mul]
  change (∫ s in Ioi (0 : ℝ), g s) = 0
  linarith

theorem gaussian :
  let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
  ∀ a b : ℝ, 0 < a → 0 < b →
    (∫ s in Set.Ioi (0 : ℝ), k a b s) = Real.exp (-2 * Real.pi * (a*b)) ∧
    (∫ s in Set.Ioi (0 : ℝ), k a (-b) s) = 0 := by
  intro k a b ha hb
  exact ⟨positive ha hb, opposite ha hb⟩

end RealOrbits

namespace RealVertical

open MeasureTheory UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField

private theorem polar (z : ℍ) (n : ℕ) :
    qParam 1 z.re ^ n * (Real.exp (-2 * Real.pi * (z.im * n)) : ℂ) = qParam 1 z ^ n := by
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  have hz : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  rw [hz]
  linear_combination (-2 * (Real.pi : ℂ) * (n : ℂ) * (z.im : ℂ)) * Complex.I_sq

private def Input2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 →
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
    let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
    let T := fun (J : Ideal (𝓞 K)) (s : ℝ) (z : ℍ) => ∑' x : J,
      let p := e (x.1 : K)
      let r := f (x.1 : K)
      let t := Real.sqrt (z.im / absNorm J)
      let P := fun b : ℝ => qParam 1 (z.re * p * b / absNorm J) * k (t*p) (t*b) s
      ψ (span {x.1}) * (if p < 0 then -1 else 1) * (P r + P (-r))
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
      ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J).Coprime N → ∀ s : ℝ, 0 < s →
        T J s (γ • z) = (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * denom γ z * T J s z

private def Vertical : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 →
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
    let a := fun n : ℕ => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I
    let F := fun z : ℍ => ∑' n : ℕ, a n * qParam 1 z ^ n
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
        (F ∣[(1 : ℤ)] (mapGL ℝ γ)) z =
          (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * F z

theorem orbits : UnitIntegration.Target :=
  UnitIntegration.assembleInputs RealUnitOrbits.coordinates RealUnitDensity.bound
    RealUnitIntervals.interchange IdealExponential.group_by_norm

theorem vertical (real : Input2) : Vertical := by
  intro K _ _ hK e f hef N ψ h
  obtain ⟨hN, h3, hz, ho, hsign, hc⟩ := h
  obtain ⟨M, hM, hM3, hline⟩ :=
    real K hK e f hef N ψ ⟨hN, h3, hz, ho, hsign, hc⟩
  obtain ⟨u, v, _, _, huv, htrans⟩ :=
    orbits K hK e f hef N ψ ⟨hN, h3, hz, ho, hsign⟩
  intro a G
  let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
  let H := fun a b : ℝ => ∫ s in Set.Ioi (0 : ℝ), k a b s
  let F := fun z : ℍ => ∑' n : ℕ, ∑ᶠ I ∈ {A : Ideal (𝓞 K) | absNorm A = n},
    let a := Real.sqrt z.im * u I
    let b := Real.sqrt z.im * v I
    ψ I * (qParam 1 z.re ^ n * H a b + qParam 1 (-z.re) ^ n * H a (-b))
  have hg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      H a b = Real.exp (-2 * Real.pi * (a*b)) ∧ H a (-b) = 0 :=
    RealOrbits.gaussian a b ha hb
  have heq : F = G := by
    funext z
    unfold F G
    apply tsum_congr
    intro n
    have hfin := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
    unfold a
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro I hI
    have hnorm : absNorm I = n := hfin.mem_toFinset.mp hI
    by_cases hi : I = ⊥
    · have hzero : ψ ⊥ = 0 := by
        apply (hz _).mpr
        simpa [Ideal.absNorm_bot] using hN.ne'
      simp only [hi, hzero, zero_mul]
    obtain ⟨hu, hv, he, _⟩ := huv I hi
    have ht := Real.sqrt_pos.mpr z.im_pos
    obtain ⟨hp, hn⟩ := hg _ _ (mul_pos ht hu) (mul_pos ht hv)
    have hab : Real.sqrt z.im * u I * (Real.sqrt z.im * v I) = z.im * n := by
      rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt z.im_pos.le, he, hnorm]
    try dsimp only
    rw [hp, hn, hab, Complex.ofReal_zero, mul_zero, add_zero, polar]
  refine ⟨M, hM, hM3, ?_⟩
  intro γ hγ z hline'
  let d := if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1
  have hm : F (γ • z) = d * denom γ z * F z :=
    htrans z (γ • z) (d * denom γ z) (hline γ hγ z hline')
  rw [heq] at hm
  change (G ∣[(1 : ℤ)] γ) z = d * G z
  rw [ModularForm.SL_slash_apply, zpow_neg, zpow_one, hm, mul_right_comm d,
    mul_assoc (d * G z), mul_inv_cancel₀ (denom_ne_zero _ _), mul_one]

end RealVertical

namespace ConeEstimate

open UpperHalfPlane Function.Periodic
open scoped Real

private theorem abel (b : ℕ → ℂ) (C u : ℝ)
    (h : ∀ n : ℕ, ‖∑ j ∈ Finset.range (n+1), b j‖ ≤ C + u * (n + 1 : ℝ))
    (q : ℂ) (hq : ‖q‖ < 1) :
    ‖∑' n : ℕ, b n * q ^ n‖ ≤
      ‖1 - q‖ * (C / (1 - ‖q‖) + u / (1 - ‖q‖) ^ 2) := by
  let S := fun n : ℕ => ∑ j ∈ Finset.range n, b j
  let V := fun n : ℕ => S (n+1) * q ^ n
  let W := fun n : ℕ => S n * q ^ n
  let B := fun n : ℕ => C * ‖q‖ ^ n + u * ((n + 1 : ℝ) * ‖q‖ ^ n)
  have hb : HasSum B (C / (1 - ‖q‖) + u / (1 - ‖q‖) ^ 2) := by
    have hq' : ‖‖q‖‖ < 1 := by simpa using hq
    have hg := ((hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).add
      ((hasSum_choose_mul_geometric_of_norm_lt_one 1 hq').mul_left u)
    simpa only [B, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, one_add_one_eq_two,
      div_eq_mul_inv, one_mul] using hg
  have hmaj (n : ℕ) : ‖V n‖ ≤ B n := by
    calc
      _ = ‖S (n+1)‖ * ‖q‖ ^ n := by simp only [V, norm_mul, norm_pow]
      _ ≤ (C + u * (n + 1 : ℝ)) * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (h n) (by positivity)
      _ = B n := by dsimp [B]; ring
  obtain ⟨v, hv⟩ := Summable.of_norm_bounded hb.summable hmaj
  have hw' : HasSum (fun n : ℕ => W (n+1)) (v * q) := by
    convert! hv.mul_right q using 1
    funext n
    simp only [W, V, pow_succ, mul_assoc]
  have hw : HasSum W (v * q) := by
    have hw0 : W 0 = 0 := by simp [W, S]
    simpa only [hw0, zero_add] using (HasSum.zero_add (f := W) hw')
  have hu : HasSum (fun n : ℕ => b n * q ^ n) ((1 - q) * v) := by
    convert! hv.sub hw using 1
    · funext n
      simp only [V, W, S, Finset.sum_range_succ]
      ring
    · ring
  rw [hu.tsum_eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (hv.norm_le_of_bounded hb hmaj) (norm_nonneg _)

private theorem estimates (z : ℍ) (r : ℚ) (hz : z.im ≤ 1 / (4 * π))
    (hc : ‖(z : ℂ) - (r : ℂ)‖ ≤ 2 * z.im) :
    let q := qParam 1 ((z : ℂ) - (r : ℂ))
    π * z.im ≤ 1 - ‖q‖ ∧ ‖1 - q‖ ≤ 8 * π * z.im := by
  intro q
  let t := 2 * π * z.im
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : 2 * t ≤ 1 := by
    dsimp [t]
    linarith only [(le_div_iff₀ (show 0 < 4 * π by positivity)).mp hz]
  constructor
  · have hn : ‖q‖ = Real.exp (-t) := by
      simp only [q, Function.Periodic.norm_qParam, Complex.sub_im, Complex.ratCast_im,
        sub_zero, coe_im, div_one, neg_mul, t]
    have he := Real.abs_exp_sub_one_sub_id_le (x := -t)
      (by rw [abs_neg, abs_of_pos ht]; linarith only [hsmall])
    have ht' : t ^ 2 ≤ t / 2 := by nlinarith only [ht, hsmall]
    rw [hn, show π * z.im = t / 2 by dsimp [t]; ring]
    linarith only [ht', (abs_le.mp he).2]
  · let x := (2 * (π : ℂ) * Complex.I) * ((z : ℂ) - (r : ℂ))
    have hx : ‖x‖ ≤ 2 * t := by
      calc
        _ = 2 * π * ‖(z : ℂ) - (r : ℂ)‖ := by
          simp [x, norm_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        _ ≤ 2 * π * (2 * z.im) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by dsimp [t]; ring
    have hq : q = Complex.exp x := by simp only [q, qParam, Complex.ofReal_one, div_one, x]
    rw [hq, norm_sub_rev]
    calc
      _ ≤ 2 * ‖x‖ := Complex.norm_exp_sub_one_le (hx.trans hsmall)
      _ ≤ 2 * (2 * t) := by gcongr
      _ = _ := by dsimp [t]; ring

set_option maxHeartbeats 1000000 in
theorem decay :
  ∀ (a : ℕ → ℂ) (r : ℚ),
    (∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖∑ j ∈ Finset.range (n+1), a j * qParam 1 (r : ℂ) ^ j‖ ≤
        C + u * (n + 1 : ℝ)) →
    let F := fun z : ℍ => ∑' n : ℕ, a n * qParam 1 z ^ n
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ z : ℍ, z.im ≤ η → ‖(z : ℂ) - (r : ℂ)‖ ≤ 2 * z.im → z.im * ‖F z‖ ≤ ε := by
  intro a r h F ε hε
  let u := ε * π / 16
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨C, hC, hb⟩ := h u hu
  refine ⟨min (1 / (4 * π)) (ε / (16 * C)), by positivity, ?_⟩
  intro z hz hc
  obtain ⟨hz₁, hz₂⟩ := le_min_iff.mp hz
  let q := qParam 1 ((z : ℂ) - (r : ℂ))
  let b := fun j : ℕ => a j * qParam 1 (r : ℂ) ^ j
  have he : qParam 1 z = qParam 1 (r : ℂ) * q := by
    simp only [q, qParam, ← Complex.exp_add]
    congr 1
    ring
  have hf : F z = ∑' n : ℕ, b n * q ^ n := by
    dsimp only [F]
    apply tsum_congr
    intro n
    simp only [b, he, mul_pow, mul_assoc]
  obtain ⟨hlow, hupp⟩ := estimates z r hz₁ hc
  have hpos : 0 < π * z.im := by positivity
  have hq0 : 0 < 1 - ‖q‖ := hpos.trans_le hlow
  have hq : ‖q‖ < 1 := sub_pos.mp hq0
  rw [hf]
  calc
    _ ≤ z.im * (‖1 - q‖ * (C / (1 - ‖q‖) + u / (1 - ‖q‖) ^ 2)) :=
      mul_le_mul_of_nonneg_left (abel b C u hb q hq) z.im_pos.le
    _ ≤ z.im * (8 * π * z.im * (C / (π * z.im) + u / (π * z.im) ^ 2)) := by
      gcongr
    _ = 8 * C * z.im + ε / 2 := by
      dsimp [u]
      field_simp <;> ring
    _ ≤ ε := by linarith only [(le_div_iff₀ (show 0 < 16 * C by positivity)).mp hz₂]

end ConeEstimate


namespace IdealResidueSum

open Function.Periodic
open Ideal (absNorm)
open scoped NumberField Classical

private theorem phase (r : ℚ) : qParam 1 (r : ℂ) ^ r.den = 1 := by
  have hd : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  rw [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  refine (congrArg Complex.exp ?_).trans (Complex.exp_int_mul_two_pi_mul_I r.num)
  rw [Rat.cast_def]
  field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem twists :
  ∀ (K : Type) [Field K] [NumberField K] (ψ : Ideal (𝓞 K) →* ℂ),
    (∀ d : ℕ, 0 < d → ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
      ∀ j : Fin d, ∀ n : ℕ,
        ‖∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J ≤ n ∧ absNorm J % d = j.val}, ψ I‖ ≤
          C + u * (n + 1 : ℝ)) →
    let a := fun n : ℕ => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I
    ∀ r : ℚ, ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖∑ j ∈ Finset.range (n+1), a j * qParam 1 (r : ℂ) ^ j‖ ≤
        C + u * (n + 1 : ℝ) := by
  intro K _ _ ψ h a r u hu
  let ζ := qParam 1 (r : ℂ)
  have hd : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hζ : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (phase r) r.den_ne_zero
  obtain ⟨C, hC, hb⟩ := h r.den r.den_pos (u / r.den) (div_pos hu hd)
  refine ⟨r.den * C, mul_pos hd hC, ?_⟩
  intro n
  let S := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset
  let L := fun I : Ideal (𝓞 K) => ψ I * ζ ^ absNorm I
  let f := fun I : Ideal (𝓞 K) =>
    (⟨absNorm I % r.den, Nat.mod_lt _ r.den_pos⟩ : Fin r.den)
  have hmaps : ∀ I ∈ S, absNorm I ∈ Finset.range (n+1) := by
    intro I hI
    have hi : absNorm I ≤ n := by simpa [S] using hI
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hsum : (∑ j ∈ Finset.range (n+1), a j * ζ ^ j) = ∑ I ∈ S, L I := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps L]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjf := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) j
    have eq : hjf.toFinset = S.filter (fun I => absNorm I = j) := by
      ext I
      simp [S] <;> omega
    have hja : a j = ∑ I ∈ hjf.toFinset, ψ I :=
      finsum_mem_eq_finite_toFinset_sum (fun I => ψ I) hjf
    rw [hja, eq, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro I hI
    simp only [L, (Finset.mem_filter.mp hI).2]
  have hclass (j : Fin r.den) :
      ‖∑ I ∈ S with f I = j, L I‖ ≤ C + u / r.den * (n + 1 : ℝ) := by
    have hf : {I : Ideal (𝓞 K) | absNorm I ≤ n ∧ absNorm I % r.den = j.val}.Finite :=
      (Ideal.finite_setOfPred_absNorm_le n).subset fun _ hi => hi.1
    have eq : hf.toFinset = S.filter (fun I => f I = j) := by
      ext I
      simp [S, f, Fin.ext_iff]
    have twist : (∑ I ∈ S with f I = j, L I) =
        (∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J ≤ n ∧ absNorm J % r.den = j.val}, ψ I) *
          ζ ^ j.val := by
      rw [finsum_mem_eq_finite_toFinset_sum (fun I => ψ I) hf, eq, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro I hI
      have hj : absNorm I % r.den = j.val := congrArg Fin.val (Finset.mem_filter.mp hI).2
      have hper : ζ ^ absNorm I = ζ ^ (absNorm I % r.den) := pow_eq_pow_mod _ (phase r)
      simp only [L, hper, hj]
    rw [twist, norm_mul, norm_pow, hζ, one_pow, mul_one]
    exact hb j n
  change ‖∑ j ∈ Finset.range (n+1), a j * ζ ^ j‖ ≤ _
  rw [hsum, ← Finset.sum_fiberwise S f L]
  calc
    _ ≤ ∑ _ : Fin r.den, (C + u / r.den * (n + 1 : ℝ)) :=
      norm_sum_le_of_le _ fun j _ => hclass j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp <;> ring

end IdealResidueSum


namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open MeasureTheory UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  (∀ e f : K →+* ℝ, e = f) →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∃ ν : (K →+* ℝ) → Bool, Function.Injective ν ∧
        ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 →
          ψ (span {a}) = if ∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0 then -1 else 1) ∧
      (∃ q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ ∃ A B : Ideal (𝓞 K),
        absNorm A = q ∧ absNorm B = q ∧ ψ A ≠ ψ B) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
    let a := fun n : ℕ => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I
    let F := fun z : ℍ => ∑' n : ℕ, a n * qParam 1 z ^ n
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
        (F ∣[(1 : ℤ)] (mapGL ℝ γ)) z =
          (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * F z

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 →
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
    let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
    let T := fun (J : Ideal (𝓞 K)) (s : ℝ) (z : ℍ) => ∑' x : J,
      let p := e (x.1 : K)
      let r := f (x.1 : K)
      let t := Real.sqrt (z.im / absNorm J)
      let P := fun b : ℝ => qParam 1 (z.re * p * b / absNorm J) * k (t*p) (t*b) s
      ψ (span {x.1}) * (if p < 0 then -1 else 1) * (P r + P (-r))
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
      ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J).Coprime N → ∀ s : ℝ, 0 < s →
        T J s (γ • z) = (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * denom γ z * T J s z


set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro imag real
  intro K _ _ hK N ψ h
  let a := fun n => ∑ᶠ I ∈ {J : Ideal (𝓞 K) | absNorm J = n}, ψ I

  by_cases hp : ∃ e f : K →+* ℝ, e ≠ f
  · obtain ⟨hN, h3, hz, ho, ⟨ν, hν, hr⟩, hw, hc⟩ := h
    have pair : ∃ e f : K →+* ℝ, e ≠ f ∧ ν e = true := by
      obtain ⟨e, f, hne⟩ := hp
      by_cases he : ν e = true
      · exact ⟨e, f, hne, he⟩
      refine ⟨f, e, hne.symm, ?_⟩
      have hdiff := hν.ne hne
      cases hf' : ν f
      · cases he' : ν e
        · exact (hdiff (he'.trans hf'.symm)).elim
        · exact (he he').elim
      · rfl
    obtain ⟨e, f, hef, he⟩ := pair
    have hsign (x : 𝓞 K) (hx : x ≠ 0) (hx' : (N : 𝓞 K) ∣ x - 1) :
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1 := by
      have hi : (∃ g : K →+* ℝ, ν g = true ∧ g (x : K) < 0) ↔ e (x : K) < 0 := by
        refine ⟨?_, fun he' => ⟨e, he, he'⟩⟩
        rintro ⟨g, hg, hg'⟩
        rwa [hν (hg.trans he.symm)] at hg'
      simp only [hr x hx hx', hi]
    obtain ⟨M, hM, hM3, hline⟩ :=
      (RealVertical.vertical real) K hK e f hef N ψ ⟨hN, h3, hz, ho, hsign, hc⟩
    have htw := IdealResidueSum.twists K ψ (Boundary.residues K hK N ψ
      ⟨hN,h3,hz,ho,⟨ν,hν,hr⟩,hw⟩)
    have hb := LinearBound.bound K hK N ψ hN hz ho hc
    have hzero : a 0 = 0 := by simpa only [Nat.cast_zero,norm_le_zero_iff] using hb 0
    have haq (n : ℕ) : ‖a n‖ ≤ (n : ℝ)^2 := by
      apply (hb n).trans
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    obtain ⟨hd,hz',hs⟩ := Sprint13.analytic a hzero haq
    obtain ⟨g,hg,hslash⟩ := Sprint13.RationalCusp.criterion M hM hM3 (fun z : ℍ => ∑' n, a n * qParam 1 z ^ n)
      hd hz' hline (fun r => ConeEstimate.decay a r (htw r))
    letI : NeZero M := ⟨hM.ne'⟩
    have hper : (1 : ℝ) ∈ ((Gamma1 M).map (mapGL ℝ)).strictPeriods := by simp
    refine ⟨M,hM,hM3,g,hslash,?_⟩
    intro n
    symm
    apply ModularFormClass.qExpansion_coeff_unique (c := a) (f := g) one_pos hper _ n
    intro z
    rw [hg]
    exact hs z

  · obtain ⟨M,hM,hM3,hline⟩ := imag K hK
      (fun e f => Classical.byContradiction fun hne => hp ⟨e, f, hne⟩) N ψ h
    obtain ⟨hN,h3,hz,ho,⟨ν,hν,hr⟩,hw,hc⟩ := h
    have htw := IdealResidueSum.twists K ψ (Boundary.residues K hK N ψ
      ⟨hN,h3,hz,ho,⟨ν,hν,hr⟩,hw⟩)
    have hb := LinearBound.bound K hK N ψ hN hz ho hc
    have hzero : a 0 = 0 := by simpa only [Nat.cast_zero,norm_le_zero_iff] using hb 0
    have haq (n : ℕ) : ‖a n‖ ≤ (n : ℝ)^2 := by
      apply (hb n).trans
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    obtain ⟨hd,hz',hs⟩ := Sprint13.analytic a hzero haq
    obtain ⟨g,hg,hslash⟩ := Sprint13.RationalCusp.criterion M hM hM3 (fun z : ℍ => ∑' n, a n * qParam 1 z ^ n)
      hd hz' hline (fun r => ConeEstimate.decay a r (htw r))
    letI : NeZero M := ⟨hM.ne'⟩
    have hper : (1 : ℝ) ∈ ((Gamma1 M).map (mapGL ℝ)).strictPeriods := by simp
    refine ⟨M,hM,hM3,g,hslash,?_⟩
    intro n
    symm
    apply ModularFormClass.qExpansion_coeff_unique (c := a) (f := g) one_pos hper _ n
    intro z
    rw [hg]
    exact hs z

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
