import OMAReductions.R_oeis_a128380_R1_H1_R1
import Mathlib

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open Filter Finset
open OMA.S_oeis_a128380
open scoped Topology

noncomputable section
namespace TauExpansion

/-- The finite Euler product indexed from zero, with its initial factor of X. -/
private def eulerPoly (s : Finset ℕ) : Polynomial ℂ :=
  Polynomial.X * (∏ i ∈ s, (1 - Polynomial.X ^ (i+1))) ^ 24

/-- Once all the first n factors occur, no further factors affect coefficient n. -/
private lemma stable (n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) :
    (eulerPoly s).coeff n = (eulerPoly (range n)).coeff n := by
  suffices ∀ t : Finset ℕ, (eulerPoly (range n ∪ t)).coeff n =
      (eulerPoly (range n)).coeff n by
    simpa only [union_eq_right.mpr hs] using this s
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [union_insert]
    by_cases hi : i ∈ range n ∪ t
    · rwa [insert_eq_of_mem hi]
    have hi' : n < i + 1 := by
      simp only [mem_union, mem_range, not_or] at hi
      omega
    rw [← ih, ← sub_eq_zero, ← Polynomial.coeff_sub]
    apply Polynomial.X_pow_dvd_iff.mp _ n hi'
    have hv : (Polynomial.X : Polynomial ℂ) ^ (i+1) ∣
        (1 - Polynomial.X ^ (i+1)) ^ 24 - 1 := by
      apply dvd_trans _ (sub_one_dvd_pow_sub_one _ 24)
      simp
    unfold eulerPoly
    rw [prod_insert hi, mul_pow, mul_comm ((1 - Polynomial.X ^ (i+1) : Polynomial ℂ) ^ 24),
      ← mul_assoc, ← mul_sub_one]
    exact dvd_mul_of_dvd_right hv _

/-- Change the indexing of the Euler product and map the integer coefficients to ℂ. -/
private lemma range_coeff (n : ℕ) : (eulerPoly (range n)).coeff n = (tau n : ℂ) := by
  have hprod : (∏ i ∈ range n, (1 - PowerSeries.X ^ (i+1) : PowerSeries ℂ) ^ 24) =
      ∏ i ∈ Icc 1 n, (1 - PowerSeries.X ^ i : PowerSeries ℂ) ^ 24 := by
    apply prod_bij (fun i _ => i+1)
    · simp only [mem_range, mem_Icc]; omega
    · intro i _ j _ h; omega
    · intro j hj
      simp only [mem_Icc] at hj
      exact ⟨j-1, mem_range.mpr (by omega), by omega⟩
    · intros; rfl
  rw [← Polynomial.coeff_coe, ← Polynomial.coeToPowerSeries.ringHom_apply]
  change _ = Int.castRingHom ℂ (tau n)
  unfold tau eulerPoly
  rw [← PowerSeries.coeff_map]
  simp only [map_mul, map_prod, map_pow, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, PowerSeries.map_X,
    ← prod_pow, hprod]

/-- Local uniform convergence inside the disc allows differentiation of every order. -/
private lemma euler_limit :
    TendstoLocallyUniformlyOn (fun s q => (eulerPoly s).eval q)
      (cuspFunction 1 discriminant) atTop (Metric.ball (0 : ℂ) 1) := by
  let u (s : Finset ℕ) (q : ℂ) := ∏ i ∈ s, (1 - q^(i+1))
  let v (q : ℂ) := ∏' i : ℕ, (1 - q^(i+1))
  have huv : TendstoLocallyUniformlyOn u v atTop (Metric.ball (0 : ℂ) 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hv : ContinuousOn v (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_tprod_one_sub_pow.continuousOn
  have hp (k : ℕ) : TendstoLocallyUniformlyOn (fun s q => q * u s q ^ k)
      (fun q => q * v q ^ k) atTop (Metric.ball (0 : ℂ) 1) := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      intro U hU x hx
      exact ⟨Set.univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hU⟩
    | succ k ih =>
      simpa only [pow_succ, mul_assoc] using
        ih.fun_mul₀ huv (continuousOn_id.mul (hv.pow k)) hv
  refine ((hp 24).congr ?_).congr_right ?_
  · intro s q _
    simp [eulerPoly, Polynomial.eval_prod, u]
  · intro q hq
    rw [discriminant_cuspFunction_eqOn hq]
    simp only [v, (multipliable_one_sub_pow (q := q) (by simpa using hq)).tprod_pow]

private lemma derivative_limit (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s q => (Polynomial.derivative^[n] (eulerPoly s)).eval q)
      (iteratedDeriv n (cuspFunction 1 discriminant)) atTop (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa using euler_limit
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine (ih.deriv (.of_forall fun s => (Polynomial.differentiable _).differentiableOn)
      Metric.isOpen_ball).congr ?_
    intro s q _
    simp only [Function.comp_apply, Polynomial.deriv, Function.iterate_succ_apply']

/-- The finite product definition in the problem indeed gives the coefficients of Δ. -/
private lemma tau_coeff (n : ℕ) : (qExpansion 1 discriminant).coeff n = (tau n : ℂ) := by
  have ht := (derivative_limit n).tendsto_at (Metric.mem_ball_self one_pos)
  have h : iteratedDeriv n (cuspFunction 1 discriminant) 0 = (n.factorial : ℂ) * tau n := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (range n)] with s hs
    simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, stable n s hs, range_coeff]
  rw [qExpansion_coeff, h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma bernoulli_twelve : bernoulli 12 = -691 / 2730 := by decide +kernel

private lemma E12_coeff (n : ℕ) (hn : 0 < n) :
    (qExpansion 1 (E (by decide : 3 ≤ 12))).coeff n =
      (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨6, rfl⟩, if_neg hn.ne', bernoulli_twelve]
  norm_num

/-- E₄ has integral Fourier coefficients, so the same is true of its cube. -/
private lemma E4_cube_integral (n : ℕ) :
    ∃ a : ℤ, ((qExpansion 1 E₄) ^ 3).coeff n = (a : ℂ) := by
  let f : PowerSeries ℤ := .mk fun m =>
    if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℤ)
  have h : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) f := by
    ext m
    rw [PowerSeries.coeff_map]
    unfold f
    rw [PowerSeries.coeff_mk, E_qExpansion_coeff _ ⟨2, rfl⟩]
    split <;> norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
  refine ⟨(f ^ 3).coeff n, ?_⟩
  rw [h, ← map_pow, PowerSeries.coeff_map]
  rfl

/-- As in Mathlib's weight-12 proof for E₄³ − E₆², the constant coefficient gives
cuspidality and the first coefficient determines the multiple of Δ. -/
private lemma E4_cube_sub_E12 :
    qExpansion 1 E₄ ^ 3 - qExpansion 1 (E (by decide : 3 ≤ 12)) =
      (432000 / 691 : ℂ) • qExpansion 1 discriminant := by
  let F : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3) -
    E (by decide : 3 ≤ 12)
  have hF : qExpansion 1 F = qExpansion 1 E₄ ^ 3 - qExpansion 1 (E (by decide : 3 ≤ 12)) := by
    simp only [F, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have h0 : IsCuspForm F := by
    simp [isCuspForm_iff_coeffZero_eq_zero, hF, pow_succ, PowerSeries.coeff_mul,
      -PowerSeries.coeff_zero_eq_constantCoeff,
      E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨6, rfl⟩]
  have h1 : (qExpansion 1 F).coeff 1 = 432000 / 691 := by
    rw [hF, map_sub, E12_coeff 1 one_pos]
    norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
      E₄_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]
  obtain ⟨g, hg⟩ := h0
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hgf : (g : ℍ → ℂ) = F := congrArg DFunLike.coe hg
  have hcg : (c • CuspForm.discriminant : ℍ → ℂ) = g := congrArg DFunLike.coe hc
  have hd := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
    CuspForm.discriminant
  rw [hcg, hgf] at hd
  have he : c = 432000 / 691 := by
    simpa [PowerSeries.coeff_smul, discriminant_qExpansion_coeff_one, h1] using
      (congr_arg (·.coeff 1) hd).symm
  rw [← hF, ← he]
  exact hd

private lemma integer_identity (n : ℕ) (hn : 0 < n) :
    ∃ a : ℤ, 691 * a - 65520 * (∑ d ∈ n.divisors, (d : ℤ)^11) = 432000 * tau n := by
  obtain ⟨a, ha⟩ := E4_cube_integral n
  have h := congr_arg (PowerSeries.coeff n) E4_cube_sub_E12
  rw [map_sub, ha, E12_coeff n hn, PowerSeries.coeff_smul, smul_eq_mul, tau_coeff,
    ArithmeticFunction.sigma_apply] at h
  have h' : 691 * (a : ℂ) - 65520 * (∑ d ∈ n.divisors, (d : ℂ)^11) =
      432000 * (tau n : ℂ) := by
    push_cast at h
    linear_combination 691 * h
  exact ⟨a, by exact_mod_cast h'⟩

end TauExpansion
end

theorem OMA.solution : OMA.R_oeis_a128380_R1_H1_R1.H2 := by
  intro n hn
  change (691 : ℤ) ∣ (∑ d ∈ n.divisors, (d : ℤ)^11) - tau n
  obtain ⟨a, ha⟩ := TauExpansion.integer_identity n hn
  -- 199 is the inverse of 65520 modulo 691.
  refine ⟨199 * (a - 720 * tau n) - 18869 * ((∑ d ∈ n.divisors, (d : ℤ)^11) - tau n), ?_⟩
  linarith
