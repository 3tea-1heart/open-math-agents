import OMAReductions.R_oeis_a003185_R2_H2_R1
import Mathlib

/- Adapted from the merged proofs/oeis-a003185.R2.H2.lean, Apache-2.0.
The 24th power of the eta product is a product of discriminants, so arbitrary
integral exponents can be handled at every cusp. -/

section
open Complex UpperHalfPlane ModularForm Filter Function CongruenceSubgroup
open scoped Topology MatrixGroups ModularForm

/-- At the cusp γ∞, Δ(mz) has order gcd(m,c)²/m: a triangular factorization of
diag(m,1) γ moves it to Δ at infinity. -/
lemma cusp_factor (γ : SL(2,ℤ)) (m : ℕ) (hm : 0 < m ∧ m ∣ 96) : ∃ R : ℍ → ℂ, ∃ l : ℂ, l ≠ 0 ∧
    Tendsto R atImInfty (𝓝 l) ∧ ∀ z : ℍ, η (m * (γ • z : ℍ)) ^ 24 =
      R z * denom γ z ^ 12 * Periodic.qParam 96 z ^ ((96/m) * Int.gcd m (γ 1 0) ^ 2) := by
  have hg : 0 < Int.gcd m (γ 1 0) := Int.gcd_pos_of_ne_zero_left _ (by omega)
  obtain ⟨h, C, cop, em, ec⟩ := Int.exists_gcd_one hg
  generalize Int.gcd m (γ 1 0) = g at *
  have hh : 0 < h := pos_of_mul_pos_left (em ▸ Int.natCast_pos.2 hm.1) g.cast_nonneg
  have det := γ.det_coe
  rw [Matrix.det_fin_two] at det
  obtain ⟨M, hA, hC⟩ := ((Int.isCoprime_iff_gcd_eq_one.2 cop).mul_left (y := γ 0 0)
    ⟨γ 1 1, -(γ 0 1 * g), by linear_combination det + γ 0 1 * ec⟩).exists_SL2_col 0
  have dM := M.det_coe
  rw [Matrix.det_fin_two, hA, hC] at dM
  obtain ⟨s, es⟩ : ∃ s, s = M 1 1 * m * γ 0 1 - M 0 1 * γ 1 1 := ⟨_, rfl⟩
  have u : (M 0 0 : ℂ) * g = m * γ 0 0 := by
    exact_mod_cast (show M 0 0 * g = m * γ 0 0 by rw [hA, em]; ring)
  have v : (M 1 0 : ℂ) * g = γ 1 0 := by exact_mod_cast hC ▸ ec.symm
  have x : (M 0 0 : ℂ) * s + M 0 1 * h = m * γ 0 1 := by
    exact_mod_cast (show M 0 0 * s + M 0 1 * h = m * γ 0 1 by
      rw [es, hA]
      linear_combination (m*γ 0 1) * dM + M 0 1 * γ 0 1 * C * em - M 0 1 * h * γ 0 1 * ec
        - M 0 1 * h * det)
  have y : (M 1 0 : ℂ) * s + M 1 1 * h = γ 1 1 := by
    exact_mod_cast (show M 1 0 * s + M 1 1 * h = γ 1 1 by
      rw [es, hC]
      linear_combination γ 1 1 * dM - M 1 1 * h * det + M 1 1 * γ 0 1 * C * em
        - M 1 1 * h * γ 0 1 * ec)
  have h0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have : (0:ℝ) < h := Int.cast_pos.2 hh
  let w : ℍ → ℍ := fun z => ⟨(g*z+s)/h, by
    rw [div_intCast_im]
    have := z.im_pos
    simp; positivity⟩
  have hw : Tendsto w atImInfty atImInfty := tendsto_comap_iff.2 <|
    (tendsto_comap.const_mul_atTop (show (0:ℝ) < g/h by positivity)).congr fun z => by
      change _ = ((g*(z:ℂ)+s)/h).im
      simp [div_intCast_im]; ring
  refine ⟨_, _, ?_, (tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp hw).const_mul
    (Periodic.qParam h s / h^12), fun z => ?_⟩
  · simp [Periodic.qParam_ne_zero, h0]
  have D := denom_ne_zero γ z
  rw [ModularGroup.denom_apply] at D ⊢
  have dw : (M 1 0 : ℂ) * w z + M 1 1 = (γ 1 0 * z + γ 1 1) / h := by
    change (M 1 0 : ℂ) * ((g*z+s)/h) + M 1 1 = _
    field_simp
    linear_combination (z:ℂ) * v + y
  have act : ((M • w z : ℍ):ℂ) = m * (γ • z : ℍ) := by
    have nw : (M 0 0 : ℂ) * w z + M 0 1 = m * (γ 0 0 * z + γ 0 1) / h := by
      change (M 0 0 : ℂ) * ((g*z+s)/h) + M 0 1 = _
      field_simp
      linear_combination (z:ℂ) * u + x
    simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast, ofReal_intCast, nw, dw]
    field_simp
  have T : η (M • w z : ℍ) ^ 24 = ((M 1 0 : ℂ) * w z + M 1 1) ^ (12:ℤ) * discriminant (w z) :=
    (slash_action_eq'_iff 12 _ M (w z)).1
      (congrFun (SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨M, rfl⟩) _)
  have q : Periodic.qParam 1 (w z) =
      Periodic.qParam 96 z ^ ((96/m) * g ^ 2) * Periodic.qParam h s := by
    obtain ⟨k, ek⟩ := hm.2
    rw [show 96/m = k by rw [ek, Nat.mul_div_cancel_left k hm.1],
      show (w z : ℂ) = (g*z+s)/h from rfl]
    have : (k : ℂ) * (h * g) = 96 := by
      exact_mod_cast (show (k : ℤ) * (h * g) = 96 by rw [← em, mul_comm]; exact_mod_cast ek.symm)
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination -(z:ℂ) * g * this
  rw [← act, T, dw, discriminant_eq_q_prod, q, Function.comp_apply, zpow_ofNat]
  ring

theorem OMA.solution : OMA.R_oeis_a003185_R2_H2_R1.H2 := by
  intro v
  dsimp only
  intro hd weight pos c hc _
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  refine (OnePoint.isZeroAt_iff_forall_SL2Z hc).2 fun γ _ => ?_
  have hv : ∀ e ∈ v, 0 < e.1 ∧ e.1 ∣ 96 := fun e he =>
    ⟨Nat.pos_of_dvd_of_pos (hd e he) (by decide), hd e he⟩
  choose! R l hl0 hl hR using cusp_factor γ
  have hW : 0 < (v.map fun e => (((96/e.1) * Int.gcd e.1 (γ 1 0) ^ 2 : ℕ):ℤ) * e.2).sum := by
    convert pos ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide)
      (Nat.gcd_dvd_left 96 (γ 1 0).natAbs))⟩ (Nat.gcd_dvd_left _ _) using 2
    refine List.map_congr_left fun e he => ?_
    rw [Nat.gcd_comm (Nat.gcd 96 _), ← Nat.gcd_assoc, Nat.gcd_eq_left (hd e he)]
    rfl
  have split (z : ℍ) (L : List (ℕ × ℤ)) (hL : ∀ e ∈ L, 0 < e.1 ∧ e.1 ∣ 96) :
      (L.map fun e => η (e.1 * (γ • z : ℍ)) ^ e.2).prod ^ 24 =
      (L.map fun e => R e.1 z ^ e.2).prod * (denom γ z ^ 12) ^ (L.map Prod.snd).sum *
        Periodic.qParam 96 z ^ (L.map fun e => (((96/e.1) * Int.gcd e.1 (γ 1 0) ^ 2 : ℕ):ℤ) * e.2).sum := by
    induction L with
    | nil => simp
    | cons e L ih =>
      have one : (η (e.1 * (γ • z : ℍ)) ^ e.2) ^ 24 =
          R e.1 z ^ e.2 * (denom γ z ^ 12) ^ e.2 *
          Periodic.qParam 96 z ^ ((((96/e.1) * Int.gcd e.1 (γ 1 0) ^ 2 : ℕ):ℤ) * e.2) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm e.2, zpow_mul, zpow_natCast,
          hR _ (hL e List.mem_cons_self), mul_zpow, mul_zpow, zpow_mul _ (Nat.cast _), zpow_natCast]
      simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_pow, one,
        ih fun e he => hL e (List.mem_cons_of_mem _ he),
        zpow_add₀ (pow_ne_zero 12 (denom_ne_zero _ z)), zpow_add₀ (Periodic.qParam_ne_zero _)]
      ring
  have key (z : ℍ) : ((fun z : ℍ => (v.map fun e => η (e.1 * (z:ℂ)) ^ e.2).prod) ∣[(6:ℤ)] γ) z ^ 24
      = (v.map fun e => R e.1 z ^ e.2).prod *
        Periodic.qParam 96 z ^ (v.map fun e => (((96/e.1) * Int.gcd e.1 (γ 1 0) ^ 2 : ℕ):ℤ) * e.2).sum := by
    rw [SL_slash_apply, mul_pow, split z v hv,
      show (v.map Prod.snd).sum = 12 by simpa using weight]
    have := denom_ne_zero γ z
    simp only [zpow_neg, zpow_ofNat]
    field_simp
  have lim := (tendsto_list_prod v fun e he =>
    (hl _ (hv e he)).zpow₀ e.2 (Or.inl (hl0 _ (hv e he)))).mul
    ((qParam_tendsto_atImInfty (h := 96) (by norm_num)).zpow₀ _ (Or.inr hW.le))
  rw [zero_zpow _ hW.ne', mul_zero] at lim
  refine Metric.tendsto_nhds.2 fun ε hε =>
    (Metric.tendsto_nhds.1 lim _ (pow_pos hε 24)).mono fun z hz => ?_
  rw [← key, dist_zero_right, norm_pow] at hz
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 24 hε.le hz

end
