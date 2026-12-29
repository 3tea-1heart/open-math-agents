import OMAReductions.R_mo_127777_R1

open UpperHalfPlane MatrixGroups
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_mo_127777_R1.H1 := by
  have hsum : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.range n, (n.choose k : ℚ) * bernoulli k = 0 := by
    intro n hn
    have h := sum_bernoulli n
    rw [if_neg (by omega)] at h
    exact h
  have hb0 : bernoulli 0 = 1 := bernoulli_zero
  have hb1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have hb2 : bernoulli 2 = 1 / 6 := by
    have h := hsum 3 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    have hc : Nat.choose 3 0 = 1 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 3 2 = 3 := by decide
    simp only [hc, hb0, hb1] at h; linarith
  have hb3 : bernoulli 3 = 0 := by
    have h := hsum 4 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    have hc : Nat.choose 4 0 = 1 ∧ Nat.choose 4 1 = 4 ∧ Nat.choose 4 2 = 6 ∧
        Nat.choose 4 3 = 4 := by decide
    simp only [hc, hb0, hb1, hb2] at h; linarith
  have hb4 : bernoulli 4 = -1 / 30 := by
    have h := hsum 5 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    have hc : Nat.choose 5 0 = 1 ∧ Nat.choose 5 1 = 5 ∧ Nat.choose 5 2 = 10 ∧
        Nat.choose 5 3 = 10 ∧ Nat.choose 5 4 = 5 := by decide
    simp only [hc, hb0, hb1, hb2, hb3] at h; linarith
  have hb5 : bernoulli 5 = 0 := by
    have h := hsum 6 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    have hc : Nat.choose 6 0 = 1 ∧ Nat.choose 6 1 = 6 ∧ Nat.choose 6 2 = 15 ∧
        Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 ∧ Nat.choose 6 5 = 6 := by decide
    simp only [hc, hb0, hb1, hb2, hb3, hb4] at h; linarith
  have hb6 : bernoulli 6 = 1 / 42 := by
    have h := hsum 7 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    have hc : Nat.choose 7 0 = 1 ∧ Nat.choose 7 1 = 7 ∧ Nat.choose 7 2 = 21 ∧
        Nat.choose 7 3 = 35 ∧ Nat.choose 7 4 = 35 ∧ Nat.choose 7 5 = 21 ∧
        Nat.choose 7 6 = 7 := by decide
    simp only [hc, hb0, hb1, hb2, hb3, hb4, hb5] at h; linarith
  have hG0 : (↑(CongruenceSubgroup.Gamma0 1) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    ext x
    constructor
    · rintro ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      refine ⟨g, ?_, rfl⟩
      change ((g 1 0 : ℤ) : ZMod 1) = 0
      exact Subsingleton.elim _ _
  let U : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else (σ 3 n : ℤ)
  let V : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else (σ 5 n : ℤ)
  have h12_dvd_sub : ∀ d : ℕ, (12 : ℤ) ∣ (d : ℤ) ^ 5 - (d : ℤ) ^ 3 := by
    intro d
    have hfac : (d : ℤ) ^ 5 - (d : ℤ) ^ 3 = (d : ℤ) ^ 3 * ((d : ℤ) - 1) * ((d : ℤ) + 1) := by ring
    rw [hfac]
    have h3 : (3 : ℤ) ∣ (d : ℤ) ^ 3 * ((d : ℤ) - 1) * ((d : ℤ) + 1) := by
      have : (d : ℤ) % 3 = 0 ∨ (d : ℤ) % 3 = 1 ∨ (d : ℤ) % 3 = 2 := by omega
      rcases this with h | h | h
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow (Int.dvd_of_emod_eq_zero h) (by norm_num)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
      · exact dvd_mul_of_dvd_right (by omega) _
    have h4 : (4 : ℤ) ∣ (d : ℤ) ^ 3 * ((d : ℤ) - 1) * ((d : ℤ) + 1) := by
      have : (d : ℤ) % 2 = 0 ∨ (d : ℤ) % 2 = 1 := by omega
      rcases this with h | h
      · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
        exact ⟨2 * k ^ 3 * ((2 * k) - 1) * ((2 * k) + 1), by rw [hk]; ring⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, (d : ℤ) = 2 * k + 1 := ⟨(d : ℤ) / 2, by omega⟩
        exact ⟨(2 * k + 1) ^ 3 * k * (k + 1), by rw [hk]; ring⟩
    exact (by norm_num : IsCoprime (3 : ℤ) 4).mul_dvd h3 h4
  have h12_dvd_sigma : ∀ n : ℕ, (12 : ℤ) ∣ (σ 5 n : ℤ) - (σ 3 n : ℤ) := by
    intro n
    simp only [ArithmeticFunction.sigma_apply]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun d _ => h12_dvd_sub d
  let W : PowerSeries ℤ := PowerSeries.mk fun n =>
    if n = 0 then 0 else ((σ 5 n : ℤ) - (σ 3 n : ℤ)) / 12
  let A : PowerSeries ℤ := 1 + 240 * U
  let B : PowerSeries ℤ := 1 - 504 * V
  let D : PowerSeries ℤ := U + 100 * U ^ 2 + 8000 * U ^ 3 - 147 * V ^ 2 + 7 * W
  have hVU : V - U = 12 * W := by
    ext n
    change (V - U).coeff n = (PowerSeries.C (12 : ℤ) * W).coeff n
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, U, V, W]
    split_ifs
    · simp
    · exact (Int.mul_ediv_cancel' (h12_dvd_sigma n)).symm
  have h1728D : (1728 : PowerSeries ℤ) * D = A ^ 3 - B ^ 2 := by
    have hWU : (12 : PowerSeries ℤ) * W = V - U := hVU.symm
    dsimp only [A, B, D]
    linear_combination 1008 * hWU
  have hA : PowerSeries.map (Int.castRingHom ℂ) A = qExpansion 1 ModularForm.E₄ := by
    ext n
    rw [PowerSeries.coeff_map, EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩ n]
    have hA_coeff : A.coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℤ) := by
      change (1 + PowerSeries.C (240 : ℤ) * U).coeff n = _
      simp only [U, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      split_ifs <;> ring
    rw [hA_coeff]
    split_ifs with hn
    · simp
    · push_cast; norm_num [hb4]
  have hB : PowerSeries.map (Int.castRingHom ℂ) B = qExpansion 1 ModularForm.E₆ := by
    ext n
    rw [PowerSeries.coeff_map, EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨3, rfl⟩ n]
    have hB_coeff : B.coeff n = if n = 0 then 1 else -504 * (σ 5 n : ℤ) := by
      change (1 - PowerSeries.C (504 : ℤ) * V).coeff n = _
      simp only [V, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      split_ifs <;> ring
    rw [hB_coeff]
    split_ifs with hn
    · simp
    · push_cast; norm_num [hb6]
  have hD : PowerSeries.map (Int.castRingHom ℂ) D = qExpansion 1 ModularForm.discriminant := by
    have hΔ_rel : (1728 : ℂ) • qExpansion 1 ModularForm.discriminant =
        qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2 := by
      have hfun : ((1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ)) =
          ((ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
            ModularForm.mcast (by decide) (ModularForm.E₆.pow 2) : ModularForm 𝒮ℒ 12) : ℍ → ℂ) := by
        ext z
        have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
        simp only [Pi.smul_apply, smul_eq_mul, FunLike.coe_sub, ModularForm.coe_mcast,
          ModularForm.coe_pow, Pi.sub_apply, Pi.pow_apply, CuspForm.coe_discriminant]
        linear_combination 1728 * this
      have hq := congrArg (qExpansion 1) hfun
      rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL 1728
            CuspForm.discriminant,
          FunLike.coe_sub,
          ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
          ModularForm.coe_mcast, ModularForm.coe_mcast,
          ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
          ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at hq
      exact hq
    have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ)) h1728D
    simp only [map_mul, map_sub, map_pow, map_ofNat, hA, hB] at hmap
    rw [← hΔ_rel] at hmap
    ext n
    have hn := congrArg (PowerSeries.coeff n) hmap
    change (PowerSeries.C (1728 : ℂ) * PowerSeries.map (Int.castRingHom ℂ) D).coeff n = _ at hn
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul] at hn
    exact mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hn
  have hA5 : PowerSeries.map (Int.castRingHom (ZMod 5)) A = 1 := by
    have h240 : (240 : PowerSeries (ZMod 5)) = 0 := by
      rw [← map_ofNat (PowerSeries.C (R := ZMod 5)) 240]
      rw [show (240 : ZMod 5) = 0 by decide, map_zero]
    rw [show A = 1 + (240 : PowerSeries ℤ) * U from rfl, map_add, map_one, map_mul, map_ofNat,
      h240, zero_mul, add_zero]
  have hD_coeff0 : D.coeff 0 = 0 := by
    simp [D, U, V, W, pow_succ]
  have hD_coeff1 : D.coeff 1 = 1 := by
    simp only [D, U, V, W, pow_succ, pow_zero, one_mul, map_add, map_sub,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      PowerSeries.coeff_mk, ArithmeticFunction.sigma_one]
    simp
  let D5 : PowerSeries (ZMod 5) := PowerSeries.map (Int.castRingHom (ZMod 5)) D
  have hD5_coeff0 : D5.coeff 0 = 0 := by simp [D5, PowerSeries.coeff_map, hD_coeff0]
  have hD5_coeff1 : D5.coeff 1 = 1 := by simp [D5, PowerSeries.coeff_map, hD_coeff1]
  let e := HahnSeries.ofPowerSeries ℤ (ZMod 5)
  have he_alg : ∀ c : ZMod 5, algebraMap (ZMod 5) (LaurentSeries (ZMod 5)) c =
      e (algebraMap (ZMod 5) (PowerSeries (ZMod 5)) c) := by
    intro c
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [map_natCast, map_natCast, map_natCast]
  let ea : PowerSeries (ZMod 5) →ₐ[ZMod 5] LaurentSeries (ZMod 5) :=
    { toRingHom := e
      commutes' := fun c => (he_alg c).symm }
  let t : LaurentSeries (ZMod 5) := e D5
  have ht : Transcendental (ZMod 5) t := by
    rw [transcendental_iff]
    intro p hp
    by_contra hp0
    let d := p.natTrailingDegree
    have hpd : p.coeff d ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp0
    have hD5_pow_lt : ∀ i k : ℕ, k < i → (D5 ^ i).coeff k = 0 := by
      intro i
      induction i with
      | zero => intro k hk; omega
      | succ i ih =>
        intro k hk
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply Finset.sum_eq_zero
        intro a ha
        have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases hb : k - a = 0
        · simp [hb, hD5_coeff0]
        · rw [ih a (by omega), zero_mul]
    have hD5_pow_diag : ∀ i : ℕ, (D5 ^ i).coeff i = 1 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_eq_single i]
        · simp [ih, hD5_coeff1]
        · intro a ha hne
          have ha_le : a ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases hb : i + 1 - a = 0
          · simp [hb, hD5_coeff0]
          · rw [hD5_pow_lt i a (by omega), zero_mul]
        · intro hmem
          exact (hmem (Finset.mem_range.mpr (by omega))).elim
    have haeval_eq : Polynomial.aeval t p = e (Polynomial.aeval D5 p) :=
      Polynomial.aeval_algHom_apply ea D5 p
    have hzero_ps : Polynomial.aeval D5 p = 0 := by
      have h1 : e (Polynomial.aeval D5 p) = e 0 := by rw [← haeval_eq, hp, map_zero]
      exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ)) h1
    have hcoeff_d : (Polynomial.aeval D5 p).coeff d = p.coeff d := by
      rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_eq_single d]
      · rw [PowerSeries.coeff_smul, hD5_pow_diag d, smul_eq_mul, mul_one]
      · intro i _ hne
        rw [PowerSeries.coeff_smul, smul_eq_mul]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt]
        · simp [hD5_pow_lt i d hgt]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree p)))).elim
    rw [hzero_ps, map_zero] at hcoeff_d
    exact hpd hcoeff_d.symm
  refine ⟨A, D, hA, hD, hA5, ht, ?_⟩
  have hD_dvd : ∃ D1 : PowerSeries ℤ, D = PowerSeries.X * D1 ∧ IsUnit D1 := by
    obtain ⟨D1, hD1⟩ := PowerSeries.X_dvd_iff.mpr
      (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hD_coeff0)
    refine ⟨D1, hD1, ?_⟩
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : D.coeff 1 = D1.coeff 0 := by
      rw [hD1, PowerSeries.coeff_succ_X_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← h1, hD_coeff1]
    exact isUnit_one
  obtain ⟨D1, hD1, hD1_unit⟩ := hD_dvd
  have hmem_ind : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ (4 * (m : ℤ))) (F : PowerSeries ℤ),
      PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f →
      PowerSeries.map (Int.castRingHom (ZMod 5)) F ∈ Algebra.adjoin (ZMod 5) {D5} := by
    intro m
    induction m using Nat.strong_induction_on with | h m ih =>
    intro f F hF
    let c : ℤ := F.coeff 0
    let Em : ModularForm 𝒮ℒ (4 * (m : ℤ)) := ModularForm.mcast (by ring) (ModularForm.E₄.pow m)
    let g : ModularForm 𝒮ℒ (4 * (m : ℤ)) := f - (c : ℂ) • Em
    let G : PowerSeries ℤ := F - PowerSeries.C c * A ^ m
    have hG_map : PowerSeries.map (Int.castRingHom ℂ) G = qExpansion 1 g := by
      simp only [G, g, map_sub, map_mul, map_pow, eq_intCast, hF, hA]
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
          FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
          ModularForm.coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
      congr 1
      rw [map_intCast]
      ext n
      rw [show ((c : PowerSeries ℂ) * qExpansion 1 ModularForm.E₄ ^ m) =
          PowerSeries.C (c : ℂ) * qExpansion 1 ModularForm.E₄ ^ m by rw [map_intCast]]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]
    have hG_coeff0 : G.coeff 0 = 0 := by
      have hA0 : PowerSeries.constantCoeff A = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [A, U]
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [G, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, hA0, one_pow, mul_one]
      simp [c, ← PowerSeries.coeff_zero_eq_constantCoeff]
    have hcusp : (qExpansion 1 g).coeff 0 = 0 := by
      rw [← hG_map, PowerSeries.coeff_map, hG_coeff0, map_zero]
    obtain ⟨G1, hG1⟩ := PowerSeries.X_dvd_iff.mpr
      (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hG_coeff0)
    let H : PowerSeries ℤ := G1 * ↑(hD1_unit.unit⁻¹)
    have hDH : D * H = G := by
      dsimp only [H]
      rw [hD1, hG1]
      calc PowerSeries.X * D1 * (G1 * ↑hD1_unit.unit⁻¹)
          = PowerSeries.X * G1 * (↑hD1_unit.unit * ↑hD1_unit.unit⁻¹) := by
            simp only [IsUnit.unit_spec]; ring
        _ = PowerSeries.X * G1 := by rw [Units.mul_inv, mul_one]
    have hfact := ModularForm.qExpansion_eq_qExpansion_discriminant_mul g hcusp
    let h := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hcusp)
    have hH_map : PowerSeries.map (Int.castRingHom ℂ) H = qExpansion 1 h := by
      have hmul : qExpansion 1 ModularForm.discriminant * PowerSeries.map (Int.castRingHom ℂ) H =
          qExpansion 1 ModularForm.discriminant * qExpansion 1 h := by
        rw [← hD, ← map_mul, hDH, hG_map, hfact, hD]
      have hΔ_ne : qExpansion 1 ModularForm.discriminant ≠ 0 := by
        intro h0
        have := congrArg (PowerSeries.coeff 1) h0
        simp [ModularForm.discriminant_qExpansion_coeff_one] at this
      exact mul_left_cancel₀ hΔ_ne hmul
    have hF_eq : F = PowerSeries.C c * A ^ m + D * H := by
      dsimp only [G] at hDH; linear_combination -hDH
    have hF5_eq : PowerSeries.map (Int.castRingHom (ZMod 5)) F =
        algebraMap (ZMod 5) (PowerSeries (ZMod 5)) (c : ZMod 5) +
          D5 * PowerSeries.map (Int.castRingHom (ZMod 5)) H := by
      rw [hF_eq, map_add, map_mul, map_pow, PowerSeries.map_C, eq_intCast, hA5, one_pow, mul_one,
          map_mul]
      rfl
    rw [hF5_eq]
    apply add_mem (algebraMap_mem _ _)
    apply mul_mem (Algebra.subset_adjoin (Set.mem_singleton D5))
    by_cases hm : m < 3
    · have hh0 : (h : ℍ → ℂ) = 0 :=
        ModularFormClass.levelOne_neg_weight_eq_zero (by omega) h
      have hH0 : H = 0 := by
        apply PowerSeries.map_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))
        rw [hH_map, map_zero]
        ext n
        have hz : ∀ τ : ℍ, HasSum (fun k : ℕ => (0 : ℂ) • Function.Periodic.qParam (1 : ℝ) τ ^ k) (h τ) := by
          intro τ
          have : h τ = 0 := congrFun hh0 τ
          rw [this]
          simp only [zero_smul]
          exact hasSum_zero
        exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hz n).symm
      simp [hH0]
    · have hwt : (4 * (m : ℤ) - 12) = 4 * ((m - 3 : ℕ) : ℤ) := by omega
      let h' : ModularForm 𝒮ℒ (4 * ((m - 3 : ℕ) : ℤ)) := ModularForm.mcast hwt h
      have hH'_map : PowerSeries.map (Int.castRingHom ℂ) H = qExpansion 1 h' := by
        have hcoe : (h' : ℍ → ℂ) = (h : ℍ → ℂ) := ModularForm.coe_mcast hwt h
        rw [hcoe]
        exact hH_map
      exact ih (m - 3) (by omega) h' H hH'_map
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    change g ∈ Subring.closure (OMA.S_mo_127777.reductions 5 1) at hg
    have hle : OMA.S_mo_127777.MSharp 5 1 ≤
        (Algebra.adjoin (ZMod 5) ({D5} : Set (PowerSeries (ZMod 5)))).toSubring := by
      apply Subring.closure_le.mpr
      rintro _ ⟨k, hk, f, F, hF, rfl⟩
      let f' : ModularForm 𝒮ℒ k :=
        { toFun := f
          slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (hG0 ▸ hγ)
          holo' := f.holo'
          bdd_at_cusps' := fun hc => f.bdd_at_cusps' (hG0 ▸ hc) }
      have hF' : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f' := hF
      rcases lt_or_ge k 0 with hk_neg | hk_nn
      · have hf0 : (f' : ℍ → ℂ) = 0 :=
          ModularFormClass.levelOne_neg_weight_eq_zero hk_neg f'
        have hF0 : F = 0 := by
          apply PowerSeries.map_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))
          rw [hF', map_zero]
          ext n
          have hz : ∀ τ : ℍ, HasSum (fun k : ℕ => (0 : ℂ) • Function.Periodic.qParam (1 : ℝ) τ ^ k) (f' τ) := by
            intro τ
            have : f' τ = 0 := congrFun hf0 τ
            rw [this]
            simp only [zero_smul]
            exact hasSum_zero
          exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hz n).symm
        simp [hF0]
      · obtain ⟨q, rfl⟩ := hk
        have hq_nn : 0 ≤ q := by omega
        lift q to ℕ using hq_nn
        have hwt : ((5 : ℤ) - 1) * (q : ℤ) = 4 * (q : ℤ) := by ring
        let f'' : ModularForm 𝒮ℒ (4 * (q : ℤ)) := ModularForm.mcast hwt f'
        have hF'' : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f'' := by
          have hcoe : (f'' : ℍ → ℂ) = (f' : ℍ → ℂ) := ModularForm.coe_mcast hwt f'
          rw [hcoe]
          exact hF'
        exact hmem_ind q f'' F hF''
    have hg_mem : g ∈ Algebra.adjoin (ZMod 5) ({D5} : Set (PowerSeries (ZMod 5))) := hle hg
    change ea g ∈ Algebra.adjoin (ZMod 5) {ea D5}
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg_mem ⊢
    obtain ⟨p, hp⟩ := hg_mem
    refine ⟨p, ?_⟩
    change Polynomial.aeval (ea D5) p = ea g
    rw [Polynomial.aeval_algHom_apply ea D5 p]
    exact congrArg ea hp
  · intro x hx
    change x ∈ (Algebra.adjoin (ZMod 5) {t}).toSubring at hx
    rw [Algebra.adjoin_eq_ring_closure] at hx
    have hsub : Subring.closure (Set.range (algebraMap (ZMod 5) (LaurentSeries (ZMod 5))) ∪ {t}) ≤
        (OMA.S_mo_127777.MSharp 5 1).map e := by
      apply Subring.closure_le.mpr
      rintro y (⟨a, rfl⟩ | hy)
      · obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
        refine ⟨PowerSeries.C (n : ZMod 5), Subring.subset_closure ?_, ?_⟩
        · refine ⟨0, dvd_zero _, ModularForm.const (n : ℂ), PowerSeries.C (n : ℤ), ?_, ?_⟩
          · ext m
            rw [PowerSeries.coeff_map, PowerSeries.coeff_C]
            have hq : ∀ τ : ℍ, HasSum (fun k : ℕ => (if k = 0 then (n : ℂ) else 0) •
                Function.Periodic.qParam (1 : ℝ) τ ^ k)
                ((ModularForm.const (Γ := 𝒮ℒ) (n : ℂ)) τ) := fun τ => by
              have h0 : (fun k : ℕ => (if k = 0 then (n : ℂ) else 0) •
                  Function.Periodic.qParam (1 : ℝ) τ ^ k) =
                  fun k : ℕ => if k = 0 then (n : ℂ) else 0 := by
                ext k; split_ifs with hk <;> simp [hk]
              rw [h0]
              exact hasSum_ite_eq (0 : ℕ) (n : ℂ)
            have hc := (ModularFormClass.qExpansion_coeff_unique
              (f := ModularForm.const (Γ := 𝒮ℒ) (n : ℂ))
              one_pos one_mem_strictPeriods_SL hq m).symm
            change (Int.castRingHom ℂ) (if m = 0 then (n : ℤ) else 0) =
              (qExpansion 1 (ModularForm.const (Γ := 𝒮ℒ) (n : ℂ))).coeff m
            rw [hc]
            split_ifs <;> simp
          · simp
        · rw [he_alg, map_natCast, PowerSeries.algebraMap_eq]
          simp
      · rw [Set.mem_singleton_iff.mp hy]
        refine ⟨D5, Subring.subset_closure ?_, rfl⟩
        refine ⟨12, by decide, ?_, D, ?_, rfl⟩
        · let Δm : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
          exact
            { toFun := Δm
              slash_action_eq' := fun γ hγ => Δm.slash_action_eq' γ (hG0.symm ▸ hγ)
              holo' := Δm.holo'
              bdd_at_cusps' := fun hc => Δm.bdd_at_cusps' (hG0.symm ▸ hc) }
        · exact hD
    exact hsub hx
