import OMAReductions.R_wp_szpiro_s_conjecture_R2
import Mathlib

/-!
# Direct Bridge Proof `wp-szpiro-s-conjecture.R2.H2`

-/

namespace OAI.SzpiroBridge

open OMA.S_wp_szpiro_s_conjecture (N)

private def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
open scoped Classical

lemma c4_cube_sub_c6_sq (W : WeierstrassCurve ℤ) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma pow_dvd_int_of_natAbs {p k : ℕ} {x : ℤ} (h : p ^ k ∣ x.natAbs) :
    (p : ℤ) ^ k ∣ x := by
  rw [← Nat.cast_pow, Int.natCast_dvd]
  exact h

lemma isIntegral_short_change (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    {a4_int a6_int : ℤ_[p]}
    (ha4 : (algebraMap ℤ_[p] ℚ_[p]) a4_int = -((W.c₄ : ℚ_[p]) / (48 * (p : ℚ_[p]) ^ 4)))
    (ha6 : (algebraMap ℤ_[p] ℚ_[p]) a6_int = -((W.c₆ : ℚ_[p]) / (864 * (p : ℚ_[p]) ^ 6))) :
    let W' := W.map (algebraMap ℤ ℚ_[p])
    let C : WeierstrassCurve.VariableChange ℚ_[p] :=
      { u := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        r := -W'.b₂ / 12
        s := -W'.a₁ / 2
        t := -(W'.a₃ + (-W'.b₂ / 12) * W'.a₁) / 2 }
    (C • W').IsIntegral ℤ_[p] := by
  intro W' C
  refine ⟨⟨0, 0, 0, a4_int, a6_int⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, map_zero]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₂, WeierstrassCurve.b₂, map_zero]
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₃, map_zero]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₄, Units.val_inv_eq_inv_val, Units.val_mk0, ha4]
    have h48 : (48 : ℚ_[p]) ≠ 0 := by norm_num
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hc4 : (W.c₄ : ℚ_[p]) = W'.c₄ := (W.map_c₄ (algebraMap ℤ ℚ_[p])).symm
    rw [hc4]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, ha6]
    have h864 : (864 : ℚ_[p]) ≠ 0 := by norm_num
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hc6 : (W.c₆ : ℚ_[p]) = W'.c₆ := (W.map_c₆ (algebraMap ℤ ℚ_[p])).symm
    rw [hc6]
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    field_simp
    ring

lemma not_isUnit_p_padicInt (p : ℕ) [hp : Fact p.Prime] : ¬ IsUnit (p : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hlt : ‖(p : ℤ_[p])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).mpr (dvd_refl _)
  exact hlt.ne

lemma padic_val_p_lt_one (p : ℕ) [hp : Fact p.Prime] :
    (IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p])) (p : ℚ_[p]) < 1 := by
  have hp_mem : (p : ℤ_[p]) ∈ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal := by
    rw [IsDiscreteValuationRing.maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_isUnit_p_padicInt p
  have hlt := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
    (K := ℚ_[p]) (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (p : ℤ_[p])).mpr hp_mem
  have hmap : (algebraMap ℤ_[p] ℚ_[p]) (p : ℤ_[p]) = (p : ℚ_[p]) := map_natCast _ p
  rwa [← hmap]

lemma exists_padicInt_of_dvd {p : ℕ} [hp : Fact p.Prime] {x : ℤ} {c k : ℕ}
    (hc : ¬ p ∣ c) (hk : (p : ℤ) ^ k ∣ x) :
    ∃ z : ℤ_[p], (algebraMap ℤ_[p] ℚ_[p]) z = -((x : ℚ_[p]) / ((c : ℚ_[p]) * (p : ℚ_[p]) ^ k)) := by
  obtain ⟨q, rfl⟩ := hk
  have hc0 : (c : ℚ_[p]) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr ?_
    intro h0; subst h0; exact hc (dvd_zero p)
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hc_unit : IsUnit (c : ℤ_[p]) := by
    by_contra hnu
    have hlt : ‖(c : ℤ_[p])‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) (mt PadicInt.isUnit_iff.mpr hnu)
    have hdvd : (p : ℤ_[p]) ∣ (c : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
    have hcop : IsCoprime (p : ℤ) (c : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hp.out.coprime_iff_not_dvd.mpr hc)
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) := by
      have hab' : (a : ℤ_[p]) * (p : ℤ_[p]) + (b : ℤ_[p]) * (c : ℤ_[p]) = 1 := by
        exact_mod_cast hab
      rw [← hab']
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)
    exact not_isUnit_p_padicInt p (isUnit_of_dvd_one h1)
  obtain ⟨u, hu⟩ := hc_unit
  refine ⟨-(q : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ), ?_⟩
  have hu_map : (algebraMap ℤ_[p] ℚ_[p]) (u : ℤ_[p]) = (c : ℚ_[p]) := by
    rw [hu]; simp
  have hu_inv : (algebraMap ℤ_[p] ℚ_[p]) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (c : ℚ_[p])⁻¹ := by
    apply mul_left_cancel₀ hc0
    rw [← hu_map, ← map_mul, Units.mul_inv, map_one, hu_map, mul_inv_cancel₀ hc0]
  rw [map_mul, map_neg, map_intCast, hu_inv]
  push_cast
  field_simp

lemma not_minimal_of_short_dvd (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (hmin : (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    {a4_int a6_int : ℤ_[p]}
    (ha4 : (algebraMap ℤ_[p] ℚ_[p]) a4_int = -((W.c₄ : ℚ_[p]) / (48 * (p : ℚ_[p]) ^ 4)))
    (ha6 : (algebraMap ℤ_[p] ℚ_[p]) a6_int = -((W.c₆ : ℚ_[p]) / (864 * (p : ℚ_[p]) ^ 6))) :
    False := by
  set W' := W.map (algebraMap ℤ ℚ_[p])
  set C : WeierstrassCurve.VariableChange ℚ_[p] :=
    { u := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      r := -W'.b₂ / 12
      s := -W'.a₁ / 2
      t := -(W'.a₃ + (-W'.b₂ / 12) * W'.a₁) / 2 }
  have hintC : (C • W').IsIntegral ℤ_[p] := isIntegral_short_change W p ha4 ha6
  have hintW' : W'.IsIntegral ℤ_[p] := ⟨W.map (algebraMap ℤ ℤ_[p]), by
    ext <;> simp [W', WeierstrassCurve.baseChange]⟩
  have hmax := hmin.val_Δ_maximal
  set v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hΔ' : W'.Δ ≠ 0 := by
    rw [show W'.Δ = (W.Δ : ℚ_[p]) from W.map_Δ (algebraMap ℤ ℚ_[p])]
    exact Int.cast_ne_zero.mpr hΔ
  have hvp_lt : v (p : ℚ_[p]) < 1 := padic_val_p_lt_one p
  have hvp_pos : 0 < v (p : ℚ_[p]) := by
    rw [zero_lt_iff, map_ne_zero]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hlt : WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W') <
      WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W') := by
    rw [Subtype.mk_lt_mk]
    simp only [WeierstrassCurve.valuation_Δ_aux, one_smul, hintW', hintC, ↓reduceDIte,
      WeierstrassCurve.variableChange_Δ, map_mul, map_pow, map_inv₀,
      Units.val_inv_eq_inv_val, Units.val_mk0, C]
    have hvΔ : 0 < v W'.Δ := zero_lt_iff.mpr ((map_ne_zero v).mpr hΔ')
    have h1 : (1 : WithZero (Multiplicative ℤ)) < (v (p : ℚ_[p]))⁻¹ :=
      one_lt_inv_iff₀.mpr ⟨hvp_pos, hvp_lt⟩
    have hpow : (1 : WithZero (Multiplicative ℤ)) < (v (p : ℚ_[p]))⁻¹ ^ 12 :=
      one_lt_pow₀ h1 (by decide)
    simpa only [one_mul, inv_pow] using mul_lt_mul_of_pos_right hpow hvΔ
  exact hlt.not_ge (hmax.2 hintC hlt.le)

lemma minimal_not_dvd_ge5 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (hmin : (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ ((p : ℤ) ^ 4 ∣ W.c₄ ∧ (p : ℤ) ^ 6 ∣ W.c₆) := by
  rintro ⟨h4, h6⟩
  have h48 : ¬ p ∣ 48 := by
    intro h
    have h' : p ∣ 2 ^ 4 * 3 := h
    rcases hp.out.dvd_mul.mp h' with h2 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h2))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h3)
  have h864 : ¬ p ∣ 864 := by
    intro h
    have h' : p ∣ 2 ^ 5 * 3 ^ 3 := h
    rcases hp.out.dvd_mul.mp h' with h2 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h2))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (hp.out.dvd_of_dvd_pow h3))
  obtain ⟨a4, ha4⟩ := exists_padicInt_of_dvd (c := 48) (k := 4) h48 h4
  obtain ⟨a6, ha6⟩ := exists_padicInt_of_dvd (c := 864) (k := 6) h864 h6
  exact not_minimal_of_short_dvd W hΔ p hmin (a4_int := a4) (a6_int := a6)
    (by simpa using ha4) (by simpa using ha6)

lemma minimal_not_dvd_3 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : (W.map (algebraMap ℤ ℚ_[3])).IsMinimal ℤ_[3]) :
    ¬ ((3 : ℤ) ^ 5 ∣ W.c₄ ∧ (3 : ℤ) ^ 9 ∣ W.c₆) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rintro ⟨h4, h6⟩
  obtain ⟨a4, ha4⟩ := exists_padicInt_of_dvd (p := 3) (c := 16) (k := 5) (by decide) h4
  obtain ⟨a6, ha6⟩ := exists_padicInt_of_dvd (p := 3) (c := 32) (k := 9) (by decide) h6
  refine not_minimal_of_short_dvd W hΔ 3 hmin (a4_int := a4) (a6_int := a6) ?_ ?_
  · rw [ha4]; congr 1; congr 1; norm_num
  · rw [ha6]; congr 1; congr 1; norm_num

lemma minimal_not_dvd_2 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : (W.map (algebraMap ℤ ℚ_[2])).IsMinimal ℤ_[2]) :
    ¬ ((2 : ℤ) ^ 8 ∣ W.c₄ ∧ (2 : ℤ) ^ 11 ∣ W.c₆) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨h4, h6⟩
  obtain ⟨a4, ha4⟩ := exists_padicInt_of_dvd (p := 2) (c := 3) (k := 8) (by decide) h4
  obtain ⟨a6, ha6⟩ := exists_padicInt_of_dvd (p := 2) (c := 27) (k := 11) (by decide) h6
  refine not_minimal_of_short_dvd W hΔ 2 hmin (a4_int := a4) (a6_int := a6) ?_ ?_
  · rw [ha4]; congr 1; congr 1; norm_num
  · rw [ha6]; congr 1; congr 1; norm_num

lemma not_mult_of_dvd_c4 (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (h : (p : ℤ) ∣ W.c₄) :
    ¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] := by
  intro hmult
  have hv1 := hmult.multiplicativeReduction
  rw [W.map_c₄ (algebraMap ℤ ℚ_[p])] at hv1
  obtain ⟨q, hq⟩ := h
  set v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hval_q : v (q : ℚ_[p]) ≤ 1 := by
    have hmap : (algebraMap ℤ_[p] ℚ_[p]) (q : ℤ_[p]) = (q : ℚ_[p]) := map_intCast _ q
    rw [← hmap]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (q : ℤ_[p])
  have hlt : v (W.c₄ : ℚ_[p]) < 1 := by
    rw [hq, Int.cast_mul, Int.cast_natCast, map_mul]
    calc v (p : ℚ_[p]) * v (q : ℚ_[p])
        ≤ v (p : ℚ_[p]) * 1 := mul_le_mul_of_nonneg_left hval_q zero_le
      _ = v (p : ℚ_[p]) := mul_one _
      _ < 1 := padic_val_p_lt_one p
  exact hlt.ne hv1

lemma N_pos (W : WeierstrassCurve ℤ) : 0 < N W := by
  unfold N
  refine Finset.prod_pos fun p _ => ?_
  split_ifs with h1 h2
  · exact h1.pos
  · exact pow_pos h1.pos 2
  · exact one_pos

lemma dvd_N_of_dvd_Δ (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ W.Δ.natAbs) : p ∣ N W := by
  have hmem : p ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold N
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  rw [dif_pos hp]
  split_ifs
  · exact dvd_refl p
  · exact dvd_pow_self p (by decide)

lemma sq_dvd_N_of_dvd_Δ_c4 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdvdΔ : p ∣ W.Δ.natAbs) (hdvdc4 : (p : ℤ) ∣ W.c₄) : p ^ 2 ∣ N W := by
  have hmem : p ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvdΔ, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold N
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  rw [dif_pos hp]
  have : Fact p.Prime := ⟨hp⟩
  rw [if_neg (not_mult_of_dvd_c4 W p hdvdc4)]

lemma factor_le_of_not_dvd {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : ¬ p ^ k ∣ n) :
    n.factorization p < k := by
  by_contra hge
  push Not at hge
  exact h ((hp.pow_dvd_iff_le_factorization hn).mpr hge)

lemma szpiro_c4_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hc4 : W.c₄ = 0) :
    W.Δ.natAbs ∣ 2 ^ 14 * 3 ^ 13 * N W ^ 6 := by
  have heq : 1728 * W.Δ.natAbs = W.c₆.natAbs ^ 2 := by
    have h := c4_cube_sub_c6_sq W
    rw [hc4, zero_pow (by decide), zero_sub] at h
    have h1 : (1728 * W.Δ).natAbs = (-W.c₆ ^ 2).natAbs := congrArg Int.natAbs h.symm
    simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using h1
  have hc6 : W.c₆ ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero, zero_pow (by decide)] at heq
    exact hΔ (Int.natAbs_eq_zero.mp (by omega))
  have hΔ0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hc60 : W.c₆.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc6
  have hN0 : N W ≠ 0 := (N_pos W).ne'
  rw [← Nat.factorization_le_iff_dvd hΔ0 (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hfac := congrArg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul (by decide) hΔ0, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at hfac
    by_cases hp2 : p = 2
    · subst hp2
      have hnot : ¬ (2 ^ 11 ∣ W.c₆.natAbs) := fun hd =>
        minimal_not_dvd_2 W hΔ (hmin 2) ⟨by simp [hc4], pow_dvd_int_of_natAbs hd⟩
      have hv6 : W.c₆.natAbs.factorization 2 ≤ 10 :=
        Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc60 Nat.prime_two hnot)
      have h1728 : (1728 : ℕ).factorization 2 = 6 := by
        rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have hrhs : 14 ≤ (2 ^ 14 * 3 ^ 13 * N W ^ 6).factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two]
        simp; omega
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hnot : ¬ (3 ^ 9 ∣ W.c₆.natAbs) := fun hd =>
          minimal_not_dvd_3 W hΔ (hmin 3) ⟨by simp [hc4], pow_dvd_int_of_natAbs hd⟩
        have hv6 : W.c₆.natAbs.factorization 3 ≤ 8 :=
          Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc60 Nat.prime_three hnot)
        have h1728 : (1728 : ℕ).factorization 3 = 3 := by
          rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
          simp
        have hrhs : 13 ≤ (2 ^ 14 * 3 ^ 13 * N W ^ 6).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by positivity),
            Nat.factorization_mul (by positivity) (by positivity),
            Finsupp.add_apply, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three]
          simp; omega
        omega
      · by_cases hdvd : p ∣ W.Δ.natAbs
        · have hnot : ¬ (p ^ 6 ∣ W.c₆.natAbs) := fun hd =>
            minimal_not_dvd_ge5 W hΔ p (hmin p) hp2 hp3 ⟨by simp [hc4], pow_dvd_int_of_natAbs hd⟩
          have hv6 : W.c₆.natAbs.factorization p ≤ 5 :=
            Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc60 hp hnot)
          have hN2 : 2 ≤ (N W).factorization p :=
            (hp.pow_dvd_iff_le_factorization hN0).mp
              (sq_dvd_N_of_dvd_Δ_c4 W hΔ hp hdvd (by simp [hc4]))
          have hrhs : 12 ≤ (2 ^ 14 * 3 ^ 13 * N W ^ 6).factorization p := by
            rw [Nat.factorization_mul (by positivity) (by positivity),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            omega
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
          exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma szpiro_c6_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hc6 : W.c₆ = 0) :
    W.Δ.natAbs ∣ 2 ^ 15 * 3 ^ 9 * N W ^ 6 := by
  have heq : 1728 * W.Δ.natAbs = W.c₄.natAbs ^ 3 := by
    have h := c4_cube_sub_c6_sq W
    rw [hc6, zero_pow (by decide), sub_zero] at h
    have h1 : (1728 * W.Δ).natAbs = (W.c₄ ^ 3).natAbs := congrArg Int.natAbs h.symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hc4 : W.c₄ ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero, zero_pow (by decide)] at heq
    exact hΔ (Int.natAbs_eq_zero.mp (by omega))
  have hΔ0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hc40 : W.c₄.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc4
  have hN0 : N W ≠ 0 := (N_pos W).ne'
  rw [← Nat.factorization_le_iff_dvd hΔ0 (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hfac := congrArg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul (by decide) hΔ0, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at hfac
    by_cases hp2 : p = 2
    · subst hp2
      have hnot : ¬ (2 ^ 8 ∣ W.c₄.natAbs) := fun hd =>
        minimal_not_dvd_2 W hΔ (hmin 2) ⟨pow_dvd_int_of_natAbs hd, by simp [hc6]⟩
      have hv4 : W.c₄.natAbs.factorization 2 ≤ 7 :=
        Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc40 Nat.prime_two hnot)
      have h1728 : (1728 : ℕ).factorization 2 = 6 := by
        rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have hrhs : 15 ≤ (2 ^ 15 * 3 ^ 9 * N W ^ 6).factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two]
        simp; omega
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hnot : ¬ (3 ^ 5 ∣ W.c₄.natAbs) := fun hd =>
          minimal_not_dvd_3 W hΔ (hmin 3) ⟨pow_dvd_int_of_natAbs hd, by simp [hc6]⟩
        have hv4 : W.c₄.natAbs.factorization 3 ≤ 4 :=
          Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc40 Nat.prime_three hnot)
        have h1728 : (1728 : ℕ).factorization 3 = 3 := by
          rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
          simp
        have hrhs : 9 ≤ (2 ^ 15 * 3 ^ 9 * N W ^ 6).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by positivity),
            Nat.factorization_mul (by positivity) (by positivity),
            Finsupp.add_apply, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three]
          simp; omega
        omega
      · by_cases hdvd : p ∣ W.Δ.natAbs
        · have hnot : ¬ (p ^ 4 ∣ W.c₄.natAbs) := fun hd =>
            minimal_not_dvd_ge5 W hΔ p (hmin p) hp2 hp3 ⟨pow_dvd_int_of_natAbs hd, by simp [hc6]⟩
          have hv4 : W.c₄.natAbs.factorization p ≤ 3 :=
            Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc40 hp hnot)
          have hdvdc4 : p ∣ W.c₄.natAbs := by
            have : p ∣ W.c₄.natAbs ^ 3 := heq ▸ dvd_mul_of_dvd_right hdvd 1728
            exact hp.dvd_of_dvd_pow this
          have hdvdc4Z : (p : ℤ) ∣ W.c₄ := Int.natCast_dvd.mpr hdvdc4
          have hN2 : 2 ≤ (N W).factorization p :=
            (hp.pow_dvd_iff_le_factorization hN0).mp
              (sq_dvd_N_of_dvd_Δ_c4 W hΔ hp hdvd hdvdc4Z)
          have hrhs : 12 ≤ (2 ^ 15 * 3 ^ 9 * N W ^ 6).factorization p := by
            rw [Nat.factorization_mul (by positivity) (by positivity),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            omega
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
          exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma radical_factorization_le_one (n p : ℕ) :
    (radical n).factorization p ≤ 1 := by
  unfold radical
  change (∏ q ∈ n.primeFactors, q).factorization p ≤ 1
  by_cases hp : p.Prime
  · by_cases hmem : p ∈ n.primeFactors
    · rw [Nat.factorization_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero,
        Finsupp.finsetSum_apply]
      have : ∑ q ∈ n.primeFactors, q.factorization p = 1 := by
        rw [Finset.sum_eq_single p]
        · exact hp.factorization_self
        · intro q hq hne
          rw [Nat.Prime.factorization (Nat.prime_of_mem_primeFactors hq),
            Finsupp.single_eq_of_ne hne.symm]
        · intro h; exact absurd hmem h
      omega
    · have hnot : ¬ p ∣ ∏ q ∈ n.primeFactors, q := by
        intro hd
        obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
        have hqp := Nat.prime_of_mem_primeFactors hq
        exact hmem ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq ▸ hq)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma key_dvd_of_nonzero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    let A := W.c₄.natAbs ^ 3
    let B := W.c₆.natAbs ^ 2
    let D := 1728 * W.Δ.natAbs
    let g := Nat.gcd A B
    let a := A / g
    let b := B / g
    let c := D / g
    g * (radical (a * b * c)) ^ 6 ∣
      2 ^ 24 * 3 ^ 24 * (N W) ^ 6 * a ^ 2 * b ^ 3 := by
  intro A B D g a b c
  have hA0 : A ≠ 0 := pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hc4)
  have hB0 : B ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc6)
  have hD0 : D ≠ 0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hΔ)
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hA0
  have hgA : g ∣ A := Nat.gcd_dvd_left A B
  have hgB : g ∣ B := Nat.gcd_dvd_right A B
  have hgD : g ∣ D := by
    have hZ : (g : ℤ) ∣ 1728 * W.Δ := by
      rw [← c4_cube_sub_c6_sq W]
      refine dvd_sub ?_ ?_
      · rw [Int.natCast_dvd]; simpa [A, Int.natAbs_pow] using hgA
      · rw [Int.natCast_dvd]; simpa [B, Int.natAbs_pow] using hgB
    simpa [D, Int.natAbs_mul] using Int.natCast_dvd.mp hZ
  have ha0 : a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hgA) (Nat.pos_of_ne_zero hg0)).ne'
  have hb0 : b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hgB) (Nat.pos_of_ne_zero hg0)).ne'
  have hc0 : c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hgD) (Nat.pos_of_ne_zero hg0)).ne'
  have hrad0 : radical (a * b * c) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hN0 : N W ≠ 0 := (N_pos W).ne'
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    set α := W.c₄.natAbs.factorization p
    set β := W.c₆.natAbs.factorization p
    set r := (radical (a * b * c)).factorization p
    have hr1 : r ≤ 1 := radical_factorization_le_one (a * b * c) p
    have hA_fac : A.factorization p = 3 * α := by
      simp [A, α, Nat.factorization_pow]
    have hB_fac : B.factorization p = 2 * β := by
      simp [B, β, Nat.factorization_pow]
    have hg_fac : g.factorization p = min (3 * α) (2 * β) := by
      rw [show g = Nat.gcd A B from rfl, Nat.factorization_gcd hA0 hB0,
        Finsupp.inf_apply, hA_fac, hB_fac]
    have ha_fac : a.factorization p = 3 * α - min (3 * α) (2 * β) := by
      have := Nat.factorization_div hgA
      rw [show a = A / g from rfl, this, Finsupp.tsub_apply, hA_fac, hg_fac]
    have hb_fac : b.factorization p = 2 * β - min (3 * α) (2 * β) := by
      have := Nat.factorization_div hgB
      rw [show b = B / g from rfl, this, Finsupp.tsub_apply, hB_fac, hg_fac]
    have hlhs : (g * (radical (a * b * c)) ^ 6).factorization p =
        min (3 * α) (2 * β) + 6 * r := by
      rw [Nat.factorization_mul hg0 (pow_ne_zero 6 hrad0), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hg_fac]
    have hrhs_base :
        (2 ^ 24 * 3 ^ 24 * (N W) ^ 6 * a ^ 2 * b ^ 3).factorization p =
        (2 ^ 24 : ℕ).factorization p + (3 ^ 24 : ℕ).factorization p +
        6 * (N W).factorization p + 2 * a.factorization p + 3 * b.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [hlhs, hrhs_base, ha_fac, hb_fac]
    by_cases hp2 : p = 2
    · subst hp2
      have hnot : ¬ (8 ≤ α ∧ 11 ≤ β) := by
        rintro ⟨h8, h11⟩
        exact minimal_not_dvd_2 W hΔ (hmin 2)
          ⟨pow_dvd_int_of_natAbs ((Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr h8),
           pow_dvd_int_of_natAbs ((Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mpr h11)⟩
      have h2_24 : (2 ^ 24 : ℕ).factorization 2 = 24 := by
        rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
      rw [h2_24]
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hnot : ¬ (5 ≤ α ∧ 9 ≤ β) := by
          rintro ⟨h5, h9⟩
          exact minimal_not_dvd_3 W hΔ (hmin 3)
            ⟨pow_dvd_int_of_natAbs ((Nat.prime_three.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr h5),
             pow_dvd_int_of_natAbs ((Nat.prime_three.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mpr h9)⟩
        have h3_24 : (3 ^ 24 : ℕ).factorization 3 = 24 := by
          rw [Nat.Prime.factorization_pow Nat.prime_three]; simp
        rw [h3_24]
        omega
      · by_cases hdvdΔ : p ∣ W.Δ.natAbs
        · by_cases hα : α = 0
          · have hN1 : 1 ≤ (N W).factorization p := by
              simpa using (hp.pow_dvd_iff_le_factorization hN0).mp
                (show p ^ 1 ∣ N W by simpa using dvd_N_of_dvd_Δ W hΔ hp hdvdΔ)
            omega
          · have hdvdc4 : (p : ℤ) ∣ W.c₄ :=
              Int.natCast_dvd.mpr ((hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr (by omega))
            have hN2 : 2 ≤ (N W).factorization p :=
              (hp.pow_dvd_iff_le_factorization hN0).mp
                (sq_dvd_N_of_dvd_Δ_c4 W hΔ hp hdvdΔ hdvdc4)
            have hnot : ¬ (4 ≤ α ∧ 6 ≤ β) := by
              rintro ⟨h4', h6'⟩
              exact minimal_not_dvd_ge5 W hΔ p (hmin p) hp2 hp3
                ⟨pow_dvd_int_of_natAbs ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr h4'),
                 pow_dvd_int_of_natAbs ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mpr h6')⟩
            omega
        · have hpD : ¬ p ∣ D := by
            intro h
            rcases hp.dvd_mul.mp h with h1728 | hΔ'
            · have h' : p ∣ 2 ^ 6 * 3 ^ 3 := h1728
              rcases hp.dvd_mul.mp h' with h2 | h3
              · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
              · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
            · exact hdvdΔ hΔ'
          have hgp0 : g.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun h => hpD (dvd_trans h hgD))
          have hmin0 : min (3 * α) (2 * β) = 0 := hg_fac ▸ hgp0
          by_cases hr0 : r = 0
          · omega
          · have hprad : p ∣ radical (a * b * c) :=
              (hp.dvd_iff_one_le_factorization hrad0).mpr (by omega)
            have hpabc : p ∣ a * b * c := by
              unfold radical at hprad
              obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hprad
              have hqp := Nat.prime_of_mem_primeFactors hq
              have heq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
              subst heq
              exact Nat.dvd_of_mem_primeFactors hq
            have hpc : ¬ p ∣ c := fun h => hpD (dvd_trans h (Nat.div_dvd_of_dvd hgD))
            have hpab : p ∣ a * b := (hp.dvd_mul.mp hpabc).resolve_right hpc
            have hαβ : 1 ≤ α + β := by
              rcases hp.dvd_mul.mp hpab with hpa | hpb
              · have hpA : p ∣ W.c₄.natAbs ^ 3 := dvd_trans hpa (Nat.div_dvd_of_dvd hgA)
                have : 1 ≤ α := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mp
                  (hp.dvd_of_dvd_pow hpA)
                omega
              · have hpB : p ∣ W.c₆.natAbs ^ 2 := dvd_trans hpb (Nat.div_dvd_of_dvd hgB)
                have : 1 ≤ β := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mp
                  (hp.dvd_of_dvd_pow hpB)
                omega
            omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma pairwise_coprime_of_add {a b c : ℕ} (hcop : Nat.Coprime a b) (hsum : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := hsum ▸ Nat.coprime_self_add_right.mpr hcop
  have hbc : Nat.Coprime b c := hsum ▸ Nat.coprime_add_self_right.mpr hcop.symm
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm

lemma abc_max_bound {η K : ℝ}
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + η))
    {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hcop : Nat.Coprime a b)
    (hsum : a + b = c ∨ a + c = b ∨ b + c = a) :
    ((max (max a b) c : ℕ) : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + η) := by
  rcases hsum with h1 | h2 | h3
  · have hmax : max (max a b) c = c := by omega
    rw [hmax]
    exact (habc a b c (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc)
      (pairwise_coprime_of_add hcop h1) h1).le
  · have hmax : max (max a b) c = b := by omega
    rw [hmax]
    have hcop_ac : Nat.Coprime a c := by
      have : Nat.Coprime a (a + c) := h2 ▸ hcop
      exact (Nat.coprime_self_add_right).mp this
    have hrad : a * c * b = a * b * c := by ring
    rw [← hrad]
    exact (habc a c b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hb)
      (pairwise_coprime_of_add hcop_ac h2) h2).le
  · have hmax : max (max a b) c = a := by omega
    rw [hmax]
    have hcop_bc : Nat.Coprime b c := by
      have : Nat.Coprime b (b + c) := h3 ▸ hcop.symm
      exact (Nat.coprime_self_add_right).mp this
    have hrad : b * c * a = a * b * c := by ring
    rw [← hrad]
    exact (habc b c a (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero ha)
      (pairwise_coprime_of_add hcop_bc h3) h3).le

theorem szpiro_of_abc (habc_all : ∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,   ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →     ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →     (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
      (W.Δ.natAbs : ℝ) ≤ C * (N W : ℝ) ^ (6 + ε) := by
  intro ε hε
  set η : ℝ := ε / (36 + 5 * ε)
  have hη : 0 < η := by positivity
  have h5η : 5 * η < 1 := by
    rw [show 5 * η = (5 * ε) / (36 + 5 * ε) by ring]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have h1m5η : 0 < 1 - 5 * η := by linarith
  have hexp_eq : 6 * (1 + η) / (1 - 5 * η) = 6 + ε := by
    have hden : (36 + 5 * ε : ℝ) ≠ 0 := by linarith
    have h1 : 1 - 5 * η = 36 / (36 + 5 * ε) := by
      dsimp only [η]; field_simp; ring
    have h2 : 1 + η = (36 + 6 * ε) / (36 + 5 * ε) := by
      dsimp only [η]; field_simp; ring
    rw [h1, h2]
    field_simp
    ring
  obtain ⟨K0, habc0⟩ := habc_all η hη
  set K : ℝ := max K0 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K0 1)
  have habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + η) := by
    intro a b c ha hb hc hpw hsum
    refine (habc0 a b c ha hb hc hpw hsum).trans_le ?_
    exact mul_le_mul_of_nonneg_right (le_max_left K0 1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set C0 : ℝ := ((2 ^ 24 * 3 ^ 24 : ℕ) : ℝ)
  have hC0 : 0 < C0 := by positivity
  set K1 : ℝ := K ^ 6 * C0 ^ (1 + η)
  have hK1 : 0 < K1 := by positivity
  set K2 : ℝ := K1 ^ (1 - 5 * η)⁻¹
  have hK2 : 0 < K2 := Real.rpow_pos_of_pos hK1 _
  set C_deg : ℝ := ((2 ^ 15 * 3 ^ 13 : ℕ) : ℝ)
  refine ⟨max K2 C_deg, lt_of_lt_of_le hK2 (le_max_left _ _), ?_⟩
  intro W hΔ hmin
  have hN1 : (1 : ℝ) ≤ N W := Nat.one_le_cast.mpr (N_pos W)
  have hNpos : (0 : ℝ) < N W := by linarith
  by_cases hc4 : W.c₄ = 0
  · have hdvd := szpiro_c4_zero W hΔ hmin hc4
    have hle : W.Δ.natAbs ≤ 2 ^ 14 * 3 ^ 13 * N W ^ 6 :=
      Nat.le_of_dvd (by have := N_pos W; positivity) hdvd
    have hleR : (W.Δ.natAbs : ℝ) ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := by
      have h1 : (W.Δ.natAbs : ℝ) ≤ ((2 ^ 14 * 3 ^ 13 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := by
        exact_mod_cast hle
      have h2 : ((2 ^ 14 * 3 ^ 13 : ℕ) : ℝ) ≤ C_deg := by
        dsimp only [C_deg]; norm_num
      calc (W.Δ.natAbs : ℝ)
          ≤ ((2 ^ 14 * 3 ^ 13 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := h1
        _ ≤ C_deg * (N W : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = C_deg * (N W : ℝ) ^ (6 : ℝ) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (W.Δ.natAbs : ℝ)
        ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := hleR
      _ ≤ C_deg * (N W : ℝ) ^ (6 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
      _ ≤ max K2 C_deg * (N W : ℝ) ^ (6 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · by_cases hc6 : W.c₆ = 0
    · have hdvd := szpiro_c6_zero W hΔ hmin hc6
      have hle : W.Δ.natAbs ≤ 2 ^ 15 * 3 ^ 9 * N W ^ 6 :=
        Nat.le_of_dvd (by have := N_pos W; positivity) hdvd
      have hleR : (W.Δ.natAbs : ℝ) ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := by
        have h1 : (W.Δ.natAbs : ℝ) ≤ ((2 ^ 15 * 3 ^ 9 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := by
          exact_mod_cast hle
        have h2 : ((2 ^ 15 * 3 ^ 9 : ℕ) : ℝ) ≤ C_deg := by
          dsimp only [C_deg]; norm_num
        calc (W.Δ.natAbs : ℝ)
            ≤ ((2 ^ 15 * 3 ^ 9 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := h1
          _ ≤ C_deg * (N W : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = C_deg * (N W : ℝ) ^ (6 : ℝ) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (W.Δ.natAbs : ℝ)
          ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := hleR
        _ ≤ C_deg * (N W : ℝ) ^ (6 + ε) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
        _ ≤ max K2 C_deg * (N W : ℝ) ^ (6 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · set A := W.c₄.natAbs ^ 3
      set B := W.c₆.natAbs ^ 2
      set D := 1728 * W.Δ.natAbs
      set g := Nat.gcd A B
      set a := A / g
      set b := B / g
      set c := D / g
      have hA0 : A ≠ 0 := pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hc4)
      have hB0 : B ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc6)
      have hD0 : D ≠ 0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hΔ)
      have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hA0
      have hgA : g ∣ A := Nat.gcd_dvd_left A B
      have hgB : g ∣ B := Nat.gcd_dvd_right A B
      have hgD : g ∣ D := by
        have hZ : (g : ℤ) ∣ 1728 * W.Δ := by
          rw [← c4_cube_sub_c6_sq W]
          refine dvd_sub ?_ ?_
          · rw [Int.natCast_dvd]; simpa [A, Int.natAbs_pow] using hgA
          · rw [Int.natCast_dvd]; simpa [B, Int.natAbs_pow] using hgB
        simpa [D, Int.natAbs_mul] using Int.natCast_dvd.mp hZ
      have ha0 : a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hgA) (Nat.pos_of_ne_zero hg0)).ne'
      have hb0 : b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hgB) (Nat.pos_of_ne_zero hg0)).ne'
      have hc0 : c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hgD) (Nat.pos_of_ne_zero hg0)).ne'
      have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg0)
      have hsum_big : A + B = D ∨ A + D = B ∨ B + D = A := by
        have h := c4_cube_sub_c6_sq W
        have hB_eq : (B : ℤ) = W.c₆ ^ 2 := by
          dsimp only [B]; rw [Nat.cast_pow, Int.natAbs_sq]
        have hD_eq : (D : ℤ) = (1728 * W.Δ).natAbs := by
          dsimp only [D]; rw [Int.natAbs_mul]; rfl
        by_cases h4pos : 0 ≤ W.c₄
        · have hA_eq : (A : ℤ) = W.c₄ ^ 3 := by
            dsimp only [A]; rw [Nat.cast_pow, Int.natAbs_of_nonneg h4pos]
          by_cases hΔpos : 0 ≤ W.Δ
          · right; right
            have hD' : (D : ℤ) = 1728 * W.Δ := by
              rw [hD_eq, Int.natAbs_of_nonneg (by linarith)]
            zify; linarith
          · right; left
            have hD' : (D : ℤ) = -(1728 * W.Δ) := by
              rw [hD_eq, Int.ofNat_natAbs_of_nonpos (by linarith)]
            zify; linarith
        · left
          have hA_eq : (A : ℤ) = -(W.c₄ ^ 3) := by
            dsimp only [A]
            have hneg : (W.c₄.natAbs : ℤ) = -W.c₄ := Int.ofNat_natAbs_of_nonpos (by linarith)
            rw [Nat.cast_pow, hneg]; ring
          have hΔneg : 1728 * W.Δ ≤ 0 := by
            have : (A : ℤ) ≥ 0 := Nat.cast_nonneg A
            have : (B : ℤ) ≥ 0 := Nat.cast_nonneg B
            linarith
          have hD' : (D : ℤ) = -(1728 * W.Δ) := by
            rw [hD_eq, Int.ofNat_natAbs_of_nonpos hΔneg]
          zify; linarith
      have hsum : a + b = c ∨ a + c = b ∨ b + c = a := by
        have hae : g * a = A := Nat.mul_div_cancel' hgA
        have hbe : g * b = B := Nat.mul_div_cancel' hgB
        have hce : g * c = D := Nat.mul_div_cancel' hgD
        have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
        rcases hsum_big with h1 | h2 | h3
        · left; exact Nat.eq_of_mul_eq_mul_left hgpos (by rw [mul_add, hae, hbe, hce, h1])
        · right; left; exact Nat.eq_of_mul_eq_mul_left hgpos (by rw [mul_add, hae, hce, hbe, h2])
        · right; right; exact Nat.eq_of_mul_eq_mul_left hgpos (by rw [mul_add, hbe, hce, hae, h3])
      set M : ℕ := max (max a b) c
      have hM_ge_a : a ≤ M := le_trans (le_max_left a b) (le_max_left _ c)
      have hM_ge_b : b ≤ M := le_trans (le_max_right a b) (le_max_left _ c)
      have hM_ge_c : c ≤ M := le_max_right _ c
      have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero ha0) hM_ge_a)
      have hMpos : (0 : ℝ) < M := by linarith
      have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hg0)
      have hgpos : (0 : ℝ) < g := by linarith
      have habcM : (M : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + η) :=
        abc_max_bound habc ha0 hb0 hc0 hcop hsum
      have hkey_dvd := key_dvd_of_nonzero W hΔ hmin hc4 hc6
      have hkey_nat : g * (radical (a * b * c)) ^ 6 ≤
          2 ^ 24 * 3 ^ 24 * (N W) ^ 6 * a ^ 2 * b ^ 3 :=
        Nat.le_of_dvd (by have := N_pos W; have := Nat.pos_of_ne_zero ha0; have := Nat.pos_of_ne_zero hb0; positivity) hkey_dvd
      have hkey_real : (g : ℝ) * (radical (a * b * c) : ℝ) ^ 6 ≤
          C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 5 := by
        have h1 : (g : ℝ) * (radical (a * b * c) : ℝ) ^ 6 ≤
            C0 * (N W : ℝ) ^ 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
          dsimp only [C0]
          exact_mod_cast hkey_nat
        have haM : (a : ℝ) ≤ M := Nat.cast_le.mpr hM_ge_a
        have hbM : (b : ℝ) ≤ M := Nat.cast_le.mpr hM_ge_b
        calc (g : ℝ) * (radical (a * b * c) : ℝ) ^ 6
            ≤ C0 * (N W : ℝ) ^ 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := h1
          _ ≤ C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 2 * (M : ℝ) ^ 3 := by gcongr
          _ = C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 5 := by ring
      set R : ℝ := (radical (a * b * c) : ℝ)
      have hRpos : 0 < R := Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
      have hM6 : (M : ℝ) ^ 6 ≤ K ^ 6 * (R ^ 6) ^ (1 + η) := by
        have hpow := pow_le_pow_left₀ hMpos.le habcM 6
        rw [mul_pow, ← Real.rpow_natCast (R ^ (1 + η)) 6, ← Real.rpow_mul hRpos.le,
          mul_comm (1 + η) ((6 : ℕ) : ℝ), Real.rpow_mul hRpos.le, Real.rpow_natCast] at hpow
        exact hpow
      have hg_rpow : (g : ℝ) ≤ (g : ℝ) ^ (1 + η) := by
        conv_lhs => rw [← Real.rpow_one (g : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
      have hgM6 : (g : ℝ) * (M : ℝ) ^ 6 ≤
          K1 * (N W : ℝ) ^ (6 * (1 + η)) * (M : ℝ) ^ (5 * (1 + η)) := by
        calc (g : ℝ) * (M : ℝ) ^ 6
            ≤ (g : ℝ) * (K ^ 6 * (R ^ 6) ^ (1 + η)) := mul_le_mul_of_nonneg_left hM6 hgpos.le
          _ = K ^ 6 * ((g : ℝ) * (R ^ 6) ^ (1 + η)) := by ring
          _ ≤ K ^ 6 * ((g : ℝ) ^ (1 + η) * (R ^ 6) ^ (1 + η)) := by gcongr
          _ = K ^ 6 * ((g : ℝ) * R ^ 6) ^ (1 + η) := by
              rw [← Real.mul_rpow hgpos.le (pow_nonneg hRpos.le 6)]
          _ ≤ K ^ 6 * (C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 5) ^ (1 + η) := by
              gcongr
          _ = K ^ 6 * ((C0 ^ (1 + η) * ((N W : ℝ) ^ 6) ^ (1 + η)) * ((M : ℝ) ^ 5) ^ (1 + η)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow hC0.le (by positivity)]
          _ = K1 * (N W : ℝ) ^ (6 * (1 + η)) * (M : ℝ) ^ (5 * (1 + η)) := by
              rw [← Real.rpow_natCast (N W : ℝ) 6, ← Real.rpow_mul hNpos.le,
                ← Real.rpow_natCast (M : ℝ) 5, ← Real.rpow_mul hMpos.le]
              dsimp only [K1]; push_cast; ring
      have hM_split : (M : ℝ) ^ 6 = (M : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (5 * (1 + η)) := by
        rw [← Real.rpow_add hMpos]
        have : (1 - 5 * η) + 5 * (1 + η) = (6 : ℝ) := by ring
        rw [this, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hgM_pow : ((g : ℝ) * (M : ℝ)) ^ (1 - 5 * η) ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) := by
        have hstep1 : (g : ℝ) * (M : ℝ) ^ (1 - 5 * η) ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) := by
          apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hMpos (5 * (1 + η)))
          calc (g : ℝ) * (M : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (5 * (1 + η))
              = (g : ℝ) * ((M : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (5 * (1 + η))) := by ring
            _ = (g : ℝ) * (M : ℝ) ^ 6 := by rw [← hM_split]
            _ ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) * (M : ℝ) ^ (5 * (1 + η)) := hgM6
        have hg_shrink : (g : ℝ) ^ (1 - 5 * η) ≤ (g : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (g : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
        calc ((g : ℝ) * (M : ℝ)) ^ (1 - 5 * η)
            = (g : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (1 - 5 * η) := Real.mul_rpow hgpos.le hMpos.le
          _ ≤ (g : ℝ) * (M : ℝ) ^ (1 - 5 * η) :=
              mul_le_mul_of_nonneg_right hg_shrink (Real.rpow_nonneg hMpos.le _)
          _ ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) := hstep1
      have hgM_le : (g : ℝ) * (M : ℝ) ≤ K2 * (N W : ℝ) ^ (6 + ε) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hgpos.le hMpos.le) _)
          hgM_pow (inv_nonneg.mpr h1m5η.le)
        rw [← Real.rpow_mul (mul_nonneg hgpos.le hMpos.le), mul_inv_cancel₀ h1m5η.ne',
          Real.rpow_one] at hpow
        rw [Real.mul_rpow hK1.le (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul hNpos.le, ← div_eq_mul_inv, hexp_eq] at hpow
        exact hpow
      have hΔ_le_gM : (W.Δ.natAbs : ℝ) ≤ (g : ℝ) * (M : ℝ) := by
        have h1 : W.Δ.natAbs ≤ D := Nat.le_mul_of_pos_left _ (by decide)
        have h2 : D = g * c := (Nat.mul_div_cancel' hgD).symm
        have h3 : g * c ≤ g * M := Nat.mul_le_mul_left g hM_ge_c
        exact_mod_cast le_trans h1 (h2 ▸ h3)
      calc (W.Δ.natAbs : ℝ)
          ≤ (g : ℝ) * (M : ℝ) := hΔ_le_gM
        _ ≤ K2 * (N W : ℝ) ^ (6 + ε) := hgM_le
        _ ≤ max K2 C_deg * (N W : ℝ) ^ (6 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end OAI.SzpiroBridge

theorem OMA.solution : OMA.R_wp_szpiro_s_conjecture_R2.H2 :=
  fun habc => OAI.SzpiroBridge.szpiro_of_abc habc

