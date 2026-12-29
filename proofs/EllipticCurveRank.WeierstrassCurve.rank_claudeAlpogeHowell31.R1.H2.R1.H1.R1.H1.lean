import OMAReductions.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1_H1_R1
import Mathlib.FieldTheory.Minpoly.Field

-- Step EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1.H2.R1.H1.R1
-- Credit: @benfavre

open Polynomial NumberField
open EllipticCurveRank.WeierstrassCurve (claudeAlpogeHowell31)
open OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1
  (short_model_coefficients short_cubic_root_free_mod_31)

private abbrev cA : ℤ :=
  1665007182291183775853209736276457060451253155114940643755762604753675

private abbrev cB : ℤ :=
  26144544405770017044368029315807785787305444894561450700514938908225759062376208254436069009884671694150

private noncomputable def cubicRat : ℚ[X] :=
  X ^ 3 - C (cA : ℚ) * X + C (cB : ℚ)

private lemma cubicRat_monic : cubicRat.Monic := by
  unfold cubicRat
  have hlt1 : (C (cA : ℚ) * X).degree < (X ^ 3 : ℚ[X]).degree := by
    calc (C (cA : ℚ) * X).degree
        ≤ (C (cA : ℚ)).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ < (X ^ 3 : ℚ[X]).degree := by simp
  have h1 : (X ^ 3 - C (cA : ℚ) * X).Monic := (monic_X_pow 3).sub_of_left hlt1
  have hd1 : (X ^ 3 - C (cA : ℚ) * X).degree = 3 := by
    rw [degree_sub_eq_left_of_degree_lt hlt1]; simp
  apply h1.add_of_left
  rw [hd1]
  exact degree_C_le.trans_lt (by decide)

private lemma cubicRat_natDegree : cubicRat.natDegree = 3 := by
  unfold cubicRat
  have hlt1 : (C (cA : ℚ) * X).degree < (X ^ 3 : ℚ[X]).degree := by
    calc (C (cA : ℚ) * X).degree
        ≤ (C (cA : ℚ)).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ < (X ^ 3 : ℚ[X]).degree := by simp
  have hd1 : (X ^ 3 - C (cA : ℚ) * X).degree = 3 := by
    rw [degree_sub_eq_left_of_degree_lt hlt1]; simp
  have hd : (X ^ 3 - C (cA : ℚ) * X + C (cB : ℚ)).degree = 3 := by
    rw [degree_add_eq_left_of_degree_lt]
    · exact hd1
    · rw [hd1]; exact degree_C_le.trans_lt (by decide)
  exact natDegree_eq_of_degree_eq_some hd

private lemma cubicRat_no_root (r : ℚ) : cubicRat.eval r ≠ 0 := by
  intro hr
  have hre : r ^ 3 - (cA : ℚ) * r + (cB : ℚ) = 0 := by
    simpa [cubicRat] using hr
  have hden_pos : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum_div : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  have hint_q : ((r.num ^ 3 - cA * r.num * (r.den : ℤ) ^ 2 + cB * (r.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast
    have h1 : (r.num : ℚ) = r * (r.den : ℚ) := (div_eq_iff hden_pos).mp hnum_div
    rw [h1]
    linear_combination (r.den : ℚ) ^ 3 * hre
  have hint : r.num ^ 3 - cA * r.num * (r.den : ℤ) ^ 2 + cB * (r.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hint_q
  have hdvd_z : (r.den : ℤ) ∣ r.num ^ 3 := by
    refine ⟨cA * r.num * (r.den : ℤ) - cB * (r.den : ℤ) ^ 2, ?_⟩
    linarith
  have hdvd_n : r.den ∣ r.num.natAbs ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_pow] using this
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ 3) := r.reduced.symm.pow_right 3
  have hden1 : r.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_n))
  have hz : r.num ^ 3 - cA * r.num + cB = 0 := by
    rw [hden1] at hint
    simpa using hint
  have hmod : ((r.num ^ 3 - cA * r.num + cB : ℤ) : ZMod 31) = 0 := by
    rw [hz]; simp
  have hne := short_cubic_root_free_mod_31 (r.num : ZMod 31)
  apply hne
  simpa [cA, cB] using hmod

private lemma cubicRat_irreducible : Irreducible cubicRat := by
  have hmon : cubicRat.Monic := cubicRat_monic
  have hdeg : cubicRat.natDegree = 3 := cubicRat_natDegree
  have hnu : ¬ IsUnit cubicRat := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun a b hab => ?_⟩
  have hne : cubicRat ≠ 0 := hmon.ne_zero
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne)
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha1 : a.natDegree = 0
  · left
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha1]; rfl)
  · by_cases hb1 : b.natDegree = 0
    · right
      exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb1]; rfl)
    · exfalso
      have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      rcases hlin with ha | hb
      · have hle : a.degree ≤ 1 := by rw [degree_eq_natDegree ha0, ha]; rfl
        have haeq := eq_X_add_C_of_degree_le_one hle
        have hc1 : a.coeff 1 ≠ 0 := by
          rw [← ha]; exact leadingCoeff_ne_zero.mpr ha0
        let r : ℚ := -a.coeff 0 / a.coeff 1
        have har : a.eval r = 0 := by
          rw [haeq]; simp [r]; field_simp; ring
        exact cubicRat_no_root r (by rw [hab, eval_mul, har, zero_mul])
      · have hle : b.degree ≤ 1 := by rw [degree_eq_natDegree hb0, hb]; rfl
        have hbeq := eq_X_add_C_of_degree_le_one hle
        have hc1 : b.coeff 1 ≠ 0 := by
          rw [← hb]; exact leadingCoeff_ne_zero.mpr hb0
        let r : ℚ := -b.coeff 0 / b.coeff 1
        have hbr : b.eval r = 0 := by
          rw [hbeq]; simp [r]; field_simp; ring
        exact cubicRat_no_root r (by rw [hab, eval_mul, hbr, mul_zero])

theorem OMA.solution : OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1_H1_R1.H1 := by
  intro K _ _ x hfin hx _
  exfalso
  have hmon : cubicRat.Monic := cubicRat_monic
  have hdeg : cubicRat.natDegree = 3 := cubicRat_natDegree
  have hirr : Irreducible cubicRat := cubicRat_irreducible
  have haeval : aeval x cubicRat = 0 := by
    have hc := short_model_coefficients
    have hc4 : algebraMap ℚ K ((-27 : ℚ) * claudeAlpogeHowell31.c₄) =
        algebraMap ℚ K (-(cA : ℚ)) :=
      congrArg (algebraMap ℚ K) hc.1
    have hc6 : algebraMap ℚ K ((-54 : ℚ) * claudeAlpogeHowell31.c₆) =
        algebraMap ℚ K (cB : ℚ) :=
      congrArg (algebraMap ℚ K) hc.2
    simp only [map_mul, map_neg, map_ofNat] at hc4 hc6
    have hqeval : aeval x cubicRat =
        x ^ 3 - algebraMap ℚ K (cA : ℚ) * x + algebraMap ℚ K (cB : ℚ) := by
      simp [cubicRat]
    rw [hqeval]
    have h4 : algebraMap ℚ K (cA : ℚ) = 27 * algebraMap ℚ K claudeAlpogeHowell31.c₄ := by
      linear_combination hc4
    have h6 : algebraMap ℚ K (cB : ℚ) = -(54 * algebraMap ℚ K claudeAlpogeHowell31.c₆) := by
      linear_combination -hc6
    rw [h4, h6, hx]
    ring
  have hmin : minpoly ℚ x = cubicRat :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
  have hli : LinearIndependent ℚ (fun i : Fin 3 => x ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let r : ℚ[X] := C (g 0) + C (g 1) * X + C (g 2) * X ^ 2
    have hr_eval : aeval x r = 0 := by
      have hg' : g 0 • (1 : K) + g 1 • x + g 2 • x ^ 2 = 0 := by
        simpa [Fin.sum_univ_three] using hg
      simpa [r, Algebra.smul_def] using hg'
    have hr_deg : r.natDegree ≤ 2 := by
      have h0 : (C (g 0) : ℚ[X]).natDegree ≤ 2 := by simp
      have h1 : (C (g 1) * X : ℚ[X]).natDegree ≤ 2 :=
        (natDegree_mul_le).trans (by simp)
      have h2 : (C (g 2) * X ^ 2 : ℚ[X]).natDegree ≤ 2 :=
        (natDegree_mul_le).trans (by simp)
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h0 h1)) h2)
    have hr0 : r = 0 := by
      by_contra hne
      have hdvd : cubicRat ∣ r := hmin ▸ minpoly.dvd ℚ x hr_eval
      have hle : cubicRat.natDegree ≤ r.natDegree := natDegree_le_of_dvd hdvd hne
      omega
    intro i
    fin_cases i
    · have := congrArg (fun p : ℚ[X] => p.coeff 0) hr0
      simpa [r] using this
    · have := congrArg (fun p : ℚ[X] => p.coeff 1) hr0
      simpa [r] using this
    · have := congrArg (fun p : ℚ[X] => p.coeff 2) hr0
      simpa [r] using this
  have hcard : Fintype.card (Fin 3) ≤ Module.finrank ℚ K := hli.fintype_card_le_finrank
  simp at hcard
  omega
