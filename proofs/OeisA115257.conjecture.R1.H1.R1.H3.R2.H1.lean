import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R2

-- Step OeisA115257.conjecture.R1.H1.R1.H3.R2.H1: hypothesis H1 of reduction OeisA115257.conjecture.R1.H1.R1.H3.R2
-- Credit: @ebastos
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382173
-- Credit: @yhay81 for the short-Weierstrass vc1Hom and division-polynomial strong induction adapted here to char p >= 5.
-- H1 := ∀ p : ℕ, p.Prime → p%4 = 1 → let D := ∑ i ∈ range (p/2+1), C (((p/2-i).centralBinom:ZMod p)^2) * X^i; D ∣ X^(p^2)-X ∧ IsCoprime D (X^p-X)

namespace DeuringA115257


open Polynomial Finset

noncomputable def hassePoly (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range (p / 2 + 1), C (((p / 2).choose k : ZMod p) ^ 2) * X ^ k

noncomputable def deuringPoly (p : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range (p / 2 + 1), C (((p / 2 - i).centralBinom : ZMod p) ^ 2) * X ^ i

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

lemma two_mul_half_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) * ((p / 2 : ℕ) : ZMod p) = -1 := by
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  have hnat : 2 * (p / 2) + 1 = p := by omega
  have hcast : ((2 * (p / 2) + 1 : ℕ) : ZMod p) = 0 := by
    rw [hnat, ZMod.natCast_self]
  push_cast at hcast
  linear_combination hcast

lemma centralBinom_zmod_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ {k : ℕ}, k ≤ p / 2 →
      (k.centralBinom : ZMod p) = (-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk_le : k ≤ p / 2 := Nat.le_of_succ_le hk
    have hlt : k + 1 < p := by
      have hp_ge := (Fact.out : p.Prime).two_le
      omega
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.succ_pos k) hd) hlt
    have hcb : (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
      have h1 := Nat.succ_mul_centralBinom_succ k
      linarith
    have hch : (k + 1) * (p / 2).choose (k + 1) = (p / 2 - k) * (p / 2).choose k := by
      have h1 := Nat.choose_succ_right_eq (p / 2) k
      linarith
    have hcb_z : ((k + 1 : ℕ) : ZMod p) * ((k + 1).centralBinom : ZMod p) =
        (2 : ZMod p) * (2 * (k : ZMod p) + 1) * (k.centralBinom : ZMod p) := by
      have hc := congrArg (Nat.cast (R := ZMod p)) hcb
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hc
    have hch_z : ((k + 1 : ℕ) : ZMod p) * ((p / 2).choose (k + 1) : ZMod p) =
        (((p / 2 : ℕ) : ZMod p) - (k : ZMod p)) * ((p / 2).choose k : ZMod p) := by
      have hcast : ((p / 2 - k : ℕ) : ZMod p) = ((p / 2 : ℕ) : ZMod p) - (k : ZMod p) :=
        Nat.cast_sub hk_le
      have hc := congrArg (Nat.cast (R := ZMod p)) hch
      simp only [Nat.cast_mul, hcast] at hc
      exact hc
    have h2m : (2 : ZMod p) * ((p / 2 : ℕ) : ZMod p) = -1 := two_mul_half_zmod hp2
    apply mul_left_cancel₀ hk1_ne
    rw [hcb_z, ih hk_le]
    calc
      (2 : ZMod p) * (2 * (k : ZMod p) + 1) * ((-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p))
          = (-4 : ZMod p) ^ (k + 1) * ((((p / 2 : ℕ) : ZMod p) - (k : ZMod p)) *
              ((p / 2).choose k : ZMod p)) := by
            rw [pow_succ]
            linear_combination (((-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p)) * 2) * h2m
      _ = (-4 : ZMod p) ^ (k + 1) * (((k + 1 : ℕ) : ZMod p) * ((p / 2).choose (k + 1) : ZMod p)) := by
            rw [← hch_z]
      _ = ((k + 1 : ℕ) : ZMod p) * ((-4 : ZMod p) ^ (k + 1) * ((p / 2).choose (k + 1) : ZMod p)) := by
            ring

lemma deuringPoly_coeff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : ℕ) :
    (deuringPoly p).coeff i =
      if i ≤ p / 2 then
        (16 : ZMod p) ^ (p / 2 - i) * ((p / 2).choose (p / 2 - i) : ZMod p) ^ 2
      else 0 := by
  unfold deuringPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hi
  · rw [centralBinom_zmod_eq hp2 (Nat.sub_le (p / 2) i), mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  · rfl

lemma hassePoly_coeff (p i : ℕ) :
    (hassePoly p).coeff i =
      if i ≤ p / 2 then ((p / 2).choose i : ZMod p) ^ 2 else 0 := by
  unfold hassePoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

lemma deuringPoly_natDegree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (deuringPoly p).natDegree = p / 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [deuringPoly_coeff hp2, if_neg (by omega)]
  · rw [deuringPoly_coeff hp2, if_pos le_rfl, Nat.sub_self, pow_zero, Nat.choose_zero_right]
    simp

lemma deuringPoly_monic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (deuringPoly p).Monic := by
  rw [Monic, leadingCoeff, deuringPoly_natDegree hp2, deuringPoly_coeff hp2, if_pos le_rfl,
    Nat.sub_self, pow_zero, Nat.choose_zero_right]
  simp

lemma hassePoly_natDegree {p : ℕ} [Fact p.Prime] :
    (hassePoly p).natDegree = p / 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hassePoly_coeff, if_neg (by omega)]
  · rw [hassePoly_coeff, if_pos le_rfl, Nat.choose_self]
    simp

lemma hassePoly_eval_zero (p : ℕ) : (hassePoly p).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, hassePoly_coeff, if_pos (Nat.zero_le _), Nat.choose_zero_right]
  simp

lemma hassePoly_eval_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (hassePoly p).eval 1 = (-4 : ZMod p) ^ (p / 2) := by
  unfold hassePoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  have hsum : ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k) ^ 2 = (p / 2).centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose_sq]
  have hcast : ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : ZMod p) ^ 2 =
      ((p / 2).centralBinom : ZMod p) := by
    have hc := congrArg (Nat.cast (R := ZMod p)) hsum
    simpa [Nat.cast_sum, Nat.cast_pow] using hc
  rw [hcast, centralBinom_zmod_eq hp2 le_rfl, Nat.choose_self]
  simp

lemma neg_four_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (-4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod hp2
  have h4 : (-4 : ZMod p) = -((2 : ZMod p) * 2) := by ring
  rw [h4]
  exact neg_ne_zero.mpr (mul_ne_zero h2 h2)

lemma sixteen_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (16 : ZMod p) ≠ 0 := by
  have h4 := neg_four_ne_zero_zmod hp2
  have h16 : (16 : ZMod p) = (-4 : ZMod p) ^ 2 := by ring
  rw [h16]
  exact pow_ne_zero 2 h4

lemma hassePoly_eval_one_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (hassePoly p).eval 1 ≠ 0 := by
  rw [hassePoly_eval_one hp2]
  exact pow_ne_zero _ (neg_four_ne_zero_zmod hp2)

lemma deuringPoly_eval_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (deuringPoly p).eval 0 = (16 : ZMod p) ^ (p / 2) := by
  rw [← coeff_zero_eq_eval_zero, deuringPoly_coeff hp2, if_pos (Nat.zero_le _), Nat.sub_zero,
    Nat.choose_self]
  simp

lemma deuringPoly_eval_zero_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (deuringPoly p).eval 0 ≠ 0 := by
  rw [deuringPoly_eval_zero hp2]
  exact pow_ne_zero _ (sixteen_ne_zero_zmod hp2)

lemma hassePoly_ode {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    X * (1 - X) * derivative (derivative (hassePoly p)) +
      (1 - 2 * X) * derivative (hassePoly p) -
      C (((p / 2 : ℕ) : ZMod p) ^ 2) * hassePoly p = 0 := by
  have h2m : (2 : ZMod p) * ((p / 2 : ℕ) : ZMod p) = -1 := two_mul_half_zmod hp2
  ext k
  have h1 : (X * (1 - X) * derivative (derivative (hassePoly p))).coeff k =
      ((k : ZMod p) + 1) * (k : ZMod p) * (hassePoly p).coeff (k + 1) -
        (k : ZMod p) * ((k : ZMod p) - 1) * (hassePoly p).coeff k := by
    have hsplit : X * (1 - X) * derivative (derivative (hassePoly p)) =
        X * derivative (derivative (hassePoly p)) - X ^ 2 * derivative (derivative (hassePoly p)) := by ring
    rw [hsplit, coeff_sub]
    cases k with
    | zero =>
      simp
    | succ k =>
      cases k with
      | zero =>
        rw [coeff_X_mul, coeff_X_pow_mul', if_neg (by omega : ¬(2 ≤ 1))]
        simp only [coeff_derivative]
        ring
      | succ k =>
        rw [coeff_X_mul, coeff_X_pow_mul', if_pos (by omega : 2 ≤ k + 1 + 1)]
        have hsub : k + 1 + 1 - 2 = k := by omega
        rw [hsub]
        simp only [coeff_derivative]
        push_cast
        ring
  have h2 : ((1 - 2 * X) * derivative (hassePoly p)).coeff k =
      ((k : ZMod p) + 1) * (hassePoly p).coeff (k + 1) - 2 * (k : ZMod p) * (hassePoly p).coeff k := by
    have hsplit : (1 - 2 * X) * derivative (hassePoly p) =
        derivative (hassePoly p) - C (2 : ZMod p) * (X * derivative (hassePoly p)) := by
      rw [map_ofNat]; ring
    rw [hsplit, coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      simp [coeff_derivative]
    | succ k =>
      rw [coeff_X_mul]
      simp only [coeff_derivative]
      push_cast
      ring
  rw [coeff_sub, coeff_add, h1, h2, coeff_C_mul, coeff_zero]
  have hcomb :
      ((k : ZMod p) + 1) * (k : ZMod p) * (hassePoly p).coeff (k + 1) -
          (k : ZMod p) * ((k : ZMod p) - 1) * (hassePoly p).coeff k +
          (((k : ZMod p) + 1) * (hassePoly p).coeff (k + 1) -
            2 * (k : ZMod p) * (hassePoly p).coeff k) -
          ((p / 2 : ℕ) : ZMod p) ^ 2 * (hassePoly p).coeff k =
        ((k : ZMod p) + 1) ^ 2 * (hassePoly p).coeff (k + 1) -
          ((k : ZMod p) ^ 2 + (k : ZMod p) + ((p / 2 : ℕ) : ZMod p) ^ 2) *
            (hassePoly p).coeff k := by ring
  rw [hcomb]
  have hrec : ((k : ZMod p) + 1) ^ 2 * (hassePoly p).coeff (k + 1) =
      (((p / 2 : ℕ) : ZMod p) - (k : ZMod p)) ^ 2 * (hassePoly p).coeff k := by
    by_cases hk : k + 1 ≤ p / 2
    · have hk' : k ≤ p / 2 := Nat.le_of_succ_le hk
      rw [hassePoly_coeff p (k + 1), hassePoly_coeff p k, if_pos hk, if_pos hk']
      have hnat : (k + 1) * (p / 2).choose (k + 1) = (p / 2 - k) * (p / 2).choose k := by
        have h' := Nat.choose_succ_right_eq (p / 2) k
        linarith
      have hz : ((k : ZMod p) + 1) * ((p / 2).choose (k + 1) : ZMod p) =
          (((p / 2 : ℕ) : ZMod p) - (k : ZMod p)) * ((p / 2).choose k : ZMod p) := by
        have hsub : ((p / 2 - k : ℕ) : ZMod p) = ((p / 2 : ℕ) : ZMod p) - (k : ZMod p) :=
          Nat.cast_sub hk'
        have hc := congrArg (Nat.cast (R := ZMod p)) hnat
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] using hc
      calc
        ((k : ZMod p) + 1) ^ 2 * ((p / 2).choose (k + 1) : ZMod p) ^ 2
            = (((k : ZMod p) + 1) * ((p / 2).choose (k + 1) : ZMod p)) ^ 2 := by ring
        _ = ((((p / 2 : ℕ) : ZMod p) - (k : ZMod p)) * ((p / 2).choose k : ZMod p)) ^ 2 := by rw [hz]
        _ = (((p / 2 : ℕ) : ZMod p) - (k : ZMod p)) ^ 2 * ((p / 2).choose k : ZMod p) ^ 2 := by ring
    · by_cases hkm : k = p / 2
      · subst hkm
        rw [hassePoly_coeff p (p / 2 + 1), hassePoly_coeff p (p / 2),
          if_neg (by omega : ¬(p / 2 + 1 ≤ p / 2)), if_pos le_rfl]
        ring
      · rw [hassePoly_coeff p (k + 1), hassePoly_coeff p k, if_neg hk,
          if_neg (by omega : ¬(k ≤ p / 2))]
        ring
  rw [hrec]
  linear_combination -((hassePoly p).coeff k * (k : ZMod p)) * h2m

lemma hassePoly_no_multiple_root {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra (ZMod p) K] (α : K)
    (h0 : aeval α (hassePoly p) = 0) :
    aeval α (derivative (hassePoly p)) ≠ 0 := by
  intro h1
  let i : ZMod p →+* K := algebraMap (ZMod p) K
  let H : K[X] := (hassePoly p).map i
  have hH_ne : H ≠ 0 := by
    intro hz
    have hev := congrArg (eval 0) hz
    rw [eval_map, eval₂_at_zero, hassePoly_coeff, if_pos (Nat.zero_le _),
      Nat.choose_zero_right] at hev
    simp at hev
  have hα0 : α ≠ 0 := by
    intro hz
    subst hz
    rw [aeval_def, eval₂_at_zero] at h0
    have hcz : (hassePoly p).coeff 0 = 1 := by
      rw [hassePoly_coeff, if_pos (Nat.zero_le _), Nat.choose_zero_right]; simp
    rw [hcz, map_one] at h0
    exact one_ne_zero h0
  have hα1 : α ≠ 1 := by
    intro ho
    subst ho
    have hev : aeval (1 : K) (hassePoly p) = i ((hassePoly p).eval 1) := by
      rw [aeval_def, ← eval_map, ← map_one i, eval_map_apply]
    rw [hev] at h0
    exact hassePoly_eval_one_ne_zero hp2 ((map_eq_zero i).mp h0)
  have hroot0 : H.IsRoot α := by
    rwa [IsRoot.def, eval_map, ← aeval_def]
  have hroot1 : (derivative H).IsRoot α := by
    rw [IsRoot.def, derivative_map, eval_map, ← aeval_def]
    exact h1
  have hdvd2 : (X - C α) ^ 2 ∣ H := by
    rcases dvd_iff_isRoot.mpr hroot0 with ⟨Q, hQ⟩
    have hQ0 : Q.IsRoot α := by
      have hderiv := congrArg derivative hQ
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hderiv
      have hev := congrArg (eval α) hderiv
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
      rw [IsRoot.def] at hroot1 ⊢
      exact hev.symm.trans hroot1
    rcases dvd_iff_isRoot.mpr hQ0 with ⟨R, rfl⟩
    exact ⟨R, by rw [hQ]; ring⟩
  let s := H.rootMultiplicity α
  have hs_ge : 2 ≤ s := (le_rootMultiplicity_iff hH_ne).mpr hdvd2
  have hpow_dvd : (X - C α) ^ s ∣ H := pow_rootMultiplicity_dvd H α
  have hs_le : s ≤ p / 2 := by
    have h1 : ((X - C α) ^ s).natDegree ≤ H.natDegree := natDegree_le_of_dvd hpow_dvd hH_ne
    have h2 : ((X - C α) ^ s).natDegree = s := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have h3 : H.natDegree ≤ (hassePoly p).natDegree := natDegree_map_le
    rw [h2] at h1
    exact h1.trans (h3.trans hassePoly_natDegree.le)
  rcases hpow_dvd with ⟨Q, hQ⟩
  have hQ_ne : Q.eval α ≠ 0 := by
    intro hQ0
    rcases dvd_iff_isRoot.mpr hQ0 with ⟨R, rfl⟩
    have hdvd_succ : (X - C α) ^ (s + 1) ∣ H := ⟨R, by rw [hQ]; ring⟩
    have hle := (le_rootMultiplicity_iff hH_ne).mpr hdvd_succ
    omega
  have hode : X * (1 - X) * derivative (derivative H) +
      (1 - 2 * X) * derivative H - C (i (((p / 2 : ℕ) : ZMod p) ^ 2)) * H = 0 := by
    have h0' := congrArg (Polynomial.map i) (hassePoly_ode hp2)
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_ofNat, Polynomial.map_zero, ← derivative_map, ← derivative_map] at h0'
    exact h0'
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hs_ge
  have hH_eq : H = (X - C α) ^ (t + 2) * Q := by rwa [ht] at hQ
  have hH1 : derivative H = (X - C α) ^ (t + 1) *
      (C ((t + 2 : ℕ) : K) * Q + (X - C α) * derivative Q) := by
    rw [hH_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, show t + 2 - 1 = t + 1 by omega]
    have hp1 : (X - C α) ^ (t + 2) = (X - C α) ^ (t + 1) * (X - C α) := pow_succ _ _
    rw [hp1, map_natCast]
    ring
  have hH2 : derivative (derivative H) = (X - C α) ^ t *
      (C ((t + 2 : ℕ) : K) * C ((t + 1 : ℕ) : K) * Q +
        (X - C α) * (2 * C ((t + 2 : ℕ) : K) * derivative Q +
          (X - C α) * derivative (derivative Q))) := by
    rw [hH1, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, show t + 1 - 1 = t by omega, derivative_add, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul]
    have hp1 : (X - C α) ^ (t + 1) = (X - C α) ^ t * (X - C α) := pow_succ _ _
    rw [hp1, map_natCast, map_natCast]
    push_cast
    ring
  have hfac : (X - C α) ^ t *
      (X * (1 - X) * (C ((t + 2 : ℕ) : K) * C ((t + 1 : ℕ) : K) * Q +
          (X - C α) * (2 * C ((t + 2 : ℕ) : K) * derivative Q +
            (X - C α) * derivative (derivative Q))) +
        (1 - 2 * X) * (X - C α) * (C ((t + 2 : ℕ) : K) * Q + (X - C α) * derivative Q) -
        C (i (((p / 2 : ℕ) : ZMod p) ^ 2)) * (X - C α) ^ 2 * Q) = 0 := by
    calc
      _ = X * (1 - X) * derivative (derivative H) +
            (1 - 2 * X) * derivative H - C (i (((p / 2 : ℕ) : ZMod p) ^ 2)) * H := by
          rw [hH2, hH1, hH_eq]
          have hp1 : (X - C α) ^ (t + 1) = (X - C α) ^ t * (X - C α) := pow_succ _ _
          have hp2' : (X - C α) ^ (t + 2) = (X - C α) ^ t * (X - C α) ^ 2 := by ring
          rw [hp1, hp2']
          ring
      _ = 0 := hode
  have hpow_ne : ((X - C α) ^ t : K[X]) ≠ 0 := pow_ne_zero t (X_sub_C_ne_zero α)
  have hinner := (mul_eq_zero.mp hfac).resolve_left hpow_ne
  have hev := congrArg (eval α) hinner
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat,
    eval_zero, sub_self, zero_pow two_ne_zero, zero_mul, mul_zero, add_zero, sub_zero] at hev
  have hchar : CharP K p := charP_of_injective_algebraMap i.injective p
  have ht2_ne : ((t + 2 : ℕ) : K) ≠ 0 := by
    intro h0
    have hd : p ∣ t + 2 := (CharP.cast_eq_zero_iff K p (t + 2)).mp h0
    have hle := Nat.le_of_dvd (by omega) hd
    have hp_ge := (Fact.out : p.Prime).two_le
    omega
  have ht1_ne : ((t + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    have hd : p ∣ t + 1 := (CharP.cast_eq_zero_iff K p (t + 1)).mp h0
    have hle := Nat.le_of_dvd (by omega) hd
    have hp_ge := (Fact.out : p.Prime).two_le
    omega
  have h1mα : (1 - α : K) ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hprod_ne : α * (1 - α) * (((t + 2 : ℕ) : K) * ((t + 1 : ℕ) : K) * Q.eval α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα0 h1mα) (mul_ne_zero (mul_ne_zero ht2_ne ht1_ne) hQ_ne)
  exact hprod_ne hev

lemma aeval_deuringPoly_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Algebra (ZMod p) K] {α : K} (hα : α ≠ 0) :
    aeval α (deuringPoly p) = α ^ (p / 2) * aeval (16 / α) (hassePoly p) := by
  let m := p / 2
  have hD : aeval α (deuringPoly p) =
      ∑ i ∈ range (m + 1), (16 : K) ^ (m - i) * ((m.choose (m - i) : K) ^ 2) * α ^ i := by
    unfold deuringPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, aeval_C, aeval_X_pow, centralBinom_zmod_eq hp2 (Nat.sub_le (p / 2) i),
      mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    have h16 : ((-4 : ZMod p) ^ 2) = (16 : ZMod p) := by ring
    rw [h16]
    simp only [map_mul, map_pow, map_ofNat, map_natCast, m]
  have hH : aeval (16 / α) (hassePoly p) =
      ∑ k ∈ range (m + 1), ((m.choose k : K) ^ 2) * (16 / α) ^ k := by
    unfold hassePoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, aeval_C, aeval_X_pow]
    simp only [map_pow, map_natCast, m]
  rw [hD, hH, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun i => (16 : K) ^ (m - i) * ((m.choose (m - i) : K) ^ 2) * α ^ i) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : m + 1 - 1 - k = m - k := by omega
  have hsub2 : m - (m - k) = k := Nat.sub_sub_self hkm
  rw [hsub1, hsub2, div_pow]
  have hpow : α ^ m / α ^ k = α ^ (m - k) := by
    rw [div_eq_iff (pow_ne_zero k hα), ← pow_add, Nat.sub_add_cancel hkm]
  calc
    (16 : K) ^ k * (m.choose k : K) ^ 2 * α ^ (m - k)
        = (16 : K) ^ k * (m.choose k : K) ^ 2 * (α ^ m / α ^ k) := by rw [hpow]
    _ = α ^ m * ((m.choose k : K) ^ 2 * ((16 : K) ^ k / α ^ k)) := by ring

lemma aeval_derivative_deuringPoly_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [Algebra (ZMod p) K] {α : K} (hα : α ≠ 0) :
    aeval α (derivative (deuringPoly p)) =
      (p / 2 : ℕ) * α ^ (p / 2 - 1) * aeval (16 / α) (hassePoly p) -
        16 * α ^ (p / 2 - 2) * aeval (16 / α) (derivative (hassePoly p)) := by
  have hp2 : p ≠ 2 := by omega
  let m := p / 2
  have hm2 : 2 ≤ m := by omega
  have hD' : aeval α (derivative (deuringPoly p)) =
      ∑ i ∈ range (m + 1), (i : K) * (16 : K) ^ (m - i) * ((m.choose (m - i) : K) ^ 2) * α ^ (i - 1) := by
    unfold deuringPoly
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivative_C_mul_X_pow, map_mul, map_mul, map_mul, aeval_C, aeval_C, aeval_X_pow,
      centralBinom_zmod_eq hp2 (Nat.sub_le (p / 2) i), mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    have h16 : ((-4 : ZMod p) ^ 2) = (16 : ZMod p) := by ring
    rw [h16]
    simp only [map_mul, map_pow, map_ofNat, map_natCast, m]
    ring
  have hH : aeval (16 / α) (hassePoly p) =
      ∑ k ∈ range (m + 1), ((m.choose k : K) ^ 2) * (16 / α) ^ k := by
    unfold hassePoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, aeval_C, aeval_X_pow]
    simp only [map_pow, map_natCast, m]
  have hH' : aeval (16 / α) (derivative (hassePoly p)) =
      ∑ k ∈ range (m + 1), (k : K) * ((m.choose k : K) ^ 2) * (16 / α) ^ (k - 1) := by
    unfold hassePoly
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_C_mul_X_pow, map_mul, map_mul, map_mul, aeval_C, aeval_C, aeval_X_pow]
    simp only [map_pow, map_natCast, m]
    ring
  rw [hD', hH, hH', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_range_reflect
    (fun i => (i : K) * (16 : K) ^ (m - i) * ((m.choose (m - i) : K) ^ 2) * α ^ (i - 1)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : m + 1 - 1 - k = m - k := by omega
  have hsub2 : m - (m - k) = k := Nat.sub_sub_self hkm
  rw [hsub1, hsub2]
  have hmk_cast : ((m - k : ℕ) : K) = (m : K) - (k : K) := Nat.cast_sub hkm
  by_cases hk0 : k = 0
  · subst hk0
    simp [m]
  · by_cases hkm_eq : k = m
    · subst hkm_eq
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, div_pow]
      have hp1 : α ^ (m - 1) / α ^ m = α ^ (m - 2) / α ^ (m - 1) := by
        rw [div_eq_div_iff (pow_ne_zero _ hα) (pow_ne_zero _ hα), ← pow_add, ← pow_add]
        congr 1; omega
      have h16p : (16 : K) ^ m = 16 * (16 : K) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h1 : (m : K) * α ^ (m - 1) * ((m.choose m : K) ^ 2 * ((16 : K) ^ m / α ^ m)) =
          (m : K) * (m.choose m : K) ^ 2 * (16 : K) ^ m * (α ^ (m - 1) / α ^ m) := by ring
      have h2 : 16 * α ^ (m - 2) * ((m : K) * (m.choose m : K) ^ 2 * ((16 : K) ^ (m - 1) / α ^ (m - 1))) =
          (m : K) * (m.choose m : K) ^ 2 * (16 * (16 : K) ^ (m - 1)) * (α ^ (m - 2) / α ^ (m - 1)) := by ring
      rw [h1, h2, ← h16p, ← hp1, sub_self]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hmk1 : 1 ≤ m - k := by omega
      have hpow1 : α ^ (m - 1) / α ^ k = α ^ (m - k - 1) := by
        rw [div_eq_iff (pow_ne_zero k hα), ← pow_add]
        congr 1; omega
      have hpow2 : α ^ (m - 2) / α ^ (k - 1) = α ^ (m - k - 1) := by
        rw [div_eq_iff (pow_ne_zero (k - 1) hα), ← pow_add]
        congr 1; omega
      have h16p : (16 : K) ^ k = 16 * (16 : K) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      rw [div_pow, div_pow, hmk_cast]
      calc
        ((m : K) - (k : K)) * (16 : K) ^ k * (m.choose k : K) ^ 2 * α ^ (m - k - 1)
            = (m : K) * (16 : K) ^ k * (m.choose k : K) ^ 2 * (α ^ (m - 1) / α ^ k) -
                (k : K) * (16 * (16 : K) ^ (k - 1)) * (m.choose k : K) ^ 2 *
                  (α ^ (m - 2) / α ^ (k - 1)) := by
              rw [hpow1, hpow2, ← h16p]; ring
        _ = (m : K) * α ^ (m - 1) * ((m.choose k : K) ^ 2 * ((16 : K) ^ k / α ^ k)) -
              16 * α ^ (m - 2) * ((k : K) * (m.choose k : K) ^ 2 * ((16 : K) ^ (k - 1) / α ^ (k - 1))) := by
              ring

lemma deuringPoly_separable {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (deuringPoly p).Separable := by
  classical
  have hp2 : p ≠ 2 := by omega
  let K := AlgebraicClosure (ZMod p)
  rw [← Polynomial.separable_map (algebraMap (ZMod p) K)]
  let f : K[X] := (deuringPoly p).map (algebraMap (ZMod p) K)
  show IsCoprime f (derivative f)
  by_contra hnc
  have hgcd_not_unit : ¬IsUnit (EuclideanDomain.gcd f (derivative f)) := by
    rintro ⟨u, hu⟩
    apply hnc
    refine ⟨↑u⁻¹ * EuclideanDomain.gcdA f (derivative f),
      ↑u⁻¹ * EuclideanDomain.gcdB f (derivative f), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f (derivative f)
    calc
      ↑u⁻¹ * EuclideanDomain.gcdA f (derivative f) * f +
          ↑u⁻¹ * EuclideanDomain.gcdB f (derivative f) * derivative f
          = ↑u⁻¹ * (f * EuclideanDomain.gcdA f (derivative f) +
              derivative f * EuclideanDomain.gcdB f (derivative f)) := by ring
      _ = ↑u⁻¹ * EuclideanDomain.gcd f (derivative f) := by rw [← hbez]
      _ = ↑u⁻¹ * ↑u := by rw [hu]
      _ = 1 := u.inv_mul
  have hgcd_ne0 : EuclideanDomain.gcd f (derivative f) ≠ 0 := by
    intro hz
    have hf0 : f = 0 := by
      have hd := EuclideanDomain.gcd_dvd_left f (derivative f)
      rw [hz, zero_dvd_iff] at hd
      exact hd
    exact ((deuringPoly_monic hp2).map (algebraMap (ZMod p) K)).ne_zero hf0
  have hdeg_pos : 0 < (EuclideanDomain.gcd f (derivative f)).degree := by
    rw [lt_iff_le_and_ne]
    refine ⟨Polynomial.zero_le_degree_iff.mpr hgcd_ne0, fun h0 => ?_⟩
    exact hgcd_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0.symm)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd f (derivative f))
    (ne_of_gt hdeg_pos)
  have hα : f.IsRoot α :=
    IsRoot.dvd hα_root (EuclideanDomain.gcd_dvd_left f (derivative f))
  have hα' : (derivative f).IsRoot α :=
    IsRoot.dvd hα_root (EuclideanDomain.gcd_dvd_right f (derivative f))
  have hα_ne : α ≠ 0 := by
    intro hz
    subst hz
    rw [IsRoot.def, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, deuringPoly_eval_zero hp2] at hα
    exact deuringPoly_eval_zero_ne_zero hp2 (by
      rw [deuringPoly_eval_zero hp2]
      exact (map_eq_zero (algebraMap (ZMod p) K)).mp hα)
  have hD0 : aeval α (deuringPoly p) = 0 := by
    rwa [aeval_def, ← eval_map]
  rw [aeval_deuringPoly_eq hp2 hα_ne] at hD0
  have hH0 : aeval (16 / α) (hassePoly p) = 0 :=
    (mul_eq_zero.mp hD0).resolve_left (pow_ne_zero _ hα_ne)
  have hH1 : aeval (16 / α) (derivative (hassePoly p)) ≠ 0 :=
    hassePoly_no_multiple_root hp2 (16 / α) hH0
  rw [IsRoot.def, derivative_map, eval_map, ← aeval_def,
    aeval_derivative_deuringPoly_eq hp5 hα_ne, hH0, mul_zero, zero_sub] at hα'
  have h16K : (16 : K) ≠ 0 := by
    have h16m : (algebraMap (ZMod p) K) (16 : ZMod p) ≠ 0 :=
      (_root_.map_ne_zero (algebraMap (ZMod p) K)).mpr (sixteen_ne_zero_zmod hp2)
    rwa [map_ofNat] at h16m
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h16K (pow_ne_zero _ hα_ne)) hH1)) hα'

/-! ### Shared finite-field character sum & Legendre point count -/

lemma card_sq_eq_cast {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (c : F) :
    ((Finset.univ.filter (fun y : F => y ^ 2 = c)).card : F) =
      1 + c ^ ((Fintype.card F - 1) / 2) := by
  set q := Fintype.card F
  have h2F : (2 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨r, _, hq_eq⟩ := FiniteField.card F p
  have hodd_q : q % 2 = 1 := by
    have hodd_p : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
    have hq_nat : q = p ^ (r : ℕ) := hq_eq
    rw [hq_nat, Nat.pow_mod, hodd_p, one_pow]
    decide
  have hq_ge : 3 ≤ q := by
    have hge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    have hq_nat : q = p ^ (r : ℕ) := hq_eq
    have hr1 : 1 ≤ (r : ℕ) := r.pos
    calc
      3 ≤ p := hge
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (r : ℕ) := Nat.pow_le_pow_right (by omega) hr1
      _ = q := hq_nat.symm
  set e := (q - 1) / 2
  have he_pos : 0 < e := by omega
  have h2e : 2 * e = q - 1 := by omega
  by_cases hc : c = 0
  · subst hc
    have hfilt : Finset.univ.filter (fun y : F => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one, zero_pow (Nat.ne_of_gt he_pos), add_zero]
  · by_cases hsq : IsSquare c
    · rcases hsq with ⟨u, hu⟩
      have hu_eq : u ^ 2 = c := by rw [sq, hu]
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hu_eq; exact hc hu_eq.symm
      have hne_neg : u ≠ -u := by
        intro h
        have h2u : (2 : F) * u = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2u).elim h2F hu_ne
      have hfilt : Finset.univ.filter (fun y : F => y ^ 2 = c) = {u, -u} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hu_eq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hfilt, Finset.card_pair hne_neg, Nat.cast_two, ← hu_eq, ← pow_mul, h2e,
        FiniteField.pow_card_sub_one_eq_one u hu_ne]
      ring
    · have hfilt : Finset.univ.filter (fun y : F => y ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      have hsq_ce : (c ^ e) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2e, FiniteField.pow_card_sub_one_eq_one c hc]
      have hce_or : c ^ e = 1 ∨ c ^ e = -1 := by
        have h0 : (c ^ e - 1) * (c ^ e + 1) = 0 := by linear_combination hsq_ce
        rcases mul_eq_zero.mp h0 with h | h
        · left; exact sub_eq_zero.mp h
        · right; linear_combination h
      have hce_ne_one : c ^ e ≠ 1 := by
        intro hce1
        let sqImg : Finset F := (Finset.univ.filter (fun x : F => x ≠ 0)).image (fun x => x ^ 2)
        have hcard_sq : sqImg.card = e := by
          have h2card : 2 * sqImg.card = q - 1 := by
            have huniv : (Finset.univ.filter (fun x : F => x ≠ 0)).card = q - 1 := by
              have hcompl : Finset.univ.filter (fun x : F => x ≠ 0) = Finset.univ.erase 0 := by
                ext x; simp
              rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
            rw [← huniv]
            have hfib : (Finset.univ.filter (fun x : F => x ≠ 0)).card =
                ∑ a ∈ sqImg, ((Finset.univ.filter (fun x : F => x ≠ 0)).filter (fun x => x ^ 2 = a)).card := by
              rw [Finset.card_eq_sum_card_image (fun x => x ^ 2)]
            rw [hfib]
            have heach : ∀ a ∈ sqImg,
                ((Finset.univ.filter (fun x : F => x ≠ 0)).filter (fun x => x ^ 2 = a)).card = 2 := by
              intro a ha
              rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
              have hx_ne : x ≠ 0 := (Finset.mem_filter.mp hx).2
              have hx_neg : x ≠ -x := by
                intro h
                exact (mul_eq_zero.mp (by linear_combination h : (2 : F) * x = 0)).elim h2F hx_ne
              have hf : (Finset.univ.filter (fun y : F => y ≠ 0)).filter (fun y => y ^ 2 = x ^ 2) =
                  {x, -x} := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
                constructor
                · exact fun h => h.2
                · rintro (rfl | rfl)
                  · exact ⟨hx_ne, Or.inl rfl⟩
                  · exact ⟨neg_ne_zero.mpr hx_ne, Or.inr rfl⟩
              rw [hf, Finset.card_pair hx_neg]
            rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        let P : F[X] := X ^ e - 1
        have hP_ne : P ≠ 0 := by
          intro h0
          have hc0 := congrArg (fun g : F[X] => g.coeff e) h0
          simp only [P, coeff_sub, coeff_X_pow, coeff_one, coeff_zero] at hc0
          rw [if_pos trivial, if_neg (Nat.ne_of_gt he_pos), sub_zero] at hc0
          exact one_ne_zero hc0
        have hP_deg : P.natDegree ≤ e :=
          (natDegree_sub_le _ _).trans (by simp)
        have hsub : sqImg ⊆ P.roots.toFinset := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          have hx_ne : x ≠ 0 := (Finset.mem_filter.mp hx).2
          rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
          simp only [P, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul]
          rw [h2e, FiniteField.pow_card_sub_one_eq_one x hx_ne, sub_self]
        have hcard_le : P.roots.toFinset.card ≤ e :=
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
        have heq_set : sqImg = P.roots.toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hc_in : c ∈ P.roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
          simp [P, hce1]
        rw [← heq_set] at hc_in
        rcases Finset.mem_image.mp hc_in with ⟨x, _, rfl⟩
        exact hsq ⟨x, sq x⟩
      have hce_neg : c ^ e = -1 := hce_or.resolve_left hce_ne_one
      rw [hce_neg, add_neg_cancel]

lemma sum_pow_finiteField {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : k < 2 * (Fintype.card F - 1)) :
    (∑ x : F, x ^ k) = if k = Fintype.card F - 1 then (-1 : F) else 0 := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcard_zero : (q : F) = 0 := by
    obtain ⟨p, hp⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨r, _, hqr⟩ := FiniteField.card F p
    have hq_nat : q = p ^ (r : ℕ) := hqr
    rw [hq_nat, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (Nat.ne_of_gt r.pos)]
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_neg (by omega)]
    simp [q, hcard_zero]
  · by_cases hkq : k = q - 1
    · subst hkq
      rw [if_pos rfl]
      have hsplit : ∑ x : F, x ^ (q - 1) =
          (0 : F) ^ (q - 1) + ∑ x ∈ Finset.univ.erase (0 : F), x ^ (q - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      rw [hsplit, zero_pow (by omega), zero_add]
      have heach : ∀ x ∈ Finset.univ.erase (0 : F), x ^ (q - 1) = (1 : F) := by
        intro x hx
        exact FiniteField.pow_card_sub_one_eq_one x (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl heach, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ q), hcard_zero,
        Nat.cast_one, zero_sub]
    · rw [if_neg hkq]
      have hndvd : ¬(q - 1 ∣ k) := by
        rintro ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · omega
        · nlinarith
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hgk_ne : (g : F) ^ k ≠ 1 := by
        intro h1
        have hg_ord : orderOf g = q - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            Fintype.card_units]
        have hgk_u : g ^ k = 1 := Units.ext (by simpa using h1)
        exact hndvd (hg_ord ▸ orderOf_dvd_of_pow_eq_one hgk_u)
      have hmul : (g : F) ^ k * ∑ x : F, x ^ k = ∑ x : F, x ^ k := by
        rw [Finset.mul_sum]
        have hbij : ∑ x : F, (g : F) ^ k * x ^ k = ∑ x : F, ((g : F) * x) ^ k := by
          refine Finset.sum_congr rfl fun x _ => (mul_pow (g : F) x k).symm
        rw [hbij]
        exact Equiv.sum_comp (Equiv.mulLeft₀ (g : F) g.ne_zero) (fun x : F => x ^ k)
      have h0 : ((g : F) ^ k - 1) * ∑ x : F, x ^ k = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hgk_ne)

lemma sum_eval_eq_neg_coeff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : F[X]) (hdeg : P.natDegree < 2 * (Fintype.card F - 1)) :
    (∑ x : F, P.eval x) = -P.coeff (Fintype.card F - 1) := by
  set q := Fintype.card F
  have hP : P = ∑ k ∈ range (P.natDegree + 1), C (P.coeff k) * X ^ k := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_range P)
  conv_lhs => rw [hP]
  simp_rw [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ range (P.natDegree + 1),
      (∑ x : F, P.coeff k * x ^ k) =
        if k = q - 1 then -P.coeff (q - 1) else 0 := by
    intro k hk
    rw [← Finset.mul_sum]
    have hkl : k < 2 * (q - 1) := by
      have := Finset.mem_range.mp hk
      omega
    rw [sum_pow_finiteField hkl]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · have hgt : P.natDegree < q - 1 := by
      rw [Finset.mem_range] at hm
      omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, neg_zero]

lemma coeff_legendre_pow {F : Type*} [CommRing F] (t : F) (m : ℕ) :
    ((X * (X - 1) * (X - C t) : F[X]) ^ m).coeff (2 * m) =
      (-1 : F) ^ m * ∑ k ∈ range (m + 1), ((m.choose k : F) ^ 2) * t ^ k := by
  have hsplit : (X * (X - 1) * (X - C t) : F[X]) ^ m =
      X ^ m * ((X - 1) ^ m * (X - C t) ^ m) := by
    rw [mul_pow, mul_pow, mul_assoc]
  rw [hsplit, show 2 * m = m + m by ring, coeff_X_pow_mul, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((X - 1 : F[X]) ^ m).coeff i * ((X - C t : F[X]) ^ m).coeff j) m]
  have h1 : ∀ a : F, ∀ k ≤ m,
      ((X - C a : F[X]) ^ m).coeff k = (m.choose k : F) * (-a) ^ (m - k) := by
    intro a k hk
    rw [sub_eq_add_neg, ← C_neg, add_pow, finsetSum_coeff]
    have ht : ∀ i ∈ range (m + 1),
        (X ^ i * (C (-a)) ^ (m - i) * (m.choose i : F[X])).coeff k =
          if k = i then (m.choose i : F) * (-a) ^ (m - i) else 0 := by
      intro i _
      rw [← C_pow, ← C_eq_natCast, mul_comm (X ^ i), mul_assoc, mul_comm (X ^ i), ← mul_assoc,
        ← C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc1 := h1 1 k hkm
  rw [map_one] at hc1
  have hc2 := h1 t (m - k) (Nat.sub_le m k)
  rw [hc1, hc2, Nat.sub_sub_self hkm, Nat.choose_symm hkm]
  have hpow : (-1 : F) ^ (m - k) * (-t) ^ k = (-1 : F) ^ m * t ^ k := by
    rw [show (-t : F) = (-1 : F) * t by ring, mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hkm]
  calc
    (m.choose k : F) * (-1 : F) ^ (m - k) * ((m.choose k : F) * (-t) ^ k)
        = (m.choose k : F) ^ 2 * ((-1 : F) ^ (m - k) * (-t) ^ k) := by ring
    _ = (-1 : F) ^ m * ((m.choose k : F) ^ 2 * t ^ k) := by rw [hpow]; ring

/-! ### Helper: Finset cardinality divisible by 4 via two commuting free involutions -/

lemma card_dvd_four_of_involutions {α : Type*} [DecidableEq α]
    (B : Finset α) (σ τ : α → α)
    (hσ_mem : ∀ P ∈ B, σ P ∈ B)
    (hτ_mem : ∀ P ∈ B, τ P ∈ B)
    (hσ2 : ∀ P ∈ B, σ (σ P) = P)
    (hτ2 : ∀ P ∈ B, τ (τ P) = P)
    (hστ : ∀ P ∈ B, σ (τ P) = τ (σ P))
    (hσ_ne : ∀ P ∈ B, σ P ≠ P)
    (hτ_ne : ∀ P ∈ B, τ P ≠ P)
    (hστ_ne : ∀ P ∈ B, σ (τ P) ≠ P) :
    4 ∣ B.card := by
  let orb : α → Finset α := fun P => {P, σ P, τ P, σ (τ P)}
  have horb_card : ∀ P ∈ B, (orb P).card = 4 := by
    intro P hP
    dsimp only [orb]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hσ_ne (τ P) (hτ_mem P hP) h.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hστ_ne P hP ?_, fun h => hτ_ne P hP ?_⟩
      · rw [← h, hσ2 P hP]
      · exact (((hσ2 P hP).symm.trans (congrArg σ h)).trans (hσ2 (τ P) (hτ_mem P hP))).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hσ_ne P hP).symm, (hτ_ne P hP).symm, (hστ_ne P hP).symm⟩
  have horb_sub : ∀ P ∈ B, orb P ⊆ B := by
    intro P hP Q hQ
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact hP
    · exact hσ_mem P hP
    · exact hτ_mem P hP
    · exact hσ_mem (τ P) (hτ_mem P hP)
  have horb_eq : ∀ P ∈ B, ∀ Q ∈ orb P, orb Q = orb P := by
    intro P hP Q hQ
    have hσP := hσ_mem P hP
    have hτP := hτ_mem P hP
    have hσ2P := hσ2 P hP
    have hτ2P := hτ2 P hP
    have hστP := hστ P hP
    have hτσP : τ (σ P) = σ (τ P) := hστP.symm
    have hστσ : σ (τ (σ P)) = τ P := by rw [hτσP, hσ2 (τ P) hτP]
    have hσττ : σ (τ (τ P)) = σ P := by rw [hτ2P]
    have hτστ : τ (σ (τ P)) = σ P := by rw [hστP, hτ2 (σ P) hσP]
    have hσστ : σ (σ (τ P)) = τ P := hσ2 (τ P) hτP
    have hστστ : σ (τ (σ (τ P))) = P := by rw [hτστ, hσ2P]
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · rfl
    · ext R
      simp only [orb, Finset.mem_insert, Finset.mem_singleton]
      rw [hσ2P, hστσ, hτσP]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    · ext R
      simp only [orb, Finset.mem_insert, Finset.mem_singleton]
      rw [hσττ, hτ2P]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    · ext R
      simp only [orb, Finset.mem_insert, Finset.mem_singleton]
      rw [hστστ, hσστ, hτστ]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  let O := B.image orb
  have hB_biUnion : B = O.biUnion id := by
    ext P
    simp only [O, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hP
      exact ⟨orb P, ⟨P, hP, rfl⟩, by simp [orb]⟩
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, hPQ⟩
      exact horb_sub Q hQ hPQ
  have hdisj : Set.PairwiseDisjoint (O : Set (Finset α)) id := by
    intro s hs t' ht' hne
    rcases Finset.mem_image.mp hs with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.mp ht' with ⟨Q, hQ, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro R hRP hRQ
    exact hne ((horb_eq P hP R hRP).symm.trans (horb_eq Q hQ R hRQ))
  have hcard_O : B.card = O.card * 4 := by
    conv_lhs => rw [hB_biUnion]
    rw [Finset.card_biUnion hdisj]
    have heach : ∀ s ∈ O, (id s).card = 4 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨P, hP, rfl⟩
      exact horb_card P hP
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  exact ⟨O.card, by linarith⟩

/-! ### Step 3: H_p has no root in ZMod p when p % 4 = 1 -/

lemma hassePoly_eval_ne_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (t : ZMod p) :
    (hassePoly p).eval t ≠ 0 := by
  intro ht0
  have hp_ge5 : 5 ≤ p := by
    have hpr := (Fact.out : p.Prime).two_le
    omega
  have hp2 : p ≠ 2 := by omega
  have h2z : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have ht_ne0 : t ≠ 0 := by
    intro h; subst h; rw [hassePoly_eval_zero] at ht0; exact one_ne_zero ht0
  have ht_ne1 : t ≠ 1 := by
    intro h; subst h; exact hassePoly_eval_one_ne_zero hp2 ht0
  set m := p / 2
  have h2m_nat : 2 * m = p - 1 := by omega
  set f : (ZMod p)[X] := X * (X - 1) * (X - C t)
  set S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 * (P.1 - 1) * (P.1 - t))
  have hfib : S.card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x)).card := by
    have hprod : S = (Finset.univ.sigma (fun x : ZMod p =>
        Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x))).map
        ⟨fun ⟨x, y⟩ => (x, y), fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by cases h; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, eval_mul, eval_sub, eval_X, eval_one, eval_C]
      exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨a, b⟩, h, hab⟩ => by cases hab; exact h⟩
    rw [hprod, Finset.card_map, Finset.card_sigma]
  have hS_cast : (S.card : ZMod p) = 0 := by
    rw [hfib, Nat.cast_sum]
    have heach : ∀ x : ZMod p,
        ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x)).card : ZMod p) =
          1 + (f.eval x) ^ m := by
      intro x
      have h := card_sq_eq_cast (F := ZMod p) hp2 (f.eval x)
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      have he : (Fintype.card (ZMod p) - 1) / 2 = m := by rw [hcard]; omega
      rwa [he] at h
    rw [Finset.sum_congr rfl (fun x _ => heach x), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_one, ZMod.natCast_self, zero_add]
    have hdeg_f : f.natDegree ≤ 3 := by
      have h1 : (X * (X - 1) : (ZMod p)[X]).natDegree ≤ 2 := by
        refine (natDegree_mul_le).trans ?_
        have : (X - 1 : (ZMod p)[X]).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (by simp)
        simp; omega
      refine (natDegree_mul_le).trans ?_
      have : (X - C t : (ZMod p)[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      omega
    have hdeg_fm : (f ^ m).natDegree < 2 * (Fintype.card (ZMod p) - 1) := by
      have hle : (f ^ m).natDegree ≤ m * f.natDegree := natDegree_pow_le
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      rw [hcard]
      have h3m : m * f.natDegree ≤ 3 * m := by
        calc
          m * f.natDegree ≤ m * 3 := Nat.mul_le_mul_left m hdeg_f
          _ = 3 * m := by ring
      omega
    have hsum_f : (∑ x : ZMod p, (f.eval x) ^ m) = -(f ^ m).coeff (p - 1) := by
      have h := sum_eval_eq_neg_coeff (F := ZMod p) (f ^ m) hdeg_fm
      have hcard : Fintype.card (ZMod p) = p := ZMod.card p
      simpa [hcard, eval_pow] using h
    rw [hsum_f, ← h2m_nat, coeff_legendre_pow t m]
    have hH_eval : ∑ k ∈ range (m + 1), ((m.choose k : ZMod p) ^ 2) * t ^ k =
        (hassePoly p).eval t := by
      unfold hassePoly
      simp [eval_finsetSum, eval_mul, eval_pow, eval_X, m]
    rw [hH_eval, ht0, mul_zero, neg_zero]
  have hp_dvd_S : p ∣ S.card := (ZMod.natCast_eq_zero_iff S.card p).mp hS_cast
  -- Partition S into the 3 points with y = 0 and Spos with y ≠ 0
  set S0 : Finset (ZMod p × ZMod p) := {(0, 0), (1, 0), (t, 0)}
  set Spos : Finset (ZMod p × ZMod p) := S.filter (fun P => P.2 ≠ 0)
  have hS0_card : S0.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact ht_ne1 (Prod.mk.inj h).1.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true, not_or]
      exact ⟨zero_ne_one, ht_ne0.symm⟩
  have hS_part : S = S0 ∪ Spos := by
    ext ⟨x, y⟩
    simp only [S, S0, Spos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro heq
      by_cases hy : y = 0
      · left
        subst hy
        have h0 : x * (x - 1) * (x - t) = 0 := by linear_combination -heq
        rcases mul_eq_zero.mp h0 with h01 | h2
        · rcases mul_eq_zero.mp h01 with rfl | h1
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨sub_eq_zero.mp h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨sub_eq_zero.mp h2, rfl⟩)
      · exact Or.inr ⟨heq, hy⟩
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨heq, _⟩)
      · simp
      · simp
      · simp
      · exact heq
  have hS_disj : Disjoint S0 Spos := by
    rw [Finset.disjoint_left]
    intro P hP0 hPp
    have hy : P.2 ≠ 0 := (Finset.mem_filter.mp hPp).2
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hP0
    rcases hP0 with rfl | rfl | rfl <;> exact hy rfl
  have hS_card_eq : S.card = 3 + Spos.card := by
    rw [hS_part, Finset.card_union_of_disjoint hS_disj, hS0_card]
  have hS_lt : S.card < 2 * p := by
    have hle2 : ∀ x : ZMod p,
        (Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x)).card ≤ 2 := by
      intro x
      by_cases hsq : ∃ y₀ : ZMod p, y₀ ^ 2 = f.eval x
      · rcases hsq with ⟨y₀, hy₀⟩
        have hsub : Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x) ⊆ {y₀, -y₀} := by
          intro y hy
          have hye : y ^ 2 = y₀ ^ 2 := (Finset.mem_filter.mp hy).2.trans hy₀.symm
          simpa [sq_eq_sq_iff_eq_or_eq_neg] using hye
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · push Not at hsq
        have hempty : Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro y _; exact hsq y
        rw [hempty, Finset.card_empty]; omega
    have h0_card : (Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval 0)).card = 1 := by
      have hf0 : f.eval 0 = 0 := by simp [f]
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval 0) = {0} := by
        ext y; simp [hf0]
      rw [hf, Finset.card_singleton]
    rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h0_card]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        (Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x)).card ≤ 2 * (p - 1) := by
      calc
        _ ≤ ∑ _x ∈ Finset.univ.erase (0 : ZMod p), 2 := Finset.sum_le_sum fun x _ => hle2 x
        _ = (Finset.univ.erase (0 : ZMod p)).card * 2 := by simp
        _ = (p - 1) * 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
        _ = 2 * (p - 1) := by ring
    omega
  have hS_eq_p : S.card = p := by
    rcases hp_dvd_S with ⟨c, hc⟩
    have hc1 : c = 1 := by nlinarith
    rw [hc, hc1, mul_one]
  -- Split Spos into A (x^2 = t) and B (x^2 ≠ t)
  set A : Finset (ZMod p × ZMod p) := Spos.filter (fun P => P.1 ^ 2 = t)
  set B : Finset (ZMod p × ZMod p) := Spos.filter (fun P => P.1 ^ 2 ≠ t)
  have hSpos_card : Spos.card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext P
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro P hA hB
      exact (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
  have h4_A : 4 ∣ A.card := by
    by_cases htsq : ∃ u : ZMod p, u ^ 2 = t
    · rcases htsq with ⟨u, hu⟩
      have hu0 : u ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hu; exact ht_ne0 hu.symm
      have hu1 : u ≠ 1 := by intro h; rw [h, one_pow] at hu; exact ht_ne1 hu.symm
      have hum1 : u ≠ -1 := by intro h; rw [h, neg_one_sq] at hu; exact ht_ne1 hu.symm
      have hi_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      rcases hi_sq with ⟨i, hi⟩
      have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
      have hi0 : i ≠ 0 := by
        intro h; rw [h, zero_pow two_ne_zero] at hi2
        exact one_ne_zero (neg_eq_zero.mp hi2.symm)
      set y1 : ZMod p := i * u * (u - 1)
      set y2 : ZMod p := i * (-u) * (-u - 1)
      have hy1_ne : y1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hi0 hu0) (sub_ne_zero.mpr hu1)
      have hy2_ne : y2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hi0 (neg_ne_zero.mpr hu0))
          (by intro h; exact hum1 (by linear_combination -h))
      have hy1_sq : y1 ^ 2 = u * (u - 1) * (u - t) := by
        rw [← hu]
        calc
          (i * u * (u - 1)) ^ 2 = i ^ 2 * u ^ 2 * (u - 1) ^ 2 := by ring
          _ = (-1) * u ^ 2 * (u - 1) ^ 2 := by rw [hi2]
          _ = u * (u - 1) * (u - u ^ 2) := by ring
      have hy2_sq : y2 ^ 2 = (-u) * (-u - 1) * (-u - t) := by
        rw [← hu]
        calc
          (i * (-u) * (-u - 1)) ^ 2 = i ^ 2 * u ^ 2 * (-u - 1) ^ 2 := by ring
          _ = (-1) * u ^ 2 * (-u - 1) ^ 2 := by rw [hi2]
          _ = (-u) * (-u - 1) * (-u - u ^ 2) := by ring
      have hA_eq : A = {(u, y1), (u, -y1), (-u, y2), (-u, -y2)} := by
        ext ⟨x, y⟩
        simp only [A, Spos, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨heq, _⟩, hx2⟩
          have hx_or : x = u ∨ x = -u := sq_eq_sq_iff_eq_or_eq_neg.mp (hx2.trans hu.symm)
          rcases hx_or with rfl | rfl
          · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq.trans hy1_sq.symm) with rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq.trans hy2_sq.symm) with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hy1_sq, hy1_ne⟩, hu⟩
          · exact ⟨⟨by rw [neg_sq]; exact hy1_sq, neg_ne_zero.mpr hy1_ne⟩, hu⟩
          · exact ⟨⟨hy2_sq, hy2_ne⟩, by rw [neg_sq]; exact hu⟩
          · exact ⟨⟨by rw [neg_sq]; exact hy2_sq, neg_ne_zero.mpr hy2_ne⟩, by rw [neg_sq]; exact hu⟩
      have hu_ne_neg : u ≠ -u := by
        intro h; exact (mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * u = 0)).elim h2z hu0
      have hy1_ne_neg : y1 ≠ -y1 := by
        intro h; exact (mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * y1 = 0)).elim h2z hy1_ne
      have hy2_ne_neg : y2 ≠ -y2 := by
        intro h; exact (mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * y2 = 0)).elim h2z hy2_ne
      rw [hA_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hy2_ne_neg (Prod.mk.inj h).2
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hu_ne_neg h.1, fun h => hu_ne_neg h.1⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hy1_ne_neg h.2, fun h => hu_ne_neg h.1, fun h => hu_ne_neg h.1⟩
    · push Not at htsq
      have hA_empty : A = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro P _
        exact htsq P.1
      rw [hA_empty, Finset.card_empty]
      exact dvd_zero 4
  have h4_B : 4 ∣ B.card := by
    let σ : ZMod p × ZMod p → ZMod p × ZMod p := fun P => (P.1, -P.2)
    let τ : ZMod p × ZMod p → ZMod p × ZMod p := fun P => (t / P.1, -t * P.2 / P.1 ^ 2)
    have hB_mem : ∀ P, P ∈ B ↔
        (P.2 ^ 2 = P.1 * (P.1 - 1) * (P.1 - t) ∧ P.2 ≠ 0) ∧ P.1 ^ 2 ≠ t := by
      intro P
      simp [B, Spos, S]
    have hB_x0 : ∀ P ∈ B, P.1 ≠ 0 := by
      intro P hP hx0
      rcases (hB_mem P).mp hP with ⟨⟨heq, hy0⟩, _⟩
      rw [hx0, zero_mul, zero_mul] at heq
      exact hy0 (sq_eq_zero_iff.mp heq)
    apply card_dvd_four_of_involutions B σ τ
    · intro P hP
      rcases (hB_mem P).mp hP with ⟨⟨heq, hy0⟩, hx2⟩
      exact (hB_mem (σ P)).mpr ⟨⟨by simp only [σ]; rw [neg_sq]; exact heq,
        neg_ne_zero.mpr hy0⟩, hx2⟩
    · intro P hP
      rcases (hB_mem P).mp hP with ⟨⟨heq, hy0⟩, hx2⟩
      have hx0 : P.1 ≠ 0 := hB_x0 P hP
      refine (hB_mem (τ P)).mpr ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [τ]; rw [div_pow, mul_pow, neg_sq, heq]; field_simp [hx0]; ring
      · simp only [τ]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht_ne0) hy0) (pow_ne_zero 2 hx0)
      · intro hsq
        apply hx2
        simp only [τ, div_pow] at hsq
        have h1 : t ^ 2 = t * P.1 ^ 2 := (div_eq_iff (pow_ne_zero 2 hx0)).mp hsq
        exact (mul_left_cancel₀ ht_ne0 (by linear_combination -h1.symm)).symm
    · intro ⟨x, y⟩ _; simp [σ]
    · intro P hP
      have hx0 : P.1 ≠ 0 := hB_x0 P hP
      ext
      · simp only [τ]; field_simp [hx0, ht_ne0]
      · simp only [τ]; field_simp [hx0, ht_ne0]
    · intro ⟨x, y⟩ _; simp only [σ, τ, Prod.mk.injEq, true_and]; ring
    · intro P hP h
      rcases (hB_mem P).mp hP with ⟨⟨_, hy0⟩, _⟩
      have hy : -P.2 = P.2 := congrArg Prod.snd h
      exact (mul_eq_zero.mp (by linear_combination -hy : (2 : ZMod p) * P.2 = 0)).elim h2z hy0
    · intro P hP h
      rcases (hB_mem P).mp hP with ⟨_, hx2⟩
      have hx0 : P.1 ≠ 0 := hB_x0 P hP
      have hx : t / P.1 = P.1 := congrArg Prod.fst h
      exact hx2 (by linear_combination -((div_eq_iff hx0).mp hx))
    · intro P hP h
      rcases (hB_mem P).mp hP with ⟨_, hx2⟩
      have hx0 : P.1 ≠ 0 := hB_x0 P hP
      have hx : t / P.1 = P.1 := congrArg Prod.fst h
      exact hx2 (by linear_combination -((div_eq_iff hx0).mp hx))
  have h4_Spos : 4 ∣ Spos.card := by
    rw [hSpos_card]
    exact dvd_add h4_A h4_B
  omega

lemma isCoprime_deuringPoly_X_pow_sub_X {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    IsCoprime (deuringPoly p) (X ^ p - X) := by
  have hp2 : p ≠ 2 := by
    have := (Fact.out : p.Prime).two_le; omega
  have h1lt : 1 < p := (Fact.out : p.Prime).one_lt
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast h1lt
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa [ZMod.card p] using (FiniteField.roots_X_pow_card_sub_X (ZMod p))
  have hcard : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_univ, ZMod.card p,
      FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) h1lt]
  have hsplit : (X ^ p - X : (ZMod p)[X]) = ∏ a : ZMod p, (X - C a) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
    rw [← hprod, hroots]
    rfl
  rw [hsplit]
  refine IsCoprime.prod_right fun a _ => ?_
  have hev_ne : (deuringPoly p).eval a ≠ 0 := by
    by_cases ha : a = 0
    · subst ha; exact deuringPoly_eval_zero_ne_zero hp2
    · have h := aeval_deuringPoly_eq (K := ZMod p) hp2 ha
      have haev : ∀ P : (ZMod p)[X], ∀ x : ZMod p, aeval x P = P.eval x := fun P x => by
        rw [aeval_def, Algebra.algebraMap_self, eval₂_id]
      rw [haev, haev] at h
      rw [h]
      exact mul_ne_zero (pow_ne_zero _ ha) (hassePoly_eval_ne_zero hp4 (16 / a))
  exact ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
    (fun hd => hev_ne (dvd_iff_isRoot.mp hd))).symm



open Polynomial Finset WeierstrassCurve
open scoped Classical

/-! ### Module B: Trivial geometric p-torsion on supersingular Legendre curves -/

def legendreCurve {R : Type*} [CommRing R] (t : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(1 + t)
  a₃ := 0
  a₄ := t
  a₆ := 0

lemma legendreCurve_equation_iff {F : Type*} [Field F] (t x y : F) :
    (legendreCurve t).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - t) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + -(1 + t) * x ^ 2 + t * x + 0 ↔ _
  constructor <;> intro h <;> linear_combination h

lemma legendreCurve_nonsingular_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {t : F} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (x y : F) :
    (legendreCurve t).toAffine.Nonsingular x y ↔ y ^ 2 = x * (x - 1) * (x - t) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, legendreCurve_equation_iff]
  refine ⟨fun h => h.1, fun heq => ⟨heq, ?_⟩⟩
  change (0 * y ≠ 3 * x ^ 2 + 2 * -(1 + t) * x + t) ∨ (y ≠ -y - 0 * x - 0)
  by_cases hy : y = 0
  · left
    subst hy
    have h0 : x * (x - 1) * (x - t) = 0 := by linear_combination -heq
    intro hdx
    have hdx' : 3 * x ^ 2 - 2 * (1 + t) * x + t = 0 := by linear_combination -hdx
    rcases mul_eq_zero.mp h0 with h01 | hx_t
    · rcases mul_eq_zero.mp h01 with rfl | hx_1
      · apply ht0; linear_combination hdx'
      · have hx1 : x = 1 := sub_eq_zero.mp hx_1
        rw [hx1] at hdx'
        apply ht1
        linear_combination -hdx'
    · have hxt : x = t := sub_eq_zero.mp hx_t
      rw [hxt] at hdx'
      have hfac : t * (t - 1) = 0 := by linear_combination hdx'
      rcases mul_eq_zero.mp hfac with rfl | h1
      · exact ht0 rfl
      · exact ht1 (sub_eq_zero.mp h1)
  · right
    intro hy'
    have h2y : (2 : F) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp h2y).elim h2 hy

lemma sum_pow_char_poly {F : Type*} [CommRing F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F[X]) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

lemma coeff_pow_char {F : Type*} [CommRing F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (Q : F[X]) (k : ℕ) :
    (Q ^ p).coeff k = if p ∣ k then (Q.coeff (k / p)) ^ p else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hQ : Q = ∑ i ∈ range (Q.natDegree + 1), C (Q.coeff i) * X ^ i := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_range Q)
  conv_lhs => rw [hQ]
  rw [sum_pow_char_poly, finsetSum_coeff]
  have hterm : ∀ i ∈ range (Q.natDegree + 1),
      ((C (Q.coeff i) * X ^ i) ^ p).coeff k =
        if k = i * p then (Q.coeff i) ^ p else 0 := by
    intro i _
    rw [mul_pow, ← C_pow, ← pow_mul, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hdvd : p ∣ k
  · rw [if_pos hdvd]
    rcases hdvd with ⟨m, rfl⟩
    have hdiv : p * m / p = m := Nat.mul_div_cancel_left m hp_pos
    rw [hdiv]
    have hiff : ∀ i ∈ range (Q.natDegree + 1),
        (if p * m = i * p then (Q.coeff i) ^ p else 0) =
          if m = i then (Q.coeff i) ^ p else 0 := by
      intro i _
      have heq : p * m = i * p ↔ m = i := by
        rw [mul_comm p m]
        exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hp_pos h.symm |>.symm, fun h => by rw [h]⟩
      simp [heq]
    rw [Finset.sum_congr rfl hiff, Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · have hgt : Q.natDegree < m := by
        rw [Finset.mem_range] at hm; omega
      rw [coeff_eq_zero_of_natDegree_lt hgt, zero_pow (Fact.out : p.Prime).ne_zero]
  · rw [if_neg hdvd]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro heq
    exact hdvd ⟨i, by linarith⟩

lemma coeff_mul_pow_char_eq_zero {F : Type*} [CommRing F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (g Q : F[X]) (hg_deg : g.natDegree ≤ 2 * p - 2) (hg_coeff : g.coeff (p - 1) = 0)
    {r : ℕ} (hr : 1 ≤ r) :
    (g * Q ^ p).coeff (p ^ r - 1) = 0 := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hab : x.1 + x.2 = p ^ r - 1 := HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases ha_gt : g.natDegree < x.1
  · rw [coeff_eq_zero_of_natDegree_lt ha_gt, zero_mul]
  · have ha_le : x.1 ≤ 2 * p - 2 := le_trans (Nat.not_lt.mp ha_gt) hg_deg
    rw [coeff_pow_char]
    split_ifs with hdvd
    · have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
      have hp_dvd_pr : p ∣ p ^ r := dvd_pow_self p (by omega)
      have hsum : x.1 + 1 + x.2 = p ^ r := by omega
      have hp_dvd_a1 : p ∣ x.1 + 1 := by
        have hsub : x.1 + 1 = p ^ r - x.2 := by omega
        rw [hsub]
        exact Nat.dvd_sub hp_dvd_pr hdvd
      rcases hp_dvd_a1 with ⟨c, hc⟩
      have hlt : x.1 + 1 < 2 * p := by omega
      have hc1 : c = 1 := by nlinarith
      rw [hc1, mul_one] at hc
      have ha_eq : x.1 = p - 1 := by omega
      rw [ha_eq, hg_coeff, zero_mul]
    · rw [mul_zero]

lemma legendre_no_p_torsion_finiteField
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p)
    (hcard_sq : ∀ c : F, ((Finset.univ.filter (fun y : F => y ^ 2 = c)).card : F) =
      1 + c ^ ((Fintype.card F - 1) / 2))
    (hsum_eval : ∀ P : F[X], P.natDegree < 2 * (Fintype.card F - 1) →
      (∑ x : F, P.eval x) = -P.coeff (Fintype.card F - 1))
    (hcoeff_leg : ∀ (t : F) (m : ℕ),
      ((X * (X - 1) * (X - C t) : F[X]) ^ m).coeff (2 * m) =
        (-1 : F) ^ m * ∑ k ∈ range (m + 1), ((m.choose k : F) ^ 2) * t ^ k)
    {t : F} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (htH : ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : F) ^ 2 * t ^ k = 0)
    (P : (legendreCurve t).toAffine.Point) (hP : p • P = 0) :
    P = 0 := by
  have hp2 : p ≠ 2 := by omega
  have h2F : (2 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  obtain ⟨r, _, hq_eq⟩ := FiniteField.card F p
  set q := Fintype.card F
  have hq_nat : q = p ^ (r : ℕ) := hq_eq
  have hr1 : 1 ≤ (r : ℕ) := r.pos
  have hodd_p : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have hodd_q : q % 2 = 1 := by
    rw [hq_nat, Nat.pow_mod, hodd_p, one_pow]; decide
  have hq_ge5 : 5 ≤ q := by
    calc
      5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (r : ℕ) := Nat.pow_le_pow_right (by omega) hr1
      _ = q := hq_nat.symm
  let S : Finset (F × F) :=
    Finset.univ.filter (fun P : F × F => P.2 ^ 2 = P.1 * (P.1 - 1) * (P.1 - t))
  let equivPt : (legendreCurve t).toAffine.Point ≃ Option { z : F × F // z ∈ S } :=
    { toFun := fun Q => match Q with
        | .zero => none
        | .some x y h =>
          some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (legendreCurve_nonsingular_iff h2F ht0 ht1 x y).mp h⟩⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨⟨x, y⟩, h⟩ =>
          .some x y ((legendreCurve_nonsingular_iff h2F ht0 ht1 x y).mpr
            (Finset.mem_filter.mp h).2)
      left_inv := fun Q => by cases Q <;> rfl
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some z => rcases z with ⟨⟨x, y⟩, h⟩; rfl }
  let : Fintype (legendreCurve t).toAffine.Point := Fintype.ofEquiv _ equivPt.symm
  have hcard_pts : Fintype.card (legendreCurve t).toAffine.Point = 1 + S.card := by
    rw [Fintype.card_congr equivPt, Fintype.card_option, Fintype.card_coe, add_comm]
  set f : F[X] := X * (X - 1) * (X - C t)
  have hfib : S.card = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 2 = f.eval x)).card := by
    have hprod : S = (Finset.univ.sigma (fun x : F =>
        Finset.univ.filter (fun y : F => y ^ 2 = f.eval x))).map
        ⟨fun ⟨x, y⟩ => (x, y), fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by cases h; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, eval_mul, eval_sub, eval_X, eval_one, eval_C]
      exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨a, b⟩, h, hab⟩ => by cases hab; exact h⟩
    rw [hprod, Finset.card_map, Finset.card_sigma]
  have hcard_zero : (q : F) = 0 := by
    rw [hq_nat, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (by omega)]
  have hS_cast : (S.card : F) = 0 := by
    rw [hfib, Nat.cast_sum]
    rw [Finset.sum_congr rfl (fun x _ => hcard_sq (f.eval x)), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_zero, zero_add]
    set e := (q - 1) / 2
    have hdeg_f : f.natDegree ≤ 3 := by
      have h1 : (X * (X - 1) : F[X]).natDegree ≤ 2 := by
        refine (natDegree_mul_le).trans ?_
        have : (X - 1 : F[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
        simp; omega
      refine (natDegree_mul_le).trans ?_
      have : (X - C t : F[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      omega
    have hdeg_fe : (f ^ e).natDegree < 2 * (q - 1) := by
      have hle : (f ^ e).natDegree ≤ e * f.natDegree := natDegree_pow_le
      have h3e : e * f.natDegree ≤ 3 * e := by
        calc
          e * f.natDegree ≤ e * 3 := Nat.mul_le_mul_left e hdeg_f
          _ = 3 * e := by ring
      omega
    have hsum_f : (∑ x : F, (f.eval x) ^ e) = -(f ^ e).coeff (q - 1) := by
      simpa [eval_pow] using hsum_eval (f ^ e) hdeg_fe
    rw [hsum_f]
    -- Write e = (p / 2) + p * N so f^e = f^(p/2) * (f^N)^p
    set m := p / 2
    set N := (p ^ ((r : ℕ) - 1) - 1) / 2
    have hpr_odd : p ^ ((r : ℕ) - 1) % 2 = 1 := by
      rw [Nat.pow_mod, hodd_p, one_pow]; decide
    have hpr_pos : 1 ≤ p ^ ((r : ℕ) - 1) := Nat.one_le_pow _ p (by omega)
    have hpr_mul : p * p ^ ((r : ℕ) - 1) = p ^ (r : ℕ) := by
      rw [← pow_succ', Nat.sub_add_cancel hr1]
    have he_eq : e = m + p * N := by
      have h2m : 2 * m = p - 1 := by omega
      have h2N : 2 * N = p ^ ((r : ℕ) - 1) - 1 := by omega
      have h2e : 2 * e = p ^ (r : ℕ) - 1 := by omega
      have h2rhs : 2 * (m + p * N) = p ^ (r : ℕ) - 1 := by
        calc
          2 * (m + p * N) = 2 * m + p * (2 * N) := by ring
          _ = (p - 1) + p * (p ^ ((r : ℕ) - 1) - 1) := by rw [h2m, h2N]
          _ = p * p ^ ((r : ℕ) - 1) - 1 := by
            have hdist : p * (p ^ ((r : ℕ) - 1) - 1) + p = p * p ^ ((r : ℕ) - 1) := by
              rw [← mul_add_one, Nat.sub_add_cancel hpr_pos]
            omega
          _ = p ^ (r : ℕ) - 1 := by rw [hpr_mul]
      omega
    have hfe_split : f ^ e = f ^ m * (f ^ N) ^ p := by
      rw [he_eq, pow_add, pow_mul']
    have hdeg_fm : (f ^ m).natDegree ≤ 2 * p - 2 := by
      have hle : (f ^ m).natDegree ≤ m * f.natDegree := natDegree_pow_le
      have h3m : m * f.natDegree ≤ 3 * m := by
        calc
          m * f.natDegree ≤ m * 3 := Nat.mul_le_mul_left m hdeg_f
          _ = 3 * m := by ring
      omega
    have hcoeff_fm : (f ^ m).coeff (p - 1) = 0 := by
      have h2m : 2 * m = p - 1 := by omega
      rw [← h2m, hcoeff_leg t m, htH, mul_zero]
    rw [hfe_split, hq_nat, coeff_mul_pow_char_eq_zero (f ^ m) (f ^ N) hdeg_fm hcoeff_fm hr1,
      neg_zero]
  have hp_ndvd : ¬(p ∣ Fintype.card (legendreCurve t).toAffine.Point) := by
    intro hd
    have hc0 : (Fintype.card (legendreCurve t).toAffine.Point : F) = 0 :=
      (CharP.cast_eq_zero_iff F p _).mpr hd
    rw [hcard_pts, Nat.cast_add, Nat.cast_one, hS_cast, add_zero] at hc0
    exact one_ne_zero hc0
  by_contra hP_ne
  have hord_dvd_p : addOrderOf P ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hP
  have hord_ne1 : addOrderOf P ≠ 1 := by
    intro h1
    have hz := addOrderOf_nsmul_eq_zero P
    rw [h1, one_nsmul] at hz
    exact hP_ne hz
  have hord_eq : addOrderOf P = p :=
    ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hord_dvd_p).resolve_left hord_ne1
  have hord_dvd_card : addOrderOf P ∣ Fintype.card (legendreCurve t).toAffine.Point :=
    addOrderOf_dvd_card
  rw [hord_eq] at hord_dvd_card
  exact hp_ndvd hord_dvd_card

lemma heq_point_some {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve.Affine K} (hW : W₁ = W₂)
    {x₁ y₁ x₂ y₂ : K} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : W₁.Nonsingular x₁ y₁) (h₂ : W₂.Nonsingular x₂ y₂) :
    HEq (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)
        (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  subst hW hx hy; rfl

lemma legendre_no_p_torsion_algClosure
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hcard_sq : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F p] (c : F),
      ((Finset.univ.filter (fun y : F => y ^ 2 = c)).card : F) =
        1 + c ^ ((Fintype.card F - 1) / 2))
    (hsum_eval : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (P : F[X]),
      P.natDegree < 2 * (Fintype.card F - 1) →
        (∑ x : F, P.eval x) = -P.coeff (Fintype.card F - 1))
    (hcoeff_leg : ∀ {F : Type} [Field F] (t : F) (m : ℕ),
      ((X * (X - 1) * (X - C t) : F[X]) ^ m).coeff (2 * m) =
        (-1 : F) ^ m * ∑ k ∈ range (m + 1), ((m.choose k : F) ^ 2) * t ^ k)
    {t : AlgebraicClosure (ZMod p)} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (htH : ∑ k ∈ range (p / 2 + 1),
      ((p / 2).choose k : AlgebraicClosure (ZMod p)) ^ 2 * t ^ k = 0)
    (P : (legendreCurve t).toAffine.Point) (hP : p • P = 0) :
    P = 0 := by
  cases P with
  | zero => rfl
  | some x₀ y₀ h₀ =>
    exfalso
    let K := AlgebraicClosure (ZMod p)
    let S : Set K := {t, x₀, y₀}
    let F : IntermediateField (ZMod p) K := IntermediateField.adjoin (ZMod p) S
    have hS_fin : S.Finite := by simp [S]
    have : Finite S := hS_fin.to_subtype
    have hS_int : ∀ z ∈ S, IsIntegral (ZMod p) z := fun z _ =>
      Algebra.IsIntegral.isIntegral z
    have : FiniteDimensional (ZMod p) F :=
      IntermediateField.finiteDimensional_adjoin hS_int
    have : Finite F := Module.finite_of_finite (ZMod p)
    let : Fintype F := Fintype.ofFinite F
    have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
    let tF : F := ⟨t, IntermediateField.subset_adjoin (ZMod p) S (by simp [S])⟩
    let xF : F := ⟨x₀, IntermediateField.subset_adjoin (ZMod p) S (by simp [S])⟩
    let yF : F := ⟨y₀, IntermediateField.subset_adjoin (ZMod p) S (by simp [S])⟩
    have htF0 : tF ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
    have htF1 : tF ≠ 1 := fun h => ht1 (congrArg Subtype.val h)
    have htFH : ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : F) ^ 2 * tF ^ k = 0 := by
      apply Subtype.ext
      have hcast : (((∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : F) ^ 2 * tF ^ k : F) : K)) =
          ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : K) ^ 2 * t ^ k := by
        change F.val _ = _
        simp [map_sum, map_mul, map_pow, tF]
      rw [hcast, htH]
      rfl
    have h2K : (2 : K) ≠ 0 := by
      have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
      intro h
      have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by decide) hd
      omega
    have h2F : (2 : F) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by decide) hd
      omega
    have heqK : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - t) :=
      (legendreCurve_nonsingular_iff h2K ht0 ht1 x₀ y₀).mp h₀
    have heqF : yF ^ 2 = xF * (xF - 1) * (xF - tF) := by
      apply Subtype.ext
      change (yF : K) ^ 2 = (xF : K) * ((xF : K) - 1) * ((xF : K) - (tF : K))
      exact heqK
    have h₀F : (legendreCurve tF).toAffine.Nonsingular xF yF :=
      (legendreCurve_nonsingular_iff h2F htF0 htF1 xF yF).mpr heqF
    have hbc : (legendreCurve tF).toAffine.baseChange K = (legendreCurve t).toAffine := by
      ext
      · simp [legendreCurve]
      · simp [legendreCurve, tF]
      · simp [legendreCurve]
      · simp [legendreCurve, tF]
      · simp [legendreCurve]
    have hbcF : (legendreCurve tF).toAffine.baseChange F = (legendreCurve tF).toAffine := by
      ext <;> simp [legendreCurve]
    let PF : ((legendreCurve tF).toAffine.baseChange F).Point :=
      WeierstrassCurve.Affine.Point.some xF yF (hbcF.symm ▸ h₀F)
    have hmap_p : WeierstrassCurve.Affine.Point.baseChange F K (p • PF) = 0 := by
      rw [map_nsmul]
      have hcast_pt : ∀ (W₁ W₂ : WeierstrassCurve.Affine K) (heq : W₁ = W₂)
          (Q : W₁.Point) (Q' : W₂.Point),
          HEq Q Q' → p • Q' = 0 → p • Q = 0 := by
        intro W₁ W₂ heq Q Q' hQ hQ'
        subst heq
        cases hQ
        exact hQ'
      refine hcast_pt _ _ hbc _ (WeierstrassCurve.Affine.Point.some x₀ y₀ h₀) ?_ hP
      exact heq_point_some hbc rfl rfl _ h₀
    have hPF0 : p • PF = 0 :=
      WeierstrassCurve.Affine.Point.map_injective (Algebra.ofId F K) (by simpa using hmap_p)
    have hPF_eq : p • (WeierstrassCurve.Affine.Point.some xF yF h₀F :
        (legendreCurve tF).toAffine.Point) = 0 := by
      have htr : ∀ (W₁ W₂ : WeierstrassCurve.Affine F) (heq : W₁ = W₂)
          (Q : W₁.Point) (Q' : W₂.Point),
          HEq Q Q' → p • Q = 0 → p • Q' = 0 := by
        intro W₁ W₂ heq Q Q' hQ hQ0
        subst heq
        cases hQ
        exact hQ0
      exact htr _ _ hbcF PF _ (heq_point_some hbcF rfl rfl _ h₀F) hPF0
    have hzero := legendre_no_p_torsion_finiteField hp5
      (fun c => hcard_sq c) (fun P hd => hsum_eval P hd) (fun t' m => hcoeff_leg t' m)
      htF0 htF1 htFH _ hPF_eq
    exact WeierstrassCurve.Affine.Point.some_ne_zero h₀F hzero



open WeierstrassCurve Polynomial

/-! ### Part C1: Short-Weierstrass vc1Hom and division-polynomial strong induction in char ≠ 2
Adapted from https://github.com/lefttosolve2/open-math-agents/pull/382173 (Credit: @yhay81)
to work over any field K with (2 : K) ≠ 0 and arbitrary torsion-avoidance bound N. -/

section ShortChange

variable {K : Type*} [Field K]

lemma vc1_equation_iff (W : WeierstrassCurve K) (r s t x y : K) :
    (VariableChange.mk 1 r s t • W).toAffine.Equation (x - r) (y - s * (x - r) - t) ↔
      W.toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  have h :
      (y - s * (x - r) - t) ^ 2 + (W.a₁ + 2 * s) * (x - r) * (y - s * (x - r) - t) +
          (W.a₃ + r * W.a₁ + 2 * t) * (y - s * (x - r) - t) -
          ((x - r) ^ 3 + (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) * (x - r) ^ 2 +
            (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) *
              (x - r) +
            (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁)) =
        y ^ 2 + W.a₁ * x * y + W.a₃ * y -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by ring
  rw [h]

lemma vc1_nonsingular_iff (W : WeierstrassCurve K) (r s t x y : K) :
    (VariableChange.mk 1 r s t • W).toAffine.Nonsingular (x - r) (y - s * (x - r) - t) ↔
      W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff, Affine.nonsingular_iff, vc1_equation_iff]
  refine and_congr_right fun _ => ?_
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    inv_one, Units.val_one, one_pow, one_mul]
  have hX :
      (W.a₁ + 2 * s) * (y - s * (x - r) - t) -
          (3 * (x - r) ^ 2 + 2 * (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) * (x - r) +
            (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t)) =
        (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) +
          s * (2 * y + W.a₁ * x + W.a₃) := by ring
  have hY :
      2 * (y - s * (x - r) - t) + (W.a₁ + 2 * s) * (x - r) + (W.a₃ + r * W.a₁ + 2 * t) =
        2 * y + W.a₁ * x + W.a₃ := by ring
  have hsub2 : ∀ y' a₁' x' a₃' : K, y' ≠ -y' - a₁' * x' - a₃' ↔ 2 * y' + a₁' * x' + a₃' ≠ 0 := by
    intro y' a₁' x' a₃'
    rw [ne_eq, ne_eq, not_iff_not]
    constructor <;> intro h <;> linear_combination h
  rw [← sub_ne_zero, hsub2, show ∀ a b : K, (a ≠ b) ↔ a - b ≠ 0 from fun _ _ => sub_ne_zero.symm, hsub2]
  have ha1 : W.toAffine.a₁ = W.a₁ := rfl
  have ha2 : W.toAffine.a₂ = W.a₂ := rfl
  have ha3 : W.toAffine.a₃ = W.a₃ := rfl
  have ha4 : W.toAffine.a₄ = W.a₄ := rfl
  rw [sub_zero, ha1, ha2, ha3, ha4]
  constructor
  · rintro (h | h)
    · by_contra hc
      push Not at hc
      apply h
      linear_combination hX + hc.1 + s * hc.2
    · exact Or.inr (fun hy => h (by linear_combination hY + hy))
  · rintro (h | h)
    · by_cases hy : 2 * y + W.a₁ * x + W.a₃ = 0
      · exact Or.inl (fun hx => h (by linear_combination -hX + hx - s * hy))
      · exact Or.inr (fun hy' => hy (by linear_combination -hY + hy'))
    · exact Or.inr (fun hy' => h (by linear_combination -hY + hy'))

lemma vc1_negY (W : WeierstrassCurve K) (r s t x y : K) :
    (VariableChange.mk 1 r s t • W).toAffine.negY (x - r) (y - s * (x - r) - t) =
      W.toAffine.negY x y - s * (x - r) - t := by
  simp only [Affine.negY, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

lemma vc1_slope [DecidableEq K] (W : WeierstrassCurve K) (r s t x₁ x₂ y₁ y₂ : K)
    (he₁ : W.toAffine.Equation x₁ y₁) (he₂ : W.toAffine.Equation x₂ y₂) :
    (VariableChange.mk 1 r s t • W).toAffine.slope (x₁ - r) (x₂ - r)
        (y₁ - s * (x₁ - r) - t) (y₂ - s * (x₂ - r) - t) =
      if x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ then 0 else W.toAffine.slope x₁ x₂ y₁ y₂ - s := by
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = W.toAffine.negY x₁ y₂
    · have hy' : y₁ - s * (x₁ - r) - t =
          (VariableChange.mk 1 r s t • W).toAffine.negY (x₁ - r) (y₂ - s * (x₁ - r) - t) := by
        rw [vc1_negY, hy]
      rw [Affine.slope_of_Y_eq rfl hy', if_pos (And.intro rfl hy)]
    · have hy_eq : y₁ = y₂ := by
        rw [Affine.equation_iff] at he₁ he₂
        have hfac : (y₁ - y₂) * (y₁ - W.toAffine.negY x₁ y₂) = 0 := by
          simp only [Affine.negY]
          linear_combination he₁ - he₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy))
      subst hy_eq
      have hyne : y₁ - s * (x₁ - r) - t ≠
          -(y₁ - s * (x₁ - r) - t) - (W.a₁ + 2 * s) * (x₁ - r) - (W.a₃ + r * W.a₁ + 2 * t) := by
        intro h; apply hy; simp only [Affine.negY]; linear_combination h
      have hyne0 : y₁ ≠ -y₁ - W.a₁ * x₁ - W.a₃ := by
        simpa only [Affine.negY] using hy
      have hd_ne : y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) ≠ 0 := sub_ne_zero.mpr hyne0
      simp only [Affine.slope, if_true,
        Affine.negY, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        inv_one, Units.val_one, one_pow, one_mul, if_neg hyne,
        if_neg (by simpa only [Affine.negY] using hyne0)]
      have hd :
          (y₁ - s * (x₁ - r) - t) -
            (-(y₁ - s * (x₁ - r) - t) - (W.a₁ + 2 * s) * (x₁ - r) - (W.a₃ + r * W.a₁ + 2 * t)) =
          y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) := by ring
      have hd_ne2 : x₁ * W.a₁ + W.a₃ + y₁ * 2 ≠ 0 := fun h => hd_ne (by linear_combination h)
      rw [hd, if_neg (by simpa only [true_and] using hyne0)]
      have hsub_eq : y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) = x₁ * W.a₁ + W.a₃ + y₁ * 2 := by ring
      rw [hsub_eq]
      apply mul_right_cancel₀ hd_ne2
      ring_nf
      field_simp [hd_ne2]
      ring
  · have hx' : x₁ - r ≠ x₂ - r := fun h => hx (by linear_combination h)
    have h1 : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hx h.1
    rw [if_neg h1, Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx']
    ring

noncomputable def vc1Hom [DecidableEq K] (W : WeierstrassCurve K) (r s t : K) :
    W.toAffine.Point →+ (VariableChange.mk 1 r s t • W).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (x - r) (y - s * (x - r) - t) ((vc1_nonsingular_iff W r s t x y).mpr h)
  map_zero' := rfl
  map_add' := by
    intro P Q
    cases P with
    | zero =>
      change (match (0 : W.toAffine.Point) + Q with | .zero => .zero | .some x y h => _) =
        (0 : (VariableChange.mk 1 r s t • W).toAffine.Point) + _
      rw [zero_add, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change (match Affine.Point.some x₁ y₁ h₁ + 0 with | .zero => .zero | .some x y h => _) =
          Affine.Point.some _ _ _ + 0
        rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · rcases hxy with ⟨rfl, hy⟩
          have hy' : y₁ - s * (x₁ - r) - t =
              (VariableChange.mk 1 r s t • W).toAffine.negY (x₁ - r) (y₂ - s * (x₁ - r) - t) := by
            rw [vc1_negY, hy]
          rw [Affine.Point.add_of_Y_eq rfl hy, Affine.Point.add_of_Y_eq rfl hy']
          rfl
        · have hxy' : ¬(x₁ - r = x₂ - r ∧
              y₁ - s * (x₁ - r) - t =
                (VariableChange.mk 1 r s t • W).toAffine.negY (x₂ - r) (y₂ - s * (x₂ - r) - t)) := by
            rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := by linear_combination hx
            subst hx'
            rw [vc1_negY] at hy
            exact hxy ⟨rfl, by linear_combination hy⟩
          rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
          have hsl : (VariableChange.mk 1 r s t • W).toAffine.slope (x₁ - r) (x₂ - r)
              (y₁ - s * (x₁ - r) - t) (y₂ - s * (x₂ - r) - t) =
              W.toAffine.slope x₁ x₂ y₁ y₂ - s := by
            have h := vc1_slope W r s t x₁ x₂ y₁ y₂ h₁.1 h₂.1
            rwa [if_neg hxy] at h
          change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
          rw [Affine.Point.some.injEq]
          refine ⟨?_, ?_⟩
          · simp only [Affine.addX, hsl, WeierstrassCurve.variableChange_a₁,
              WeierstrassCurve.variableChange_a₂, inv_one, Units.val_one, one_pow, one_mul]
            ring
          · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, hsl,
              WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
              WeierstrassCurve.variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
            ring

lemma vc1Hom_injective [DecidableEq K] (W : WeierstrassCurve K) (r s t : K) :
    Function.Injective (vc1Hom W r s t) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [vc1Hom] at h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [vc1Hom] at h
    | some x₂ y₂ h₂ =>
      simp only [vc1Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Affine.Point.some.injEq] at h
      have hx : x₁ = x₂ := by linear_combination h.1
      subst hx
      have hy : y₁ = y₂ := by linear_combination h.2
      subst hy
      rfl

lemma vc1Hom_surjective [DecidableEq K] (W : WeierstrassCurve K) (r s t : K) :
    Function.Surjective (vc1Hom W r s t) := by
  intro Q
  cases Q with
  | zero => exact ⟨.zero, rfl⟩
  | some u v h =>
    let x := u + r
    let y := v + s * u + t
    have hx : x - r = u := by ring
    have hy : y - s * (x - r) - t = v := by rw [hx]; ring
    have hns : W.toAffine.Nonsingular x y :=
      (vc1_nonsingular_iff W r s t x y).mp (by rw [hy, hx]; exact h)
    refine ⟨.some x y hns, ?_⟩
    show Affine.Point.some (x - r) (y - s * (x - r) - t) _ = Affine.Point.some u v h
    rw [Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

end ShortChange

section ShortDivision

variable {K : Type*} [Field K]

noncomputable def psiVal (W : WeierstrassCurve K) (x₀ y₀ : K) (n : ℕ) : K :=
  (W.preΨ' n).eval x₀ * if Even n then 2 * y₀ else 1

noncomputable def omegaPoly (W : WeierstrassCurve K) (p : ℕ) : K[X] :=
  W.preΨ' (p - 1) ^ 2 * W.preΨ' (p + 2) - W.preΨ' (p - 2) * W.preΨ' (p + 1) ^ 2

lemma preΨ'_two_mul_eq_mul_omegaPoly (W : WeierstrassCurve K) {p : ℕ} (hp : 3 ≤ p) :
    W.preΨ' (2 * p) = W.preΨ' p * omegaPoly W p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h1 : m + 3 - 1 = m + 2 := by omega
  have h2 : m + 3 + 2 = m + 5 := by omega
  have h3 : m + 3 - 2 = m + 1 := by omega
  have h4 : m + 3 + 1 = m + 4 := by omega
  rw [omegaPoly, h1, h2, h3, h4, W.preΨ'_even m]
  ring

lemma short_b₂ (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) : W.b₂ = 0 := by
  simp [WeierstrassCurve.b₂, h₁, h₂]

lemma short_b₄ (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    W.b₄ = 2 * W.a₄ := by
  simp [WeierstrassCurve.b₄, h₁, h₃]

lemma short_b₆ (W : WeierstrassCurve K) (h₃ : W.a₃ = 0) : W.b₆ = 4 * W.a₆ := by
  simp [WeierstrassCurve.b₆, h₃]

lemma short_b₈ (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    W.b₈ = -W.a₄ ^ 2 := by
  simp [WeierstrassCurve.b₈, h₁, h₂, h₃]

lemma short_eval_Ψ₂Sq (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₀ y₀ : K} (heq : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆) :
    W.Ψ₂Sq.eval x₀ = (2 * y₀) ^ 2 := by
  rw [WeierstrassCurve.Ψ₂Sq, short_b₂ W h₁ h₂, short_b₄ W h₁ h₃, short_b₆ W h₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination -4 * heq

lemma psiVal_zero (W : WeierstrassCurve K) (x₀ y₀ : K) : psiVal W x₀ y₀ 0 = 0 := by
  simp [psiVal]

lemma psiVal_one (W : WeierstrassCurve K) (x₀ y₀ : K) : psiVal W x₀ y₀ 1 = 1 := by
  simp [psiVal]

lemma psiVal_two (W : WeierstrassCurve K) (x₀ y₀ : K) : psiVal W x₀ y₀ 2 = 2 * y₀ := by
  simp [psiVal]

lemma psiVal_three (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x₀ y₀ : K) :
    psiVal W x₀ y₀ 3 = 3 * x₀ ^ 4 + 6 * W.a₄ * x₀ ^ 2 + 12 * W.a₆ * x₀ - W.a₄ ^ 2 := by
  rw [psiVal, if_neg (by decide : ¬Even 3), mul_one, preΨ'_three, WeierstrassCurve.Ψ₃,
    short_b₂ W h₁ h₂, short_b₄ W h₁ h₃, short_b₆ W h₃, short_b₈ W h₁ h₂ h₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  ring

lemma psiVal_four (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x₀ y₀ : K) :
    psiVal W x₀ y₀ 4 =
      4 * y₀ * (x₀ ^ 6 + 5 * W.a₄ * x₀ ^ 4 + 20 * W.a₆ * x₀ ^ 3 -
        5 * W.a₄ ^ 2 * x₀ ^ 2 - 4 * W.a₄ * W.a₆ * x₀ - 8 * W.a₆ ^ 2 - W.a₄ ^ 3) := by
  rw [psiVal, if_pos (by decide : Even 4), preΨ'_four, WeierstrassCurve.preΨ₄,
    short_b₂ W h₁ h₂, short_b₄ W h₁ h₃, short_b₆ W h₃, short_b₈ W h₁ h₂ h₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  ring

lemma psiVal_even (W : WeierstrassCurve K) {x₀ y₀ : K} {m : ℕ} (hm : 3 ≤ m) :
    psiVal W x₀ y₀ (2 * m) * (2 * y₀) =
      psiVal W x₀ y₀ m *
        (psiVal W x₀ y₀ (m + 2) * psiVal W x₀ y₀ (m - 1) ^ 2 -
          psiVal W x₀ y₀ (m - 2) * psiVal W x₀ y₀ (m + 1) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hs1 : k + 3 + 2 = k + 5 := by omega
  have hs2 : k + 3 - 1 = k + 2 := by omega
  have hs3 : k + 3 - 2 = k + 1 := by omega
  have hs4 : k + 3 + 1 = k + 4 := by omega
  rw [hs1, hs2, hs3, hs4]
  simp only [psiVal, if_pos (even_two_mul (k + 3)), W.preΨ'_even k,
    eval_sub, eval_mul, eval_pow]
  by_cases hk : Even k
  · have h3 : ¬Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    have h5 : ¬Even (k + 5) := by rw [Nat.even_add]; simp [hk, show ¬Even 5 by decide]
    have h1' : ¬Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h2' : Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h4' : Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    simp only [if_neg h3, if_neg h5, if_neg h1', if_pos h2', if_pos h4']
    ring
  · have h3 : Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    have h5 : Even (k + 5) := by rw [Nat.even_add]; simp [hk, show ¬Even 5 by decide]
    have h1' : Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h2' : ¬Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h4' : ¬Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    simp only [if_pos h3, if_pos h5, if_pos h1', if_neg h2', if_neg h4']
    ring

lemma psiVal_odd (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₀ y₀ : K} (heq : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆) {m : ℕ} (hm : 2 ≤ m) :
    psiVal W x₀ y₀ (2 * m + 1) =
      psiVal W x₀ y₀ (m + 2) * psiVal W x₀ y₀ m ^ 3 -
        psiVal W x₀ y₀ (m - 1) * psiVal W x₀ y₀ (m + 1) ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hs1 : k + 2 + 2 = k + 4 := by omega
  have hs2 : k + 2 - 1 = k + 1 := by omega
  have hs3 : k + 2 + 1 = k + 3 := by omega
  rw [hs1, hs2, hs3]
  have hodd : ¬Even (2 * (k + 2) + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k + 2, rfl⟩
  simp only [psiVal, if_neg hodd, mul_one, W.preΨ'_odd k,
    eval_sub, eval_mul, eval_pow]
  have hψ2 := short_eval_Ψ₂Sq W h₁ h₂ h₃ heq
  by_cases hk : Even k
  · have h4 : Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    have h2' : Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h1' : ¬Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h3' : ¬Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    simp only [if_pos hk, if_pos h4, if_pos h2', if_neg h1', if_neg h3', eval_pow, hψ2, eval_one]
    ring
  · have h4 : ¬Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    have h2' : ¬Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h1' : Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h3' : Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    simp only [if_neg hk, if_neg h4, if_neg h2', if_pos h1', if_pos h3', eval_pow, hψ2, eval_one]
    ring

lemma short_eq_iff (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x y : K) : W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff]
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ↔ _
  rw [h₁, h₂, h₃]; simp

lemma short_negY (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (x y : K) :
    W.toAffine.negY x y = -y := by
  simp [Affine.negY, h₁, h₃]

lemma short_addX_of_X_ne [DecidableEq K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    {x₁ x₂ y₁ y₂ : K} (hx : x₁ ≠ x₂) :
    W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
  simp [Affine.addX, Affine.slope_of_X_ne hx, h₁, h₂]

lemma short_addX_self [DecidableEq K] (h2K : (2 : K) ≠ 0)
    (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₁ y₁ : K} (hy : y₁ ≠ 0) :
    W.toAffine.addX x₁ x₁ (W.toAffine.slope x₁ x₁ y₁ y₁) =
      ((3 * x₁ ^ 2 + W.a₄) / (2 * y₁)) ^ 2 - 2 * x₁ := by
  have hyne : y₁ ≠ W.toAffine.negY x₁ y₁ := by
    rw [short_negY W h₁ h₃]
    intro h; apply hy
    have h2 : (2 : K) * y₁ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left h2K
  have hyne' : y₁ ≠ -y₁ := by simpa only [short_negY W h₁ h₃] using hyne
  simp only [Affine.addX, Affine.slope, if_true, short_negY W h₁ h₃, if_neg hyne']
  change ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - -y₁)) ^ 2 +
      W.a₁ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - -y₁)) - W.a₂ - x₁ - x₁ = _
  rw [h₁, h₂]
  have hd : y₁ - -y₁ = 2 * y₁ := by ring
  rw [hd]; ring

lemma id1_add_sub {A B x₁ y₁ x₂ y₂ : K}
    (hx : x₁ ≠ x₂)
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (he₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B) :
    (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) - (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) =
      -4 * y₁ * y₂ / (x₁ - x₂) ^ 2 := by
  have _ := he₁; have _ := he₂
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hne]
  ring

lemma id2_double (h2K : (2 : K) ≠ 0) {A B x₁ y₁ x₂ y₂ : K}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ 0)
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (he₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B) :
    let xd := ((3 * x₁ ^ 2 + A) / (2 * y₁)) ^ 2 - 2 * x₁
    let xp := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    let xm := ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    4 * y₁ ^ 2 * (xd - x₂) = (x₁ - xm) * (x₁ - xp) * (x₁ - x₂) ^ 2 := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have h2y : 2 * y₁ ≠ 0 := mul_ne_zero h2K hy
  dsimp only
  field_simp [hne, h2y]
  have h_mid :
      (x₁ * (x₁ - x₂) ^ 2 - ((y₁ + y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2)) *
          (x₁ * (x₁ - x₂) ^ 2 - ((y₁ - y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2)) =
        (y₁ ^ 2 - y₂ ^ 2) ^ 2 -
          2 * (2 * x₁ + x₂) * (x₁ - x₂) ^ 2 * (y₁ ^ 2 + y₂ ^ 2) +
          (2 * x₁ + x₂) ^ 2 * (x₁ - x₂) ^ 4 := by ring
  have h_poly :
      ((3 * x₁ ^ 2 + A) ^ 2 - 4 * (x₁ ^ 3 + A * x₁ + B) * (2 * x₁ + x₂)) * (x₁ - x₂) ^ 2 =
        (y₁ ^ 2 - y₂ ^ 2) ^ 2 -
          2 * (2 * x₁ + x₂) * (x₁ - x₂) ^ 2 * (y₁ ^ 2 + y₂ ^ 2) +
          (2 * x₁ + x₂) ^ 2 * (x₁ - x₂) ^ 4 := by
    rw [he₁, he₂]; ring
  calc
    4 * ((3 * x₁ ^ 2 + A) ^ 2 - y₁ ^ 2 * x₁ * 2 ^ 3 - y₁ ^ 2 * 2 ^ 2 * x₂) * (x₁ - x₂) ^ 2
        = 4 * (((3 * x₁ ^ 2 + A) ^ 2 - 4 * y₁ ^ 2 * (2 * x₁ + x₂)) * (x₁ - x₂) ^ 2) := by ring
    _ = 4 * (((3 * x₁ ^ 2 + A) ^ 2 - 4 * (x₁ ^ 3 + A * x₁ + B) * (2 * x₁ + x₂)) * (x₁ - x₂) ^ 2) := by
          rw [he₁]
    _ = 4 * ((x₁ * (x₁ - x₂) ^ 2 - ((y₁ + y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2)) *
          (x₁ * (x₁ - x₂) ^ 2 - ((y₁ - y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2))) := by
          rw [h_poly, h_mid]
    _ = _ := by ring

lemma eq_some_of_ne_zero {W : WeierstrassCurve K} {P : W.toAffine.Point} (hP : P ≠ 0) :
    ∃ x y h, P = .some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

lemma x_add_sub_eq [DecidableEq K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₁ y₁ x₂ y₂ xp yp xm ym : K} {hn₁ : W.toAffine.Nonsingular x₁ y₁}
    {hn₂ : W.toAffine.Nonsingular x₂ y₂}
    {hnp : W.toAffine.Nonsingular xp yp} {hnm : W.toAffine.Nonsingular xm ym}
    (hx : x₁ ≠ x₂)
    (hp : (Affine.Point.some x₁ y₁ hn₁) + (Affine.Point.some x₂ y₂ hn₂) = .some xp yp hnp)
    (hm : (Affine.Point.some x₁ y₁ hn₁) - (Affine.Point.some x₂ y₂ hn₂) = .some xm ym hnm) :
    xp - xm = -4 * y₁ * y₂ / (x₁ - x₂) ^ 2 := by
  have hne1 : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hx h.1
  have hne2 : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := fun h => hx h.1
  rw [Affine.Point.add_some hne1, Affine.Point.some.injEq] at hp
  rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_some hne2,
    Affine.Point.some.injEq] at hm
  rw [← hp.1, ← hm.1, short_addX_of_X_ne W h₁ h₂ hx, short_addX_of_X_ne W h₁ h₂ hx,
    short_negY W h₁ h₃, sub_neg_eq_add]
  exact id1_add_sub hx ((short_eq_iff W h₁ h₂ h₃ _ _).mp hn₁.1)
    ((short_eq_iff W h₁ h₂ h₃ _ _).mp hn₂.1)

/-- Unified strong induction for division polynomials of a short Weierstrass curve over any field
of characteristic ≠ 2: if `j • P₀ ≠ 0` for all `1 ≤ j < N`, then for every `1 ≤ k < N`,
`ψ_k(P₀) ≠ 0`, `x(k • P₀) = x₀ - ψ_{k-1} ψ_{k+1} / ψ_k^2`, and for `j < k`,
`y(j • P₀) = ψ_{2j} / (2 ψ_j^4)`. -/
lemma divpoly_strong_ind [DecidableEq K] (h2K : (2 : K) ≠ 0) {W : WeierstrassCurve K}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₀ y₀ : K} {h₀ : W.toAffine.Nonsingular x₀ y₀}
    {N : ℕ} (hN : 3 ≤ N)
    (hns : ∀ j : ℕ, 1 ≤ j → j < N →
      j • (Affine.Point.some x₀ y₀ h₀ : W.toAffine.Point) ≠ 0) :
    let P₀ : W.toAffine.Point := .some x₀ y₀ h₀
    let ψ : ℕ → K := psiVal W x₀ y₀
    let fx : ℕ → K := fun k => x₀ - ψ (k - 1) * ψ (k + 1) / ψ k ^ 2
    let fy : ℕ → K := fun k => ψ (2 * k) / (2 * ψ k ^ 4)
    ∀ k : ℕ, 1 ≤ k → k < N →
      ψ k ≠ 0 ∧
      (∃ y h, k • P₀ = .some (fx k) y h) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ k → ∃ h, j • P₀ = .some (fx j) (fy j) h) := by
  intro P₀ ψ fx fy
  have he₀ : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆ := (short_eq_iff W h₁ h₂ h₃ _ _).mp h₀.1
  have fx_def : ∀ k, fx k = x₀ - ψ (k - 1) * ψ (k + 1) / ψ k ^ 2 := fun _ => rfl
  have fy_def : ∀ k, fy k = ψ (2 * k) / (2 * ψ k ^ 4) := fun _ => rfl
  have x_eq_imp : ∀ {a b : ℕ} {xa ya xb yb : K} {ha hb},
      1 ≤ a → 1 ≤ b → a + b < N →
      a • P₀ = .some xa ya ha → b • P₀ = .some xb yb hb →
      xa = xb → a = b := by
    intro a b xa ya xb yb ha hb ha1 hb1 hab hpa hpb hxx
    have hor : (Affine.Point.some xa ya ha : W.toAffine.Point) = .some xb yb hb ∨
        (Affine.Point.some xa ya ha : W.toAffine.Point) = -(.some xb yb hb) := by
      apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
      simp [Affine.Point.xRep_some, hxx]
    rcases hor with heq | hneq
    · rw [← hpa, ← hpb] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hns (b - a) (by omega) (by omega) (by
          have : (b - a) • P₀ + a • P₀ = b • P₀ := by rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
          rw [heq] at this
          exact add_eq_right.mp this)
      · exact hns (a - b) (by omega) (by omega) (by
          have : (a - b) • P₀ + b • P₀ = a • P₀ := by rw [← add_nsmul, Nat.sub_add_cancel hgt.le]
          rw [← heq] at this
          exact add_eq_right.mp this)
    · rw [← hpa, ← hpb] at hneq
      exfalso
      exact hns (a + b) (by omega) hab (by rw [add_nsmul, hneq, neg_add_cancel])
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkN
    have get_x : ∀ j : ℕ, 1 ≤ j → j < k → ψ j ≠ 0 ∧ ∃ y h, j • P₀ = .some (fx j) y h :=
      fun j hj1 hjk => ⟨(ih j hjk hj1 (by omega)).1, (ih j hjk hj1 (by omega)).2.1⟩
    have get_y : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ k → ∃ h, j • P₀ = .some (fx j) (fy j) h :=
      fun j hj1 hjk => (ih (k - 1) (by omega) (by omega) (by omega)).2.2 j hj1 (by omega)
    have hψ0 : ψ 0 = 0 := psiVal_zero W x₀ y₀
    have hψ1 : ψ 1 = 1 := psiVal_one W x₀ y₀
    have hψ2 : ψ 2 = 2 * y₀ := psiVal_two W x₀ y₀
    have hy0_ne : y₀ ≠ 0 := by
      intro h0
      have h2z : 2 • P₀ = 0 := by
        rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
        rw [short_negY W h₁ h₃, h0, neg_zero]
      exact hns 2 (by omega) (by omega) h2z
    have hψ2_ne : ψ 2 ≠ 0 := by rw [hψ2]; exact mul_ne_zero h2K hy0_ne
    have finish_y : ∀ (hψk : ψ k ≠ 0) (hxk : ∃ y h, k • P₀ = .some (fx k) y h),
        4 ≤ k →
        ∀ j : ℕ, 1 ≤ j → j + 1 ≤ k → ∃ h, j • P₀ = .some (fx j) (fy j) h := by
      intro hψk hxk hk4 j hj1 hjk
      by_cases hjk' : j + 2 ≤ k
      · exact get_y j hj1 hjk'
      have hj_eq : j = k - 1 := by omega
      subst hj_eq
      obtain ⟨hψm1, ym1, hm1n, hm1e⟩ := get_x (k - 1) (by omega) (by omega)
      obtain ⟨hψm2, ym2, hm2n, hm2e⟩ := get_x (k - 2) (by omega) (by omega)
      obtain ⟨yk, hkn, hke⟩ := hxk
      have hxm1_ne : fx (k - 1) ≠ x₀ := by
        intro hxx
        have he := x_eq_imp (by omega) (by omega) (by omega) hm1e (one_nsmul P₀) hxx
        omega
      have hadd_m1 : (Affine.Point.some (fx (k - 1)) ym1 hm1n) + P₀ =
          .some (fx k) yk hkn := by
        rw [← hm1e, ← succ_nsmul, show k - 1 + 1 = k by omega, hke]
      have hsub_m1 : (Affine.Point.some (fx (k - 1)) ym1 hm1n) - P₀ =
          .some (fx (k - 2)) ym2 hm2n := by
        rw [← hm1e, ← hm2e]
        have : (k - 2) • P₀ + P₀ = (k - 1) • P₀ := by
          rw [← succ_nsmul, show k - 2 + 1 = k - 1 by omega]
        rw [← this, add_sub_cancel_right]
      have hid := x_add_sub_eq h₁ h₂ h₃ hxm1_ne hadd_m1 hsub_m1
      have hψm1_ne : ψ (k - 1) ≠ 0 := hψm1
      have hψm2_ne : ψ (k - 2) ≠ 0 := hψm2
      have hrec := psiVal_even W (x₀ := x₀) (y₀ := y₀) (m := k - 1) (by omega)
      have ha1 : k - 1 + 2 = k + 1 := by omega
      have ha2 : k - 1 - 1 = k - 2 := by omega
      have ha3 : k - 1 - 2 = k - 3 := by omega
      have ha4 : k - 1 + 1 = k := by omega
      have ha5 : k - 2 + 1 = k - 1 := by omega
      have ha6 : k - 2 - 1 = k - 3 := by omega
      rw [ha1, ha2, ha3, ha4] at hrec
      have hfxk : fx k = x₀ - ψ (k - 1) * ψ (k + 1) / ψ k ^ 2 := rfl
      have hfxm1 : fx (k - 1) = x₀ - ψ (k - 2) * ψ k / ψ (k - 1) ^ 2 := by
        simp only [fx_def, ha2, ha4]
      have hfxm2 : fx (k - 2) = x₀ - ψ (k - 3) * ψ (k - 1) / ψ (k - 2) ^ 2 := by
        simp only [fx_def, ha5, ha6]
      have hdiff_ne : fx (k - 1) - x₀ ≠ 0 := sub_ne_zero.mpr hxm1_ne
      have hym1_eq : ym1 = fy (k - 1) := by
        have h1' : -4 * ym1 * y₀ = (fx k - fx (k - 2)) * (fx (k - 1) - x₀) ^ 2 := by
          rw [hid]; field_simp [hdiff_ne]
        have h2' : (fx k - fx (k - 2)) * (fx (k - 1) - x₀) ^ 2 =
            -ψ (k - 1) * (ψ (k + 1) * ψ (k - 2) ^ 2 - ψ (k - 3) * ψ k ^ 2) / ψ (k - 1) ^ 4 := by
          rw [hfxk, hfxm1, hfxm2]
          field_simp [hψk, hψm1_ne, hψm2_ne]
          ring
        have h3' : ψ (2 * (k - 1)) * (2 * y₀) =
            ψ (k - 1) * (ψ (k + 1) * ψ (k - 2) ^ 2 - ψ (k - 3) * ψ k ^ 2) := hrec
        rw [fy_def]
        have h4' : 2 * y₀ * (2 * ym1 * ψ (k - 1) ^ 4) = 2 * y₀ * ψ (2 * (k - 1)) := by
          calc
            2 * y₀ * (2 * ym1 * ψ (k - 1) ^ 4)
                = -(-4 * ym1 * y₀) * ψ (k - 1) ^ 4 := by ring
            _ = -((fx k - fx (k - 2)) * (fx (k - 1) - x₀) ^ 2) * ψ (k - 1) ^ 4 := by
                  rw [h1']
            _ = ψ (k - 1) * (ψ (k + 1) * ψ (k - 2) ^ 2 - ψ (k - 3) * ψ k ^ 2) := by
                  rw [h2']; field_simp [hψm1_ne]
            _ = 2 * y₀ * ψ (2 * (k - 1)) := by linear_combination -h3'
        have h5' : 2 * ym1 * ψ (k - 1) ^ 4 = ψ (2 * (k - 1)) :=
          mul_left_cancel₀ (mul_ne_zero h2K hy0_ne) h4'
        field_simp [hψm1_ne, h2K]
        linear_combination h5'
      exact ⟨hym1_eq ▸ hm1n, hym1_eq ▸ hm1e⟩
    by_cases hk_1 : k = 1
    · subst hk_1
      have hx1 : fx 1 = x₀ := by simp [fx_def, hψ0]
      refine ⟨by rw [hψ1]; exact one_ne_zero, ⟨y₀, hx1.symm ▸ h₀, ?_⟩, fun j hj1 hjk => by omega⟩
      rw [one_nsmul]
      show Affine.Point.some x₀ y₀ h₀ = Affine.Point.some (fx 1) y₀ (hx1.symm ▸ h₀)
      simp only [Affine.Point.some.injEq]
      exact ⟨hx1.symm, trivial⟩
    by_cases hk_2 : k = 2
    · subst hk_2
      have hne : y₀ ≠ W.toAffine.negY x₀ y₀ := by
        rw [short_negY W h₁ h₃]
        intro h; apply hy0_ne
        exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * y₀ = 0)).resolve_left h2K
      have h2eq := Affine.Point.add_self_of_Y_ne (h₁ := h₀) hne
      rw [← two_nsmul] at h2eq
      have hx2 : W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀) = fx 2 := by
        rw [short_addX_self h2K W h₁ h₂ h₃ hy0_ne, fx_def]
        have h3eq := psiVal_three W h₁ h₂ h₃ x₀ y₀
        change _ = x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2
        rw [hψ1, hψ2, show ψ 3 = psiVal W x₀ y₀ 3 from rfl, h3eq]
        field_simp [mul_ne_zero h2K hy0_ne]
        rw [he₀]; ring
      have hx2_pair : ∃ y h, 2 • P₀ = Affine.Point.some (fx 2) y h := by
        have hns2 : W.toAffine.Nonsingular
            (W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀))
            (W.toAffine.addY x₀ x₀ y₀ (W.toAffine.slope x₀ x₀ y₀ y₀)) := by
          cases h2r : 2 • P₀ with
          | zero => exact absurd h2r (by rw [h2eq]; exact Affine.Point.some_ne_zero _)
          | some a b hab =>
            rw [h2eq, Affine.Point.some.injEq] at h2r
            exact h2r.1 ▸ h2r.2 ▸ hab
        refine ⟨_, hx2 ▸ hns2, ?_⟩
        rw [h2eq, Affine.Point.some.injEq]
        exact ⟨hx2, rfl⟩
      refine ⟨hψ2_ne, hx2_pair, ?_⟩
      intro j hj1 hjk
      have hj_eq : j = 1 := by omega
      subst hj_eq
      have hfx1 : fx 1 = x₀ := by simp [fx_def, hψ0]
      have hfy1 : fy 1 = y₀ := by
        rw [fy_def, mul_one, hψ1, hψ2, one_pow, mul_one]
        field_simp [h2K]
      refine ⟨hfx1.symm ▸ hfy1.symm ▸ h₀, ?_⟩
      rw [one_nsmul]
      show Affine.Point.some x₀ y₀ h₀ = Affine.Point.some (fx 1) (fy 1) _
      rw [Affine.Point.some.injEq]
      exact ⟨hfx1.symm, hfy1.symm⟩
    by_cases hk_3 : k = 3
    · subst hk_3
      obtain ⟨_, y2, h2n, h2e⟩ := get_x 2 (by omega) (by omega)
      have hx2_ne : fx 2 ≠ x₀ := by
        intro hxx
        have he := x_eq_imp (by omega) (by omega) (by omega) h2e (one_nsmul P₀) hxx
        omega
      have hψ3_ne : ψ 3 ≠ 0 := by
        intro h0
        apply hx2_ne
        rw [fx_def]; change x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2 = x₀; rw [h0]; simp
      have hne : y₀ ≠ W.toAffine.negY x₀ y₀ := by
        rw [short_negY W h₁ h₃]
        intro h; apply hy0_ne
        exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * y₀ = 0)).resolve_left h2K
      have h2add := Affine.Point.add_self_of_Y_ne (h₁ := h₀) hne
      rw [← two_nsmul] at h2add
      have hy2_eq : y2 = fy 2 := by
        rw [h2e, Affine.Point.some.injEq] at h2add
        rw [h2add.2, fy_def]
        have hyne' : y₀ ≠ -y₀ := by simpa only [short_negY W h₁ h₃] using hne
        have hℓ : W.toAffine.slope x₀ x₀ y₀ y₀ = (3 * x₀ ^ 2 + W.a₄) / (2 * y₀) := by
          simp only [Affine.slope, if_true, if_neg hyne', short_negY W h₁ h₃]
          change (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) / (y₀ - -y₀) = _
          rw [h₁, h₂]
          have : y₀ - -y₀ = 2 * y₀ := by ring
          rw [this]; ring
        have hax : W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀) =
            ((3 * x₀ ^ 2 + W.a₄) / (2 * y₀)) ^ 2 - 2 * x₀ := short_addX_self h2K W h₁ h₂ h₃ hy0_ne
        simp only [Affine.addY, Affine.negAddY, short_negY W h₁ h₃]; rw [hax, hℓ]
        rw [show (2 * 2 : ℕ) = 4 by rfl]
        change -((3 * x₀ ^ 2 + W.a₄) / (2 * y₀) *
            (((3 * x₀ ^ 2 + W.a₄) / (2 * y₀)) ^ 2 - 2 * x₀ - x₀) + y₀) =
          ψ 4 / (2 * ψ 2 ^ 4)
        rw [hψ2, show ψ 4 = psiVal W x₀ y₀ 4 from rfl, psiVal_four W h₁ h₂ h₃ x₀ y₀]
        field_simp [mul_ne_zero h2K hy0_ne]
        have hy4 : y₀ ^ 4 = (x₀ ^ 3 + W.a₄ * x₀ + W.a₆) ^ 2 := by
          rw [show y₀ ^ 4 = (y₀ ^ 2) ^ 2 by ring, he₀]
        rw [hy4, he₀]; ring
      have h3ne := hns 3 (by omega) (by omega)
      obtain ⟨x3, y3, h3n, h3e⟩ := eq_some_of_ne_zero h3ne
      have hadd2 : (Affine.Point.some (fx 2) y2 h2n) + P₀ = .some x3 y3 h3n := by
        rw [← h2e, ← succ_nsmul, h3e]
      have hsub2 : (Affine.Point.some (fx 2) y2 h2n) - P₀ = P₀ := by
        rw [← h2e, two_nsmul, add_sub_cancel_right]
      have hid := x_add_sub_eq h₁ h₂ h₃ hx2_ne hadd2 hsub2
      have hx3 : x3 = fx 3 := by
        have : fx 2 - x₀ = -ψ 3 / ψ 2 ^ 2 := by
          rw [fx_def]; change (x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2) - x₀ = _; rw [hψ1]; ring
        have h1' : x3 = x₀ + -4 * y2 * y₀ / (fx 2 - x₀) ^ 2 := by linear_combination hid
        rw [h1', hy2_eq, fy_def, this, fx_def]
        change x₀ + -4 * (ψ 4 / (2 * ψ 2 ^ 4)) * y₀ / (-ψ 3 / ψ 2 ^ 2) ^ 2 =
          x₀ - ψ 2 * ψ 4 / ψ 3 ^ 2
        field_simp [hψ2_ne, hψ3_ne, h2K]
        rw [hψ2]; ring
      refine ⟨hψ3_ne, ⟨y3, hx3 ▸ h3n, hx3 ▸ h3e⟩, ?_⟩
      intro j hj1 hjk
      by_cases hj2 : j = 2
      · subst hj2; exact ⟨hy2_eq ▸ h2n, hy2_eq ▸ h2e⟩
      · have hj1' : j = 1 := by omega
        subst hj1'
        exact (ih 2 (by omega) (by omega) (by omega)).2.2 1 (by omega) (by omega)
    by_cases hk_4 : k = 4
    · subst hk_4
      obtain ⟨_, y2, h2n, h2e⟩ := get_x 2 (by omega) (by omega)
      obtain ⟨hψ3n, y3, h3n, h3e⟩ := get_x 3 (by omega) (by omega)
      obtain ⟨_, h2ye⟩ := get_y 2 (by omega) (by omega)
      have hy2_eq : y2 = fy 2 := by
        rw [h2e, Affine.Point.some.injEq] at h2ye; exact h2ye.2
      have hψ4_ne : ψ 4 ≠ 0 := by
        intro h0
        have hy2z : y2 = 0 := by rw [hy2_eq, fy_def]; change ψ 4 / (2 * ψ 2 ^ 4) = 0; rw [h0]; simp
        have h4z : 4 • P₀ = 0 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, h2e, Affine.Point.add_self_of_Y_eq]
          rw [short_negY W h₁ h₃, hy2z, neg_zero]
        exact hns 4 (by omega) (by omega) h4z
      have hy2_ne : y2 ≠ 0 := by
        rw [hy2_eq, fy_def]; exact div_ne_zero hψ4_ne (mul_ne_zero h2K (pow_ne_zero 4 hψ2_ne))
      have hx2_ne : fx 2 ≠ x₀ := by
        intro hxx
        have he := x_eq_imp (by omega) (by omega) (by omega) h2e (one_nsmul P₀) hxx
        omega
      have h4ne := hns 4 (by omega) (by omega)
      obtain ⟨x4, y4, h4n, h4e⟩ := eq_some_of_ne_zero h4ne
      have h2d : 2 • (Affine.Point.some (fx 2) y2 h2n) = .some x4 y4 h4n := by
        rw [← h2e, ← mul_nsmul, show 2 * 2 = 4 by rfl, h4e]
      have h2self : x4 = ((3 * fx 2 ^ 2 + W.a₄) / (2 * y2)) ^ 2 - 2 * fx 2 := by
        have hyne : y2 ≠ W.toAffine.negY (fx 2) y2 := by
          rw [short_negY W h₁ h₃]; intro h; apply hy2_ne
          exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * y2 = 0)).resolve_left h2K
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.some.injEq] at h2d
        rw [← h2d.1, short_addX_self h2K W h₁ h₂ h₃ hy2_ne]
      have hadd2 : (Affine.Point.some (fx 2) y2 h2n) + P₀ = .some (fx 3) y3 h3n := by
        rw [← h2e, ← succ_nsmul, h3e]
      have hsub2 : (Affine.Point.some (fx 2) y2 h2n) - P₀ = P₀ := by
        rw [← h2e, two_nsmul, add_sub_cancel_right]
      have hxp_eq : fx 3 = ((y2 - y₀) / (fx 2 - x₀)) ^ 2 - fx 2 - x₀ := by
        have hne : ¬(fx 2 = x₀ ∧ y2 = W.toAffine.negY x₀ y₀) := fun h => hx2_ne h.1
        rw [Affine.Point.add_some hne, Affine.Point.some.injEq] at hadd2
        rw [← hadd2.1, short_addX_of_X_ne W h₁ h₂ hx2_ne]
      have hxm_eq : x₀ = ((y2 + y₀) / (fx 2 - x₀)) ^ 2 - fx 2 - x₀ := by
        have hne : ¬(fx 2 = x₀ ∧ y2 = W.toAffine.negY x₀ (W.toAffine.negY x₀ y₀)) :=
          fun h => hx2_ne h.1
        rw [sub_eq_add_neg, show P₀ = .some x₀ y₀ h₀ from rfl, Affine.Point.neg_some,
          Affine.Point.add_some hne, Affine.Point.some.injEq] at hsub2
        conv_lhs => rw [← hsub2.1]
        rw [short_addX_of_X_ne W h₁ h₂ hx2_ne, short_negY W h₁ h₃, sub_neg_eq_add]
      have hid2 := id2_double h2K hx2_ne hy2_ne
        ((short_eq_iff W h₁ h₂ h₃ _ _).mp h2n.1) he₀
      dsimp only at hid2
      rw [← h2self, ← hxp_eq, ← hxm_eq] at hid2
      have hx4 : x4 = fx 4 := by
        have hrec5 := psiVal_odd W h₁ h₂ h₃ he₀ (m := 2) (by omega)
        change ψ 5 = ψ 4 * ψ 2 ^ 3 - ψ 1 * ψ 3 ^ 3 at hrec5
        have h2m1 : fx 2 - x₀ = -ψ 3 / ψ 2 ^ 2 := by
          rw [fx_def]; change (x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2) - x₀ = _; rw [hψ1]; ring
        have h2m3 : fx 2 - fx 3 = ψ 5 / (ψ 2 ^ 2 * ψ 3 ^ 2) := by
          rw [fx_def, fx_def]
          change (x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2) - (x₀ - ψ 2 * ψ 4 / ψ 3 ^ 2) = _
          field_simp [hψ2_ne, hψ3n]
          rw [hrec5, hψ1]; ring
        have h4y2 : 4 * y2 ^ 2 = ψ 4 ^ 2 / ψ 2 ^ 8 := by
          rw [hy2_eq, fy_def]; change 4 * (ψ 4 / (2 * ψ 2 ^ 4)) ^ 2 = _
          field_simp [hψ2_ne, h2K]; ring
        have hrhs : (fx 2 - x₀) * (fx 2 - fx 3) * (fx 2 - x₀) ^ 2 =
            -ψ 3 * ψ 5 / ψ 2 ^ 8 := by
          rw [h2m1, h2m3]
          field_simp [hψ2_ne, hψ3n]
        rw [h4y2, hrhs] at hid2
        rw [fx_def]
        change x4 = x₀ - ψ 3 * ψ 5 / ψ 4 ^ 2
        have h4y_ne : ψ 4 ^ 2 / ψ 2 ^ 8 ≠ 0 := div_ne_zero (pow_ne_zero 2 hψ4_ne) (pow_ne_zero 8 hψ2_ne)
        have hsol : x4 - x₀ = (-ψ 3 * ψ 5 / ψ 2 ^ 8) / (ψ 4 ^ 2 / ψ 2 ^ 8) :=
          eq_div_of_mul_eq h4y_ne (by linear_combination hid2)
        have hsimp : (-ψ 3 * ψ 5 / ψ 2 ^ 8) / (ψ 4 ^ 2 / ψ 2 ^ 8) = -ψ 3 * ψ 5 / ψ 4 ^ 2 := by
          field_simp [hψ2_ne, hψ4_ne]
        linear_combination hsol + hsimp
      have hxk4 : ∃ y h, (4 : ℕ) • P₀ = .some (fx 4) y h := ⟨y4, hx4 ▸ h4n, hx4 ▸ h4e⟩
      exact ⟨hψ4_ne, hxk4, finish_y hψ4_ne hxk4 (by omega)⟩
    have hk5 : 5 ≤ k := by omega
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm3 : 3 ≤ m := by omega
      have hk_eq : m + m = 2 * m := by omega
      obtain ⟨hψm, ym, hmn, hme⟩ := get_x m (by omega) (by omega)
      obtain ⟨hψmm, ymm, hmmn, hmme⟩ := get_x (m - 1) (by omega) (by omega)
      obtain ⟨hψmp, ymp, hmpn, hmpe⟩ := get_x (m + 1) (by omega) (by omega)
      obtain ⟨_, hmye⟩ := get_y m (by omega) (by omega)
      have hym_eq : ym = fy m := by
        rw [hme, Affine.Point.some.injEq] at hmye; exact hmye.2
      have hψk_ne : ψ (m + m) ≠ 0 := by
        intro h0
        have hymz : ym = 0 := by
          rw [hym_eq, fy_def, ← hk_eq, h0]; simp
        have hkz : (m + m) • P₀ = 0 := by
          rw [add_nsmul, hme, Affine.Point.add_self_of_Y_eq]
          rw [short_negY W h₁ h₃, hymz, neg_zero]
        exact hns (m + m) (by omega) (by omega) hkz
      have hym_ne : ym ≠ 0 := by
        rw [hym_eq, fy_def, ← hk_eq]
        exact div_ne_zero hψk_ne (mul_ne_zero h2K (pow_ne_zero 4 hψm))
      have hxm_ne : fx m ≠ x₀ := by
        intro hxx
        have he := x_eq_imp (by omega) (by omega) (by omega) hme (one_nsmul P₀) hxx
        omega
      have hkne := hns (m + m) (by omega) (by omega)
      obtain ⟨xk, yk, hkn, hke⟩ := eq_some_of_ne_zero hkne
      have h2d : 2 • (Affine.Point.some (fx m) ym hmn) = .some xk yk hkn := by
        rw [← hme, ← smul_assoc, show (2 : ℕ) • m = m + m by rw [smul_eq_mul]; omega, hke]
      have hkself : xk = ((3 * fx m ^ 2 + W.a₄) / (2 * ym)) ^ 2 - 2 * fx m := by
        have hyne : ym ≠ W.toAffine.negY (fx m) ym := by
          rw [short_negY W h₁ h₃]; intro h; apply hym_ne
          exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * ym = 0)).resolve_left h2K
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.some.injEq] at h2d
        rw [← h2d.1, short_addX_self h2K W h₁ h₂ h₃ hym_ne]
      have haddm : (Affine.Point.some (fx m) ym hmn) + P₀ = .some (fx (m + 1)) ymp hmpn := by
        rw [← hme, ← succ_nsmul, hmpe]
      have hsubm : (Affine.Point.some (fx m) ym hmn) - P₀ = .some (fx (m - 1)) ymm hmmn := by
        rw [← hme, ← hmme]
        have : (m - 1) • P₀ + P₀ = m • P₀ := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
        rw [← this, add_sub_cancel_right]
      have hxp_eq : fx (m + 1) = ((ym - y₀) / (fx m - x₀)) ^ 2 - fx m - x₀ := by
        have hne : ¬(fx m = x₀ ∧ ym = W.toAffine.negY x₀ y₀) := fun h => hxm_ne h.1
        rw [Affine.Point.add_some hne, Affine.Point.some.injEq] at haddm
        rw [← haddm.1, short_addX_of_X_ne W h₁ h₂ hxm_ne]
      have hxm_eq : fx (m - 1) = ((ym + y₀) / (fx m - x₀)) ^ 2 - fx m - x₀ := by
        have hne : ¬(fx m = x₀ ∧ ym = W.toAffine.negY x₀ (W.toAffine.negY x₀ y₀)) :=
          fun h => hxm_ne h.1
        rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_some hne,
          Affine.Point.some.injEq] at hsubm
        rw [← hsubm.1, short_addX_of_X_ne W h₁ h₂ hxm_ne, short_negY W h₁ h₃, sub_neg_eq_add]
      have hid2 := id2_double h2K hxm_ne hym_ne
        ((short_eq_iff W h₁ h₂ h₃ _ _).mp hmn.1) he₀
      dsimp only at hid2
      rw [← hkself, ← hxp_eq, ← hxm_eq] at hid2
      have hxk_eq : xk = fx (m + m) := by
        have hrodd1 := psiVal_odd W h₁ h₂ h₃ he₀ (m := m - 1) (by omega)
        have hrodd2 := psiVal_odd W h₁ h₂ h₃ he₀ (m := m) (by omega)
        have h2m1_eq : 2 * (m - 1) + 1 = m + m - 1 := by omega
        have h2m2_eq : 2 * m + 1 = m + m + 1 := by omega
        have hs_a : m - 1 + 2 = m + 1 := by omega
        have hs_b : m - 1 + 1 = m := by omega
        rw [h2m1_eq, hs_a, hs_b] at hrodd1
        rw [h2m2_eq] at hrodd2
        have hmx0 : fx m - x₀ = -ψ (m - 1) * ψ (m + 1) / ψ m ^ 2 := by
          rw [fx_def]; ring
        have hmm : fx m - fx (m - 1) = -ψ (m + m - 1) / (ψ (m - 1) ^ 2 * ψ m ^ 2) := by
          have hfxmm : fx (m - 1) = x₀ - ψ (m - 1 - 1) * ψ m / ψ (m - 1) ^ 2 := by
            simp only [fx_def, hs_b]
          rw [fx_def, hfxmm]
          field_simp [hψmm, hψm]
          change ψ (m + m - 1) = ψ (m + 1) * ψ (m - 1) ^ 3 - ψ (m - 1 - 1) * ψ m ^ 3 at hrodd1
          rw [hrodd1]; ring
        have hmp : fx m - fx (m + 1) = ψ (m + m + 1) / (ψ m ^ 2 * ψ (m + 1) ^ 2) := by
          have hfxmp : fx (m + 1) = x₀ - ψ m * ψ (m + 2) / ψ (m + 1) ^ 2 := by
            simp only [fx_def, Nat.add_sub_cancel]
          rw [fx_def, hfxmp]
          field_simp [hψm, hψmp]
          change ψ (m + m + 1) = ψ (m + 2) * ψ m ^ 3 - ψ (m - 1) * ψ (m + 1) ^ 3 at hrodd2
          rw [hrodd2]; ring
        have h4ym : 4 * ym ^ 2 = ψ (m + m) ^ 2 / ψ m ^ 8 := by
          rw [hym_eq, fy_def, ← hk_eq]; field_simp [hψm, h2K]; ring
        have hrhs : (fx m - fx (m - 1)) * (fx m - fx (m + 1)) *
            (fx m - x₀) ^ 2 = -ψ (m + m - 1) * ψ (m + m + 1) / ψ m ^ 8 := by
          rw [hmm, hmp, hmx0]
          field_simp [hψmm, hψm, hψmp]
        rw [h4ym, hrhs] at hid2
        have h4y_ne : ψ (m + m) ^ 2 / ψ m ^ 8 ≠ 0 :=
          div_ne_zero (pow_ne_zero 2 hψk_ne) (pow_ne_zero 8 hψm)
        have hsol : xk - x₀ = (-ψ (m + m - 1) * ψ (m + m + 1) / ψ m ^ 8) /
            (ψ (m + m) ^ 2 / ψ m ^ 8) :=
          eq_div_of_mul_eq h4y_ne (by linear_combination hid2)
        have hsimp : (-ψ (m + m - 1) * ψ (m + m + 1) / ψ m ^ 8) / (ψ (m + m) ^ 2 / ψ m ^ 8) =
            -ψ (m + m - 1) * ψ (m + m + 1) / ψ (m + m) ^ 2 := by
          field_simp [hψm, hψk_ne]
        rw [fx_def]
        linear_combination hsol + hsimp
      have hxk : ∃ y h, (m + m) • P₀ = .some (fx (m + m)) y h := ⟨yk, hxk_eq ▸ hkn, hxk_eq ▸ hke⟩
      exact ⟨hψk_ne, hxk, finish_y hψk_ne hxk (by omega)⟩
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hψm, ym, hmn, hme⟩ := get_x m (by omega) (by omega)
      obtain ⟨hψmp, ymp, hmpn, hmpe⟩ := get_x (m + 1) (by omega) (by omega)
      obtain ⟨_, hmye⟩ := get_y m (by omega) (by omega)
      obtain ⟨_, hmpye⟩ := get_y (m + 1) (by omega) (by omega)
      have hym_eq : ym = fy m := by
        rw [hme, Affine.Point.some.injEq] at hmye; exact hmye.2
      have hymp_eq : ymp = fy (m + 1) := by
        rw [hmpe, Affine.Point.some.injEq] at hmpye; exact hmpye.2
      have hdiff_x : fx (m + 1) - fx m = -ψ (2 * m + 1) / (ψ m ^ 2 * ψ (m + 1) ^ 2) := by
        have hrodd := psiVal_odd W h₁ h₂ h₃ he₀ (m := m) hm2
        have hfxmp : fx (m + 1) = x₀ - ψ m * ψ (m + 2) / ψ (m + 1) ^ 2 := by
          simp only [fx_def, Nat.add_sub_cancel]
        rw [hfxmp, fx_def]
        field_simp [hψm, hψmp]
        linear_combination hrodd
      have hxmp_ne : fx (m + 1) ≠ fx m := by
        intro hxx
        have he := x_eq_imp (by omega) (by omega) (by omega) hmpe hme hxx
        omega
      have hψk_ne : ψ (2 * m + 1) ≠ 0 := by
        intro h0
        apply hxmp_ne
        have : fx (m + 1) - fx m = 0 := by rw [hdiff_x, h0]; simp
        exact sub_eq_zero.mp this
      have hkne := hns (2 * m + 1) (by omega) (by omega)
      obtain ⟨xk, yk, hkn, hke⟩ := eq_some_of_ne_zero hkne
      have hadd_m : (Affine.Point.some (fx (m + 1)) ymp hmpn) +
          (Affine.Point.some (fx m) ym hmn) = .some xk yk hkn := by
        rw [← hmpe, ← hme, ← add_nsmul, show m + 1 + m = 2 * m + 1 by omega, hke]
      have hsub_m : (Affine.Point.some (fx (m + 1)) ymp hmpn) -
          (Affine.Point.some (fx m) ym hmn) = P₀ := by
        rw [← hmpe, ← hme]
        have : m • P₀ + P₀ = (m + 1) • P₀ := by rw [succ_nsmul]
        rw [← this, add_sub_cancel_left]
      have hid := x_add_sub_eq h₁ h₂ h₃ hxmp_ne hadd_m hsub_m
      have hxk_eq : xk = fx (2 * m + 1) := by
        have h1' : xk = x₀ + -4 * ymp * ym / (fx (m + 1) - fx m) ^ 2 := by
          linear_combination hid
        rw [h1', hymp_eq, hym_eq, fy_def, fy_def, hdiff_x, fx_def]
        have ha1 : 2 * m + 1 - 1 = 2 * m := by omega
        have ha2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [ha1, ha2]
        field_simp [hψm, hψmp, hψk_ne, h2K]; ring
      have hxk : ∃ y h, (2 * m + 1) • P₀ = .some (fx (2 * m + 1)) y h :=
        ⟨yk, hxk_eq ▸ hkn, hxk_eq ▸ hke⟩
      exact ⟨hψk_ne, hxk, finish_y hψk_ne hxk (by omega)⟩

/-- Corollary 1: If `P₀ = (x₀, y₀)` has exact additive order `d ≥ 3`, then `(W.preΨ' d).eval x₀ = 0`. -/
lemma eval_preΨ'_eq_zero_of_addOrderOf [DecidableEq K] (h2K : (2 : K) ≠ 0) {W : WeierstrassCurve K}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {d : ℕ} (hd3 : 3 ≤ d)
    {x₀ y₀ : K} {h₀ : W.toAffine.Nonsingular x₀ y₀}
    (hord : addOrderOf (Affine.Point.some x₀ y₀ h₀ : W.toAffine.Point) = d) :
    (W.preΨ' d).eval x₀ = 0 := by
  set P₀ : W.toAffine.Point := .some x₀ y₀ h₀
  have hns : ∀ j : ℕ, 1 ≤ j → j < d → j • P₀ ≠ 0 := by
    intro j hj1 hjd hj0
    have hdvd : d ∣ j := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero hj0
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hjd
  have htor : d • P₀ = 0 := hord ▸ addOrderOf_nsmul_eq_zero P₀
  have hy0_ne : y₀ ≠ 0 := by
    intro h0
    have h2z : 2 • P₀ = 0 := by
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
      rw [short_negY W h₁ h₃, h0, neg_zero]
    exact hns 2 (by omega) (by omega) h2z
  have hmain := divpoly_strong_ind h2K h₁ h₂ h₃ hd3 hns
  have hdm1 := hmain (d - 1) (by omega) (by omega)
  have hdm2 := hmain (d - 2) (by omega) (by omega)
  obtain ⟨ydm1, hdm1n, hdm1e⟩ := hdm1.2.1
  have hneg : (d - 1) • P₀ = -P₀ := by
    have : (d - 1) • P₀ + P₀ = 0 := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega), htor]
    exact eq_neg_of_add_eq_zero_left this
  rw [hneg, show P₀ = .some x₀ y₀ h₀ from rfl, Affine.Point.neg_some,
    Affine.Point.some.injEq] at hdm1e
  have hfx_eq : x₀ - psiVal W x₀ y₀ (d - 1 - 1) * psiVal W x₀ y₀ (d - 1 + 1) /
      psiVal W x₀ y₀ (d - 1) ^ 2 = x₀ := hdm1e.1.symm
  rw [show d - 1 - 1 = d - 2 by omega, show d - 1 + 1 = d by omega] at hfx_eq
  have hprod0 : psiVal W x₀ y₀ (d - 2) * psiVal W x₀ y₀ d = 0 := by
    have : psiVal W x₀ y₀ (d - 2) * psiVal W x₀ y₀ d / psiVal W x₀ y₀ (d - 1) ^ 2 = 0 := by
      linear_combination -hfx_eq
    exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 hdm1.1)
  have hψd0 : psiVal W x₀ y₀ d = 0 := (mul_eq_zero.mp hprod0).resolve_left hdm2.1
  rw [psiVal] at hψd0
  rcases mul_eq_zero.mp hψd0 with h | h
  · exact h
  · exfalso
    split_ifs at h
    · exact mul_ne_zero h2K hy0_ne h
    · exact one_ne_zero h

/-- Corollary 2: For odd `p ≥ 5`, if `j • P₀ ≠ 0` for all `1 ≤ j ≤ p + 1`, then
`(W.preΨ' p).eval x₀ ≠ 0` and `p • P₀ = (Φ_p(x₀)/preΨ'_p(x₀)^2, (Ω_p(x₀)/preΨ'_p(x₀)^3) * y₀)`. -/
lemma divpoly_mul_p_of_not_torsion [DecidableEq K] (h2K : (2 : K) ≠ 0) {W : WeierstrassCurve K}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {p : ℕ} (hp5 : 5 ≤ p) (hp_odd : Odd p)
    {x₀ y₀ : K} {h₀ : W.toAffine.Nonsingular x₀ y₀}
    (hns : ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 →
      j • (Affine.Point.some x₀ y₀ h₀ : W.toAffine.Point) ≠ 0) :
    (W.preΨ' p).eval x₀ ≠ 0 ∧
      ∃ h, p • (Affine.Point.some x₀ y₀ h₀ : W.toAffine.Point) =
        Affine.Point.some
          ((W.Φ p).eval x₀ / (W.preΨ' p).eval x₀ ^ 2)
          (((omegaPoly W p).eval x₀ / (W.preΨ' p).eval x₀ ^ 3) * y₀) h := by
  have he₀ : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆ := (short_eq_iff W h₁ h₂ h₃ _ _).mp h₀.1
  have hmain := divpoly_strong_ind h2K h₁ h₂ h₃ (N := p + 2) (by omega)
    (fun j hj1 hjlt => hns j hj1 (by omega))
  have hp_not_even : ¬Even p := Nat.not_even_iff_odd.mpr hp_odd
  have hpm1_even : Even (p - 1) := by
    rcases hp_odd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hpp1_even : Even (p + 1) := by
    rcases hp_odd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have h2p_even : Even (2 * p) := even_two_mul p
  have hstep_p := hmain p (by omega) (by omega)
  have hstep_p1 := hmain (p + 1) (by omega) (by omega)
  have hψp_ne : (W.preΨ' p).eval x₀ ≠ 0 := by
    simpa [psiVal, if_neg hp_not_even] using hstep_p.1
  obtain ⟨hp_ns, hp_eq⟩ := hstep_p1.2.2 p (by omega) (by omega)
  have hfx_eq :
      x₀ - psiVal W x₀ y₀ (p - 1) * psiVal W x₀ y₀ (p + 1) / psiVal W x₀ y₀ p ^ 2 =
        (W.Φ p).eval x₀ / (W.preΨ' p).eval x₀ ^ 2 := by
    have hΦ_eq : W.Φ p =
        X * W.preΨ' p ^ 2 - W.preΨ' (p + 1) * W.preΨ' (p - 1) * W.Ψ₂Sq := by
      have hp_succ : (p : ℤ) = ((p - 1 : ℕ) + 1 : ℤ) := by omega
      rw [hp_succ, W.Φ_ofNat (p - 1), if_pos hpm1_even, if_pos hpm1_even, mul_one,
        show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega]
    rw [hΦ_eq]
    simp only [psiVal, if_pos hpm1_even, if_pos hpp1_even, if_neg hp_not_even, mul_one,
      eval_sub, eval_mul, eval_pow, eval_X, short_eval_Ψ₂Sq W h₁ h₂ h₃ he₀]
    field_simp [hψp_ne]
  have hfy_eq :
      psiVal W x₀ y₀ (2 * p) / (2 * psiVal W x₀ y₀ p ^ 4) =
        ((omegaPoly W p).eval x₀ / (W.preΨ' p).eval x₀ ^ 3) * y₀ := by
    simp only [psiVal, if_pos h2p_even, if_neg hp_not_even, mul_one]
    rw [preΨ'_two_mul_eq_mul_omegaPoly W (p := p) (by omega), eval_mul]
    field_simp [hψp_ne, h2K]
  refine ⟨hψp_ne, by rw [← hfx_eq, ← hfy_eq]; exact hp_ns, ?_⟩
  rw [hp_eq, Affine.Point.some.injEq]
  exact ⟨hfx_eq, hfy_eq⟩

end ShortDivision



open WeierstrassCurve Polynomial Finset

/-! ### Part C2: Symmetrization pole/2-torsion elimination & Repeated-Frobenius rigidity -/

section Symmetrization

variable {K : Type*} [Field K]

lemma exists_not_mem_finset_of_isAlgClosed [IsAlgClosed K] (s : Finset K) :
    ∃ x : K, x ∉ s := by
  by_cases hs : s = ∅
  · subst hs; exact ⟨0, by simp⟩
  · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    let P : K[X] := 1 + ∏ a ∈ s, (X - C a)
    have hprod_monic : (∏ a ∈ s, (X - C a : K[X])).Monic :=
      monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
    have hprod_deg : (∏ a ∈ s, (X - C a : K[X])).natDegree = s.card := by
      rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a]
      simp
    have hP_deg : P.natDegree = s.card := by
      rw [show P = (∏ a ∈ s, (X - C a)) + 1 by ring]
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact hprod_deg
      · rw [natDegree_one, hprod_deg]; exact hpos
    have hP_deg_ne0 : P.degree ≠ 0 := by
      intro h0
      have : P.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hP_deg_ne0
    refine ⟨x, fun hxs => ?_⟩
    rw [IsRoot.def, eval_add, eval_one, eval_prod] at hx
    have hprod0 : ∏ a ∈ s, (X - C a).eval x = 0 :=
      Finset.prod_eq_zero hxs (by simp)
    rw [hprod0, add_zero] at hx
    exact one_ne_zero hx

lemma poly_eq_zero_of_cofinite_roots [IsAlgClosed K] (P : K[X]) (S : Finset K)
    (h : ∀ x : K, x ∉ S → P.eval x = 0) : P = 0 := by
  classical
  by_contra hP
  obtain ⟨x, hx⟩ := exists_not_mem_finset_of_isAlgClosed (S ∪ P.roots.toFinset)
  have hxS : x ∉ S := fun h1 => hx (Finset.mem_union_left _ h1)
  have hxR : x ∉ P.roots.toFinset := fun h1 => hx (Finset.mem_union_right _ h1)
  exact hxR (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (h x hxS)))

noncomputable def qmul (f : K[X]) (u v : K[X] × K[X]) : K[X] × K[X] :=
  (u.1 * v.1 + f * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

noncomputable def qpow (f : K[X]) (u : K[X] × K[X]) : ℕ → K[X] × K[X]
  | 0 => (1, 0)
  | n + 1 => qmul f (qpow f u n) u

lemma eval_qpow (f a b : K[X]) {x y : K} (hy : y ^ 2 = f.eval x) :
    ∀ n : ℕ,
      (qpow f (a, b) n).1.eval x + (qpow f (a, b) n).2.eval x * y =
        (a.eval x + b.eval x * y) ^ n := by
  intro n
  induction n with
  | zero => simp [qpow]
  | succ n ih =>
    simp only [qpow, qmul, eval_add, eval_mul, pow_succ]
    rw [← ih]
    linear_combination -((qpow f (a, b) n).2.eval x * b.eval x) * hy

noncomputable def qevalHom (f a b w : K[X]) (d : ℕ) (P : K[X]) : K[X] × K[X] :=
  (∑ i ∈ range (d + 1), C (P.coeff i) * w ^ (d - i) * (qpow f (a, b) i).1,
   ∑ i ∈ range (d + 1), C (P.coeff i) * w ^ (d - i) * (qpow f (a, b) i).2)

lemma eval_qevalHom (f a b w : K[X]) {d : ℕ} {P : K[X]} (hP : P.natDegree ≤ d)
    {x y : K} (hy : y ^ 2 = f.eval x) (hw : w.eval x ≠ 0) :
    (qevalHom f a b w d P).1.eval x + (qevalHom f a b w d P).2.eval x * y =
      w.eval x ^ d * P.eval ((a.eval x + b.eval x * y) / w.eval x) := by
  unfold qevalHom
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcomb :
      P.coeff i * w.eval x ^ (d - i) * (qpow f (a, b) i).1.eval x +
        P.coeff i * w.eval x ^ (d - i) * (qpow f (a, b) i).2.eval x * y =
      P.coeff i * w.eval x ^ (d - i) *
        ((qpow f (a, b) i).1.eval x + (qpow f (a, b) i).2.eval x * y) := by ring
  rw [hcomb, eval_qpow f a b hy i, div_pow]
  have hpow : w.eval x ^ d / w.eval x ^ i = w.eval x ^ (d - i) := by
    rw [div_eq_iff (pow_ne_zero i hw), ← pow_add, Nat.sub_add_cancel hid]
  calc
    P.coeff i * w.eval x ^ (d - i) * (a.eval x + b.eval x * y) ^ i
        = P.coeff i * (w.eval x ^ d / w.eval x ^ i) * (a.eval x + b.eval x * y) ^ i := by
          rw [hpow]
    _ = w.eval x ^ d * (P.coeff i * ((a.eval x + b.eval x * y) ^ i / w.eval x ^ i)) := by ring

/-- Exact x-coordinate formula for `(x, y) + (x₁, y₁)` on a short Weierstrass curve when `x ≠ x₁`. -/
lemma short_addX_num_den [DecidableEq K] (W : WeierstrassCurve K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (_h₃ : W.a₃ = 0)
    {x y x₁ y₁ : K} (hx : x ≠ x₁)
    (he : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆)
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + W.a₄ * x₁ + W.a₆) :
    W.toAffine.addX x x₁ (W.toAffine.slope x x₁ y y₁) =
      (x₁ * x ^ 2 + (x₁ ^ 2 + W.a₄) * x + (W.a₄ * x₁ + 2 * W.a₆) - 2 * y₁ * y) /
        (x - x₁) ^ 2 := by
  have hne : x - x₁ ≠ 0 := sub_ne_zero.mpr hx
  simp only [Affine.addX, Affine.slope_of_X_ne hx, h₁, h₂, zero_mul, add_zero, sub_zero]
  field_simp [hne]
  linear_combination he + he₁

/-- Finite set of all points on a short Weierstrass curve with x-coordinate in a given finset. -/
noncomputable def ptsOfX (W : WeierstrassCurve K) (S : Finset K) : Finset W.toAffine.Point := by
  classical
  exact S.biUnion fun x =>
    ((X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆) : K[X]).roots.toFinset).biUnion fun y =>
      if h : W.toAffine.Nonsingular x y then {Affine.Point.some x y h} else ∅

lemma mem_ptsOfX {W : WeierstrassCurve K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {S : Finset K} {x y : K} (h : W.toAffine.Nonsingular x y) (hx : x ∈ S) :
    Affine.Point.some x y h ∈ ptsOfX W S := by
  classical
  unfold ptsOfX
  rw [Finset.mem_biUnion]
  refine ⟨x, hx, Finset.mem_biUnion.mpr ⟨y, ?_, by simp [h]⟩⟩
  have hpoly_ne : (X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆) : K[X]) ≠ 0 := by
    intro hz
    have hc := congrArg (fun g : K[X] => g.coeff 2) hz
    simp only [coeff_sub, coeff_X_pow, coeff_C, coeff_zero] at hc
    norm_num at hc
  rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def]
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  have heq : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
    have h0 := h.1
    rw [Affine.equation_iff] at h0
    change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at h0
    rw [h₁, h₂, h₃] at h0
    linear_combination h0
  exact sub_eq_zero.mpr heq

def xCoord (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x

lemma exists_y_on_short [IsAlgClosed K] (W : WeierstrassCurve K) (x : K) :
    ∃ y : K, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  let Q : K[X] := X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆)
  have hdeg : Q.degree ≠ 0 := by
    have hnd : Q.natDegree = 2 := by
      have hQ : Q = X ^ 2 + C (-(x ^ 3 + W.a₄ * x + W.a₆)) := by
        simp [Q, sub_eq_add_neg]
      rw [hQ, natDegree_add_C, natDegree_X_pow]
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root Q hdeg
  rw [IsRoot.def] at hy
  simp only [Q, eval_sub, eval_pow, eval_X, eval_C] at hy
  exact ⟨y, sub_eq_zero.mp hy⟩

lemma nsmul_injective_of_no_p_torsion [DecidableEq K] {W : WeierstrassCurve K} {p : ℕ}
    (hno_p : ∀ P : W.toAffine.Point, p • P = 0 → P = 0) :
    Function.Injective (fun P : W.toAffine.Point => p • P) := by
  intro P Q hPQ
  dsimp only at hPQ
  have h0 : p • (P - Q) = 0 := by rw [smul_sub, hPQ, sub_self]
  exact sub_eq_zero.mp (hno_p (P - Q) h0)

lemma point_add_eq_some_of_addX_eq [DecidableEq K] {W : WeierstrassCurve K}
    {x₁ y₁ x₂ y₂ u : K} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (hx : x₁ ≠ x₂) (hu : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = u) :
    ∃ y h, (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) + Affine.Point.some x₂ y₂ h₂ =
      Affine.Point.some u y h := by
  have hne : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hx h.1
  have hadd := Affine.Point.add_some (h₁ := h₁) (h₂ := h₂) hne
  generalize_proofs hns at hadd
  refine ⟨W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂), hu ▸ hns, ?_⟩
  rw [hadd, Affine.Point.some.injEq]
  exact ⟨hu, rfl⟩

lemma sub_C_mul_ne_zero_of_mul_p [DecidableEq K] [IsAlgClosed K] {W : WeierstrassCurve K}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hns_all : ∀ x y : K, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ → W.toAffine.Nonsingular x y)
    {p : ℕ} (hno_p : ∀ P : W.toAffine.Point, p • P = 0 → P = 0)
    {BadX : Finset K} {U V : K[X]}
    (hmul_x : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      V.eval x ≠ 0 ∧ ∃ yp hp,
        p • (Affine.Point.some x y h : W.toAffine.Point) =
          Affine.Point.some (U.eval x / V.eval x) yp hp)
    (c : K) :
    U - C c * V ≠ 0 := by
  intro h0
  have hUV : U = C c * V := sub_eq_zero.mp h0
  obtain ⟨x₁, hx₁⟩ := exists_not_mem_finset_of_isAlgClosed BadX
  obtain ⟨x₂, hx₂⟩ := exists_not_mem_finset_of_isAlgClosed (insert x₁ BadX)
  obtain ⟨x₃, hx₃⟩ := exists_not_mem_finset_of_isAlgClosed (insert x₂ (insert x₁ BadX))
  have hx₂_ne : x₂ ≠ x₁ := fun h => hx₂ (Finset.mem_insert.mpr (Or.inl h))
  have hx₂_bad : x₂ ∉ BadX := fun h => hx₂ (Finset.mem_insert_of_mem h)
  have hx₃_ne2 : x₃ ≠ x₂ := fun h => hx₃ (Finset.mem_insert.mpr (Or.inl h))
  have hx₃_ne1 : x₃ ≠ x₁ := fun h => hx₃ (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hx₃_bad : x₃ ∉ BadX := fun h => hx₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  obtain ⟨y₁, hy₁⟩ := exists_y_on_short W x₁
  obtain ⟨y₂, hy₂⟩ := exists_y_on_short W x₂
  obtain ⟨y₃, hy₃⟩ := exists_y_on_short W x₃
  have hn₁ := hns_all x₁ y₁ hy₁
  have hn₂ := hns_all x₂ y₂ hy₂
  have hn₃ := hns_all x₃ y₃ hy₃
  obtain ⟨hV₁, yp₁, hp₁, hmul₁⟩ := hmul_x x₁ y₁ hn₁ hx₁
  obtain ⟨hV₂, yp₂, hp₂, hmul₂⟩ := hmul_x x₂ y₂ hn₂ hx₂_bad
  obtain ⟨hV₃, yp₃, hp₃, hmul₃⟩ := hmul_x x₃ y₃ hn₃ hx₃_bad
  have hc_eval : ∀ x : K, V.eval x ≠ 0 → U.eval x / V.eval x = c := fun x hV => by
    rw [hUV, eval_mul, eval_C, mul_div_cancel_right₀ c hV]
  have hc1 := hc_eval x₁ hV₁
  have hc2 := hc_eval x₂ hV₂
  have hc3 := hc_eval x₃ hV₃
  have hp₁' : W.toAffine.Nonsingular c yp₁ := hc1 ▸ hp₁
  have hp₂' : W.toAffine.Nonsingular c yp₂ := hc2 ▸ hp₂
  have hp₃' : W.toAffine.Nonsingular c yp₃ := hc3 ▸ hp₃
  have hmul₁' : p • (Affine.Point.some x₁ y₁ hn₁ : W.toAffine.Point) =
      Affine.Point.some c yp₁ hp₁' := by
    rw [hmul₁, Affine.Point.some.injEq]; exact ⟨hc1, rfl⟩
  have hmul₂' : p • (Affine.Point.some x₂ y₂ hn₂ : W.toAffine.Point) =
      Affine.Point.some c yp₂ hp₂' := by
    rw [hmul₂, Affine.Point.some.injEq]; exact ⟨hc2, rfl⟩
  have hmul₃' : p • (Affine.Point.some x₃ y₃ hn₃ : W.toAffine.Point) =
      Affine.Point.some c yp₃ hp₃' := by
    rw [hmul₃, Affine.Point.some.injEq]; exact ⟨hc3, rfl⟩
  have hy_sq : ∀ y, W.toAffine.Nonsingular c y → y ^ 2 = c ^ 3 + W.a₄ * c + W.a₆ := by
    intro y h
    have h0 := h.1
    rw [Affine.equation_iff] at h0
    change y ^ 2 + W.a₁ * c * y + W.a₃ * y = c ^ 3 + W.a₂ * c ^ 2 + W.a₄ * c + W.a₆ at h0
    rw [h₁, h₂, h₃] at h0
    linear_combination h0
  have heq12 : yp₂ ^ 2 = yp₁ ^ 2 := (hy_sq yp₂ hp₂').trans (hy_sq yp₁ hp₁').symm
  have heq13 : yp₃ ^ 2 = yp₁ ^ 2 := (hy_sq yp₃ hp₃').trans (hy_sq yp₁ hp₁').symm
  have hinj := nsmul_injective_of_no_p_torsion hno_p
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq12 with h21 | h21
  · have hP : (Affine.Point.some x₂ y₂ hn₂ : W.toAffine.Point) = .some x₁ y₁ hn₁ :=
      hinj (by dsimp only; rw [hmul₂', hmul₁', Affine.Point.some.injEq]; exact ⟨rfl, h21⟩)
    exact hx₂_ne (Affine.Point.some.inj hP).1
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq13 with h31 | h31
    · have hP : (Affine.Point.some x₃ y₃ hn₃ : W.toAffine.Point) = .some x₁ y₁ hn₁ :=
        hinj (by dsimp only; rw [hmul₃', hmul₁', Affine.Point.some.injEq]; exact ⟨rfl, h31⟩)
      exact hx₃_ne1 (Affine.Point.some.inj hP).1
    · have h32 : yp₃ = yp₂ := h31.trans h21.symm
      have hP : (Affine.Point.some x₃ y₃ hn₃ : W.toAffine.Point) = .some x₂ y₂ hn₂ :=
        hinj (by dsimp only; rw [hmul₃', hmul₂', Affine.Point.some.injEq]; exact ⟨rfl, h32⟩)
      exact hx₃_ne2 (Affine.Point.some.inj hP).1

/-- Core symmetrization polynomial identity for any translation point `T = (x₁, y₁)` with
`p • T = (xT, yT)`. -/
lemma sym_poly_id [DecidableEq K] [IsAlgClosed K] {W : WeierstrassCurve K}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hns_all : ∀ x y : K, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ → W.toAffine.Nonsingular x y)
    {p : ℕ} (hno_p : ∀ P : W.toAffine.Point, p • P = 0 → P = 0)
    {BadX : Finset K} {U V : K[X]}
    (hmul_x : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      V.eval x ≠ 0 ∧ ∃ yp hp,
        p • (Affine.Point.some x y h : W.toAffine.Point) =
          Affine.Point.some (U.eval x / V.eval x) yp hp)
    {x₁ y₁ xT yT : K} {hT : W.toAffine.Nonsingular x₁ y₁} {hQT : W.toAffine.Nonsingular xT yT}
    (hpT : p • (Affine.Point.some x₁ y₁ hT : W.toAffine.Point) = Affine.Point.some xT yT hQT) :
    let f : K[X] := X ^ 3 + C W.a₄ * X + C W.a₆
    let S : K[X] := C x₁ * X ^ 2 + C (x₁ ^ 2 + W.a₄) * X + C (W.a₄ * x₁ + 2 * W.a₆)
    let D₁ : K[X] := (X - C x₁) ^ 2
    let d : ℕ := max U.natDegree V.natDegree
    let AU := (qevalHom f S (C (-2 * y₁)) D₁ d U).1
    let BU := (qevalHom f S (C (-2 * y₁)) D₁ d U).2
    let AV := (qevalHom f S (C (-2 * y₁)) D₁ d V).1
    let BV := (qevalHom f S (C (-2 * y₁)) D₁ d V).2
    let NumR : K[X] := 2 * (AU * AV - BU * BV * f)
    let DenR : K[X] := AV ^ 2 - BV ^ 2 * f
    let NumL : K[X] :=
      2 * (C xT * U ^ 2 + C (xT ^ 2 + W.a₄) * U * V + C (W.a₄ * xT + 2 * W.a₆) * V ^ 2)
    let DenL : K[X] := (U - C xT * V) ^ 2
    NumL * DenR = NumR * DenL := by
  intro f S D₁ d AU BU AV BV NumR DenR NumL DenL
  have hUV_xT : U - C xT * V ≠ 0 :=
    sub_C_mul_ne_zero_of_mul_p h₁ h₂ h₃ hns_all hno_p hmul_x xT
  set T : W.toAffine.Point := Affine.Point.some x₁ y₁ hT
  set QT : W.toAffine.Point := Affine.Point.some xT yT hQT
  let badPts : Finset W.toAffine.Point := ptsOfX W BadX
  let BadAll : Finset K :=
    BadX ∪ {x₁} ∪ (badPts.image fun Q => xCoord W (Q - T)) ∪
      (badPts.image fun Q => xCoord W (T - Q)) ∪ (U - C xT * V).roots.toFinset
  apply sub_eq_zero.mp
  apply poly_eq_zero_of_cofinite_roots (NumL * DenR - NumR * DenL) BadAll
  intro x hx_bad
  have hx_not_BadX : x ∉ BadX := fun h =>
    hx_bad (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  have hx_ne_x1 : x ≠ x₁ := fun h =>
    hx_bad (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have hx_not_sub : x ∉ badPts.image fun Q => xCoord W (Q - T) := fun h =>
    hx_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hx_not_tsub : x ∉ badPts.image fun Q => xCoord W (T - Q) := fun h =>
    hx_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hx_not_root : x ∉ (U - C xT * V).roots.toFinset := fun h =>
    hx_bad (Finset.mem_union_right _ h)
  obtain ⟨y, hy⟩ := exists_y_on_short W x
  have hPns : W.toAffine.Nonsingular x y := hns_all x y hy
  set P : W.toAffine.Point := Affine.Point.some x y hPns
  have he_f : y ^ 2 = f.eval x := by simp [f, hy]
  have he_T : y₁ ^ 2 = x₁ ^ 3 + W.a₄ * x₁ + W.a₆ := by
    have h0 := hT.1; rw [Affine.equation_iff] at h0
    change y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆ at h0
    rw [h₁, h₂, h₃] at h0; linear_combination h0
  have he_QT : yT ^ 2 = xT ^ 3 + W.a₄ * xT + W.a₆ := by
    have h0 := hQT.1; rw [Affine.equation_iff] at h0
    change yT ^ 2 + W.a₁ * xT * yT + W.a₃ * yT = xT ^ 3 + W.a₂ * xT ^ 2 + W.a₄ * xT + W.a₆ at h0
    rw [h₁, h₂, h₃] at h0; linear_combination h0
  obtain ⟨hVx_ne, yp, hpP, hmulP⟩ := hmul_x x y hPns hx_not_BadX
  have hUV_ne : (U - C xT * V).eval x ≠ 0 := by
    intro h0; exact hx_not_root (Multiset.mem_toFinset.mpr ((mem_roots hUV_xT).mpr h0))
  have hxP_ne_xT : U.eval x / V.eval x ≠ xT := by
    intro h
    apply hUV_ne
    simp only [eval_sub, eval_mul, eval_C]
    have := (div_eq_iff hVx_ne).mp h
    linear_combination this
  -- Compute x(P + T) and x(-P + T)
  set u1 : K := (S.eval x + (C (-2 * y₁)).eval x * y) / D₁.eval x
  set u2 : K := (S.eval x + (C (-2 * y₁)).eval x * (-y)) / D₁.eval x
  have hD1_ne : D₁.eval x ≠ 0 := by
    simp only [D₁, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hx_ne_x1)
  have hu1_eq : W.toAffine.addX x x₁ (W.toAffine.slope x x₁ y y₁) = u1 := by
    rw [short_addX_num_den W h₁ h₂ h₃ hx_ne_x1 hy he_T]
    simp only [u1, S, D₁, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
  obtain ⟨yPT, hPT_ns, hPT_add⟩ :=
    point_add_eq_some_of_addX_eq (h₁ := hPns) (h₂ := hT) hx_ne_x1 hu1_eq
  have hnegP_ns : W.toAffine.Nonsingular x (-y) := hns_all x (-y) (by rw [neg_sq]; exact hy)
  have hnegP : -P = Affine.Point.some x (-y) hnegP_ns := by
    show -(Affine.Point.some x y hPns) = _
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [Affine.negY, h₁, h₃]⟩
  have hu2_eq : W.toAffine.addX x x₁ (W.toAffine.slope x x₁ (-y) y₁) = u2 := by
    rw [short_addX_num_den W h₁ h₂ h₃ hx_ne_x1 (by rw [neg_sq]; exact hy) he_T]
    simp only [u2, S, D₁, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
  obtain ⟨yNPT, hNPT_ns, hNPT_add'⟩ :=
    point_add_eq_some_of_addX_eq (h₁ := hnegP_ns) (h₂ := hT) hx_ne_x1 hu2_eq
  have hNPT_add : (-P) + T = Affine.Point.some u2 yNPT hNPT_ns := by
    rw [hnegP]; exact hNPT_add'
  have hu1_bad : u1 ∉ BadX := by
    intro hu1b
    apply hx_not_sub
    rw [Finset.mem_image]
    refine ⟨P + T, ?_, ?_⟩
    · rw [show P + T = Affine.Point.some u1 yPT hPT_ns from hPT_add]
      exact mem_ptsOfX h₁ h₂ h₃ _ hu1b
    · rw [add_sub_cancel_right]; rfl
  have hu2_bad : u2 ∉ BadX := by
    intro hu2b
    apply hx_not_tsub
    rw [Finset.mem_image]
    refine ⟨(-P) + T, ?_, ?_⟩
    · rw [hNPT_add]; exact mem_ptsOfX h₁ h₂ h₃ _ hu2b
    · have hsub : T - ((-P) + T) = P := by abel
      rw [hsub]; rfl
  -- Apply hmul_x to P + T and (-P) + T
  obtain ⟨hVu1, yp1, hp1, hmul_PT⟩ := hmul_x u1 yPT hPT_ns hu1_bad
  obtain ⟨hVu2, yp2, hp2, hmul_NPT⟩ := hmul_x u2 yNPT hNPT_ns hu2_bad
  rw [← hPT_add, smul_add, hmulP, hpT] at hmul_PT
  rw [← hNPT_add, smul_add, smul_neg, show P = Affine.Point.some x y hPns from rfl, hmulP, hpT] at hmul_NPT
  -- Compute x(p • P + Q_T) and x(-(p • P) + Q_T)
  have hne_pP : ¬(U.eval x / V.eval x = xT ∧ yp = W.toAffine.negY xT yT) := fun h => hxP_ne_xT h.1
  have hadd_pP := Affine.Point.add_some (h₁ := hpP) (h₂ := hQT) hne_pP
  rw [hadd_pP, Affine.Point.some.injEq] at hmul_PT
  have hneg_pP : -(Affine.Point.some (U.eval x / V.eval x) yp hpP : W.toAffine.Point) =
      Affine.Point.some (U.eval x / V.eval x) (-yp) (hns_all _ (-yp) (by
        rw [neg_sq]
        have h0 := hpP.1; rw [Affine.equation_iff] at h0
        change yp ^ 2 + W.a₁ * _ * yp + W.a₃ * yp = _ at h0
        rw [h₁, h₂, h₃] at h0; linear_combination h0)) := by
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [Affine.negY, h₁, h₃]⟩
  have hne_npP : ¬(U.eval x / V.eval x = xT ∧ -yp = W.toAffine.negY xT yT) := fun h => hxP_ne_xT h.1
  rw [hneg_pP, Affine.Point.add_some hne_npP, Affine.Point.some.injEq] at hmul_NPT
  have he_pP : yp ^ 2 = (U.eval x / V.eval x) ^ 3 + W.a₄ * (U.eval x / V.eval x) + W.a₆ := by
    have h0 := hpP.1; rw [Affine.equation_iff] at h0
    change yp ^ 2 + W.a₁ * _ * yp + W.a₃ * yp = _ at h0
    rw [h₁, h₂, h₃] at h0; linear_combination h0
  have hsum_x :
      U.eval u1 / V.eval u1 + U.eval u2 / V.eval u2 =
        NumL.eval x / DenL.eval x := by
    rw [← hmul_PT.1, ← hmul_NPT.1,
      short_addX_num_den W h₁ h₂ h₃ hxP_ne_xT he_pP he_QT,
      short_addX_num_den W h₁ h₂ h₃ hxP_ne_xT (by rw [neg_sq]; exact he_pP) he_QT]
    simp only [NumL, DenL, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_ofNat]
    have hUVx_ne : U.eval x - xT * V.eval x ≠ 0 := by
      simpa only [eval_sub, eval_mul, eval_C] using hUV_ne
    field_simp [hVx_ne, sub_ne_zero.mpr hxP_ne_xT, hUVx_ne]
    ring
  -- Express NumR(x) and DenR(x) via eval_qevalHom
  have hU_p := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := U) (le_max_left U.natDegree V.natDegree) he_f hD1_ne
  have hU_m := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := U) (le_max_left U.natDegree V.natDegree) (by rw [neg_sq]; exact he_f) hD1_ne
  have hV_p := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := V) (le_max_right U.natDegree V.natDegree) he_f hD1_ne
  have hV_m := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := V) (le_max_right U.natDegree V.natDegree) (by rw [neg_sq]; exact he_f) hD1_ne
  have hDenR_ev : DenR.eval x = D₁.eval x ^ (2 * d) * (V.eval u1 * V.eval u2) := by
    have hfac : DenR.eval x =
        (AV.eval x + BV.eval x * y) * (AV.eval x + BV.eval x * (-y)) := by
      simp only [DenR, eval_sub, eval_mul, eval_pow, ← he_f]; ring
    rw [hfac, hV_p, hV_m]
    rw [show 2 * d = d + d by ring, pow_add]; ring
  have hNumR_ev : NumR.eval x =
      D₁.eval x ^ (2 * d) * (U.eval u1 * V.eval u2 + U.eval u2 * V.eval u1) := by
    have hfac : NumR.eval x =
        (AU.eval x + BU.eval x * y) * (AV.eval x + BV.eval x * (-y)) +
        (AU.eval x + BU.eval x * (-y)) * (AV.eval x + BV.eval x * y) := by
      simp only [NumR, eval_mul, eval_sub, eval_ofNat, ← he_f]; ring
    rw [hfac, hU_p, hU_m, hV_p, hV_m]
    rw [show 2 * d = d + d by ring, pow_add]; ring
  have hDenL_ne : DenL.eval x ≠ 0 := by
    simp only [DenL, eval_pow, eval_sub, eval_mul, eval_C]
    exact pow_ne_zero 2 (by simpa only [eval_sub, eval_mul, eval_C] using hUV_ne)
  simp only [eval_sub, eval_mul]
  apply sub_eq_zero.mpr
  rw [hDenR_ev, hNumR_ev]
  have hcross : NumL.eval x * (V.eval u1 * V.eval u2) =
      (U.eval u1 * V.eval u2 + U.eval u2 * V.eval u1) * DenL.eval x := by
    have h1 := hsum_x
    field_simp [hVu1, hVu2, hDenL_ne] at h1
    linear_combination -h1
  calc
    NumL.eval x * (D₁.eval x ^ (2 * d) * (V.eval u1 * V.eval u2))
        = D₁.eval x ^ (2 * d) * (NumL.eval x * (V.eval u1 * V.eval u2)) := by ring
    _ = D₁.eval x ^ (2 * d) * ((U.eval u1 * V.eval u2 + U.eval u2 * V.eval u1) * DenL.eval x) := by
          rw [hcross]
    _ = D₁.eval x ^ (2 * d) * (U.eval u1 * V.eval u2 + U.eval u2 * V.eval u1) * DenL.eval x := by
          ring

/-- Application 1: No finite poles (`V.natDegree = 0`). -/
lemma denom_natDegree_eq_zero [DecidableEq K] [IsAlgClosed K] (h2K : (2 : K) ≠ 0)
    {W : WeierstrassCurve K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hns_all : ∀ x y : K, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ → W.toAffine.Nonsingular x y)
    {p : ℕ} (hno_p : ∀ P : W.toAffine.Point, p • P = 0 → P = 0)
    {BadX : Finset K} {U V : K[X]} (_hV_ne : V ≠ 0)
    (hcop : ∀ α : K, V.eval α = 0 → U.eval α ≠ 0)
    (hmul_x : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      V.eval x ≠ 0 ∧ ∃ yp hp,
        p • (Affine.Point.some x y h : W.toAffine.Point) =
          Affine.Point.some (U.eval x / V.eval x) yp hp) :
    V.natDegree = 0 := by
  by_contra hVdeg
  have hV_deg_ne0 : V.degree ≠ 0 := by
    intro h0; exact hVdeg (natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
  obtain ⟨α, hαV⟩ := IsAlgClosed.exists_root V hV_deg_ne0
  rw [IsRoot.def] at hαV
  have hαU : U.eval α ≠ 0 := hcop α hαV
  obtain ⟨β, hβ⟩ := exists_y_on_short W α
  have hP0_ns : W.toAffine.Nonsingular α β := hns_all α β hβ
  set P₀ : W.toAffine.Point := Affine.Point.some α β hP0_ns
  have hpP0_ne : p • P₀ ≠ 0 := fun h0 =>
    Affine.Point.some_ne_zero hP0_ns (hno_p P₀ h0)
  cases hpP0_eq : p • P₀ with
  | zero => exact absurd hpP0_eq hpP0_ne
  | some a b hab =>
    let cub : K[X] := X ^ 3 - C (3 * a) * X ^ 2 - C W.a₄ * X - C (W.a₄ * a + 2 * W.a₆)
    have hcub_ne : cub ≠ 0 := by
      intro h0
      have hc := congrArg (fun g : K[X] => g.coeff 3) h0
      simp only [cub, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc
      norm_num at hc
    let badX_T_vals : Finset K := {a} ∪ cub.roots.toFinset
    let badPts : Finset W.toAffine.Point := ptsOfX W BadX
    let BadT : Finset K :=
      BadX ∪ {α} ∪ (badPts.image fun Q => xCoord W (Q - P₀)) ∪
        (badPts.image fun Q => xCoord W (Q + P₀)) ∪
        badX_T_vals.biUnion fun c => (U - C c * V).roots.toFinset
    obtain ⟨x₁, hx₁_bad⟩ := exists_not_mem_finset_of_isAlgClosed BadT
    have hx₁_BadX : x₁ ∉ BadX := fun h =>
      hx₁_bad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
    have hx₁_ne_α : x₁ ≠ α := fun h =>
      hx₁_bad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
    have hx₁_not_sub : x₁ ∉ badPts.image fun Q => xCoord W (Q - P₀) := fun h =>
      hx₁_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hx₁_not_add : x₁ ∉ badPts.image fun Q => xCoord W (Q + P₀) := fun h =>
      hx₁_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hx₁_not_biU : x₁ ∉ badX_T_vals.biUnion fun c => (U - C c * V).roots.toFinset := fun h =>
      hx₁_bad (Finset.mem_union_right _ h)
    obtain ⟨y₁, hy₁⟩ := exists_y_on_short W x₁
    have hTns : W.toAffine.Nonsingular x₁ y₁ := hns_all x₁ y₁ hy₁
    set T : W.toAffine.Point := Affine.Point.some x₁ y₁ hTns
    obtain ⟨hVx₁, yT, hQT, hpT⟩ := hmul_x x₁ y₁ hTns hx₁_BadX
    set xT : K := U.eval x₁ / V.eval x₁
    have hxT_not_in : xT ∉ badX_T_vals := by
      intro hin
      apply hx₁_not_biU
      rw [Finset.mem_biUnion]
      refine ⟨xT, hin, Multiset.mem_toFinset.mpr ((mem_roots
        (sub_C_mul_ne_zero_of_mul_p h₁ h₂ h₃ hns_all hno_p hmul_x xT)).mpr ?_)⟩
      rw [IsRoot.def, eval_sub, eval_mul, eval_C]
      simp only [xT]
      rw [div_mul_cancel₀ _ hVx₁, sub_self]
    have hxT_ne_a : xT ≠ a := fun h => hxT_not_in (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))
    have hcub_ne0 : cub.eval xT ≠ 0 := fun h0 =>
      hxT_not_in (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hcub_ne).mpr h0)))
    have hid := sym_poly_id h₁ h₂ h₃ hns_all hno_p hmul_x hpT
    have hev := congrArg (eval α) hid
    set f : K[X] := X ^ 3 + C W.a₄ * X + C W.a₆
    set S : K[X] := C x₁ * X ^ 2 + C (x₁ ^ 2 + W.a₄) * X + C (W.a₄ * x₁ + 2 * W.a₆)
    set D₁ : K[X] := (X - C x₁) ^ 2
    set d : ℕ := max U.natDegree V.natDegree
    have hD1_ne : D₁.eval α ≠ 0 := by
      simp only [D₁, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hx₁_ne_α.symm)
    have he_fα : β ^ 2 = f.eval α := by simp [f, hβ]
    set u1 : K := (S.eval α + (C (-2 * y₁)).eval α * β) / D₁.eval α
    set u2 : K := (S.eval α + (C (-2 * y₁)).eval α * (-β)) / D₁.eval α
    have hu1_eq : W.toAffine.addX α x₁ (W.toAffine.slope α x₁ β y₁) = u1 := by
      rw [short_addX_num_den W h₁ h₂ h₃ hx₁_ne_α.symm hβ hy₁]
      simp only [u1, S, D₁, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
    obtain ⟨yP0T, hP0T_ns, hP0T_add⟩ :=
      point_add_eq_some_of_addX_eq (h₁ := hP0_ns) (h₂ := hTns) hx₁_ne_α.symm hu1_eq
    have hnegP0_ns : W.toAffine.Nonsingular α (-β) := hns_all α (-β) (by rw [neg_sq]; exact hβ)
    have hnegP0 : -P₀ = Affine.Point.some α (-β) hnegP0_ns := by
      show -(Affine.Point.some α β hP0_ns) = _
      rw [Affine.Point.neg_some, Affine.Point.some.injEq]
      exact ⟨rfl, by simp [Affine.negY, h₁, h₃]⟩
    have hu2_eq : W.toAffine.addX α x₁ (W.toAffine.slope α x₁ (-β) y₁) = u2 := by
      rw [short_addX_num_den W h₁ h₂ h₃ hx₁_ne_α.symm (by rw [neg_sq]; exact hβ) hy₁]
      simp only [u2, S, D₁, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
    obtain ⟨yNP0T, hNP0T_ns, hNP0T_add'⟩ :=
      point_add_eq_some_of_addX_eq (h₁ := hnegP0_ns) (h₂ := hTns) hx₁_ne_α.symm hu2_eq
    have hNP0T_add : (-P₀) + T = Affine.Point.some u2 yNP0T hNP0T_ns := by
      rw [hnegP0]; exact hNP0T_add'
    have hu1_bad : u1 ∉ BadX := by
      intro hu1b; apply hx₁_not_sub; rw [Finset.mem_image]
      refine ⟨P₀ + T, by rw [show P₀ + T = Affine.Point.some u1 yP0T hP0T_ns from hP0T_add]; exact mem_ptsOfX h₁ h₂ h₃ _ hu1b, ?_⟩
      have : (P₀ + T) - P₀ = T := by abel
      rw [this]; rfl
    have hu2_bad : u2 ∉ BadX := by
      intro hu2b; apply hx₁_not_add; rw [Finset.mem_image]
      refine ⟨(-P₀) + T, by rw [hNP0T_add]; exact mem_ptsOfX h₁ h₂ h₃ _ hu2b, ?_⟩
      have : ((-P₀) + T) + P₀ = T := by abel
      rw [this]; rfl
    obtain ⟨hVu1, yp1, hp1, hmul_P0T⟩ := hmul_x u1 yP0T hP0T_ns hu1_bad
    obtain ⟨hVu2, yp2, hp2, hmul_NP0T⟩ := hmul_x u2 yNP0T hNP0T_ns hu2_bad
    rw [← hP0T_add, smul_add, show Affine.Point.some α β hP0_ns = P₀ from rfl, hpP0_eq, hpT] at hmul_P0T
    rw [← hNP0T_add, smul_add, smul_neg, hpP0_eq, hpT] at hmul_NP0T
    have he_ab : b ^ 2 = a ^ 3 + W.a₄ * a + W.a₆ := by
      have h0 := hab.1; rw [Affine.equation_iff] at h0
      change b ^ 2 + W.a₁ * a * b + W.a₃ * b = _ at h0
      rw [h₁, h₂, h₃] at h0; linear_combination h0
    have he_QT : yT ^ 2 = xT ^ 3 + W.a₄ * xT + W.a₆ := by
      have h0 := hQT.1; rw [Affine.equation_iff] at h0
      change yT ^ 2 + W.a₁ * xT * yT + W.a₃ * yT = _ at h0
      rw [h₁, h₂, h₃] at h0; linear_combination h0
    have hne_ab : ¬(a = xT ∧ b = W.toAffine.negY xT yT) := fun h => hxT_ne_a h.1.symm
    rw [Affine.Point.add_some hne_ab, Affine.Point.some.injEq] at hmul_P0T
    have hneg_ab : -(Affine.Point.some a b hab : W.toAffine.Point) =
        Affine.Point.some a (-b) (hns_all a (-b) (by rw [neg_sq]; exact he_ab)) := by
      rw [Affine.Point.neg_some, Affine.Point.some.injEq]
      exact ⟨rfl, by simp [Affine.negY, h₁, h₃]⟩
    have hne_nab : ¬(a = xT ∧ -b = W.toAffine.negY xT yT) := fun h => hxT_ne_a h.1.symm
    rw [hneg_ab, Affine.Point.add_some hne_nab, Affine.Point.some.injEq] at hmul_NP0T
    have hsum_rhs :
        U.eval u1 / V.eval u1 + U.eval u2 / V.eval u2 =
          2 * (xT * a ^ 2 + (xT ^ 2 + W.a₄) * a + (W.a₄ * xT + 2 * W.a₆)) / (a - xT) ^ 2 := by
      rw [← hmul_P0T.1, ← hmul_NP0T.1,
        short_addX_num_den W h₁ h₂ h₃ hxT_ne_a.symm he_ab he_QT,
        short_addX_num_den W h₁ h₂ h₃ hxT_ne_a.symm (by rw [neg_sq]; exact he_ab) he_QT]
      field_simp [sub_ne_zero.mpr hxT_ne_a.symm]
      ring
    -- Evaluate NumL, DenL, NumR, DenR at α
    have hU_p := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := U) (le_max_left U.natDegree V.natDegree) he_fα hD1_ne
    have hU_m := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := U) (le_max_left U.natDegree V.natDegree) (by rw [neg_sq]; exact he_fα) hD1_ne
    have hV_p := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := V) (le_max_right U.natDegree V.natDegree) he_fα hD1_ne
    have hV_m := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := V) (le_max_right U.natDegree V.natDegree) (by rw [neg_sq]; exact he_fα) hD1_ne
    set AU := (qevalHom f S (C (-2 * y₁)) D₁ d U).1
    set BU := (qevalHom f S (C (-2 * y₁)) D₁ d U).2
    set AV := (qevalHom f S (C (-2 * y₁)) D₁ d V).1
    set BV := (qevalHom f S (C (-2 * y₁)) D₁ d V).2
    have hDenR_ev : (AV ^ 2 - BV ^ 2 * f).eval α =
        D₁.eval α ^ (2 * d) * (V.eval u1 * V.eval u2) := by
      have hfac : (AV ^ 2 - BV ^ 2 * f).eval α =
          (AV.eval α + BV.eval α * β) * (AV.eval α + BV.eval α * (-β)) := by
        simp only [eval_sub, eval_mul, eval_pow, ← he_fα]; ring
      rw [hfac, hV_p, hV_m, show 2 * d = d + d by ring, pow_add]; ring
    have hNumR_ev : (2 * (AU * AV - BU * BV * f)).eval α =
        D₁.eval α ^ (2 * d) * (U.eval u1 * V.eval u2 + U.eval u2 * V.eval u1) := by
      have hfac : (2 * (AU * AV - BU * BV * f)).eval α =
          (AU.eval α + BU.eval α * β) * (AV.eval α + BV.eval α * (-β)) +
          (AU.eval α + BU.eval α * (-β)) * (AV.eval α + BV.eval α * β) := by
        simp only [eval_mul, eval_sub, eval_ofNat, ← he_fα]; ring
      rw [hfac, hU_p, hU_m, hV_p, hV_m, show 2 * d = d + d by ring, pow_add]; ring
    rw [eval_mul, hDenR_ev] at hev
    conv at hev => rhs; rw [eval_mul, hNumR_ev]
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_ofNat, hαV,
      mul_zero, zero_pow two_ne_zero, add_zero, sub_zero] at hev
    have hfactor : D₁.eval α ^ (2 * d) * U.eval α ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hD1_ne) (pow_ne_zero 2 hαU)
    have h2xT : 2 * xT * (V.eval u1 * V.eval u2) =
        U.eval u1 * V.eval u2 + U.eval u2 * V.eval u1 := by
      apply mul_left_cancel₀ hfactor
      linear_combination hev
    have h2xT_eq : 2 * xT = U.eval u1 / V.eval u1 + U.eval u2 / V.eval u2 := by
      field_simp [hVu1, hVu2]
      linear_combination h2xT
    rw [hsum_rhs] at h2xT_eq
    have hcub0 : cub.eval xT = 0 := by
      have hne_axT : a - xT ≠ 0 := sub_ne_zero.mpr hxT_ne_a.symm
      field_simp [hne_axT] at h2xT_eq
      simp only [cub, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
      linear_combination h2xT_eq
    exact hcub_ne0 hcub0

/-- Application 2: Once `V = 1`, the polynomial `U₁` fixes every 2-torsion x-coordinate `e`. -/
lemma eval_two_torsion_fixed [DecidableEq K] [IsAlgClosed K] (h2K : (2 : K) ≠ 0)
    {W : WeierstrassCurve K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hns_all : ∀ x y : K, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ → W.toAffine.Nonsingular x y)
    {p : ℕ} (hp_odd : Odd p) (hno_p : ∀ P : W.toAffine.Point, p • P = 0 → P = 0)
    {BadX : Finset K} {U₁ : K[X]}
    (hmul_x : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      ∃ yp hp,
        p • (Affine.Point.some x y h : W.toAffine.Point) =
          Affine.Point.some (U₁.eval x) yp hp)
    {e : K} (he0 : e ^ 3 + W.a₄ * e + W.a₆ = 0) :
    U₁.eval e = e := by
  by_contra hne
  set u := U₁.eval e
  have hmul_1 : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      (1 : K[X]).eval x ≠ 0 ∧ ∃ yp hp,
        p • (Affine.Point.some x y h : W.toAffine.Point) =
          Affine.Point.some (U₁.eval x / (1 : K[X]).eval x) yp hp := by
    intro x y h hx
    obtain ⟨yp, hp, hmul⟩ := hmul_x x y h hx
    refine ⟨by simp, yp, by simpa using hp, ?_⟩
    rw [hmul, Affine.Point.some.injEq]
    simp
  have hPe_ns : W.toAffine.Nonsingular e 0 := hns_all e 0 (by rw [zero_pow two_ne_zero, he0])
  set Pe : W.toAffine.Point := Affine.Point.some e 0 hPe_ns
  have h2Pe : 2 • Pe = 0 := by
    rw [two_nsmul]
    show Affine.Point.some e 0 hPe_ns + Affine.Point.some e 0 hPe_ns = 0
    rw [Affine.Point.add_self_of_Y_eq]
    simp [Affine.negY, h₁, h₃]
  have hpPe : p • Pe = Pe := by
    rcases hp_odd with ⟨k, rfl⟩
    rw [add_nsmul, mul_comm 2 k, mul_nsmul', h2Pe, smul_zero, zero_add, one_nsmul]
  let G : K[X] :=
    (X * C (u ^ 2) + (X ^ 2 + C W.a₄) * C u + (C W.a₄ * X + C (2 * W.a₆))) * (C e - X) ^ 2 -
    (X * C (e ^ 2) + (X ^ 2 + C W.a₄) * C e + (C W.a₄ * X + C (2 * W.a₆))) * (C u - X) ^ 2
  have hG_ne : G ≠ 0 := by
    intro h0
    have hc4 := congrArg (fun g : K[X] => g.coeff 4) h0
    have hexp : G = C (u - e) * X ^ 4 +
        C (u ^ 2 - e ^ 2) * X ^ 3 +
        C (3 * e ^ 2 * u - 3 * e * u ^ 2 + 3 * W.a₄ * u - 3 * W.a₄ * e) * X ^ 2 +
        C (W.a₄ * e ^ 2 - W.a₄ * u ^ 2 + 4 * W.a₆ * u - 4 * W.a₆ * e) * X +
        C ((W.a₄ * u + 2 * W.a₆) * e ^ 2 - (W.a₄ * e + 2 * W.a₆) * u ^ 2) := by
      simp only [G, map_sub, map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hexp] at hc4
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc4
    norm_num at hc4
    exact hne (sub_eq_zero.mp hc4)
  let badXT : Finset K := {e, u} ∪ G.roots.toFinset
  let badPts : Finset W.toAffine.Point := ptsOfX W BadX
  let BadT : Finset K :=
    BadX ∪ {e} ∪ (badPts.image fun Q => xCoord W (Q - Pe)) ∪
      badXT.biUnion fun c => (U₁ - C c * 1).roots.toFinset
  obtain ⟨x₁, hx₁_bad⟩ := exists_not_mem_finset_of_isAlgClosed BadT
  have hx₁_BadX : x₁ ∉ BadX := fun h =>
    hx₁_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hx₁_ne_e : x₁ ≠ e := fun h =>
    hx₁_bad (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have hx₁_not_sub : x₁ ∉ badPts.image fun Q => xCoord W (Q - Pe) := fun h =>
    hx₁_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hx₁_not_biU : x₁ ∉ badXT.biUnion fun c => (U₁ - C c * 1).roots.toFinset := fun h =>
    hx₁_bad (Finset.mem_union_right _ h)
  obtain ⟨y₁, hy₁⟩ := exists_y_on_short W x₁
  have hTns : W.toAffine.Nonsingular x₁ y₁ := hns_all x₁ y₁ hy₁
  set T : W.toAffine.Point := Affine.Point.some x₁ y₁ hTns
  obtain ⟨yT, hQT, hpT⟩ := hmul_x x₁ y₁ hTns hx₁_BadX
  set xT : K := U₁.eval x₁
  have hxT_not_in : xT ∉ badXT := by
    intro hin
    apply hx₁_not_biU
    rw [Finset.mem_biUnion]
    refine ⟨xT, hin, Multiset.mem_toFinset.mpr ((mem_roots
      (sub_C_mul_ne_zero_of_mul_p h₁ h₂ h₃ hns_all hno_p hmul_1 xT)).mpr ?_)⟩
    simp [xT]
  have hxT_ne_e : xT ≠ e := fun h =>
    hxT_not_in (Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl h)))
  have hxT_ne_u : xT ≠ u := fun h =>
    hxT_not_in (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
  have hG_ne0 : G.eval xT ≠ 0 := fun h0 =>
    hxT_not_in (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hG_ne).mpr h0)))
  have hid := sym_poly_id h₁ h₂ h₃ hns_all hno_p hmul_1 (by simpa using hpT)
  have hev := congrArg (eval e) hid
  set f : K[X] := X ^ 3 + C W.a₄ * X + C W.a₆
  set S : K[X] := C x₁ * X ^ 2 + C (x₁ ^ 2 + W.a₄) * X + C (W.a₄ * x₁ + 2 * W.a₆)
  set D₁ : K[X] := (X - C x₁) ^ 2
  set d : ℕ := max U₁.natDegree (1 : K[X]).natDegree
  have hD1_ne : D₁.eval e ≠ 0 := by
    simp only [D₁, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hx₁_ne_e.symm)
  have he_fe : (0 : K) ^ 2 = f.eval e := by
    simp only [f, eval_add, eval_pow, eval_mul, eval_C, eval_X, zero_pow two_ne_zero, he0]
  set u1 : K := (S.eval e + (C (-2 * y₁)).eval e * 0) / D₁.eval e
  have hu1_eq : W.toAffine.addX e x₁ (W.toAffine.slope e x₁ 0 y₁) = u1 := by
    rw [short_addX_num_den W h₁ h₂ h₃ hx₁_ne_e.symm (by rw [zero_pow two_ne_zero, he0]) hy₁]
    simp only [u1, S, D₁, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
  obtain ⟨yPeT, hPeT_ns, hPeT_add⟩ :=
    point_add_eq_some_of_addX_eq (h₁ := hPe_ns) (h₂ := hTns) hx₁_ne_e.symm hu1_eq
  have hu1_bad : u1 ∉ BadX := by
    intro hu1b; apply hx₁_not_sub; rw [Finset.mem_image]
    refine ⟨Pe + T, by rw [show Pe + T = Affine.Point.some u1 yPeT hPeT_ns from hPeT_add]; exact mem_ptsOfX h₁ h₂ h₃ _ hu1b, ?_⟩
    have : (Pe + T) - Pe = T := by abel
    rw [this]; rfl
  obtain ⟨yp1, hp1, hmul_PeT⟩ := hmul_x u1 yPeT hPeT_ns hu1_bad
  rw [← hPeT_add, smul_add, show Affine.Point.some e 0 hPe_ns = Pe from rfl, hpPe, hpT] at hmul_PeT
  have hne_eT : ¬(e = xT ∧ (0 : K) = W.toAffine.negY xT yT) := fun h => hxT_ne_e h.1.symm
  rw [show Pe = Affine.Point.some e 0 hPe_ns from rfl,
    Affine.Point.add_some hne_eT, Affine.Point.some.injEq] at hmul_PeT
  have he_QT : yT ^ 2 = xT ^ 3 + W.a₄ * xT + W.a₆ := by
    have h0 := hQT.1; rw [Affine.equation_iff] at h0
    change yT ^ 2 + W.a₁ * xT * yT + W.a₃ * yT = _ at h0
    rw [h₁, h₂, h₃] at h0; linear_combination h0
  have hU1_u1 : U₁.eval u1 =
      (xT * e ^ 2 + (xT ^ 2 + W.a₄) * e + (W.a₄ * xT + 2 * W.a₆)) / (e - xT) ^ 2 := by
    rw [← hmul_PeT.1, short_addX_num_den W h₁ h₂ h₃ hxT_ne_e.symm
      (by rw [zero_pow two_ne_zero, he0]) he_QT]
    ring
  -- Evaluate NumR, DenR at e using eval_qevalHom with y = 0
  have hU_0 := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := U₁) (le_max_left U₁.natDegree (1 : K[X]).natDegree) he_fe hD1_ne
  have hV_0 := eval_qevalHom f S (C (-2 * y₁)) D₁ (P := (1 : K[X])) (le_max_right U₁.natDegree (1 : K[X]).natDegree) he_fe hD1_ne
  simp only [mul_zero, add_zero, eval_one, mul_one] at hU_0 hV_0
  set AU := (qevalHom f S (C (-2 * y₁)) D₁ d U₁).1
  set BU := (qevalHom f S (C (-2 * y₁)) D₁ d U₁).2
  set AV := (qevalHom f S (C (-2 * y₁)) D₁ d (1 : K[X])).1
  set BV := (qevalHom f S (C (-2 * y₁)) D₁ d (1 : K[X])).2
  have hfe0 : f.eval e = 0 := by rw [← he_fe, zero_pow two_ne_zero]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_ofNat,
    hfe0, mul_zero, sub_zero, mul_one, one_pow] at hev
  rw [hU_0, hV_0] at hev
  have hD_pow_ne : D₁.eval e ^ d * D₁.eval e ^ d ≠ 0 :=
    mul_ne_zero (pow_ne_zero d hD1_ne) (pow_ne_zero d hD1_ne)
  have hcancel :
      2 * (xT * u ^ 2 + (xT ^ 2 + W.a₄) * u + (W.a₄ * xT + 2 * W.a₆)) =
        2 * U₁.eval u1 * (u - xT) ^ 2 := by
    apply mul_left_cancel₀ hD_pow_ne
    have : D₁.eval e ^ d * D₁.eval e ^ d *
        (2 * (xT * u ^ 2 + (xT ^ 2 + W.a₄) * u + (W.a₄ * xT + 2 * W.a₆))) =
        D₁.eval e ^ d * D₁.eval e ^ d * (2 * U₁.eval u1 * (u - xT) ^ 2) := by
      have hu1_simp : u1 = S.eval e / D₁.eval e := by simp [u1]
      have hev' :
          2 * (xT * u ^ 2 + (xT ^ 2 + W.a₄) * u + (W.a₄ * xT + 2 * W.a₆)) * (D₁.eval e ^ d) ^ 2 =
            2 * (D₁.eval e ^ d * U₁.eval u1 * D₁.eval e ^ d) * (u - xT) ^ 2 := by
        simpa only [hu1_simp, xT, u, d] using hev
      linear_combination hev'
    exact this
  rw [hU1_u1] at hcancel
  have hG0 : G.eval xT = 0 := by
    have hne_exT : e - xT ≠ 0 := sub_ne_zero.mpr hxT_ne_e.symm
    have hcancel' :
        (xT * u ^ 2 + (xT ^ 2 + W.a₄) * u + (W.a₄ * xT + 2 * W.a₆)) * (e - xT) ^ 2 =
          (xT * e ^ 2 + (xT ^ 2 + W.a₄) * e + (W.a₄ * xT + 2 * W.a₆)) * (u - xT) ^ 2 := by
      have h1 := mul_left_cancel₀ h2K (by linear_combination hcancel :
        2 * (xT * u ^ 2 + (xT ^ 2 + W.a₄) * u + (W.a₄ * xT + 2 * W.a₆)) =
          2 * ((xT * e ^ 2 + (xT ^ 2 + W.a₄) * e + (W.a₄ * xT + 2 * W.a₆)) / (e - xT) ^ 2 *
            (u - xT) ^ 2))
      field_simp [hne_exT] at h1
      linear_combination h1
    simp only [G, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    linear_combination hcancel'
  exact hG_ne0 hG0

end Symmetrization

/-! ### Part C3: Squarefree cancellation & Repeated-Frobenius rigidity -/

section Rigidity

variable {K : Type*} [Field K]

lemma dvd_of_sq_dvd_sq_mul_squarefree [IsAlgClosed K] {f : K[X]}
    (hf_sf : ∀ α : K, ¬((X - C α) ^ 2 ∣ f)) :
    ∀ (q Ω : K[X]), q ≠ 0 → q ^ 2 ∣ Ω ^ 2 * f → q ∣ Ω := by
  intro q
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    intro Ω hq_ne hdvd
    by_cases hn0 : n = 0
    · have hu : IsUnit q := isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hq_ne, hdeg, hn0]; rfl)
      exact hu.dvd
    · have hq_deg : q.degree ≠ 0 := by
        rw [degree_eq_natDegree hq_ne, hdeg]
        exact_mod_cast hn0
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q hq_deg
      rcases dvd_iff_isRoot.mpr hα with ⟨q', hq'⟩
      have hq'_ne : q' ≠ 0 := right_ne_zero_of_mul (hq' ▸ hq_ne)
      have hq'_deg : q'.natDegree < n := by
        rw [← hdeg, hq', natDegree_mul (X_sub_C_ne_zero α) hq'_ne, natDegree_X_sub_C]
        omega
      have hsq_dvd : (X - C α) ^ 2 ∣ Ω ^ 2 * f := by
        refine dvd_trans ?_ hdvd
        rw [hq', mul_pow]
        exact dvd_mul_right _ _
      have hΩ_dvd : X - C α ∣ Ω := by
        by_contra hndvd
        have hcop1 : IsCoprime (X - C α) Ω :=
          (irreducible_X_sub_C α).coprime_iff_not_dvd.mpr hndvd
        have hcop2 : IsCoprime ((X - C α) ^ 2) (Ω ^ 2) := (hcop1.pow_left).pow_right
        exact hf_sf α (hcop2.dvd_of_dvd_mul_left hsq_dvd)
      rcases hΩ_dvd with ⟨Ω', hΩ'⟩
      have hdvd' : q' ^ 2 ∣ Ω' ^ 2 * f := by
        rcases hdvd with ⟨R, hR⟩
        rw [hq', hΩ', mul_pow, mul_pow] at hR
        have hR' : (X - C α) ^ 2 * (Ω' ^ 2 * f) = (X - C α) ^ 2 * (q' ^ 2 * R) := by
          linear_combination hR
        have hcancel := mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero α)) hR'
        exact ⟨R, hcancel⟩
      rcases ih q'.natDegree hq'_deg q' rfl Ω' hq'_ne hdvd' with ⟨T, hT⟩
      exact ⟨T, by rw [hΩ', hq', hT]; ring⟩

lemma exists_poly_H_of_omega_eq [IsAlgClosed K] {f Ψ Ω U₁ : K[X]}
    (hΨ : Ψ ≠ 0) (hf_sf : ∀ α : K, ¬((X - C α) ^ 2 ∣ f))
    (hid : Ω ^ 2 * f = Ψ ^ 6 * f.comp U₁) :
    ∃ H : K[X], H ^ 2 * f = f.comp U₁ := by
  have hdvd : (Ψ ^ 3) ^ 2 ∣ Ω ^ 2 * f := ⟨f.comp U₁, by rw [hid]; ring⟩
  rcases dvd_of_sq_dvd_sq_mul_squarefree hf_sf (Ψ ^ 3) Ω (pow_ne_zero 3 hΨ) hdvd with ⟨H, hH⟩
  refine ⟨H, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 6 hΨ)
  calc
    Ψ ^ 6 * (H ^ 2 * f) = (Ψ ^ 3 * H) ^ 2 * f := by ring
    _ = Ω ^ 2 * f := by rw [← hH]
    _ = Ψ ^ 6 * f.comp U₁ := hid

lemma deriv_eq_zero_of_even_mult [DecidableEq K] [IsAlgClosed K]
    {a₀ a₁ a₂ : K} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (B : Finset K) (hB : B.card ≤ 3)
    (P : K[X]) (hdeg : 2 ≤ P.natDegree)
    (heven : ∀ a ∈ ({a₀, a₁, a₂} : Finset K), ∀ r : K, r ∉ B →
      Even ((P - C a).rootMultiplicity r)) :
    derivative P = 0 := by
  by_contra hdP_ne
  let As : Finset K := {a₀, a₁, a₂}
  have hAs_card : As.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [h01, h02]
  have hPa_deg : ∀ a : K, (P - C a).natDegree = P.natDegree := fun a => by
    rw [sub_eq_add_neg, ← C_neg, natDegree_add_C]
  have hPa_ne : ∀ a : K, P - C a ≠ 0 := fun a h0 => by
    have := hPa_deg a; rw [h0, natDegree_zero] at this; omega
  have hPa_sum : ∀ a : K,
      ∑ r ∈ (P - C a).roots.toFinset, (P - C a).rootMultiplicity r = P.natDegree := by
    intro a
    have hroots_card : (P - C a).roots.card = P.natDegree := by
      rw [← hPa_deg a]
      exact IsAlgClosed.splits (P - C a) |> Splits.natDegree_eq_card_roots |>.symm
    rw [← hroots_card]
    have hcount : ∀ r : K, (P - C a).rootMultiplicity r = Multiset.count r (P - C a).roots :=
      fun r => (Polynomial.count_roots (P - C a)).symm ▸ rfl
    simp_rw [hcount]
    exact Multiset.toFinset_sum_count_eq (P - C a).roots
  let Sa : K → Finset K := fun a => (P - C a).roots.toFinset
  have hdisj : Set.PairwiseDisjoint (As : Set K) Sa := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro r hra hrb
    have eva : (P - C a).eval r = 0 := (mem_roots (hPa_ne a)).mp (Multiset.mem_toFinset.mp hra)
    have evb : (P - C b).eval r = 0 := (mem_roots (hPa_ne b)).mp (Multiset.mem_toFinset.mp hrb)
    simp only [eval_sub, eval_C, sub_eq_zero] at eva evb
    exact hab (eva.symm.trans evb)
  let S : Finset K := As.biUnion Sa
  let mult : K → ℕ := fun r => (P - C (P.eval r)).rootMultiplicity r
  have hmult_eq : ∀ a ∈ As, ∀ r ∈ Sa a, mult r = (P - C a).rootMultiplicity r := by
    intro a _ r hr
    have eva : (P - C a).eval r = 0 := (mem_roots (hPa_ne a)).mp (Multiset.mem_toFinset.mp hr)
    simp only [eval_sub, eval_C, sub_eq_zero] at eva
    simp only [mult, eva]
  have hsum_mult : ∑ r ∈ S, mult r = 3 * P.natDegree := by
    rw [Finset.sum_biUnion hdisj]
    have heach : ∀ a ∈ As, ∑ r ∈ Sa a, mult r = P.natDegree := by
      intro a ha
      rw [Finset.sum_congr rfl (fun r hr => hmult_eq a ha r hr)]
      exact hPa_sum a
    rw [Finset.sum_congr rfl heach, Finset.sum_const, hAs_card, smul_eq_mul]
  have hmult_ge1 : ∀ r ∈ S, 1 ≤ mult r := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨a, ha, hra⟩
    rw [hmult_eq a ha r hra]
    have hpos : 0 < (P - C a).rootMultiplicity r :=
      (rootMultiplicity_pos (hPa_ne a)).mpr ((mem_roots (hPa_ne a)).mp (Multiset.mem_toFinset.mp hra))
    omega
  have hmult_ge2 : ∀ r ∈ S, r ∉ B → 2 ≤ mult r := by
    intro r hr hrB
    rcases Finset.mem_biUnion.mp hr with ⟨a, ha, hra⟩
    have hge1 := hmult_ge1 r hr
    rw [hmult_eq a ha r hra] at hge1 ⊢
    rcases heven a ha r hrB with ⟨k, hk⟩
    omega
  -- 2 * S.card ≤ 3 * P.natDegree + 3
  have h2S_le : 2 * S.card ≤ 3 * P.natDegree + 3 := by
    have hsplit : ∑ r ∈ S, 2 ≤ (∑ r ∈ S, mult r) + (S ∩ B).card := by
      have hterm : ∑ r ∈ S, 2 ≤ ∑ r ∈ S, (mult r + if r ∈ B then 1 else 0) := by
        refine Finset.sum_le_sum fun r hr => ?_
        split_ifs with hrB
        · have := hmult_ge1 r hr; omega
        · have := hmult_ge2 r hr hrB; omega
      rw [Finset.sum_add_distrib] at hterm
      have hBsum : (∑ r ∈ S, if r ∈ B then (1 : ℕ) else 0) = (S ∩ B).card := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id]
      omega
    have hSB : (S ∩ B).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans hB
    rw [Finset.sum_const, smul_eq_mul, hsum_mult] at hsplit
    omega
  -- For every r ∈ S, mult r - 1 ≤ (derivative P).rootMultiplicity r
  have hderiv_mult : ∀ r ∈ S, mult r - 1 ≤ (derivative P).rootMultiplicity r := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨a, ha, hra⟩
    rw [hmult_eq a ha r hra]
    set m := (P - C a).rootMultiplicity r
    have hm1 : 1 ≤ m := by
      have := hmult_ge1 r hr; rwa [hmult_eq a ha r hra] at this
    rcases pow_rootMultiplicity_dvd (P - C a) r with ⟨Q, hQ⟩
    have hdvd_deriv : (X - C r) ^ (m - 1) ∣ derivative P := by
      have hder := congrArg derivative hQ
      rw [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_pow,
        derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hder
      have hpow : (X - C r) ^ m = (X - C r) ^ (m - 1) * (X - C r) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hpow] at hder
      refine ⟨C (m : K) * Q + (X - C r) * derivative Q, ?_⟩
      rw [hder, map_natCast]
      ring
    exact (le_rootMultiplicity_iff hdP_ne).mpr hdvd_deriv
  have hsum_deriv : ∑ r ∈ S, (mult r - 1) ≤ P.natDegree - 1 := by
    calc
      ∑ r ∈ S, (mult r - 1)
          ≤ ∑ r ∈ S, (derivative P).rootMultiplicity r := Finset.sum_le_sum hderiv_mult
      _ ≤ ∑ r ∈ (S ∪ (derivative P).roots.toFinset), (derivative P).rootMultiplicity r :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ = ∑ r ∈ (derivative P).roots.toFinset, (derivative P).rootMultiplicity r := by
          refine (Finset.sum_subset Finset.subset_union_right ?_).symm
          intro r _ hr_not
          rw [rootMultiplicity_eq_zero_iff]
          intro hroot
          exact absurd (Multiset.mem_toFinset.mpr ((mem_roots hdP_ne).mpr hroot)) hr_not
      _ = (derivative P).roots.card := by
          have hcount : ∀ r : K, (derivative P).rootMultiplicity r =
              Multiset.count r (derivative P).roots :=
            fun r => (Polynomial.count_roots (derivative P)).symm ▸ rfl
          simp_rw [hcount]
          exact Multiset.toFinset_sum_count_eq (derivative P).roots
      _ ≤ (derivative P).natDegree := Polynomial.card_roots' (derivative P)
      _ ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
  have hsum_sub : ∑ r ∈ S, (mult r - 1) + S.card = 3 * P.natDegree := by
    have : ∑ r ∈ S, (mult r - 1) + ∑ _r ∈ S, 1 = ∑ r ∈ S, mult r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hmult_ge1 r hr)
    simpa [hsum_mult] using this
  omega

lemma exists_comp_X_pow_of_deriv_eq_zero {p : ℕ} [Fact p.Prime] [CharP K p]
    (P : K[X]) (hder : derivative P = 0) :
    ∃ g : K[X], P = g.comp (X ^ p) ∧ P.natDegree = p * g.natDegree := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hcoeff0 : ∀ k : ℕ, ¬(p ∣ k) → P.coeff k = 0 := by
    intro k hndvd
    have hk_ne0 : k ≠ 0 := fun h => hndvd (h ▸ dvd_zero p)
    have hdk := congrArg (fun q : K[X] => q.coeff (k - 1)) hder
    rw [coeff_derivative, coeff_zero, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne0)] at hdk
    have hk_cast : ((k - 1 : ℕ) : K) + 1 = (k : K) := by
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne0)
      have hc := congrArg (Nat.cast (R := K)) hsub
      simpa [Nat.cast_add, Nat.cast_one] using hc
    rw [hk_cast] at hdk
    have hkK : (k : K) ≠ 0 := by
      intro h0
      exact hndvd ((CharP.cast_eq_zero_iff K p k).mp h0)
    exact (mul_eq_zero.mp hdk).resolve_right hkK
  let g : K[X] := ∑ j ∈ range (P.natDegree / p + 1), C (P.coeff (j * p)) * X ^ j
  have hcomp : P = g.comp (X ^ p) := by
    ext k
    have hg_comp : g.comp (X ^ p) =
        ∑ j ∈ range (P.natDegree / p + 1), C (P.coeff (j * p)) * X ^ (j * p) := by
      simp only [g, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_comm p]
    rw [hg_comp, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hdvd : p ∣ k
    · rcases hdvd with ⟨m, rfl⟩
      have hiff : ∀ j ∈ range (P.natDegree / p + 1),
          (if p * m = j * p then P.coeff (j * p) else 0) =
            if m = j then P.coeff (j * p) else 0 := by
        intro j _
        have : p * m = j * p ↔ m = j := by
          rw [mul_comm p m]
          exact ⟨fun h => (Nat.eq_of_mul_eq_mul_right hp_pos h.symm).symm, fun h => by rw [h]⟩
        simp [this]
      rw [Finset.sum_congr rfl hiff, Finset.sum_ite_eq]
      split_ifs with hm
      · rw [mul_comm]
      · rw [Finset.mem_range] at hm
        have hgt : P.natDegree < p * m := by
          have : P.natDegree / p < m := by omega
          have hdiv := Nat.div_add_mod P.natDegree p
          have hmod := Nat.mod_lt P.natDegree hp_pos
          nlinarith
        exact coeff_eq_zero_of_natDegree_lt hgt
    · rw [hcoeff0 k hdvd]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro h; exact hdvd ⟨j, by linarith⟩
  refine ⟨g, hcomp, ?_⟩
  rw [hcomp, natDegree_comp, natDegree_X_pow, mul_comm]

lemma rootMultiplicity_comp_X_pow [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (g : K[X]) (_hg : g ≠ 0) (a r' : K) :
    ((g - C a).comp (X ^ p)).rootMultiplicity r' =
      p * (g - C a).rootMultiplicity (r' ^ p) := by
  by_cases hga : g - C a = 0
  · simp [hga]
  · set m := (g - C a).rootMultiplicity (r' ^ p)
    rcases pow_rootMultiplicity_dvd (g - C a) (r' ^ p) with ⟨Q, hQ⟩
    have hQ_ne : Q.eval (r' ^ p) ≠ 0 := by
      intro hQ0
      rcases dvd_iff_isRoot.mpr hQ0 with ⟨R, rfl⟩
      have hdvd : (X - C (r' ^ p)) ^ (m + 1) ∣ g - C a := ⟨R, by rw [hQ]; ring⟩
      have hle := (le_rootMultiplicity_iff hga).mpr hdvd
      omega
    have hcomp_eq : (g - C a).comp (X ^ p) = (X - C r') ^ (p * m) * Q.comp (X ^ p) := by
      have hXp : (X - C (r' ^ p) : K[X]).comp (X ^ p) = (X - C r') ^ p := by
        rw [sub_comp, X_comp, C_comp, sub_pow_char, ← C_pow]
      rw [hQ, mul_comp, pow_comp, hXp, ← pow_mul]
    have hQcomp_ne : (Q.comp (X ^ p)).eval r' ≠ 0 := by
      rw [eval_comp, eval_pow, eval_X]
      exact hQ_ne
    have hcomp_ne : (g - C a).comp (X ^ p) ≠ 0 := by
      rw [hcomp_eq]
      exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero r')) (fun h0 => hQcomp_ne (by simp [h0]))
    apply le_antisymm
    · by_contra hgt
      have hge : p * m + 1 ≤ ((g - C a).comp (X ^ p)).rootMultiplicity r' := by omega
      have hdvd := (le_rootMultiplicity_iff hcomp_ne).mp hge
      rw [hcomp_eq] at hdvd
      rcases hdvd with ⟨R, hR⟩
      have hpow : (X - C r') ^ (p * m + 1) = (X - C r') ^ (p * m) * (X - C r') := pow_succ _ _
      rw [hpow, mul_assoc] at hR
      have hcancel := mul_left_cancel₀ (pow_ne_zero (p * m) (X_sub_C_ne_zero r')) hR
      have hev := congrArg (eval r') hcancel
      simp at hev
      exact hQ_ne hev
    · exact (le_rootMultiplicity_iff hcomp_ne).mpr ⟨Q.comp (X ^ p), hcomp_eq⟩

lemma repeated_frobenius_rigidity [DecidableEq K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) (hp_odd : Odd p)
    {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    {F H : K[X]} (hF_ge : 3 ≤ F.natDegree) (hF_le : F.natDegree ≤ p ^ 2)
    (hF0 : F.eval 0 = 0) (hF1 : F.eval 1 = 1) (hFt : F.eval t = t)
    (hHF : H ^ 2 * (X * (X - 1) * (X - C t)) = F * (F - 1) * (F - C t)) :
    t ^ (p ^ 2) = t := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hF_ne : F ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hF_ge; omega
  have hFa_ne : ∀ a : K, F - C a ≠ 0 := fun a h0 => by
    have : (F - C a).natDegree = F.natDegree := by rw [sub_eq_add_neg, ← C_neg, natDegree_add_C]
    rw [h0, natDegree_zero] at this; omega
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hHF
    have hprod_ne : F * (F - 1) * (F - C t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hF_ne (by simpa using hFa_ne 1)) (hFa_ne t)
    exact hprod_ne hHF.symm
  -- Show F has even rootMultiplicity outside B = {0, 1, t} for a ∈ {0, 1, t}
  let B : Finset K := {0, 1, t}
  have hB_card : B.card ≤ 3 := by
    calc
      B.card ≤ ({1, t} : Finset K).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({t} : Finset K).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have hF_even : ∀ a ∈ ({(0 : K), 1, t} : Finset K), ∀ r : K, r ∉ B →
      Even ((F - C a).rootMultiplicity r) := by
    intro a ha r hrB
    have hr0 : r ≠ 0 := fun h => hrB (by simp [B, h])
    have hr1 : r ≠ 1 := fun h => hrB (by simp [B, h])
    have hrt : r ≠ t := fun h => hrB (by simp [B, h])
    have hf_ne_r : (X * (X - 1) * (X - C t)).eval r ≠ 0 := by
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C]
      exact mul_ne_zero (mul_ne_zero hr0 (sub_ne_zero.mpr hr1)) (sub_ne_zero.mpr hrt)
    have hprod_ne : F * (F - 1) * (F - C t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hF_ne (by simpa using hFa_ne 1)) (hFa_ne t)
    have hLHS_mult : (H ^ 2 * (X * (X - 1) * (X - C t))).rootMultiplicity r =
        2 * H.rootMultiplicity r := by
      have hf_ne0 : (X * (X - 1) * (X - C t) : K[X]) ≠ 0 := fun h0 => hf_ne_r (by simp [h0])
      rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hH_ne) hf_ne0),
        sq, rootMultiplicity_mul (mul_ne_zero hH_ne hH_ne), ← two_mul,
        rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hf_ne_r), add_zero]
    have hRHS_mult : (F * (F - 1) * (F - C t)).rootMultiplicity r =
        F.rootMultiplicity r + (F - 1).rootMultiplicity r + (F - C t).rootMultiplicity r := by
      rw [rootMultiplicity_mul hprod_ne,
        rootMultiplicity_mul (mul_ne_zero hF_ne (by simpa using hFa_ne 1))]
    have hsum_even :
        F.rootMultiplicity r + (F - 1).rootMultiplicity r + (F - C t).rootMultiplicity r =
          2 * H.rootMultiplicity r := by
      rw [← hRHS_mult, ← hHF, hLHS_mult]
    -- At most one of F, F - 1, F - C t vanishes at r
    by_cases hFr : (F - C a).eval r = 0
    · simp only [eval_sub, eval_C, sub_eq_zero] at hFr
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · have hm1 : (F - 1).rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero_iff.mpr (fun hr => by
            rw [IsRoot.def, eval_sub, eval_one, hFr] at hr; exact absurd hr (by norm_num))
        have hmt : (F - C t).rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero_iff.mpr (fun hr => by
            rw [IsRoot.def, eval_sub, eval_C, hFr, zero_sub, neg_eq_zero] at hr; exact absurd hr ht0)
        rw [map_zero, sub_zero]
        exact ⟨H.rootMultiplicity r, by omega⟩
      · have hm0 : F.rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero_iff.mpr (fun hr => by
            rw [IsRoot.def, hFr] at hr; exact absurd hr one_ne_zero)
        have hmt : (F - C t).rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero_iff.mpr (fun hr => by
            rw [IsRoot.def, eval_sub, eval_C, hFr] at hr
            exact absurd (sub_eq_zero.mp hr).symm ht1)
        rw [map_one]
        exact ⟨H.rootMultiplicity r, by omega⟩
      · have hm0 : F.rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero_iff.mpr (fun hr => by
            rw [IsRoot.def, hFr] at hr; exact absurd hr ht0)
        have hm1 : (F - 1).rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero_iff.mpr (fun hr => by
            rw [IsRoot.def, eval_sub, eval_one, hFr] at hr
            exact absurd (sub_eq_zero.mp hr) ht1)
        exact ⟨H.rootMultiplicity r, by omega⟩
    · rw [rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hFr)]
      exact ⟨0, rfl⟩
  have hdF : derivative F = 0 :=
    deriv_eq_zero_of_even_mult zero_ne_one ht0.symm ht1.symm B hB_card F (by omega) hF_even
  obtain ⟨g, hFg, hdeg_g⟩ := exists_comp_X_pow_of_deriv_eq_zero F hdF
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, natDegree_zero, mul_zero] at hdeg_g; omega
  have hg_pos : 1 ≤ g.natDegree := by nlinarith
  have hg_le_p : g.natDegree ≤ p := by nlinarith
  by_cases hg1 : g.natDegree = 1
  · -- Linear g: F(X) = c₁ X^p + c₀
    have hg_lin : g = C (g.coeff 1) * X + C (g.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
        rw [if_neg (by omega), if_neg (by omega), mul_zero, add_zero]
        exact coeff_eq_zero_of_natDegree_lt (p := g) (by omega)
    have hF_eval : ∀ x : K, F.eval x = g.coeff 1 * x ^ p + g.coeff 0 := fun x => by
      conv_lhs => rw [hFg, eval_comp, hg_lin]
      simp [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have hc0 : g.coeff 0 = 0 := by
      have h0 := hF_eval 0
      rw [hF0, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, zero_add] at h0
      exact h0.symm
    have hc1 : g.coeff 1 = 1 := by
      have h1 := hF_eval 1
      rw [hF1, one_pow, mul_one, hc0, add_zero] at h1
      exact h1.symm
    have htp : t ^ p = t := by
      have ht' := hF_eval t
      rw [hFt, hc1, one_mul, hc0, add_zero] at ht'
      exact ht'.symm
    rw [pow_two, pow_mul, htp, htp]
  · -- g.natDegree ≥ 2: apply deriv_eq_zero_of_even_mult again to g
    have hg_ge2 : 2 ≤ g.natDegree := by omega
    let B' : Finset K := {0, 1, t ^ p}
    have hB'_card : B'.card ≤ 3 := by
      calc
        B'.card ≤ ({1, t ^ p} : Finset K).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({t ^ p} : Finset K).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hg_even : ∀ a ∈ ({(0 : K), 1, t} : Finset K), ∀ r : K, r ∉ B' →
        Even ((g - C a).rootMultiplicity r) := by
      intro a ha r hrB'
      -- Extract a p-th root r' of r in the algebraically closed field K
      let Xp : K[X] := X ^ p - C r
      have hXp_deg : Xp.degree ≠ 0 := by
        have hnd : Xp.natDegree = p := by
          rw [show Xp = X ^ p + C (-r) by simp [Xp, sub_eq_add_neg], natDegree_add_C,
            natDegree_X_pow]
        intro h0
        have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨r', hr'⟩ := IsAlgClosed.exists_root Xp hXp_deg
      rw [IsRoot.def] at hr'
      simp only [Xp, eval_sub, eval_pow, eval_X, eval_C] at hr'
      have hr'_pow : r' ^ p = r := sub_eq_zero.mp hr'
      have hr'_not_B : r' ∉ B := by
        intro hin
        apply hrB'
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hin
        rcases hin with rfl | rfl | rfl
        · rw [← hr'_pow, zero_pow (Fact.out : p.Prime).ne_zero]; simp [B']
        · rw [← hr'_pow, one_pow]; simp [B']
        · rw [← hr'_pow]; simp [B']
      have hev_F := hF_even a ha r' hr'_not_B
      have hcomp_a : (g - C a).comp (X ^ p) = F - C a := by
        rw [sub_comp, C_comp, ← hFg]
      have hmult := rootMultiplicity_comp_X_pow g hg_ne a r'
      rw [hcomp_a, hr'_pow] at hmult
      rw [hmult] at hev_F
      rcases Nat.even_mul.mp hev_F with hp_ev | hg_ev
      · exact absurd hp_ev (Nat.not_even_iff_odd.mpr hp_odd)
      · exact hg_ev
    have hdg : derivative g = 0 :=
      deriv_eq_zero_of_even_mult zero_ne_one ht0.symm ht1.symm B' hB'_card g hg_ge2 hg_even
    obtain ⟨h, hgh, hdeg_h⟩ := exists_comp_X_pow_of_deriv_eq_zero g hdg
    have hh1 : h.natDegree = 1 := by nlinarith
    have hh_lin : h = C (h.coeff 1) * X + C (h.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
        rw [if_neg (by omega), if_neg (by omega), mul_zero, add_zero]
        exact coeff_eq_zero_of_natDegree_lt (p := h) (by omega)
    have hF_eval : ∀ x : K, F.eval x = h.coeff 1 * x ^ (p ^ 2) + h.coeff 0 := fun x => by
      conv_lhs => rw [hFg, hgh, eval_comp, eval_comp, hh_lin]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, ← pow_mul, ← pow_two]
    have hc0 : h.coeff 0 = 0 := by
      have h0 := hF_eval 0
      rw [hF0, zero_pow (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero), mul_zero, zero_add] at h0
      exact h0.symm
    have hc1 : h.coeff 1 = 1 := by
      have h1 := hF_eval 1
      rw [hF1, one_pow, mul_one, hc0, add_zero] at h1
      exact h1.symm
    have htp2 := hF_eval t
    rw [hFt, hc1, one_mul, hc0, add_zero] at htp2
    exact htp2.symm

end Rigidity


/-! ### Final assembly: Deuring theorem for Hasse and Deuring polynomials -/

section FinalAssembly

open WeierstrassCurve Polynomial Finset
open scoped Classical

/-- Given a short Weierstrass curve `W` over an algebraically closed field `K` of prime char `p ≥ 5`
whose cubic splits as `(X + r)(X + r - 1)(X + r - t)` and whose `p`-torsion is trivial,
prove `t ^ (p ^ 2) = t`. -/
lemma short_weierstrass_root_pow_sq {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) (h2K : (2 : K) ≠ 0)
    (W : WeierstrassCurve K) (hW1 : W.a₁ = 0) (hW2 : W.a₂ = 0) (hW3 : W.a₃ = 0)
    {r t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hcubic_eq : ∀ x : K, x ^ 3 + W.a₄ * x + W.a₆ = (x + r) * (x + r - 1) * (x + r - t))
    (hns_all : ∀ x y : K, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ → W.toAffine.Nonsingular x y)
    (hno_p : ∀ P : W.toAffine.Point, p • P = 0 → P = 0) :
    t ^ (p ^ 2) = t := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  set f : K[X] := X ^ 3 + C W.a₄ * X + C W.a₆
  have hf_factor : f = (X - C (-r)) * (X - C (1 - r)) * (X - C (t - r)) := by
    apply sub_eq_zero.mp
    apply poly_eq_zero_of_cofinite_roots _ ∅
    intro x _
    simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [hcubic_eq x]
    ring
  have hf_sf : ∀ α : K, ¬((X - C α) ^ 2 ∣ f) := by
    intro α hdvd
    rw [hf_factor] at hdvd
    have hroot : (X - C α) ∣ (X - C (-r)) * (X - C (1 - r)) * (X - C (t - r)) :=
      dvd_trans (dvd_pow_self _ two_ne_zero) hdvd
    have hα_in : α = -r ∨ α = 1 - r ∨ α = t - r := by
      have hev := dvd_iff_isRoot.mp hroot
      rw [IsRoot.def] at hev
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
      rcases mul_eq_zero.mp hev with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact Or.inl (sub_eq_zero.mp h0)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h2))
    have hd_rem : ∀ (a b c : K), a ≠ b → a ≠ c →
        ¬((X - C a) ^ 2 ∣ (X - C a) * ((X - C b) * (X - C c))) := by
      intro a b c hab hac h
      rcases h with ⟨R, hR⟩
      have hsq : (X - C a) ^ 2 * R = (X - C a) * ((X - C a) * R) := by ring
      rw [hsq] at hR
      have hcancel := mul_left_cancel₀ (X_sub_C_ne_zero a) hR
      have hev := congrArg (eval a) hcancel
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
      exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac) hev
    rcases hα_in with rfl | rfl | rfl
    · apply hd_rem (-r) (1 - r) (t - r) (by intro h; exact zero_ne_one (by linear_combination h))
        (by intro h; exact ht0 (by linear_combination -h))
      simpa [mul_assoc] using hdvd
    · apply hd_rem (1 - r) (-r) (t - r) (by intro h; exact zero_ne_one (by linear_combination -h))
        (by intro h; exact ht1 (by linear_combination -h))
      have : (X - C (-r)) * (X - C (1 - r)) * (X - C (t - r)) =
          (X - C (1 - r)) * ((X - C (-r)) * (X - C (t - r))) := by ring
      rwa [this] at hdvd
    · apply hd_rem (t - r) (-r) (1 - r) (by intro h; exact ht0 (by linear_combination h))
        (by intro h; exact ht1 (by linear_combination h))
      have : (X - C (-r)) * (X - C (1 - r)) * (X - C (t - r)) =
          (X - C (t - r)) * ((X - C (-r)) * (X - C (1 - r))) := by ring
      rwa [this] at hdvd
  -- Build finite BadX avoiding all d-torsion for 2 ≤ d ≤ p + 1
  let BadX : Finset K :=
    {-r, 1 - r, t - r} ∪
      ((Finset.Icc 3 (p + 1)).filter (· ≠ p)).biUnion fun d => (W.preΨ' d).roots.toFinset
  have hnot_tor : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      ∀ j : ℕ, 1 ≤ j → j ≤ p + 1 →
        j • (Affine.Point.some x y h : W.toAffine.Point) ≠ 0 := by
    intro x y h hx_bad j hj1 hjp hj0
    set P : W.toAffine.Point := Affine.Point.some x y h
    have hP_ne : P ≠ 0 := Affine.Point.some_ne_zero h
    set d := addOrderOf P
    have hd_dvd : d ∣ j := addOrderOf_dvd_of_nsmul_eq_zero hj0
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : d ≤ p + 1 := (Nat.le_of_dvd (by omega) hd_dvd).trans hjp
    have hd_ne1 : d ≠ 1 := by
      intro h1
      have hz := addOrderOf_nsmul_eq_zero P
      rw [show addOrderOf P = 1 from h1, one_nsmul] at hz
      exact hP_ne hz
    by_cases hd2 : d = 2
    · have h2P : 2 • P = 0 := by
        have hz := addOrderOf_nsmul_eq_zero P
        rwa [show addOrderOf P = 2 from hd2] at hz
      have hy0 : y = 0 := by
        rw [two_nsmul] at h2P
        by_contra hyne
        have hne_neg : y ≠ W.toAffine.negY x y := by
          rw [short_negY W hW1 hW3]
          intro heq
          exact (mul_eq_zero.mp (by linear_combination heq : (2 : K) * y = 0)).elim h2K hyne
        have hadd := Affine.Point.add_self_of_Y_ne (h₁ := h) hne_neg
        rw [h2P] at hadd
        exact Affine.Point.some_ne_zero _ hadd.symm
      have heq := (short_eq_iff W hW1 hW2 hW3 x y).mp h.1
      rw [hy0, zero_pow two_ne_zero, hcubic_eq x] at heq
      apply hx_bad
      apply Finset.mem_union_left
      rcases mul_eq_zero.mp heq.symm with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · have : x = -r := by linear_combination h0
          simp [this]
        · have : x = 1 - r := by linear_combination h1
          simp [this]
      · have : x = t - r := by linear_combination h2
        simp [this]
    · by_cases hdp : d = p
      · have hpP : p • P = 0 := by
          have hz := addOrderOf_nsmul_eq_zero P
          rwa [show addOrderOf P = p from hdp] at hz
        exact hP_ne (hno_p P hpP)
      · have hd3 : 3 ≤ d := by omega
        have hd_eval0 : (W.preΨ' d).eval x = 0 :=
          eval_preΨ'_eq_zero_of_addOrderOf h2K hW1 hW2 hW3 hd3 (by rfl)
        have hdK_ne : (d : K) ≠ 0 := by
          intro h0
          have hp_dvd_d : p ∣ d := (CharP.cast_eq_zero_iff K p d).mp h0
          rcases hp_dvd_d with ⟨c, hc⟩
          have hc_pos : 1 ≤ c := by nlinarith
          have hc_le : c ≤ 1 := by nlinarith
          have hc1 : c = 1 := by omega
          rw [hc1, mul_one] at hc
          exact hdp hc
        have hpre_ne : W.preΨ' d ≠ 0 := W.preΨ'_ne_zero hdK_ne
        apply hx_bad
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd3, hd_le⟩, hdp⟩,
          Multiset.mem_toFinset.mpr ((mem_roots hpre_ne).mpr hd_eval0)⟩
  -- For all x ∉ BadX, division-polynomial formula holds for p • (x, y)
  have hmul_div : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      (W.preΨ' p).eval x ≠ 0 ∧
        ∃ hp, p • (Affine.Point.some x y h : W.toAffine.Point) =
          Affine.Point.some
            ((W.Φ p).eval x / (W.preΨ' p).eval x ^ 2)
            (((omegaPoly W p).eval x / (W.preΨ' p).eval x ^ 3) * y) hp :=
    fun x y h hx =>
      divpoly_mul_p_of_not_torsion h2K hW1 hW2 hW3 hp5 hp_odd (hnot_tor x y h hx)
  set Ψp : K[X] := W.preΨ' p
  set Φp : K[X] := W.Φ p
  set Ωp : K[X] := omegaPoly W p
  have hΨp_ne : Ψp ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_not_mem_finset_of_isAlgClosed BadX
    obtain ⟨y₀, hy₀⟩ := exists_y_on_short W x₀
    have hne := (hmul_div x₀ y₀ (hns_all x₀ y₀ hy₀) hx₀).1
    intro h0; exact hne (by simp [h0])
  -- Reduce Φp / Ψp^2 to lowest terms U / V
  set Dgcd : K[X] := EuclideanDomain.gcd Φp (Ψp ^ 2)
  have hDgcd_ne : Dgcd ≠ 0 := by
    intro h0
    have hd := EuclideanDomain.gcd_dvd_right Φp (Ψp ^ 2)
    rw [show EuclideanDomain.gcd Φp (Ψp ^ 2) = 0 from h0, zero_dvd_iff] at hd
    exact pow_ne_zero 2 hΨp_ne hd
  obtain ⟨U, hU_eq⟩ := EuclideanDomain.gcd_dvd_left Φp (Ψp ^ 2)
  obtain ⟨V, hV_eq⟩ := EuclideanDomain.gcd_dvd_right Φp (Ψp ^ 2)
  have hV_ne : V ≠ 0 := right_ne_zero_of_mul (hV_eq ▸ pow_ne_zero 2 hΨp_ne)
  have hcop_UV : ∀ α : K, V.eval α = 0 → U.eval α ≠ 0 := by
    intro α hαV hαU
    rcases dvd_iff_isRoot.mpr hαU with ⟨U', hU'⟩
    rcases dvd_iff_isRoot.mpr hαV with ⟨V', hV'⟩
    have hd1 : Dgcd * (X - C α) ∣ Φp := ⟨U', by rw [hU_eq, hU']; ring⟩
    have hd2 : Dgcd * (X - C α) ∣ Ψp ^ 2 := ⟨V', by rw [hV_eq, hV']; ring⟩
    have hdg : Dgcd * (X - C α) ∣ Dgcd := EuclideanDomain.dvd_gcd hd1 hd2
    have hle := natDegree_le_of_dvd hdg hDgcd_ne
    rw [natDegree_mul hDgcd_ne (X_sub_C_ne_zero α), natDegree_X_sub_C] at hle
    omega
  have hmul_UV : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      V.eval x ≠ 0 ∧ ∃ yp hp,
        p • (Affine.Point.some x y h : W.toAffine.Point) =
          Affine.Point.some (U.eval x / V.eval x) yp hp := by
    intro x y h hx
    obtain ⟨hΨx, hp, hmul⟩ := hmul_div x y h hx
    have hΨ2x : (Ψp ^ 2).eval x ≠ 0 := by rw [eval_pow]; exact pow_ne_zero 2 hΨx
    have hDV : Dgcd.eval x * V.eval x = (Ψp ^ 2).eval x := by
      have := congrArg (eval x) hV_eq; simpa [eval_mul] using this.symm
    have hDx_ne : Dgcd.eval x ≠ 0 := left_ne_zero_of_mul (hDV.symm ▸ hΨ2x)
    have hVx_ne : V.eval x ≠ 0 := right_ne_zero_of_mul (hDV.symm ▸ hΨ2x)
    have hratio : Φp.eval x / Ψp.eval x ^ 2 = U.eval x / V.eval x := by
      have hDU : Φp.eval x = Dgcd.eval x * U.eval x := by
        have := congrArg (eval x) hU_eq; simpa [eval_mul] using this
      rw [hDU, ← eval_pow, ← hDV, mul_div_mul_left _ _ hDx_ne]
    refine ⟨hVx_ne, ((Ωp.eval x / Ψp.eval x ^ 3) * y), by rw [← hratio]; exact hp, ?_⟩
    rw [hmul, Affine.Point.some.injEq]
    exact ⟨hratio, rfl⟩
  -- Eliminate denominator V via symmetrization
  have hV_deg0 : V.natDegree = 0 :=
    denom_natDegree_eq_zero h2K hW1 hW2 hW3 hns_all hno_p hV_ne hcop_UV hmul_UV
  have hV_C : V = C (V.coeff 0) := eq_C_of_natDegree_eq_zero hV_deg0
  set c := V.coeff 0
  have hc_ne : c ≠ 0 := by intro h0; apply hV_ne; rw [hV_C, h0, map_zero]
  set U₁ : K[X] := C c⁻¹ * U
  have hΦ_eq : Φp = U₁ * Ψp ^ 2 := by
    calc
      Φp = Dgcd * U := hU_eq
      _ = C c⁻¹ * U * (Dgcd * C c) := by
          rw [mul_comm Dgcd (C c), ← mul_assoc, mul_comm (C c⁻¹ * U), ← mul_assoc, ← C_mul,
            mul_inv_cancel₀ hc_ne, map_one, one_mul, mul_comm]
      _ = U₁ * Ψp ^ 2 := by rw [← hV_C, ← hV_eq]
  have hmul_U1 : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), x ∉ BadX →
      ∃ yp hp, p • (Affine.Point.some x y h : W.toAffine.Point) =
        Affine.Point.some (U₁.eval x) yp hp := by
    intro x y h hx
    obtain ⟨_, yp, hp, hmul⟩ := hmul_UV x y h hx
    have hUx : U.eval x / V.eval x = U₁.eval x := by
      simp only [U₁, hV_C, eval_mul, eval_C]
      field_simp [hc_ne]
    refine ⟨yp, by rw [← hUx]; exact hp, ?_⟩
    rw [hmul, Affine.Point.some.injEq]
    exact ⟨hUx, rfl⟩
  -- U₁ fixes all three 2-torsion x-coordinates -r, 1 - r, t - r
  have hU1_e0 : U₁.eval (-r) = -r :=
    eval_two_torsion_fixed h2K hW1 hW2 hW3 hns_all hp_odd hno_p hmul_U1
      (by rw [hcubic_eq (-r)]; ring)
  have hU1_e1 : U₁.eval (1 - r) = 1 - r :=
    eval_two_torsion_fixed h2K hW1 hW2 hW3 hns_all hp_odd hno_p hmul_U1
      (by rw [hcubic_eq (1 - r)]; ring)
  have hU1_e2 : U₁.eval (t - r) = t - r :=
    eval_two_torsion_fixed h2K hW1 hW2 hW3 hns_all hp_odd hno_p hmul_U1
      (by rw [hcubic_eq (t - r)]; ring)
  -- Degree bounds 3 ≤ U₁.natDegree ≤ p^2
  have hU1_ne : U₁ ≠ 0 := by
    intro h0
    have hΦ0 : Φp = 0 := by rw [hΦ_eq, h0, zero_mul]
    exact W.Φ_ne_zero p hΦ0
  have hΦ_deg : Φp.natDegree = p ^ 2 := by
    simp [Φp]
  have hΨ_deg_lt : Ψp.natDegree < (p ^ 2 - 1) / 2 := by
    have hle : Ψp.natDegree ≤ (p ^ 2 - 1) / 2 := by
      have h1 := W.natDegree_preΨ'_le p
      have hp_not_even : ¬Even p := Nat.not_even_iff_odd.mpr hp_odd
      rw [if_neg hp_not_even] at h1
      exact h1
    have hcoeff0 : Ψp.coeff ((p ^ 2 - 1) / 2) = 0 := by
      have hc := W.coeff_preΨ' p
      have hp_not_even : ¬Even p := Nat.not_even_iff_odd.mpr hp_odd
      rw [if_neg hp_not_even, if_neg hp_not_even] at hc
      rw [show Ψp = W.preΨ' p from rfl, hc, CharP.cast_eq_zero K p]
    by_contra hge
    have heq : Ψp.natDegree = (p ^ 2 - 1) / 2 := by omega
    exact leadingCoeff_ne_zero.mpr hΨp_ne (by rw [leadingCoeff, heq]; exact hcoeff0)
  have hdeg_sum : p ^ 2 = U₁.natDegree + 2 * Ψp.natDegree := by
    rw [← hΦ_deg, hΦ_eq, natDegree_mul hU1_ne (pow_ne_zero 2 hΨp_ne), natDegree_pow]
  have hp2_odd : Odd (p ^ 2) := hp_odd.pow
  have hU1_ge3 : 3 ≤ U₁.natDegree := by
    rcases hp2_odd with ⟨k, hk⟩
    omega
  have hU1_le : U₁.natDegree ≤ p ^ 2 := by omega
  -- Curve equation identity: Ωp^2 * f = Ψp^6 * f.comp U₁
  have homega_id : Ωp ^ 2 * f = Ψp ^ 6 * f.comp U₁ := by
    apply sub_eq_zero.mp
    apply poly_eq_zero_of_cofinite_roots _ BadX
    intro x hx
    obtain ⟨y, hy⟩ := exists_y_on_short W x
    obtain ⟨hΨx, hp, _⟩ := hmul_div x y (hns_all x y hy) hx
    have hcurve := (short_eq_iff W hW1 hW2 hW3 _ _).mp hp.1
    have hU1x : Φp.eval x / Ψp.eval x ^ 2 = U₁.eval x := by
      rw [hΦ_eq, eval_mul, eval_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hΨx)]
    rw [hU1x] at hcurve
    simp only [eval_sub, eval_mul, eval_pow, eval_comp]
    have hfx : f.eval x = y ^ 2 := by simp [f, hy]
    have hfUx : f.eval (U₁.eval x) = U₁.eval x ^ 3 + W.a₄ * U₁.eval x + W.a₆ := by
      simp [f]
    rw [hfx, hfUx, ← hcurve]
    field_simp [hΨx]
    ring
  obtain ⟨H, hH_eq⟩ := exists_poly_H_of_omega_eq hΨp_ne hf_sf homega_id
  -- Shift back to Legendre coordinates F(X) = U₁(X - r) + r
  set F : K[X] := U₁.comp (X - C r) + C r
  set HL : K[X] := H.comp (X - C r)
  have hF_deg : F.natDegree = U₁.natDegree := by
    rw [show F = U₁.comp (X - C r) + C r from rfl, natDegree_add_C, natDegree_comp,
      natDegree_X_sub_C, mul_one]
  have hF0 : F.eval 0 = 0 := by
    simp only [F, eval_add, eval_comp, eval_sub, eval_X, eval_C, zero_sub, hU1_e0, neg_add_cancel]
  have hF1 : F.eval 1 = 1 := by
    simp only [F, eval_add, eval_comp, eval_sub, eval_X, eval_C, hU1_e1, sub_add_cancel]
  have hFt : F.eval t = t := by
    simp only [F, eval_add, eval_comp, eval_sub, eval_X, eval_C, hU1_e2, sub_add_cancel]
  have hf_shift : f.comp (X - C r) = X * (X - 1) * (X - C t) := by
    rw [hf_factor]
    simp only [mul_comp, sub_comp, X_comp, C_comp]
    simp only [map_neg, map_sub, map_one]
    ring
  have hHF : HL ^ 2 * (X * (X - 1) * (X - C t)) = F * (F - 1) * (F - C t) := by
    have hcomp := congrArg (fun q : K[X] => q.comp (X - C r)) hH_eq
    simp only [mul_comp, pow_comp, comp_assoc] at hcomp
    rw [hf_shift] at hcomp
    have hrhs : f.comp (U₁.comp (X - C r)) = F * (F - 1) * (F - C t) := by
      rw [hf_factor]
      simp only [mul_comp, sub_comp, X_comp, C_comp]
      simp only [map_neg, map_sub, map_one, F]
      ring
    rwa [hrhs] at hcomp
  exact repeated_frobenius_rigidity hp5 hp_odd ht0 ht1
    (by omega) (by omega) hF0 hF1 hFt hHF

lemma hasse_root_pow_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (t : AlgebraicClosure (ZMod p)) (htH : aeval t (hassePoly p) = 0) :
    t ^ (p ^ 2) = t := by
  let K := AlgebraicClosure (ZMod p)
  have hp2 : p ≠ 2 := by omega
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have h2K : (2 : K) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have h3K : (3 : K) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have ht0 : t ≠ 0 := by
    intro h; subst h
    rw [aeval_def, eval₂_at_zero, hassePoly_coeff, if_pos (Nat.zero_le _),
      Nat.choose_zero_right] at htH
    simp at htH
  have ht1 : t ≠ 1 := by
    intro h; subst h
    have hev : aeval (1 : K) (hassePoly p) =
        (algebraMap (ZMod p) K) ((hassePoly p).eval 1) := by
      rw [aeval_def, ← eval_map, ← map_one (algebraMap (ZMod p) K), eval_map_apply]
    rw [hev] at htH
    exact hassePoly_eval_one_ne_zero hp2 ((map_eq_zero (algebraMap (ZMod p) K)).mp htH)
  have htH_sum : ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : K) ^ 2 * t ^ k = 0 := by
    have h := htH
    unfold hassePoly at h
    rw [map_sum] at h
    have hcongr : ∑ k ∈ range (p / 2 + 1),
        (aeval t) (C (((p / 2).choose k : ZMod p) ^ 2) * X ^ k) =
        ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : K) ^ 2 * t ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_C, aeval_X_pow]
      simp [map_pow, map_natCast]
    rwa [hcongr] at h
  have hno_p_leg : ∀ P : (legendreCurve t).toAffine.Point, p • P = 0 → P = 0 :=
    fun P hP => legendre_no_p_torsion_algClosure hp5
      (fun c => card_sq_eq_cast hp2 c)
      (fun P hd => sum_eval_eq_neg_coeff P hd)
      (fun t' m => coeff_legendre_pow t' m)
      ht0 ht1 htH_sum P hP
  let r : K := (1 + t) / 3
  have hr3 : 3 * r = 1 + t := mul_div_cancel₀ (1 + t) h3K
  let W : WeierstrassCurve K := VariableChange.mk 1 r 0 0 • legendreCurve t
  have hW1 : W.a₁ = 0 := by
    simp [W, legendreCurve, WeierstrassCurve.variableChange_a₁]
  have hW2 : W.a₂ = 0 := by
    have h : W.a₂ = -(1 + t) + 3 * r := by
      simp [W, legendreCurve, WeierstrassCurve.variableChange_a₂]
    rw [h, hr3]; ring
  have hW3 : W.a₃ = 0 := by
    simp [W, legendreCurve, WeierstrassCurve.variableChange_a₃]
  have hW4 : W.a₄ = t - 2 * r * (1 + t) + 3 * r ^ 2 := by
    simp [W, legendreCurve, WeierstrassCurve.variableChange_a₄]; ring
  have hW6 : W.a₆ = r * t - r ^ 2 * (1 + t) + r ^ 3 := by
    simp [W, legendreCurve, WeierstrassCurve.variableChange_a₆]; ring
  have hcubic_eq : ∀ x : K, x ^ 3 + W.a₄ * x + W.a₆ = (x + r) * (x + r - 1) * (x + r - t) := by
    intro x
    rw [hW4, hW6]
    linear_combination -x ^ 2 * hr3
  have hno_p : ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
    intro P hP
    obtain ⟨Q, rfl⟩ := vc1Hom_surjective (legendreCurve t) r 0 0 P
    have hQ0 : p • Q = 0 := by
      apply vc1Hom_injective (legendreCurve t) r 0 0
      rw [map_nsmul, map_zero]
      exact hP
    rw [hno_p_leg Q hQ0, map_zero]
  have hns_all : ∀ x y : K, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ → W.toAffine.Nonsingular x y := by
    intro x y hy
    have h1 : (legendreCurve t).toAffine.Nonsingular (x + r) y := by
      rw [legendreCurve_nonsingular_iff h2K ht0 ht1, ← hcubic_eq x]
      exact hy
    have h2 := (vc1_nonsingular_iff (legendreCurve t) r 0 0 (x + r) y).mpr h1
    simpa only [add_sub_cancel_right, zero_mul, sub_zero] using h2
  exact short_weierstrass_root_pow_sq hp5 h2K W hW1 hW2 hW3 ht0 ht1 hcubic_eq hns_all hno_p

lemma deuringPoly_dvd_X_pow_sq_sub_X {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    deuringPoly p ∣ X ^ (p ^ 2) - X := by
  have hp2 : p ≠ 2 := by omega
  let K := AlgebraicClosure (ZMod p)
  let i : ZMod p →+* K := algebraMap (ZMod p) K
  let D : (ZMod p)[X] := deuringPoly p
  let DK : K[X] := D.map i
  have hD_monic : D.Monic := deuringPoly_monic hp2
  have hDK_monic : DK.Monic := hD_monic.map i
  have hDK_sep : DK.Separable := (deuringPoly_separable hp5).map
  have hDK_nodup : DK.roots.Nodup := Polynomial.nodup_roots hDK_sep
  have hDK_splits : DK.Splits := IsAlgClosed.splits DK
  have hDK_prod : DK = (DK.roots.map fun α => X - C α).prod := by
    have hcard : DK.roots.card = DK.natDegree := hDK_splits.natDegree_eq_card_roots.symm
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hDK_monic hcard).symm
  -- Every root α of DK satisfies α^(p^2) = α
  have hroot_dvd : ∀ α ∈ DK.roots, X - C α ∣ (X ^ (p ^ 2) - X : K[X]) := by
    intro α hα
    have hα_root : DK.eval α = 0 := (mem_roots hDK_monic.ne_zero).mp hα
    have hα_ne : α ≠ 0 := by
      intro hz; subst hz
      rw [eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero] at hα_root
      exact deuringPoly_eval_zero_ne_zero hp2 ((map_eq_zero i).mp hα_root)
    have hD0 : aeval α (deuringPoly p) = 0 := by rwa [aeval_def, ← eval_map]
    rw [aeval_deuringPoly_eq hp2 hα_ne] at hD0
    have hH0 : aeval (16 / α) (hassePoly p) = 0 :=
      (mul_eq_zero.mp hD0).resolve_left (pow_ne_zero _ hα_ne)
    have h16_div := hasse_root_pow_sq hp5 (16 / α) hH0
    have h16_pow : (16 : K) ^ (p ^ 2) = 16 := by
      have hz : ((16 : ZMod p) ^ (p ^ 2)) = (16 : ZMod p) := by
        rw [pow_two, pow_mul, ZMod.pow_card, ZMod.pow_card]
      have hm := congrArg i hz
      rw [map_pow, map_ofNat] at hm
      exact hm
    have h16_ne : (16 : K) ≠ 0 := by
      have hm : i (16 : ZMod p) ≠ 0 := (_root_.map_ne_zero i).mpr (sixteen_ne_zero_zmod hp2)
      rwa [map_ofNat] at hm
    rw [div_pow, h16_pow] at h16_div
    have hα_p2 : α ^ (p ^ 2) = α := by
      rw [div_eq_div_iff (pow_ne_zero _ hα_ne) hα_ne] at h16_div
      exact (mul_left_cancel₀ h16_ne h16_div).symm
    exact dvd_iff_isRoot.mpr (by simp [IsRoot.def, hα_p2])
  have hDK_dvd : DK ∣ (X ^ (p ^ 2) - X : (ZMod p)[X]).map i := by
    have hmap_target : ((X ^ (p ^ 2) - X : (ZMod p)[X]).map i) = (X ^ (p ^ 2) - X : K[X]) := by
      simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    rw [hmap_target, hDK_prod]
    have hprod_eq : (DK.roots.map fun α => X - C α).prod =
        ∏ α ∈ DK.roots.toFinset, (X - C α) := by
      have htoF : DK.roots.toFinset.val = DK.roots := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hDK_nodup]
      rw [Finset.prod, htoF]
    rw [hprod_eq]
    refine Finset.prod_dvd_of_coprime ?_ fun α hα => hroot_dvd α (Multiset.mem_toFinset.mp hα)
    intro a _ b _ hab
    exact (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun hd =>
      hab (sub_eq_zero.mp (by simpa [IsRoot.def] using dvd_iff_isRoot.mp hd))
  -- Pull back divisibility from K[X] to (ZMod p)[X] via modByMonic
  set P : (ZMod p)[X] := X ^ (p ^ 2) - X
  have hdiv_eq : P = D * (P /ₘ D) + (P %ₘ D) :=
    (Polynomial.modByMonic_add_div P D).symm.trans (add_comm _ _)
  have hrem_dvd : DK ∣ (P %ₘ D).map i := by
    have hm := congrArg (Polynomial.map i) hdiv_eq
    rw [Polynomial.map_add, Polynomial.map_mul] at hm
    have h1 : DK ∣ DK * (P /ₘ D).map i + (P %ₘ D).map i := by rwa [← hm]
    exact (dvd_add_right (dvd_mul_right DK _)).mp h1
  have hrem_zero : P %ₘ D = 0 := by
    by_contra hrem_ne
    have hremK_ne : (P %ₘ D).map i ≠ 0 := by
      intro h0
      exact hrem_ne (Polynomial.map_injective i i.injective (by simpa using h0))
    have hle := natDegree_le_of_dvd hrem_dvd hremK_ne
    have hlt_deg : ((P %ₘ D).map i).degree < DK.degree := by
      rw [Polynomial.degree_map_eq_of_injective i.injective,
        Polynomial.degree_map_eq_of_injective i.injective]
      exact Polynomial.degree_modByMonic_lt P hD_monic
    have hlt_nat : ((P %ₘ D).map i).natDegree < DK.natDegree := by
      rw [Polynomial.degree_eq_natDegree hremK_ne, Polynomial.degree_eq_natDegree hDK_monic.ne_zero] at hlt_deg
      exact WithBot.coe_lt_coe.mp hlt_deg
    omega
  refine ⟨P /ₘ D, ?_⟩
  conv_lhs => rw [hdiv_eq, hrem_zero, add_zero]

end FinalAssembly

end DeuringA115257

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2.H1 := by
  intro p hp hp4
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  exact ⟨DeuringA115257.deuringPoly_dvd_X_pow_sq_sub_X hp5,
    DeuringA115257.isCoprime_deuringPoly_X_pow_sub_X hp4⟩

