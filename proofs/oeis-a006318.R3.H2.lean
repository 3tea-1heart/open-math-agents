import OMAReductions.R_oeis_a006318_R3

-- Step oeis-a006318.R3.H2: hypothesis H2 of reduction oeis-a006318.R3
-- Credit: @ebastos

namespace OMA_A006318_R3_H2

open Finset Polynomial OMA.S_oeis_a006318

-- ============================================================================
-- Section 1: 3-term recurrence for large Schröder numbers via Zeilberger
-- ============================================================================

private def schroderTermQ (n k : ℕ) : ℚ :=
  if k ≤ n then
    ((n + k).factorial : ℚ) /
      (((n - k).factorial : ℚ) * ((k + 1).factorial : ℚ) * (k.factorial : ℚ))
  else 0

private def zeilbergerG (n k : ℕ) : ℚ :=
  if 1 ≤ k ∧ k ≤ n + 2 then
    -((4 * (n : ℚ) + 6) * ((n + k).factorial : ℚ)) /
      (((n + 2 - k).factorial : ℚ) * (k.factorial : ℚ) * ((k - 1).factorial : ℚ))
  else 0

private lemma factorial_cast_ne_zero (m : ℕ) : ((m.factorial : ℕ) : ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero m

private lemma schroderTermQ_eq (n k : ℕ) (hk : k ≤ n) :
    (((n + k).choose (2 * k) : ℕ) : ℚ) * (catalan k : ℚ) = schroderTermQ n k := by
  unfold schroderTermQ
  rw [if_pos hk]
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom k)
  have h1 : (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial = (n + k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
    rwa [show n + k - 2 * k = n - k by omega] at h
  have h2 : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rwa [show 2 * k - k = k by omega] at h
  have hnat : ((n + k).choose (2 * k) * catalan k) *
      ((n - k).factorial * (k + 1).factorial * k.factorial) = (n + k).factorial := by
    rw [Nat.factorial_succ]
    calc
      ((n + k).choose (2 * k) * catalan k) *
          ((n - k).factorial * ((k + 1) * k.factorial) * k.factorial)
        = (n + k).choose (2 * k) * ((k + 1) * catalan k * k.factorial * k.factorial) *
            (n - k).factorial := by ring
      _ = (n + k).choose (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) *
            (n - k).factorial := by rw [hcat]
      _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by rw [h2]
      _ = (n + k).factorial := h1
  have hq : ((((n + k).choose (2 * k) : ℕ) : ℚ) * (catalan k : ℚ)) *
      (((n - k).factorial : ℚ) * ((k + 1).factorial : ℚ) * (k.factorial : ℚ)) =
      ((n + k).factorial : ℚ) := by
    exact_mod_cast hnat
  have hden : (((n - k).factorial : ℚ) * ((k + 1).factorial : ℚ) * (k.factorial : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (factorial_cast_ne_zero _) (factorial_cast_ne_zero _))
      (factorial_cast_ne_zero _)
  exact eq_div_of_mul_eq hden hq

private lemma schroder_cast_eq_sum (n m : ℕ) (hnm : n ≤ m) :
    (schroder n : ℚ) = ∑ k ∈ range (m + 1), schroderTermQ n k := by
  unfold schroder
  push_cast
  have hsub : range (n + 1) ⊆ range (m + 1) := range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    exact schroderTermQ_eq n k (by have := mem_range.mp hk; omega)
  · intro k _ hkn
    unfold schroderTermQ
    rw [if_neg]
    intro hle
    exact hkn (mem_range.mpr (by omega))

private lemma zeilberger_step (n k : ℕ) (hk : k ≤ n + 2) :
    ((n : ℚ) + 3) * schroderTermQ (n + 2) k -
      3 * (2 * (n : ℚ) + 3) * schroderTermQ (n + 1) k +
      (n : ℚ) * schroderTermQ n k =
    zeilbergerG n (k + 1) - zeilbergerG n k := by
  unfold schroderTermQ zeilbergerG
  have hf1 : ∀ m : ℕ, ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    intro m; rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ∀ m : ℕ, ((m + 2).factorial : ℚ) =
      ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    intro m; rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  by_cases hk0 : k = 0
  · subst hk0
    have hpos : 1 ≤ 0 + 1 ∧ 0 + 1 ≤ n + 2 := by omega
    have hneg : ¬ (1 ≤ 0 ∧ 0 ≤ n + 2) := by omega
    rw [if_pos (Nat.zero_le _), if_pos (Nat.zero_le _), if_pos (Nat.zero_le _),
        if_pos hpos, if_neg hneg]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add, Nat.sub_self,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, sub_zero]
    rw [show n + 2 - 1 = n + 1 by omega, hf2 n, hf1 n]
    have hfn : (n.factorial : ℚ) ≠ 0 := factorial_cast_ne_zero n
    have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  · by_cases hkn : k ≤ n
    · have hk1 : 1 ≤ k := by omega
      have hkn1 : k ≤ n + 1 := by omega
      have hkn2 : k ≤ n + 2 := by omega
      have hk1n2 : k + 1 ≤ n + 2 := by omega
      rw [if_pos hkn2, if_pos hkn1, if_pos hkn,
          if_pos ⟨by omega, hk1n2⟩, if_pos ⟨hk1, hkn2⟩]
      have ha1 : n + 2 + k = (n + k) + 2 := by omega
      have ha2 : n + 1 + k = (n + k) + 1 := by omega
      have ha3 : n + (k + 1) = (n + k) + 1 := by omega
      have hb1 : n + 2 - k = (n - k) + 2 := by omega
      have hb2 : n + 1 - k = (n - k) + 1 := by omega
      have hb3 : n + 2 - (k + 1) = (n - k) + 1 := by omega
      have hc1 : k = (k - 1) + 1 := by omega
      have hc2 : k + 1 - 1 = k := by omega
      rw [ha1, ha2, ha3, hb1, hb2, hb3, hc2]
      have hnk_cast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hkn
      have hkm1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk1
      have hkf : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
        conv_lhs => rw [hc1, hf1]
        rw [hkm1_cast]; ring
      rw [hf2 (n + k), hf1 (n + k), hf2 (n - k), hf1 (n - k), hf1 k, hnk_cast]
      have hne1 : ((n - k).factorial : ℚ) ≠ 0 := factorial_cast_ne_zero _
      have hne2 : ((k - 1).factorial : ℚ) ≠ 0 := factorial_cast_ne_zero _
      have hne3 : (k.factorial : ℚ) ≠ 0 := factorial_cast_ne_zero _
      have hne4 : ((k : ℚ) + 1) ≠ 0 := by positivity
      have hne5 : ((n : ℚ) - (k : ℚ) + 1) ≠ 0 := by
        have : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hkn
        linarith
      have hne6 : ((n : ℚ) - (k : ℚ) + 2) ≠ 0 := by
        have : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hkn
        linarith
      rw [hkf] at hne3 ⊢
      push_cast
      field_simp
      ring
    · by_cases hkn1 : k = n + 1
      · subst hkn1
        have h1 : n + 1 ≤ n + 2 := by omega
        have h2 : ¬ (n + 1 ≤ n) := by omega
        rw [if_pos h1, if_pos le_rfl, if_neg h2,
            if_pos ⟨by omega, le_rfl⟩, if_pos ⟨by omega, h1⟩]
        have ha1 : n + 2 + (n + 1) = (2 * n + 1) + 2 := by omega
        have ha2 : n + 1 + (n + 1) = (2 * n + 1) + 1 := by omega
        have ha3 : n + (n + 1 + 1) = (2 * n + 1) + 1 := by omega
        have ha4 : n + (n + 1) = 2 * n + 1 := by omega
        have hb1 : n + 2 - (n + 1) = 1 := by omega
        have hb2 : n + 1 - (n + 1) = 0 := by omega
        have hb3 : n + 2 - (n + 1 + 1) = 0 := by omega
        have hc1 : n + 1 - 1 = n := by omega
        have hc2 : n + 1 + 1 - 1 = n + 1 := by omega
        rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3, hc1, hc2]
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
        rw [hf2 (2 * n + 1), hf1 (2 * n + 1), hf1 (n + 1), hf1 n]
        have hfn : (n.factorial : ℚ) ≠ 0 := factorial_cast_ne_zero n
        have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      · have hkn2 : k = n + 2 := by omega
        subst hkn2
        have h1 : ¬ (n + 2 ≤ n + 1) := by omega
        have h2 : ¬ (n + 2 ≤ n) := by omega
        have h3 : ¬ (1 ≤ n + 2 + 1 ∧ n + 2 + 1 ≤ n + 2) := by omega
        rw [if_pos le_rfl, if_neg h1, if_neg h2, if_neg h3, if_pos ⟨by omega, le_rfl⟩]
        have ha1 : n + 2 + (n + 2) = (2 * n + 2) + 2 := by omega
        have ha2 : n + (n + 2) = 2 * n + 2 := by omega
        have hb1 : n + 2 - (n + 2) = 0 := by omega
        have hc1 : n + 2 - 1 = n + 1 := by omega
        rw [ha1, ha2, hb1, hc1]
        simp only [Nat.factorial_zero, Nat.cast_one]
        rw [hf2 (2 * n + 2), hf1 (n + 2), hf1 (n + 1)]
        have hfn1 : ((n + 1).factorial : ℚ) ≠ 0 := factorial_cast_ne_zero (n + 1)
        have hne1 : ((n : ℚ) + 2) ≠ 0 := by positivity
        have hne2 : ((n : ℚ) + 3) ≠ 0 := by positivity
        push_cast
        field_simp
        ring

theorem schroder_rec (n : ℕ) :
    (n + 3) * schroder (n + 2) + n * schroder n = 3 * (2 * n + 3) * schroder (n + 1) := by
  have hq : ((n : ℚ) + 3) * (schroder (n + 2) : ℚ) -
      3 * (2 * (n : ℚ) + 3) * (schroder (n + 1) : ℚ) +
      (n : ℚ) * (schroder n : ℚ) = 0 := by
    rw [schroder_cast_eq_sum (n + 2) (n + 2) le_rfl,
        schroder_cast_eq_sum (n + 1) (n + 2) (by omega),
        schroder_cast_eq_sum n (n + 2) (by omega)]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hcongr : ∑ k ∈ range (n + 3),
        (((n : ℚ) + 3) * schroderTermQ (n + 2) k -
          3 * (2 * (n : ℚ) + 3) * schroderTermQ (n + 1) k +
          (n : ℚ) * schroderTermQ n k) =
        ∑ k ∈ range (n + 3), (zeilbergerG n (k + 1) - zeilbergerG n k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact zeilberger_step n k (by have := mem_range.mp hk; omega)
    rw [hcongr, Finset.sum_range_sub (zeilbergerG n) (n + 3)]
    unfold zeilbergerG
    have hhi : ¬ (1 ≤ n + 3 ∧ n + 3 ≤ n + 2) := by omega
    have hlo : ¬ (1 ≤ 0 ∧ 0 ≤ n + 2) := by omega
    rw [if_neg hhi, if_neg hlo, sub_zero]
  have hq2 : (((n + 3) * schroder (n + 2) + n * schroder n : ℕ) : ℚ) =
      ((3 * (2 * n + 3) * schroder (n + 1) : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hq2

-- ============================================================================
-- Section 2: Quadratic recurrence for large Schröder numbers via 1st-order ODE
-- ============================================================================

private lemma schroder_0 : schroder 0 = 1 := by
  norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private lemma schroder_1 : schroder 1 = 2 := by
  norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private lemma schroder_2 : schroder 2 = 6 := by
  norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private lemma schroder_3 : schroder 3 = 22 := by
  norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private lemma schroder_4 : schroder 4 = 90 := by
  norm_num [schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private lemma schroder_5 : schroder 5 = 394 := by
  have h := schroder_rec 3
  rw [show 3 + 2 = 5 by rfl, show 3 + 1 = 4 by rfl, schroder_3, schroder_4] at h
  omega

private noncomputable def schroderGen {R : Type*} [CommRing R] (N : ℕ) : Polynomial R :=
  ∑ k ∈ range (N + 1), C (schroder k : R) * X ^ k

private lemma schroderGen_coeff {R : Type*} [CommRing R] (N k : ℕ) :
    (schroderGen (R := R) N).coeff k = if k ≤ N then (schroder k : R) else 0 := by
  unfold schroderGen
  rw [finsetSum_coeff]
  by_cases hk : k ≤ N
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      simp [hne.symm]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : k ≠ j := by have := mem_range.mp hj; omega
    simp [hjk]

private lemma coeff_X_pow_mul_apply {R : Type*} [Semiring R] (m k : ℕ) (f : Polynomial R) :
    (X ^ m * f).coeff k = if m ≤ k then f.coeff (k - m) else 0 := by
  rw [coeff_X_pow_mul']

private lemma coeff_X_mul_apply {R : Type*} [Semiring R] (k : ℕ) (f : Polynomial R) :
    (X * f).coeff k = if 1 ≤ k then f.coeff (k - 1) else 0 := by
  simpa [pow_one] using coeff_X_pow_mul_apply 1 k f

private lemma coeff_mul_zero_of_lt {R : Type*} [CommRing R] {f g : Polynomial R} {M : ℕ}
    (hf : ∀ k ≤ M, f.coeff k = 0) : ∀ k ≤ M, (f * g).coeff k = 0 := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hxk : x.1 ≤ M := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    omega
  rw [hf x.1 hxk, zero_mul]

private lemma coeff_mul_zero_right {R : Type*} [CommRing R] {f g : Polynomial R} {M : ℕ}
    (hg : ∀ k ≤ M, g.coeff k = 0) : ∀ k ≤ M, (f * g).coeff k = 0 := by
  rw [mul_comm]
  exact coeff_mul_zero_of_lt hg

private lemma coeff_schroderGen_ode {R : Type*} [CommRing R] (N : ℕ) :
    let P : Polynomial R := X * (1 - 6 * X + X ^ 2)
    let Q : Polynomial R := 1 - 3 * X
    let S : Polynomial R := schroderGen N
    ∀ k ≤ N, (P * derivative S + Q * S - (1 + X)).coeff k = 0 := by
  intro P Q S k hk
  have hP : P = X - C (6 : R) * X ^ 2 + X ^ 3 := by dsimp [P]; simp only [map_ofNat]; ring
  have hQ : Q = 1 - C (3 : R) * X := by dsimp [Q]; simp only [map_ofNat]
  rw [hP, hQ]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, coeff_sub, coeff_add, coeff_C_mul]
  rw [coeff_X_mul_apply k (derivative S), coeff_X_pow_mul_apply 2 k (derivative S),
      coeff_X_pow_mul_apply 3 k (derivative S), coeff_X_mul_apply k S]
  by_cases hk0 : k = 0
  · subst hk0
    simp [S, schroderGen_coeff, schroder_0]
  · by_cases hk1 : k = 1
    · subst hk1
      simp [S, coeff_derivative, coeff_one, schroderGen_coeff, schroder_0, schroder_1, hk]
      ring
    · have hk2 : 2 ≤ k := by omega
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      rw [coeff_one, coeff_X, if_neg hne0, if_neg hne1.symm, add_zero, sub_zero]
      have hrec := congrArg (fun m : ℕ => (m : R)) (schroder_rec (k - 2))
      have hk_eq : k - 2 + 2 = k := by omega
      have hk1_eq : k - 2 + 1 = k - 1 := by omega
      have h2k : 2 * (k - 2) + 3 = 2 * k - 1 := by omega
      have hk3 : k - 2 + 3 = k + 1 := by omega
      rw [hk_eq, hk1_eq, h2k, hk3] at hrec
      have h1 : (1 : ℕ) ≤ k := by omega
      simp only [h1, hk2, ↓reduceIte, coeff_derivative, S, schroderGen_coeff]
      have hle1 : k - 1 + 1 ≤ N := by omega
      have hle2 : k - 2 + 1 ≤ N := by omega
      have hle3 : k - 1 ≤ N := by omega
      have hkm1 : k - 1 + 1 = k := by omega
      have hkm2 : k - 2 + 1 = k - 1 := by omega
      rw [if_pos hle1, if_pos hle2, if_pos hk, if_pos hle3, hkm1, hkm2]
      by_cases hk3lt : k = 2
      · subst hk3lt
        simp only [show ¬ (3 ≤ (2 : ℕ)) by omega, ↓reduceIte, add_zero]
        norm_num [schroder_0, schroder_1, schroder_2]
      · have h3le : 3 ≤ k := by omega
        rw [if_pos h3le]
        have hle4 : k - 3 + 1 ≤ N := by omega
        have hkm3 : k - 3 + 1 = k - 2 := by omega
        rw [if_pos hle4, hkm3]
        have hc_k1 : ((k - 1 : ℕ) : R) + 1 = (k : R) := by
          have h := congrArg (Nat.cast : ℕ → R) hkm1; push_cast at h; exact h
        have hc_k2 : ((k - 2 : ℕ) : R) + 1 = ((k - 1 : ℕ) : R) := by
          have h := congrArg (Nat.cast : ℕ → R) hkm2; push_cast at h; exact h
        have hc_k3 : ((k - 3 : ℕ) : R) + 1 = ((k - 2 : ℕ) : R) := by
          have h := congrArg (Nat.cast : ℕ → R) hkm3; push_cast at h; exact h
        have hc_2k : ((2 * k - 1 : ℕ) : R) = 2 * ((k - 1 : ℕ) : R) + 1 := by
          have h := congrArg (Nat.cast : ℕ → R) (show 2 * k - 1 = 2 * (k - 1) + 1 by omega)
          push_cast at h; exact h
        push_cast at hrec
        rw [hc_k1, hc_k2, hc_k3]
        rw [hc_2k] at hrec
        linear_combination hrec

private lemma schroderGen_quad_coeff_Q (N : ℕ) :
    let S : Polynomial ℚ := schroderGen N
    ∀ k ≤ N, (X * S ^ 2 - (1 - X) * S + 1).coeff k = 0 := by
  intro S
  set P : Polynomial ℚ := X * (1 - 6 * X + X ^ 2)
  set Q : Polynomial ℚ := 1 - 3 * X
  set W : Polynomial ℚ := X * S ^ 2 - (1 - X) * S + 1
  set B : Polynomial ℚ := P * derivative S + Q * S - (1 + X)
  have hB : ∀ k ≤ N, B.coeff k = 0 := coeff_schroderGen_ode N
  have hWd : derivative W = S ^ 2 + S + (2 * X * S - (1 - X)) * derivative S := by
    dsimp [W]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_pow,
      derivative_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hid : P * derivative W + (1 - X ^ 2) * W = (2 * X * S - (1 - X)) * B := by
    rw [hWd]
    dsimp [P, Q, W, B]
    ring
  have hLHS : ∀ k ≤ N, (P * derivative W + (1 - X ^ 2) * W).coeff k = 0 := by
    intro k hk
    rw [hid]
    exact coeff_mul_zero_right hB k hk
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h0 := hLHS k hk
    have hP : P = X - C (6 : ℚ) * X ^ 2 + X ^ 3 := by dsimp [P]; simp only [map_ofNat]; ring
    rw [hP] at h0
    simp only [sub_mul, add_mul, one_mul, mul_assoc, coeff_sub, coeff_add, coeff_C_mul] at h0
    rw [coeff_X_mul_apply k (derivative W),
        coeff_X_pow_mul_apply 2 k (derivative W),
        coeff_X_pow_mul_apply 3 k (derivative W),
        coeff_X_pow_mul_apply 2 k W] at h0
    have hterm1 : (if 1 ≤ k then (derivative W).coeff (k - 1) else 0) = (k : ℚ) * W.coeff k := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [if_pos (by omega), coeff_derivative, show k - 1 + 1 = k by omega]
        have : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
          have h : k - 1 + 1 = k := by omega
          exact_mod_cast h
        rw [this]; ring
    have hterm2 : (if 2 ≤ k then (derivative W).coeff (k - 2) else 0) = 0 := by
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2, coeff_derivative, ih (k - 2 + 1) (by omega) (by omega), zero_mul]
      · rw [if_neg hk2]
    have hterm3 : (if 3 ≤ k then (derivative W).coeff (k - 3) else 0) = 0 := by
      by_cases hk3 : 3 ≤ k
      · rw [if_pos hk3, coeff_derivative, ih (k - 3 + 1) (by omega) (by omega), zero_mul]
      · rw [if_neg hk3]
    have hterm4 : (if 2 ≤ k then W.coeff (k - 2) else 0) = 0 := by
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2, ih (k - 2) (by omega) (by omega)]
      · rw [if_neg hk2]
    rw [hterm1, hterm2, hterm3, hterm4] at h0
    have hmul : ((k : ℚ) + 1) * W.coeff k = 0 := by linarith
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hmul).resolve_left hne

lemma schroder_quad_nat (k : ℕ) :
    schroder (k + 1) = schroder k + ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, schroder x.1 * schroder x.2 := by
  have h1 : (X * schroderGen (R := ℚ) (k + 1) ^ 2 -
      (1 - X) * schroderGen (R := ℚ) (k + 1) + 1).coeff (k + 1) = 0 :=
    schroderGen_quad_coeff_Q (k + 1) (k + 1) le_rfl
  rw [sub_mul, one_mul, coeff_add, coeff_sub, coeff_sub, coeff_one] at h1
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero] at h1
  rw [coeff_X_mul_apply (k + 1) (schroderGen (R := ℚ) (k + 1) ^ 2),
      coeff_X_mul_apply (k + 1) (schroderGen (R := ℚ) (k + 1)),
      if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel] at h1
  rw [sq, coeff_mul, schroderGen_coeff, schroderGen_coeff,
      if_pos le_rfl, if_pos (by omega)] at h1
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (schroderGen (R := ℚ) (k + 1)).coeff x.1 * (schroderGen (R := ℚ) (k + 1)).coeff x.2 =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (schroder x.1 : ℚ) * (schroder x.2 : ℚ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [schroderGen_coeff, schroderGen_coeff, if_pos (by omega), if_pos (by omega)]
  rw [hsum] at h1
  have hq : (schroder (k + 1) : ℚ) =
      ((schroder k + ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, schroder x.1 * schroder x.2 : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

private lemma coeff_schroderGen_quad {R : Type*} [CommRing R] (N : ℕ) :
    let S : Polynomial R := schroderGen N
    ∀ k ≤ N, (X * S ^ 2 - (1 - X) * S + 1).coeff k = 0 := by
  intro S k hk
  rw [sub_mul, one_mul, coeff_add, coeff_sub, coeff_sub]
  by_cases hk0 : k = 0
  · subst hk0
    simp [S, schroderGen_coeff, schroder_0]
  · have h1le : 1 ≤ k := by omega
    rw [coeff_one, if_neg hk0, add_zero,
        coeff_X_mul_apply k (S ^ 2), coeff_X_mul_apply k S,
        if_pos h1le, if_pos h1le,
        sq, coeff_mul, schroderGen_coeff, schroderGen_coeff,
        if_pos hk, if_pos (by omega)]
    have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k - 1), S.coeff x.1 * S.coeff x.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k - 1), (schroder x.1 : R) * (schroder x.2 : R) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [schroderGen_coeff, schroderGen_coeff, if_pos (by omega), if_pos (by omega)]
    rw [hsum]
    have hnat := congrArg (fun m : ℕ => (m : R)) (schroder_quad_nat (k - 1))
    rw [show k - 1 + 1 = k by omega] at hnat
    push_cast at hnat
    linear_combination -hnat

-- ============================================================================
-- Section 3: Exact ODE for schroderPoly p n and ruling out r >= 4 and r = 3
-- ============================================================================

private lemma schroderPoly_coeff (p n j : ℕ) :
    (schroderPoly p n).coeff j = if j ≤ n then (schroder (n - j) : ZMod p) else 0 := by
  unfold schroderPoly
  rw [finsetSum_coeff]
  by_cases hj : j ≤ n
  · rw [if_pos hj, Finset.sum_eq_single (n - j)]
    · simp [Nat.sub_sub_self hj]
    · intro k hk hne
      have hk' := mem_range.mp hk
      have hne' : j ≠ n - k := by omega
      simp [hne']
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    have hne' : j ≠ n - k := by omega
    simp [hne']

private lemma schroderPoly_shape (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).natDegree = n ∧ (schroderPoly p n).Monic := by
  have hlead : (schroderPoly p n).coeff n = 1 := by
    rw [schroderPoly_coeff, if_pos le_rfl, Nat.sub_self, schroder_0, Nat.cast_one]
  have hd : (schroderPoly p n).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hlead ▸ one_ne_zero)
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  exact ⟨hd, by simpa [Monic, leadingCoeff, hd] using hlead⟩

private lemma schroderPoly_ode (p n : ℕ) :
    -X * (X ^ 2 - C (6 : ZMod p) * X + 1) * derivative (schroderPoly p n) +
      (C ((n + 1 : ℕ) : ZMod p) * X ^ 2 - C ((6 * n + 3 : ℕ) : ZMod p) * X +
        C (n : ZMod p)) * schroderPoly p n =
    X ^ (n + 2) + X ^ (n + 1) -
      C (((n + 2) * schroder (n + 1) : ℕ) : ZMod p) * X +
      C ((n * schroder n : ℕ) : ZMod p) := by
  ext j
  set f := schroderPoly p n
  have hL : -X * (X ^ 2 - C (6 : ZMod p) * X + 1) * derivative f +
      (C ((n + 1 : ℕ) : ZMod p) * X ^ 2 - C ((6 * n + 3 : ℕ) : ZMod p) * X +
        C (n : ZMod p)) * f =
      -(X ^ 3 * derivative f) + C (6 : ZMod p) * (X ^ 2 * derivative f) - (X * derivative f) +
      C ((n + 1 : ℕ) : ZMod p) * (X ^ 2 * f) - C ((6 * n + 3 : ℕ) : ZMod p) * (X * f) +
      C (n : ZMod p) * f := by ring
  rw [hL]
  simp only [coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rw [coeff_X_mul_apply j (derivative f),
      coeff_X_pow_mul_apply 2 j (derivative f),
      coeff_X_pow_mul_apply 3 j (derivative f),
      coeff_X_mul_apply j f,
      coeff_X_pow_mul_apply 2 j f]
  by_cases hj0 : j = 0
  · subst hj0
    simp [f, schroderPoly_coeff]
  · by_cases hj1 : j = 1
    · subst hj1
      have h1 : (1 : ℕ) ≤ 1 := le_rfl
      have h2 : ¬ (2 ≤ (1 : ℕ)) := by omega
      have h3 : ¬ (3 ≤ (1 : ℕ)) := by omega
      simp only [h1, h2, h3, ↓reduceIte, mul_zero, neg_zero, zero_add, add_zero,
        Nat.sub_self, coeff_derivative, Nat.cast_zero, mul_one]
      by_cases hn0 : n = 0
      · subst hn0
        simp [f, schroderPoly_coeff, schroder_0, schroder_1]
        ring
      · have h1n : 1 ≤ n := by omega
        simp only [f, schroderPoly_coeff, h1n, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        have hrec := congrArg (fun m : ℕ => (m : ZMod p)) (schroder_rec (n - 1))
        have hn1 : n - 1 + 2 = n + 1 := by omega
        have hn2 : n - 1 + 1 = n := by omega
        have hn3 : n - 1 + 3 = n + 2 := by omega
        have hn4 : 2 * (n - 1) + 3 = 2 * n + 1 := by omega
        rw [hn1, hn2, hn3, hn4] at hrec
        have hne1 : ¬ (1 = n + 2) := by omega
        have hne2 : ¬ (1 = n + 1) := by omega
        simp only [hne1, hne2, ↓reduceIte, zero_add, zero_sub]
        have hcn1 : ((n - 1 : ℕ) : ZMod p) = (n : ZMod p) - 1 := by
          simpa using (Nat.cast_sub h1n : ((n - 1 : ℕ) : ZMod p) = (n : ZMod p) - (1 : ℕ))
        push_cast at hrec ⊢
        rw [hcn1] at hrec
        linear_combination hrec
    · by_cases hjn : j ≤ n
      · have h1le : 1 ≤ j := by omega
        have h2le : 2 ≤ j := by omega
        have hne_n2 : ¬ (j = n + 2) := by omega
        have hne_n1 : ¬ (j = n + 1) := by omega
        have hne_1 : ¬ (1 = j) := by omega
        have hne_0 : ¬ (j = 0) := by omega
        simp only [h1le, h2le, hne_n2, hne_n1, hne_1, hne_0, ↓reduceIte,
          coeff_derivative, f, schroderPoly_coeff, hjn, mul_zero, sub_zero, add_zero]
        have hj1n : j - 1 ≤ n := by omega
        have hj2n : j - 2 ≤ n := by omega
        have hj1p : j - 1 + 1 = j := by omega
        have hj2p : j - 2 + 1 = j - 1 := by omega
        rw [hj1p, hj2p, if_pos hjn, if_pos hj1n, if_pos hj2n]
        have hrec := congrArg (fun m : ℕ => (m : ZMod p)) (schroder_rec (n - j))
        have hs2 : n - j + 2 = n - (j - 2) := by omega
        have hs1 : n - j + 1 = n - (j - 1) := by omega
        rw [hs2, hs1] at hrec
        by_cases hj3 : 3 ≤ j
        · rw [if_pos hj3]
          have hj3p : j - 3 + 1 = j - 2 := by omega
          rw [hj3p, if_pos hj2n]
          have hcj1 : ((j - 1 : ℕ) : ZMod p) + 1 = (j : ZMod p) := by
            have h := congrArg (Nat.cast : ℕ → ZMod p) hj1p; push_cast at h; exact h
          have hcj2 : ((j - 2 : ℕ) : ZMod p) + 1 = ((j - 1 : ℕ) : ZMod p) := by
            have h := congrArg (Nat.cast : ℕ → ZMod p) hj2p; push_cast at h; exact h
          have hcj3 : ((j - 3 : ℕ) : ZMod p) + 1 = ((j - 2 : ℕ) : ZMod p) := by
            have h := congrArg (Nat.cast : ℕ → ZMod p) hj3p; push_cast at h; exact h
          have hcnj : ((n - j : ℕ) : ZMod p) = (n : ZMod p) - (j : ZMod p) := Nat.cast_sub hjn
          have hcj_1 : ((j - 1 : ℕ) : ZMod p) = (j : ZMod p) - 1 := by
            simpa using (Nat.cast_sub h1le : ((j - 1 : ℕ) : ZMod p) = (j : ZMod p) - (1 : ℕ))
          have hcj_2 : ((j - 2 : ℕ) : ZMod p) = (j : ZMod p) - 2 := Nat.cast_sub h2le
          rw [hcj1, hcj2, hcj3, hcj_1, hcj_2]
          push_cast at hrec ⊢
          rw [hcnj] at hrec
          linear_combination hrec
        · have hj_eq2 : j = 2 := by omega
          subst hj_eq2
          rw [if_neg (by omega : ¬ (3 ≤ (2 : ℕ))), neg_zero, zero_add]
          have hcnj : ((n - 2 : ℕ) : ZMod p) = (n : ZMod p) - 2 := Nat.cast_sub hjn
          push_cast at hrec ⊢
          rw [hcnj] at hrec
          linear_combination hrec
      · by_cases hjn1 : j = n + 1
        · subst hjn1
          have h1le : 1 ≤ n + 1 := by omega
          have h2le : 2 ≤ n + 1 := by omega
          have hne_n2 : ¬ (n + 1 = n + 2) := by omega
          have hne_1 : ¬ (1 = n + 1) := by omega
          have hne_0 : ¬ (n + 1 = 0) := by omega
          simp only [h1le, h2le, hne_n2, hne_1, hne_0, ↓reduceIte,
            coeff_derivative, f, schroderPoly_coeff, mul_zero, sub_zero, add_zero, zero_add]
          have hnot : ¬ (n + 1 ≤ n) := by omega
          have hsub1 : n + 1 - 1 = n := by omega
          have hsub2 : n + 1 - 2 = n - 1 := by omega
          have hsub1p : n + 1 - 1 + 1 = n + 1 := by omega
          have hsub2p : n + 1 - 2 + 1 = n := by omega
          rw [hsub1p, hsub2p, hsub1, hsub2, if_neg hnot, if_pos le_rfl]
          have hn1 : 1 ≤ n := by omega
          have hnm1 : n - 1 ≤ n := by omega
          rw [if_pos hnm1]
          have hnnm1 : n - (n - 1) = 1 := by omega
          rw [Nat.sub_self, hnnm1, schroder_0, schroder_1]
          by_cases h3 : 3 ≤ n + 1
          · rw [if_pos h3]
            have hsub3p : n + 1 - 3 + 1 = n - 1 := by omega
            have hsub3eq : n + 1 - 3 = n - 2 := by omega
            rw [hsub3p, hsub3eq, if_pos hnm1, hnnm1, schroder_1]
            have hc1 : ((n - 1 : ℕ) : ZMod p) + 1 = (n : ZMod p) := by
              have h := congrArg (Nat.cast : ℕ → ZMod p) (show n - 1 + 1 = n by omega)
              push_cast at h; exact h
            have hc2 : ((n - 2 : ℕ) : ZMod p) + 1 = (n : ZMod p) - 1 := by
              have h := congrArg (Nat.cast : ℕ → ZMod p) (show n - 2 + 1 = n - 1 by omega)
              push_cast at h
              rw [h]
              simpa using (Nat.cast_sub hn1 : ((n - 1 : ℕ) : ZMod p) = (n : ZMod p) - (1 : ℕ))
            rw [hc1, hc2]
            push_cast; ring
          · have hn_eq1 : n = 1 := by omega
            subst hn_eq1
            rw [if_neg (by omega : ¬ (3 ≤ (2 : ℕ)))]
            norm_num
        · by_cases hjn2 : j = n + 2
          · subst hjn2
            by_cases hn0 : n = 0
            · subst hn0
              simp [f, coeff_derivative, schroderPoly_coeff, schroder_0]
            · have h1le : 1 ≤ n + 2 := by omega
              have h2le : 2 ≤ n + 2 := by omega
              have h3le : 3 ≤ n + 2 := by omega
              have hne_n1 : ¬ (n + 2 = n + 1) := by omega
              have hne_1 : ¬ (1 = n + 2) := by omega
              have hne_0 : ¬ (n + 2 = 0) := by omega
              simp only [h1le, h2le, h3le, hne_n1, hne_1, hne_0, ↓reduceIte,
                coeff_derivative, f, schroderPoly_coeff, mul_zero, sub_zero, add_zero]
              have hsub3p : n + 2 - 3 + 1 = n := by omega
              have hsub2p : n + 2 - 2 + 1 = n + 1 := by omega
              have hsub1p : n + 2 - 1 + 1 = n + 2 := by omega
              have hsub2 : n + 2 - 2 = n := by omega
              have hsub1 : n + 2 - 1 = n + 1 := by omega
              rw [hsub3p, hsub2p, hsub1p, hsub2, hsub1,
                  if_pos le_rfl, if_neg (by omega : ¬ (n + 1 ≤ n)),
                  if_neg (by omega : ¬ (n + 2 ≤ n)), Nat.sub_self, schroder_0]
              have hc3 : ((n + 2 - 3 : ℕ) : ZMod p) + 1 = (n : ZMod p) := by
                have h := congrArg (Nat.cast : ℕ → ZMod p) hsub3p; push_cast at h; exact h
              rw [hc3]
              push_cast; ring
          · have h1le : 1 ≤ j := by omega
            have h2le : 2 ≤ j := by omega
            have h3le : 3 ≤ j := by omega
            simp only [h1le, h2le, h3le, show ¬ (j = n + 2) by omega,
              show ¬ (j = n + 1) by omega, show ¬ (1 = j) by omega, show ¬ (j = 0) by omega,
              ↓reduceIte, coeff_derivative, f, schroderPoly_coeff,
              show ¬ (j - 3 + 1 ≤ n) by omega, show ¬ (j - 2 + 1 ≤ n) by omega,
              show ¬ (j - 1 + 1 ≤ n) by omega, show ¬ (j - 2 ≤ n) by omega,
              show ¬ (j - 1 ≤ n) by omega, show ¬ (j ≤ n) by omega]
            ring

private lemma not_dvd_X_of_deg {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hgd : 2 ≤ g.natDegree) : ¬ (g ∣ X) := by
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
  rw [natDegree_X] at hle
  omega

private lemma not_dvd_linear_of_deg {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hgd : 2 ≤ g.natDegree) {a b : ZMod p} (hne : C a * X + C b ≠ 0) :
    ¬ (g ∣ C a * X + C b) := by
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  have hdeg : (C a * X + C b).natDegree ≤ 1 := by
    calc (C a * X + C b).natDegree
        ≤ max (C a * X).natDegree (C b).natDegree := natDegree_add_le _ _
      _ ≤ 1 := by
        apply max_le
        · exact (natDegree_C_mul_le _ _).trans (by simp)
        · simp
  omega

private lemma pow_dvd_derivative {R : Type*} [CommRing R] {g f : Polynomial R} {k : ℕ}
    (hk : 1 ≤ k) (hdvd : g ^ k ∣ f) : g ^ (k - 1) ∣ derivative f := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [derivative_mul, derivative_pow]
  have h1 : g ^ (k - 1) ∣ C (k : R) * g ^ (k - 1) * derivative g * q :=
    ⟨C (k : R) * derivative g * q, by ring⟩
  have h2 : g ^ (k - 1) ∣ g ^ k * derivative q := by
    have hpow : g ^ k = g ^ (k - 1) * g := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]
    exact ⟨g * derivative q, by ring⟩
  exact dvd_add h1 h2

lemma not_pow_ge_four {n p : ℕ} (hp : p.Prime) (hn : 5 ≤ n) (hnd : ¬ p ∣ n * (n + 1))
    {g : (ZMod p)[X]} {r : ℕ} (hgi : Irreducible g) (hgd : 2 ≤ g.natDegree) (hr : 4 ≤ r)
    (heq : schroderPoly p n = g ^ r) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hpn : (n : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff n p).mp h
    exact hnd (dvd_mul_of_dvd_left hd (n + 1))
  have hpn1 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff (n + 1) p).mp h
    exact hnd (dvd_mul_of_dvd_right hd n)
  set R : (ZMod p)[X] := X ^ (n + 2) + X ^ (n + 1) -
    C (((n + 2) * schroder (n + 1) : ℕ) : ZMod p) * X +
    C ((n * schroder n : ℕ) : ZMod p)
  have hR : g ^ 3 ∣ R := by
    have hode := schroderPoly_ode p n
    change _ = R at hode
    rw [← hode, heq, derivative_pow]
    have hpow1 : g ^ 3 ∣ g ^ (r - 1) := pow_dvd_pow g (by omega)
    have hpow2 : g ^ 3 ∣ g ^ r := pow_dvd_pow g (by omega)
    apply dvd_add
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow1 _) _) _
    · exact dvd_mul_of_dvd_right hpow2 _
  have hR' : g ^ 2 ∣ derivative R := by
    simpa using pow_dvd_derivative (by omega : 1 ≤ 3) hR
  have hR'' : g ∣ derivative (derivative R) := by
    simpa using pow_dvd_derivative (by omega : 1 ≤ 2) hR'
  have hdd : derivative (derivative R) =
      C ((n + 1 : ℕ) : ZMod p) * X ^ (n - 1) *
        (C ((n + 2 : ℕ) : ZMod p) * X + C (n : ZMod p)) := by
    dsimp [R]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
      derivative_C, derivative_X, zero_mul, zero_add, mul_one, add_zero, sub_zero]
    rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
        show (X : (ZMod p)[X]) ^ n = X ^ (n - 1) * X from by
          rw [← pow_succ]; congr 1; omega]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_natCast, map_ofNat, map_one]
    ring
  rw [hdd] at hR''
  have hp_g : Prime g := hgi.prime
  rcases hp_g.dvd_or_dvd hR'' with hleft | hlin
  · rcases hp_g.dvd_or_dvd hleft with hconst | hXpow
    · exact hgi.not_isUnit (isUnit_of_dvd_unit hconst (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hpn1)))
    · exact not_dvd_X_of_deg hgd (hp_g.dvd_of_dvd_pow hXpow)
  · have hlin_ne : C ((n + 2 : ℕ) : ZMod p) * X + C (n : ZMod p) ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0
      simp only [coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_add,
        coeff_zero] at hc
      exact hpn hc
    exact not_dvd_linear_of_deg hgd hlin_ne hlin

lemma not_cube_n6 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {g : (ZMod p)[X]} (hgm : g.Monic) (hgd : g.natDegree = 2)
    (heq : schroderPoly p 6 = g ^ 3) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  set a : ZMod p := g.coeff 1
  set b : ZMod p := g.coeff 0
  have hg : g = X ^ 2 + C a * X + C b := by
    ext k
    by_cases hk0 : k = 0
    · subst hk0; simp [b]
    · by_cases hk1 : k = 1
      · subst hk1; simp [a]
      · by_cases hk2 : k = 2
        · subst hk2
          have hlc : g.coeff 2 = 1 := by
            have := hgm.leadingCoeff; rw [leadingCoeff, hgd] at this; exact this
          simp [hlc]
        · have hgt : g.natDegree < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt]
          simp [coeff_X_pow, coeff_X, coeff_C, hk0, Ne.symm hk1, hk2]
  rw [hg] at heq
  have hexp : (X ^ 2 + C a * X + C b) ^ 3 =
      X ^ 6 + C (3 * a) * X ^ 5 + C (3 * b + 3 * a ^ 2) * X ^ 4 +
      C (6 * a * b + a ^ 3) * X ^ 3 + C (3 * b ^ 2 + 3 * a ^ 2 * b) * X ^ 2 +
      C (3 * a * b ^ 2) * X + C (b ^ 3) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp] at heq
  have hc5 := congrArg (fun q : (ZMod p)[X] => q.coeff 5) heq
  have hc4 := congrArg (fun q : (ZMod p)[X] => q.coeff 4) heq
  have hc3 := congrArg (fun q : (ZMod p)[X] => q.coeff 3) heq
  have hc1 := congrArg (fun q : (ZMod p)[X] => q.coeff 1) heq
  simp only [schroderPoly_coeff, show (5 : ℕ) ≤ 6 by omega, show (4 : ℕ) ≤ 6 by omega,
    show (3 : ℕ) ≤ 6 by omega, show (1 : ℕ) ≤ 6 by omega, ↓reduceIte,
    show 6 - 5 = 1 by omega, show 6 - 4 = 2 by omega, show 6 - 3 = 3 by omega,
    show 6 - 1 = 5 by omega, schroder_1, schroder_2, schroder_3, schroder_5,
    coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc5 hc4 hc3 hc1
  norm_num at hc5 hc4 hc3 hc1
  have h9b : 9 * b = 14 := by linear_combination -3 * hc4 + (3 * a + 2) * hc5
  have h418 : (418 : ZMod p) = 0 := by
    linear_combination 27 * hc3 - (9 * a ^ 2 + 6 * a + 88) * hc5 + 18 * a * h9b
  have h31522 : (31522 : ZMod p) = 0 := by
    linear_combination 81 * hc1 - 196 * hc5 + 3 * a * (9 * b + 14) * h9b
  exact htwo (by linear_combination 1282 * h418 - 17 * h31522)

lemma not_cube {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 5 ≤ n)
    (hnd : ¬ p ∣ n * (n + 1)) {g : (ZMod p)[X]} (hgm : g.Monic) (hgi : Irreducible g)
    (hgd : 2 ≤ g.natDegree) (heq : schroderPoly p n = g ^ 3) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hpn1 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff (n + 1) p).mp h
    exact hnd (dvd_mul_of_dvd_right hd n)
  set c1 : ZMod p := -(((n + 2) * schroder (n + 1) : ℕ) : ZMod p)
  set c0 : ZMod p := ((n * schroder n : ℕ) : ZMod p)
  set R : (ZMod p)[X] := X ^ (n + 2) + X ^ (n + 1) + C c1 * X + C c0
  have hR_eq : X ^ (n + 2) + X ^ (n + 1) -
      C (((n + 2) * schroder (n + 1) : ℕ) : ZMod p) * X +
      C ((n * schroder n : ℕ) : ZMod p) = R := by
    dsimp [R, c1, c0]; rw [map_neg]; ring
  have hR2 : g ^ 2 ∣ R := by
    have hode := schroderPoly_ode p n
    rw [hR_eq] at hode
    rw [← hode, heq, derivative_pow]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow g (by omega : 2 ≤ 3)) _
  have hR1 : g ∣ R := by
    simpa using (pow_dvd_pow g (by omega : 1 ≤ 2)).trans hR2
  have hR' : g ∣ derivative R := by
    simpa using pow_dvd_derivative (by omega : 1 ≤ 2) hR2
  set Q : (ZMod p)[X] :=
    (C ((n + 2 : ℕ) : ZMod p) * X + C ((n + 1 : ℕ) : ZMod p)) * R -
      (X ^ 2 + X) * derivative R
  have hgQ : g ∣ Q := dvd_sub (dvd_mul_of_dvd_right hR1 _) (dvd_mul_of_dvd_right hR' _)
  have hQ_eq : Q = C (((n + 1 : ℕ) : ZMod p) * c1) * X ^ 2 +
      C ((n : ZMod p) * c1 + ((n + 2 : ℕ) : ZMod p) * c0) * X +
      C (((n + 1 : ℕ) : ZMod p) * c0) := by
    dsimp [Q, R]
    simp only [derivative_mul, derivative_pow, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, add_zero, map_add, map_mul, map_natCast, map_one, map_ofNat,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
        show (X : (ZMod p)[X]) ^ (n + 2) = X ^ n * X ^ 2 by rw [← pow_add],
        show (X : (ZMod p)[X]) ^ (n + 1) = X ^ n * X by rw [← pow_succ]]
    ring
  by_cases hQ0 : Q = 0
  · have hq2 := congrArg (fun q : (ZMod p)[X] => q.coeff 2) (hQ0 ▸ hQ_eq)
    have hq0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) (hQ0 ▸ hQ_eq)
    simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hq2 hq0
    norm_num at hq2 hq0
    have hpn1' : (n : ZMod p) + 1 ≠ 0 := by simpa [Nat.cast_add, Nat.cast_one] using hpn1
    have hc1_0 : c1 = 0 := hq2.resolve_left hpn1'
    have hc0_0 : c0 = 0 := hq0.resolve_left hpn1'
    have hRfact : R = X ^ (n + 1) * (X + 1) := by
      dsimp [R]; rw [hc1_0, hc0_0]; simp [pow_succ]; ring
    rw [hRfact] at hR1
    have hp_g : Prime g := hgi.prime
    rcases hp_g.dvd_or_dvd hR1 with hXpow | hXp1
    · exact not_dvd_X_of_deg hgd (hp_g.dvd_of_dvd_pow hXpow)
    · have hlin : X + 1 = C (1 : ZMod p) * X + C 1 := by simp
      rw [hlin] at hXp1
      have hne : C (1 : ZMod p) * X + C 1 ≠ 0 := by
        intro h0; have := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0; simp at this
      exact not_dvd_linear_of_deg hgd hne hXp1
  · have hQdeg : Q.natDegree ≤ 2 := by
      rw [hQ_eq]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    have hgle : g.natDegree ≤ 2 := (Polynomial.natDegree_le_of_dvd hgQ hQ0).trans hQdeg
    have hgd2 : g.natDegree = 2 := by omega
    have hdeg := congrArg natDegree heq
    rw [(schroderPoly_shape p n).1, hgm.natDegree_pow, hgd2] at hdeg
    have hn6 : n = 6 := by omega
    subst hn6
    exact not_cube_n6 hp hp2 hgm hgd2 heq

-- ============================================================================
-- Section 4: Ruling out r = 2 via exact 2nd-order ODE on U = rev(g)
-- ============================================================================

private lemma coeff_unit_mul_zero {R : Type*} [CommRing R] [IsDomain R]
    {a b : Polynomial R} {M : ℕ} (ha0 : a.coeff 0 ≠ 0)
    (hab : ∀ k ≤ M, (a * b).coeff k = 0) : ∀ k ≤ M, b.coeff k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h0 := hab k hk
    rw [coeff_mul] at h0
    have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, a.coeff x.1 * b.coeff x.2 =
        a.coeff 0 * b.coeff k := by
      rw [Finset.sum_eq_single (0, k)]
      · intro x hx hne
        have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : x.2 < k := by
          by_contra hge
          have h1 : x.1 = 0 := by omega
          have h2 : x.2 = k := by omega
          exact hne (Prod.ext h1 h2)
        rw [ih x.2 hx2 (by omega), mul_zero]
      · intro h
        exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add k))).elim
    rw [hsplit] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha0

private lemma rev_sq_eq_schroderGen {p d : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hgd : g.natDegree = d) (heq : schroderPoly p (2 * d) = g ^ 2) :
    (∑ j ∈ range (d + 1), C (g.coeff (d - j)) * X ^ j) ^ 2 =
      schroderGen (R := ZMod p) (2 * d) := by
  set U : (ZMod p)[X] := ∑ j ∈ range (d + 1), C (g.coeff (d - j)) * X ^ j
  have hUcoeff : ∀ j, U.coeff j = if j ≤ d then g.coeff (d - j) else 0 := by
    intro j
    dsimp [U]
    rw [finsetSum_coeff]
    by_cases hj : j ≤ d
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro i hi hne; simp [hne.symm]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ i := by have := mem_range.mp hi; omega
      simp [hne]
  ext k
  rw [sq, coeff_mul, schroderGen_coeff]
  by_cases hk : k ≤ 2 * d
  · rw [if_pos hk]
    have hcoeff := congrArg (fun q : (ZMod p)[X] => q.coeff (2 * d - k)) heq
    rw [schroderPoly_coeff, if_pos (by omega), show 2 * d - (2 * d - k) = k by omega,
        sq, coeff_mul] at hcoeff
    rw [hcoeff]
    refine Finset.sum_bij_ne_zero (fun x _ _ => (d - x.1, d - x.2)) ?_ ?_ ?_ ?_
    · intro x hx hne
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1 : x.1 ≤ d := by
        by_contra hgt; rw [hUcoeff x.1, if_neg hgt, zero_mul] at hne; exact hne rfl
      have hx2 : x.2 ≤ d := by
        by_contra hgt; rw [hUcoeff x.2, if_neg hgt, mul_zero] at hne; exact hne rfl
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    · intro x₁ hx₁ hne₁ x₂ hx₂ hne₂ heq'
      have hx1a : x₁.1 ≤ d := by
        by_contra hgt; rw [hUcoeff x₁.1, if_neg hgt, zero_mul] at hne₁; exact hne₁ rfl
      have hx1b : x₁.2 ≤ d := by
        by_contra hgt; rw [hUcoeff x₁.2, if_neg hgt, mul_zero] at hne₁; exact hne₁ rfl
      have hx2a : x₂.1 ≤ d := by
        by_contra hgt; rw [hUcoeff x₂.1, if_neg hgt, zero_mul] at hne₂; exact hne₂ rfl
      have hx2b : x₂.2 ≤ d := by
        by_contra hgt; rw [hUcoeff x₂.2, if_neg hgt, mul_zero] at hne₂; exact hne₂ rfl
      have hp1 : d - x₁.1 = d - x₂.1 := congrArg Prod.fst heq'
      have hp2 : d - x₁.2 = d - x₂.2 := congrArg Prod.snd heq'
      exact Prod.ext (by omega) (by omega)
    · intro y hy hne
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      have hy1 : y.1 ≤ d := by
        by_contra hgt
        rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < y.1), zero_mul] at hne
        exact hne rfl
      have hy2 : y.2 ≤ d := by
        by_contra hgt
        rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < y.2), mul_zero] at hne
        exact hne rfl
      refine ⟨(d - y.1, d - y.2), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, ?_⟩
      · rw [hUcoeff, hUcoeff, if_pos (by omega), if_pos (by omega),
            Nat.sub_sub_self hy1, Nat.sub_sub_self hy2]
        exact hne
      · exact Prod.ext (Nat.sub_sub_self hy1) (Nat.sub_sub_self hy2)
    · intro x hx hne
      have hx1 : x.1 ≤ d := by
        by_contra hgt; rw [hUcoeff x.1, if_neg hgt, zero_mul] at hne; exact hne rfl
      have hx2 : x.2 ≤ d := by
        by_contra hgt; rw [hUcoeff x.2, if_neg hgt, mul_zero] at hne; exact hne rfl
      rw [hUcoeff x.1, hUcoeff x.2, if_pos hx1, if_pos hx2]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro x hx
    have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 ≤ d
    · rw [hUcoeff x.2, if_neg (by omega), mul_zero]
    · rw [hUcoeff x.1, if_neg hx1, zero_mul]

lemma not_square {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 5 ≤ n)
    (hnd : ¬ p ∣ n * (n + 1)) {g : (ZMod p)[X]} (hgm : g.Monic) (hgi : Irreducible g)
    (heq : schroderPoly p n = g ^ 2) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  set d := g.natDegree
  have hdeg := congrArg natDegree heq
  rw [(schroderPoly_shape p n).1, hgm.natDegree_pow] at hdeg
  have hn_eq : n = 2 * d := by omega
  have hd3 : 3 ≤ d := by omega
  subst hn_eq
  have hpd : (d : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff d p).mp h
    exact hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd 2) (2 * d + 1))
  have hp2d1 : ((2 * d + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff (2 * d + 1) p).mp h
    exact hnd (dvd_mul_of_dvd_right hdvd (2 * d))
  set U : (ZMod p)[X] := ∑ j ∈ range (d + 1), C (g.coeff (d - j)) * X ^ j
  have hUcoeff : ∀ j, U.coeff j = if j ≤ d then g.coeff (d - j) else 0 := by
    intro j
    dsimp [U]
    rw [finsetSum_coeff]
    by_cases hj : j ≤ d
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro i hi hne; simp [hne.symm]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ i := by have := mem_range.mp hi; omega
      simp [hne]
  have hU0 : U.coeff 0 = 1 := by
    rw [hUcoeff 0, if_pos (Nat.zero_le d), Nat.sub_zero]
    have := hgm.leadingCoeff
    rw [leadingCoeff] at this
    exact this
  have hU2 : U ^ 2 = schroderGen (R := ZMod p) (2 * d) := rev_sq_eq_schroderGen rfl heq
  set P : (ZMod p)[X] := X * (1 - 6 * X + X ^ 2)
  set Pp : (ZMod p)[X] := 1 - 12 * X + 3 * X ^ 2
  set Q : (ZMod p)[X] := 1 - 3 * X
  set P2 : (ZMod p)[X] := 2 * P * (1 + X)
  set P1 : (ZMod p)[X] := 3 - 23 * X - 7 * X ^ 2 + 3 * X ^ 3
  set P0 : (ZMod p)[X] := X - 3
  set Up := derivative U
  set Upp := derivative Up
  set A : (ZMod p)[X] := X * U ^ 4 - (1 - X) * U ^ 2 + 1
  set B : (ZMod p)[X] := 2 * P * U * Up + Q * U ^ 2 - (1 + X)
  set C_poly : (ZMod p)[X] :=
    2 * P * U * Upp + 2 * P * Up ^ 2 + 2 * (Pp + Q) * U * Up - 3 * U ^ 2 - 1
  set L : (ZMod p)[X] := P2 * Upp + P1 * Up + P0 * U
  have hA : ∀ k ≤ 2 * d, A.coeff k = 0 := by
    have hA_eq : A = X * (schroderGen (R := ZMod p) (2 * d)) ^ 2 -
        (1 - X) * schroderGen (R := ZMod p) (2 * d) + 1 := by
      dsimp [A]; rw [← hU2]; ring
    rw [hA_eq]
    exact coeff_schroderGen_quad (2 * d)
  have hB : ∀ k ≤ 2 * d, B.coeff k = 0 := by
    have hB_eq : B = P * derivative (schroderGen (R := ZMod p) (2 * d)) +
        Q * schroderGen (R := ZMod p) (2 * d) - (1 + X) := by
      dsimp [B, Up]
      rw [← hU2, derivative_pow]
      simp only [Nat.cast_ofNat, map_ofNat]
      ring
    rw [hB_eq]
    exact coeff_schroderGen_ode (2 * d)
  have hC_eq : C_poly = derivative B := by
    have hPd : derivative P = Pp := by
      dsimp [P, Pp]
      simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow,
        derivative_X, derivative_one, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
      ring
    have hQd : derivative Q = -3 := by
      dsimp [Q]
      simp only [derivative_sub, derivative_mul, derivative_one, derivative_X, derivative_ofNat]
      ring
    dsimp [C_poly, B, Up, Upp]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
      derivative_one, derivative_X, derivative_ofNat, Nat.cast_ofNat, map_ofNat, hPd, hQd]
    ring
  have hC : ∀ k ≤ 2 * d - 1, C_poly.coeff k = 0 := by
    intro k hk
    rw [hC_eq, coeff_derivative, hB (k + 1) (by omega), zero_mul]
  have hXC : ∀ k ≤ 2 * d, (X * C_poly).coeff k = 0 := by
    intro k hk
    rw [coeff_X_mul_apply k C_poly]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [if_pos (by omega), hC (k - 1) (by omega)]
  have hring : 2 * P * U ^ 3 * L =
      2 * (1 - 6 * X + X ^ 2) * U ^ 2 * (1 + X) * (X * C_poly) -
      (1 + X) * (2 * P * U * Up - Q * U ^ 2 + (1 + X)) * B +
      (P1 - 2 * (1 + X) * (Pp + Q)) * U ^ 2 * B -
      (1 + X) ^ 3 * A := by
    dsimp [P, Pp, Q, P2, P1, P0, A, B, C_poly, L]
    ring
  have hPL : ∀ k ≤ 2 * d, (2 * P * U ^ 3 * L).coeff k = 0 := by
    intro k hk
    rw [hring]
    simp only [coeff_sub, coeff_add]
    rw [coeff_mul_zero_right hXC k hk,
        coeff_mul_zero_right hB k hk,
        coeff_mul_zero_right hB k hk,
        coeff_mul_zero_right hA k hk]
    ring
  set M_poly : (ZMod p)[X] := 2 * (1 - 6 * X + X ^ 2) * U ^ 3
  have hML : ∀ k ≤ 2 * d - 1, (M_poly * L).coeff k = 0 := by
    intro k hk
    have h := hPL (k + 1) (by omega)
    have hfact : 2 * P * U ^ 3 * L = X * (M_poly * L) := by
      dsimp [P, M_poly]; ring
    rw [hfact, coeff_X_mul_apply (k + 1) (M_poly * L),
        if_pos (by omega), Nat.add_sub_cancel] at h
    exact h
  have hM0 : M_poly.coeff 0 ≠ 0 := by
    have hc : M_poly.coeff 0 = 2 := by
      rw [coeff_zero_eq_eval_zero]
      dsimp [M_poly]
      simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_ofNat]
      rw [← coeff_zero_eq_eval_zero, hU0]
      ring
    rw [hc]
    exact htwo
  have hLzero : ∀ k ≤ 2 * d - 1, L.coeff k = 0 := coeff_unit_mul_zero hM0 hML
  have hLd2 : L.coeff (d + 2) = 0 := hLzero (d + 2) (by omega)
  have hL_eval : L.coeff (d + 2) = (d : ZMod p) * ((2 * d + 1 : ℕ) : ZMod p) * U.coeff d := by
    have hP2 : P2 = C (2 : ZMod p) * X - C (10 : ZMod p) * X ^ 2 -
        C (10 : ZMod p) * X ^ 3 + C (2 : ZMod p) * X ^ 4 := by
      dsimp [P2, P]; simp only [map_ofNat]; ring
    have hP1 : P1 = C (3 : ZMod p) - C (23 : ZMod p) * X -
        C (7 : ZMod p) * X ^ 2 + C (3 : ZMod p) * X ^ 3 := by
      dsimp [P1]; simp only [map_ofNat]
    have hP0 : P0 = X - C (3 : ZMod p) := by
      dsimp [P0]; simp only [map_ofNat]
    have hL_exp : L =
        C (2 : ZMod p) * (X * Upp) - C (10 : ZMod p) * (X ^ 2 * Upp) -
        C (10 : ZMod p) * (X ^ 3 * Upp) + C (2 : ZMod p) * (X ^ 4 * Upp) +
        C (3 : ZMod p) * Up - C (23 : ZMod p) * (X * Up) -
        C (7 : ZMod p) * (X ^ 2 * Up) + C (3 : ZMod p) * (X ^ 3 * Up) +
        (X * U) - C (3 : ZMod p) * U := by
      dsimp [L]; rw [hP2, hP1, hP0]; ring
    rw [hL_exp]
    simp only [coeff_add, coeff_sub, coeff_C_mul]
    rw [coeff_X_mul_apply (d + 2) Upp,
        coeff_X_pow_mul_apply 2 (d + 2) Upp,
        coeff_X_pow_mul_apply 3 (d + 2) Upp,
        coeff_X_pow_mul_apply 4 (d + 2) Upp,
        coeff_X_mul_apply (d + 2) Up,
        coeff_X_pow_mul_apply 2 (d + 2) Up,
        coeff_X_pow_mul_apply 3 (d + 2) Up,
        coeff_X_mul_apply (d + 2) U]
    simp only [show 1 ≤ d + 2 by omega, show 2 ≤ d + 2 by omega, show 3 ≤ d + 2 by omega,
        show 4 ≤ d + 2 by omega, ↓reduceIte,
        show d + 2 - 1 = d + 1 by omega, show d + 2 - 2 = d by omega,
        show d + 2 - 3 = d - 1 by omega, show d + 2 - 4 = d - 2 by omega]
    dsimp [Upp, Up]
    simp only [coeff_derivative]
    rw [show d - 2 + 1 = d - 1 by omega, show d - 1 + 1 = d by omega]
    have hgt1 : U.coeff (d + 1) = 0 := by rw [hUcoeff, if_neg (by omega)]
    have hgt2 : U.coeff (d + 2) = 0 := by rw [hUcoeff, if_neg (by omega)]
    have hgt3 : U.coeff (d + 3) = 0 := by rw [hUcoeff, if_neg (by omega)]
    rw [hgt1, hgt2, hgt3]
    have hdm1 : ((d - 1 : ℕ) : ZMod p) + 1 = (d : ZMod p) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) (show d - 1 + 1 = d by omega)
      push_cast at h; exact h
    have hdm2 : ((d - 2 : ℕ) : ZMod p) + 1 = (d : ZMod p) - 1 := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) (show d - 2 + 1 = d - 1 by omega)
      push_cast at h
      rw [h]
      simpa using (Nat.cast_sub (show 1 ≤ d by omega) : ((d - 1 : ℕ) : ZMod p) = (d : ZMod p) - (1 : ℕ))
    rw [hdm1, hdm2]
    push_cast; ring
  rw [hL_eval] at hLd2
  have hUd : U.coeff d = 0 :=
    (mul_eq_zero.mp hLd2).resolve_left (mul_ne_zero hpd hp2d1)
  have hg0 : g.coeff 0 = 0 := by
    rw [hUcoeff d, if_pos le_rfl, Nat.sub_self] at hUd
    exact hUd
  have hXdvd : X ∣ g := by
    rw [Polynomial.X_dvd_iff]
    exact hg0
  have hXirred : Irreducible (X : (ZMod p)[X]) := Polynomial.irreducible_X
  obtain ⟨u, hu⟩ := hXdvd
  have hu_unit : IsUnit u := (hgi.isUnit_or_isUnit hu).resolve_left hXirred.not_isUnit
  have hdeg_u : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
  have hdeg_g : g.natDegree = 1 := by
    rw [hu, Polynomial.natDegree_mul X_ne_zero hu_unit.ne_zero, natDegree_X, hdeg_u]
  omega

end OMA_A006318_R3_H2

theorem OMA.solution : OMA.R_oeis_a006318_R3.H2 := by
  intro n p hn hp hp2 _ hnd g r hgm hgi hgd hr heq
  by_cases hr2 : r = 2
  · subst hr2
    exact OMA_A006318_R3_H2.not_square hp hp2 hn hnd hgm hgi heq
  · by_cases hr3 : r = 3
    · subst hr3
      exact OMA_A006318_R3_H2.not_cube hp hp2 hn hnd hgm hgi hgd heq
    · exact OMA_A006318_R3_H2.not_pow_ge_four hp hn hnd hgi hgd (by omega) heq
