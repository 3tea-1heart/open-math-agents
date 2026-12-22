import OMAReductions.R_oeis_a096537_R1_H2_R1
import Mathlib

private lemma coeff_X_mul_pow_eq_zero :
    ∀ (j : ℕ) (p : Polynomial ℚ) (r : ℕ), r < j → ((Polynomial.X * p) ^ j).coeff r = 0
  | 0, _, _, hr => by omega
  | j + 1, p, 0, _ => by
      rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
  | j + 1, p, r + 1, hr => by
      rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      have huv_eq : uv.1 + uv.2 = r := by simpa using huv
      have hlt : uv.2 < j := by omega
      rw [coeff_X_mul_pow_eq_zero j p uv.2 hlt, mul_zero]

private lemma coeff_X_mul_pow_congr :
    ∀ (j : ℕ) (p q : Polynomial ℚ) (R : ℕ),
      (∀ i ≤ R, p.coeff i = q.coeff i) →
      ∀ r ≤ R + 1, ((Polynomial.X * p) ^ j).coeff r = ((Polynomial.X * q) ^ j).coeff r
  | 0, _, _, _, _, r, _ => by simp
  | j + 1, p, q, R, hpq, 0, _ => by
      simp [pow_succ', mul_assoc]
  | j + 1, p, q, R, hpq, r + 1, hr => by
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      have huv_eq : uv.1 + uv.2 = r := by simpa using huv
      rw [hpq uv.1 (by omega),
        coeff_X_mul_pow_congr j p q R hpq uv.2 (by omega)]

private lemma tower_coeff_congr :
    ∀ (m k d₁ d₂ R : ℕ), R ≤ d₁ → R ≤ d₂ →
      ∀ r ≤ R, (OMA.S_oeis_a096537.tower d₁ m k).coeff r =
        (OMA.S_oeis_a096537.tower d₂ m k).coeff r
  | 0, _, _, _, _, _, _, _, _ => by simp [OMA.S_oeis_a096537.tower]
  | m + 1, k, d₁, d₂, 0, _, _, r, hr => by
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [OMA.S_oeis_a096537.tower, OMA.S_oeis_a096537.expTrunc, Polynomial.finsetSum_coeff]
      have hsum : ∀ d : ℕ,
          ∑ j ∈ Finset.range (d + 1),
            (((j.factorial : ℚ)⁻¹ • ((((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d m (k + 1)) ^ j)).coeff 0) = 1 := by
        intro d
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          rw [Polynomial.coeff_smul, smul_eq_mul, smul_mul_assoc, smul_pow,
            Polynomial.coeff_smul, smul_eq_mul,
            coeff_X_mul_pow_eq_zero (t + 1) _ 0 (by omega), mul_zero, mul_zero]
        · simp
      rw [hsum d₁, hsum d₂]
  | m + 1, k, d₁, d₂, R + 1, hd₁, hd₂, r, hr => by
      simp only [OMA.S_oeis_a096537.tower, OMA.S_oeis_a096537.expTrunc, Polynomial.finsetSum_coeff]
      have hsub1 :
          ∑ j ∈ Finset.range (d₁ + 1),
            (((j.factorial : ℚ)⁻¹ • ((((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d₁ m (k + 1)) ^ j)).coeff r) =
          ∑ j ∈ Finset.range (R + 2),
            (((j.factorial : ℚ)⁻¹ • ((((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d₁ m (k + 1)) ^ j)).coeff r) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
        have hgt : r < j := by simp at hj2; omega
        rw [Polynomial.coeff_smul, smul_eq_mul, smul_mul_assoc, smul_pow,
          Polynomial.coeff_smul, smul_eq_mul, coeff_X_mul_pow_eq_zero j _ r hgt, mul_zero, mul_zero]
      have hsub2 :
          ∑ j ∈ Finset.range (d₂ + 1),
            (((j.factorial : ℚ)⁻¹ • ((((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d₂ m (k + 1)) ^ j)).coeff r) =
          ∑ j ∈ Finset.range (R + 2),
            (((j.factorial : ℚ)⁻¹ • ((((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d₂ m (k + 1)) ^ j)).coeff r) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
        have hgt : r < j := by simp at hj2; omega
        rw [Polynomial.coeff_smul, smul_eq_mul, smul_mul_assoc, smul_pow,
          Polynomial.coeff_smul, smul_eq_mul, coeff_X_mul_pow_eq_zero j _ r hgt, mul_zero, mul_zero]
      rw [hsub1, hsub2]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.coeff_smul, smul_eq_mul, smul_mul_assoc, smul_pow]
      congr 2
      exact coeff_X_mul_pow_congr j _ _ R
        (tower_coeff_congr m (k + 1) d₁ d₂ R (by omega) (by omega)) r hr

theorem OMA.solution : OMA.R_oeis_a096537_R1_H2_R1.H1 := by
  intro m k d r hrd
  exact tower_coeff_congr m k d r r hrd le_rfl r le_rfl
