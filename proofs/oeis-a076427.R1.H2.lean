import OMAReductions.R_oeis_a076427_R1
import Mathlib

/-!
# Proof of `oeis-a076427.R1.H2`

Derives Pillai's conjecture (for every `n ≥ 1`, finitely many pairs `(u, v)` of
perfect powers with `u = v + n`) from the abc conjecture at `ε = 1 / 12`.
-/

private lemma prod_pf_le_of_dvd {a b : ℕ} (hb : b ≠ 0)
    (hd : ∀ p ∈ a.primeFactors, p ∣ b) :
    (∏ p ∈ a.primeFactors, p) ≤ b := by
  have hsub : a.primeFactors ⊆ b.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd p hp, hb⟩
  have hle : (∏ p ∈ a.primeFactors, p) ≤ ∏ p ∈ b.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  exact hle.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.prod_primeFactors_dvd b))

theorem OMA.solution : OMA.R_oeis_a076427_R1.H2 := by
  intro habc n hn
  obtain ⟨K, hK⟩ := habc (1 / 12) (by norm_num)
  let K0 : ℝ := max K 1
  have hK0_ge : (1 : ℝ) ≤ K0 := le_max_right _ _
  let M : ℕ := max (n ^ 2 + n + 1) (Nat.ceil ((K0 * (n : ℝ) ^ (3 : ℕ)) ^ (11 : ℕ)))
  refine ((Set.finite_Iic M).prod (Set.finite_Iic M)).subset ?_
  rintro ⟨u, v⟩ ⟨⟨a, x, ha, hx, rfl⟩, ⟨b, y, hb, hy, rfl⟩, heq⟩
  dsimp only at heq
  have hu_le : a ^ x ≤ M := by
    by_cases hb1 : b = 1
    · subst hb1; simp only [one_pow] at heq
      have : a ^ x ≤ n ^ 2 + n + 1 := by nlinarith
      exact this.trans (le_max_left _ _)
    have hb2 : 2 ≤ b := by omega
    have ha2 : 2 ≤ a := by
      by_contra hlt; push Not at hlt
      have ha1 : a = 1 := by omega
      subst ha1; simp only [one_pow] at heq
      have : 1 ≤ b ^ y := one_le_pow₀ hb
      omega
    by_cases hxy2 : x = 2 ∧ y = 2
    · rcases hxy2 with ⟨rfl, rfl⟩
      have hab : b < a := by nlinarith
      have hfac : (a - b) * (a + b) = n := by
        zify [hab.le] at heq ⊢; linarith
      have hab_le : a + b ≤ n := by
        have hpos : 0 < a - b := by omega
        exact Nat.le_of_dvd hn ⟨a - b, by linarith⟩
      have ha_le_n : a ≤ n := by omega
      have : a ^ 2 ≤ n ^ 2 + n + 1 := by nlinarith
      exact this.trans (le_max_left _ _)
    · -- At least one of x, y is ≥ 3, so 1/x + 1/y ≤ 5/6
      have hinv_le : (1 / (x : ℝ) + 1 / (y : ℝ)) ≤ 5 / 6 := by
        have hinv : ∀ {p q : ℕ}, 0 < p → p ≤ q → (1 : ℝ) / q ≤ 1 / p := fun hp hpq =>
          one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hpq)
        by_cases hx3 : 3 ≤ x
        · linarith [hinv (by omega : 0 < 3) hx3, hinv (by omega : 0 < 2) (by omega : 2 ≤ y)]
        · have hy3 : 3 ≤ y := by omega
          linarith [hinv (by omega : 0 < 2) (by omega : 2 ≤ x), hinv (by omega : 0 < 3) hy3]
      let g : ℕ := Nat.gcd (b ^ y) n
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hn
      have hg_dvd_b : g ∣ b ^ y := Nat.gcd_dvd_left _ _
      have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right _ _
      have hg_dvd_a : g ∣ a ^ x := by rw [heq]; exact dvd_add hg_dvd_b hg_dvd_n
      have hg_le_n : (g : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn hg_dvd_n
      let A : ℕ := a ^ x / g
      let B : ℕ := b ^ y / g
      let C : ℕ := n / g
      have hA_eq : g * A = a ^ x := Nat.mul_div_cancel' hg_dvd_a
      have hB_eq : g * B = b ^ y := Nat.mul_div_cancel' hg_dvd_b
      have hC_eq : g * C = n := Nat.mul_div_cancel' hg_dvd_n
      have hA_pos : 0 < A := by
        by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at hA_eq
        exact (pow_pos ha x).ne' hA_eq.symm
      have hB_pos : 0 < B := by
        by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at hB_eq
        exact (pow_pos hb y).ne' hB_eq.symm
      have hC_pos : 0 < C := by
        by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at hC_eq
        omega
      have hsum : B + C = A := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        rw [mul_add, hB_eq, hC_eq, hA_eq, heq]
      have hcopBC : B.Coprime C := Nat.coprime_div_gcd_div_gcd hg_pos
      have hcopBA : B.Coprime A := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcopBC
      have hcopCA : C.Coprime A := by rw [← hsum, add_comm]; exact Nat.coprime_self_add_right.mpr hcopBC.symm
      have hpair : ({B, C, A} : Set ℕ).Pairwise Nat.Coprime := by
        intro s hs t ht hst
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        · exact (hst rfl).elim
        · exact hcopBC
        · exact hcopBA
        · exact hcopBC.symm
        · exact (hst rfl).elim
        · exact hcopCA
        · exact hcopBA.symm
        · exact hcopCA.symm
        · exact (hst rfl).elim
      have hrad_nat : (∏ p ∈ (B * C * A).primeFactors, p) ≤ a * b * n := by
        refine prod_pf_le_of_dvd (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (by omega)) fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hd with h1 | h3
        · rcases hpr.dvd_mul.mp h1 with h1' | h2'
          · have : p ∣ b ^ y := h1'.trans (hB_eq ▸ dvd_mul_left B g)
            exact (hpr.dvd_of_dvd_pow this).trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          · have : p ∣ n := h2'.trans (hC_eq ▸ dvd_mul_left C g)
            exact this.trans (dvd_mul_left _ _)
        · have : p ∣ a ^ x := h3.trans (hA_eq ▸ dvd_mul_left A g)
          exact (hpr.dvd_of_dvd_pow this).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      have hu_pos : (0 : ℝ) < ((a ^ x : ℕ) : ℝ) := by positivity
      have hu_ge1 : (1 : ℝ) ≤ ((a ^ x : ℕ) : ℝ) := by exact_mod_cast pow_pos ha x
      have ha_le : (a : ℝ) ≤ ((a ^ x : ℕ) : ℝ) ^ (1 / (x : ℝ)) := by
        have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
        have h1 : (a : ℝ) ^ (x : ℝ) = ((a ^ x : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        rw [← h1, ← Real.rpow_mul (by positivity), mul_one_div_cancel hx_pos.ne', Real.rpow_one]
      have hb_le : (b : ℝ) ≤ ((a ^ x : ℕ) : ℝ) ^ (1 / (y : ℝ)) := by
        have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
        have h1 : (b : ℝ) ^ (y : ℝ) ≤ ((a ^ x : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast (by omega : b ^ y ≤ a ^ x)
        calc (b : ℝ) = ((b : ℝ) ^ (y : ℝ)) ^ (1 / (y : ℝ)) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hy_pos.ne', Real.rpow_one]
          _ ≤ ((a ^ x : ℕ) : ℝ) ^ (1 / (y : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have hrad_r : ((∏ p ∈ (B * C * A).primeFactors, p : ℕ) : ℝ) ≤
          (n : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by
        have h1 : ((∏ p ∈ (B * C * A).primeFactors, p : ℕ) : ℝ) ≤ (a : ℝ) * b * n := by
          exact_mod_cast hrad_nat
        calc ((∏ p ∈ (B * C * A).primeFactors, p : ℕ) : ℝ)
            ≤ (a : ℝ) * b * n := h1
          _ = (n : ℝ) * ((a : ℝ) * b) := by ring
          _ ≤ (n : ℝ) * (((a ^ x : ℕ) : ℝ) ^ (1 / (x : ℝ)) * ((a ^ x : ℕ) : ℝ) ^ (1 / (y : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul ha_le hb_le (by positivity) (by positivity)) (by positivity)
          _ = (n : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (1 / (x : ℝ) + 1 / (y : ℝ)) := by
              rw [← Real.rpow_add hu_pos]
          _ ≤ (n : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (5 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu_ge1 hinv_le) (by positivity)
      have habc_lt := hK B C A hB_pos hC_pos hA_pos hpair hsum
      have hA_mul : ((a ^ x : ℕ) : ℝ) = (g : ℝ) * (A : ℝ) := by exact_mod_cast hA_eq.symm
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt_u : ((a ^ x : ℕ) : ℝ) <
          (K0 * (n : ℝ) ^ (3 : ℕ)) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ) := by
        have hexp : (1 : ℝ) + 1 / 12 = 13 / 12 := by norm_num
        rw [hexp] at habc_lt
        have hstep1 : (A : ℝ) < K0 * ((n : ℝ) ^ (13 / 12 : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ)) := by
          calc (A : ℝ)
              < K * ((∏ p ∈ (B * C * A).primeFactors, p : ℕ) : ℝ) ^ (13 / 12 : ℝ) := habc_lt
            _ ≤ K0 * ((∏ p ∈ (B * C * A).primeFactors, p : ℕ) : ℝ) ^ (13 / 12 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ ≤ K0 * ((n : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (5 / 6 : ℝ)) ^ (13 / 12 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad_r (by norm_num)) (by positivity)
            _ = K0 * ((n : ℝ) ^ (13 / 12 : ℝ) * (((a ^ x : ℕ) : ℝ) ^ (5 / 6 : ℝ)) ^ (13 / 12 : ℝ)) := by
                rw [Real.mul_rpow (by positivity) (by positivity)]
            _ = K0 * ((n : ℝ) ^ (13 / 12 : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ)) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
        have hn_pow : (n : ℝ) * (n : ℝ) ^ (13 / 12 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
          calc (n : ℝ) * (n : ℝ) ^ (13 / 12 : ℝ)
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (13 / 12 : ℝ) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (25 / 12 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
            _ ≤ (n : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
            _ = (n : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ _
        calc ((a ^ x : ℕ) : ℝ) = (g : ℝ) * (A : ℝ) := hA_mul
          _ < (g : ℝ) * (K0 * ((n : ℝ) ^ (13 / 12 : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ))) :=
              mul_lt_mul_of_pos_left hstep1 (by exact_mod_cast hg_pos)
          _ ≤ (n : ℝ) * (K0 * ((n : ℝ) ^ (13 / 12 : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ))) :=
              mul_le_mul_of_nonneg_right hg_le_n (by positivity)
          _ = K0 * ((n : ℝ) * (n : ℝ) ^ (13 / 12 : ℝ)) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ) := by ring
          _ ≤ K0 * (n : ℝ) ^ (3 : ℕ) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_pow (by positivity)) (by positivity)
      have hu_small : ((a ^ x : ℕ) : ℝ) ^ (1 / 11 : ℝ) < K0 * (n : ℝ) ^ (3 : ℕ) := by
        have hmul : ((a ^ x : ℕ) : ℝ) ^ (1 / 11 : ℝ) * ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ) ≤
            ((a ^ x : ℕ) : ℝ) := by
          rw [← Real.rpow_add hu_pos]
          calc ((a ^ x : ℕ) : ℝ) ^ ((1 / 11 : ℝ) + 65 / 72)
              ≤ ((a ^ x : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
            _ = ((a ^ x : ℕ) : ℝ) := Real.rpow_one _
        have hpos_pow : 0 < ((a ^ x : ℕ) : ℝ) ^ (65 / 72 : ℝ) := by positivity
        nlinarith
      have hbound : ((a ^ x : ℕ) : ℝ) ≤ (K0 * (n : ℝ) ^ (3 : ℕ)) ^ (11 : ℕ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hu_small.le (by norm_num : (0 : ℝ) ≤ 11)
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num : (11 : ℝ) ≠ 0),
            Real.rpow_one] at h1
        simpa [Real.rpow_natCast] using h1
      have : a ^ x ≤ Nat.ceil ((K0 * (n : ℝ) ^ (3 : ℕ)) ^ (11 : ℕ)) := by
        exact_mod_cast (hbound.trans (Nat.le_ceil _))
      exact this.trans (le_max_right _ _)
  exact ⟨hu_le, (by omega : b ^ y ≤ a ^ x).trans hu_le⟩
