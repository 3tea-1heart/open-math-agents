import OMAReductions.R_oeis_a321883_R1
import Mathlib

/-!
# Proof of `oeis-a321883.R1.H2`

Derives finiteness of `{n | IsSquare (n! + 1)}` from the abc conjecture at
`ε = 1 / 2` (Overholt, 1993), using `Nat.primorial_le_four_pow`.
-/

private lemma factorial_gt_const_mul_pow (B : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → B * 4096 ^ n < n.factorial := by
  let A : ℕ := 8192
  let M : ℕ := A + B * 4096 ^ A + 1
  refine ⟨M, fun n hn => ?_⟩
  have hfac_ge : ∀ k : ℕ, A ^ k ≤ (A + k).factorial := by
    intro k
    induction k with
    | zero => exact Nat.factorial_pos A
    | succ k ih =>
      rw [show A + (k + 1) = (A + k) + 1 by omega, Nat.factorial_succ, pow_succ, mul_comm]
      exact Nat.mul_le_mul (by omega) ih
  have hk := hfac_ge (n - A)
  rw [show A + (n - A) = n by omega] at hk
  have hpow2 : B * 4096 ^ A < 2 ^ (n - A) := by
    have hlt : B * 4096 ^ A < n - A := by omega
    exact hlt.trans Nat.lt_two_pow_self
  have hsplit : A ^ (n - A) = 2 ^ (n - A) * 4096 ^ (n - A) := by
    rw [← mul_pow]; rfl
  have h4096 : 4096 ^ n = 4096 ^ A * 4096 ^ (n - A) := by
    rw [← pow_add, show A + (n - A) = n by omega]
  calc B * 4096 ^ n
      = (B * 4096 ^ A) * 4096 ^ (n - A) := by rw [h4096, mul_assoc]
    _ < 2 ^ (n - A) * 4096 ^ (n - A) :=
        Nat.mul_lt_mul_of_pos_right hpow2 (Nat.pow_pos (by norm_num))
    _ = A ^ (n - A) := hsplit.symm
    _ ≤ n.factorial := hk

theorem OMA.solution : OMA.R_oeis_a321883_R1.H2 := by
  intro habc
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  let K0 : ℝ := max K 1
  have hK0_ge : (1 : ℝ) ≤ K0 := le_max_right _ _
  let B : ℕ := Nat.ceil (K0 ^ (4 : ℕ))
  obtain ⟨M, hM⟩ := factorial_gt_const_mul_pow B
  refine (Set.finite_Iio M).subset ?_
  intro n hn
  change IsSquare (n.factorial + 1) at hn
  rcases hn with ⟨m, hm⟩
  change n < M
  by_contra hge
  push Not at hge
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hm_pos : 0 < m := by
    by_contra hm0; push Not at hm0
    have : m = 0 := Nat.le_zero.mp hm0
    subst this; omega
  have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
  have hsum : 1 + n.factorial = m ^ 2 := by rw [sq]; omega
  have hpair : ({1, n.factorial, m ^ 2} : Set ℕ).Pairwise Nat.Coprime := by
    have hcop_bc : n.factorial.Coprime (m ^ 2) := by
      rw [← hsum, add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_right _
    · exact (hxy rfl).elim
    · exact hcop_bc
    · exact Nat.coprime_one_right _
    · exact hcop_bc.symm
    · exact (hxy rfl).elim
  have hrad_sub : (1 * n.factorial * m ^ 2).primeFactors ⊆
      (Finset.filter Nat.Prime (Finset.range (n + 1))) ∪ m.primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hd
    rcases hpr.dvd_mul.mp hd with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hpr.dvd_factorial.mp h1)), hpr⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hpr, hpr.dvd_of_dvd_pow h2, hm_pos.ne'⟩)
  have hrad_le : (∏ p ∈ (1 * n.factorial * m ^ 2).primeFactors, p) ≤ 4 ^ n * m := by
    have hprim : (∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))), p) ≤ 4 ^ n :=
      primorial_le_four_pow n
    have hm_pf : (∏ p ∈ m.primeFactors, p) ≤ m :=
      Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m)
    calc (∏ p ∈ (1 * n.factorial * m ^ 2).primeFactors, p)
        ≤ ∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))) ∪ m.primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hrad_sub fun p hp _ => by
            rcases Finset.mem_union.mp hp with hp1 | hp2
            · exact (Finset.mem_filter.mp hp1).2.one_le
            · exact (Nat.prime_of_mem_primeFactors hp2).one_le
      _ ≤ (∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))), p) *
            (∏ p ∈ m.primeFactors, p) := by
          have hinter_pos : 0 < ∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))) ∩ m.primeFactors, p :=
            Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.pos
          calc ∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))) ∪ m.primeFactors, p
              ≤ (∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))) ∪ m.primeFactors, p) *
                  (∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))) ∩ m.primeFactors, p) :=
                Nat.le_mul_of_pos_right _ hinter_pos
            _ = (∏ p ∈ (Finset.filter Nat.Prime (Finset.range (n + 1))), p) *
                  (∏ p ∈ m.primeFactors, p) :=
                Finset.prod_union_inter
      _ ≤ 4 ^ n * m := Nat.mul_le_mul hprim hm_pf
  let r0 : ℕ := ∏ p ∈ (1 * n.factorial * m ^ 2).primeFactors, p
  have hlt : ((m ^ 2 : ℕ) : ℝ) < K * (r0 : ℝ) ^ (1 + 1 / 2 : ℝ) :=
    hK 1 n.factorial (m ^ 2) (by omega) hfac_pos hm2_pos hpair hsum
  have hrad_r : (r0 : ℝ) ≤ (4 : ℝ) ^ n * (m : ℝ) := by exact_mod_cast hrad_le
  have hle_r : (m : ℝ) ^ (2 : ℕ) ≤ K0 * ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 / 2 : ℝ) := by
    have hexp : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [hexp] at hlt
    have hm2_eq : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℕ) := by push_cast; rfl
    rw [hm2_eq] at hlt
    calc (m : ℝ) ^ (2 : ℕ)
        ≤ K * (r0 : ℝ) ^ (3 / 2 : ℝ) := hlt.le
      _ ≤ K0 * (r0 : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg (Nat.cast_nonneg r0) _)
      _ ≤ K0 * ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg r0) hrad_r (by norm_num)) (by positivity)
  have hsq_r : (m : ℝ) ^ (4 : ℕ) ≤ K0 ^ (2 : ℕ) * ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ)) hle_r 2
    have hpow_r : (((4 : ℝ) ^ n * (m : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
        ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 : ℕ) := by
      have h3 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), h3, Real.rpow_natCast]
    calc (m : ℝ) ^ (4 : ℕ) = ((m : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ (K0 * ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := h1
      _ = K0 ^ (2 : ℕ) * (((4 : ℝ) ^ n * (m : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by ring
      _ = K0 ^ (2 : ℕ) * ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 : ℕ) := by rw [hpow_r]
  have hm_lt : (m : ℝ) ≤ K0 ^ (2 : ℕ) * (64 : ℝ) ^ n := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h64 : ((4 : ℝ) ^ n) ^ (3 : ℕ) = (64 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrew : K0 ^ (2 : ℕ) * ((4 : ℝ) ^ n * (m : ℝ)) ^ (3 : ℕ) =
        (K0 ^ (2 : ℕ) * (64 : ℝ) ^ n) * (m : ℝ) ^ (3 : ℕ) := by
      rw [mul_pow, h64]; ring
    rw [hrew] at hsq_r
    have hm3_pos : (0 : ℝ) < (m : ℝ) ^ (3 : ℕ) := by positivity
    nlinarith
  have hm2_le : (m : ℝ) ^ (2 : ℕ) ≤ (B : ℝ) * (4096 : ℝ) ^ n := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ)) hm_lt 2
    have h4096 : ((64 : ℝ) ^ n) ^ (2 : ℕ) = (4096 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hB : K0 ^ (4 : ℕ) ≤ (B : ℝ) := Nat.le_ceil _
    calc (m : ℝ) ^ (2 : ℕ)
        ≤ (K0 ^ (2 : ℕ) * (64 : ℝ) ^ n) ^ (2 : ℕ) := h1
      _ = K0 ^ (4 : ℕ) * (4096 : ℝ) ^ n := by rw [mul_pow, h4096]; ring
      _ ≤ (B : ℝ) * (4096 : ℝ) ^ n := mul_le_mul_of_nonneg_right hB (by positivity)
  have hfac_le_nat : n.factorial ≤ B * 4096 ^ n := by
    have : n.factorial ≤ m ^ 2 := by omega
    have hnat : m ^ 2 ≤ B * 4096 ^ n := by exact_mod_cast hm2_le
    exact this.trans hnat
  exact (not_lt_of_ge hfac_le_nat) (hM n hge)
