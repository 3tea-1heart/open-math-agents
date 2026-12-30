import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos936.erdos_936.variants.two_pow_sub_one.R1.H2.R2.H2`

Instantiates the abc conjecture at `ε = 1 / 2` on `(1, 2 ^ n - 1, 2 ^ n)` and
squares both sides.
-/

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R2.H2 := by
  intro habc
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  let K0 : ℝ := max K 0
  let C : ℕ := max 1 (Nat.ceil (K0 ^ (2 : ℕ)))
  refine ⟨C, fun n => ?_⟩
  dsimp only
  by_cases hn : n = 0
  · subst hn
    have : 1 ≤ C := le_max_left _ _
    simp only [pow_zero, Nat.sub_self, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    omega
  have hm : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
  have hb : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow hn 2 |>.trans' (by omega)
    omega
  have hsum : 1 + (2 ^ n - 1) = 2 ^ n := by omega
  have hpair : ({1, 2 ^ n - 1, 2 ^ n} : Set ℕ).Pairwise Nat.Coprime := by
    have hcop_bc : (2 ^ n - 1).Coprime (2 ^ n) := by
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
  have hrad_sub : (1 * (2 ^ n - 1) * 2 ^ n).primeFactors ⊆
      insert 2 (2 ^ n - 1).primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hd
    rcases hpr.dvd_mul.mp hd with h1 | h2
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hpr, h1, hb.ne'⟩)
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2)
      subst hp2
      exact Finset.mem_insert_self 2 _
  have hrad_le : (∏ p ∈ (1 * (2 ^ n - 1) * 2 ^ n).primeFactors, p) ≤
      2 * ∏ p ∈ (2 ^ n - 1).primeFactors, p := by
    have h2mem : (2 : ℕ) ∉ (2 ^ n - 1).primeFactors := by
      intro hmem
      have hd : 2 ∣ 2 ^ n - 1 := Nat.dvd_of_mem_primeFactors hmem
      have hd2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn
      have : 2 ∣ 1 := by
        rw [show (1 : ℕ) = 2 ^ n - (2 ^ n - 1) by omega]
        exact Nat.dvd_sub hd2 hd
      omega
    calc (∏ p ∈ (1 * (2 ^ n - 1) * 2 ^ n).primeFactors, p)
        ≤ ∏ p ∈ insert 2 (2 ^ n - 1).primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hrad_sub fun p hp _ => by
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · omega
            · exact (Nat.prime_of_mem_primeFactors hp').one_le
      _ = 2 * ∏ p ∈ (2 ^ n - 1).primeFactors, p := Finset.prod_insert h2mem
  let r0 : ℕ := ∏ p ∈ (1 * (2 ^ n - 1) * 2 ^ n).primeFactors, p
  let r : ℕ := ∏ p ∈ (2 ^ n - 1).primeFactors, p
  have hlt : ((2 ^ n : ℕ) : ℝ) < K * (r0 : ℝ) ^ (1 + 1 / 2 : ℝ) :=
    hK 1 (2 ^ n - 1) (2 ^ n) (by omega) hb hm hpair hsum
  have hrad_r : (r0 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hrad_le
  have hK0_nn : 0 ≤ K0 := le_max_right K 0
  have hle_r : ((2 ^ n : ℕ) : ℝ) ≤ K0 * ((2 * r : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    have hexp : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [hexp] at hlt
    calc ((2 ^ n : ℕ) : ℝ)
        ≤ K * (r0 : ℝ) ^ (3 / 2 : ℝ) := hlt.le
      _ ≤ K0 * (r0 : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg (Nat.cast_nonneg r0) _)
      _ ≤ K0 * ((2 * r : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg r0) hrad_r (by norm_num)) hK0_nn
  have hsq : (((2 ^ n) ^ 2 : ℕ) : ℝ) ≤ (C : ℝ) * (((2 * r) ^ 3 : ℕ) : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (2 ^ n)) hle_r 2
    have hpow_r : (((2 * r : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (((2 * r) ^ 3 : ℕ) : ℝ) := by
      have h3 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg (2 * r)), h3, Real.rpow_natCast]
      push_cast; rfl
    have hC : K0 ^ (2 : ℕ) ≤ (C : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (K0 ^ (2 : ℕ))))
    calc (((2 ^ n) ^ 2 : ℕ) : ℝ)
        = ((2 ^ n : ℕ) : ℝ) ^ (2 : ℕ) := by push_cast; rfl
      _ ≤ (K0 * ((2 * r : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := h1
      _ = K0 ^ (2 : ℕ) * (((2 * r : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by ring
      _ = K0 ^ (2 : ℕ) * (((2 * r) ^ 3 : ℕ) : ℝ) := by rw [hpow_r]
      _ ≤ (C : ℝ) * (((2 * r) ^ 3 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
  exact_mod_cast hsq
