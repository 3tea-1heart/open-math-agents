import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R2_H2_R1
import Mathlib

-- Step OeisA237578.conjecture_3.R1.H2.R2.H2.R1.H2
-- Credit: @SultanovIlnur
-- Chebyshev-type bound with n = x - 1: 2^n ≤ (n+1) lcm(1..n) ≤ (n+1) n^c, c = #primes ≤ n.
-- With n+1 ≤ 2^L and n < 2^L this gives n < L(1+c), so x = n+1 ≤ 2Lc as c ≥ 1.

namespace OMA.AuxA237578

open Finset

lemma lcm_le (n : ℕ) (hn : n ≠ 0) :
    Nat.lcmUpto n ≤ n ^ (Nat.primesLE n).card := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  calc ∏ p ∈ Nat.primesLE n, p ^ p.log n ≤ ∏ _p ∈ Nat.primesLE n, n :=
        Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hn
    _ = n ^ (Nat.primesLE n).card := Finset.prod_const n

end OMA.AuxA237578

open Finset in
theorem OMA.solution : OMA.R_OeisA237578_conjecture_3_R1_H2_R2_H2_R1.H2 := by
  intro L x hx hL
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have hcP : (Nat.primesLE n).card = ((range (n + 1)).filter Nat.Prime).card := rfl
  have h2 : 2 ∈ (range (n + 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have hc1 : 1 ≤ ((range (n + 1)).filter Nat.Prime).card := Finset.card_pos.mpr ⟨2, h2⟩
  have hA := Chebyshev.two_pow_le_mul_lcmUpto n
  have hB := OMA.AuxA237578.lcm_le n (by omega)
  rw [hcP] at hB
  generalize ((range (n + 1)).filter Nat.Prime).card = c at hB hc1 ⊢
  have hnL : n < 2 ^ L := by omega
  have hpow : n ^ c < (2 ^ L) ^ c := Nat.pow_lt_pow_left hnL (by omega)
  have key : 2 ^ n < 2 ^ (L * (1 + c)) := by
    calc 2 ^ n ≤ (n + 1) * Nat.lcmUpto n := hA
      _ ≤ (n + 1) * n ^ c := Nat.mul_le_mul_left _ hB
      _ ≤ 2 ^ L * n ^ c := Nat.mul_le_mul_right _ hL
      _ < 2 ^ L * (2 ^ L) ^ c := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
      _ = 2 ^ (L * (1 + c)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hlt : n < L * (1 + c) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp key
  have hLc : L ≤ L * c := Nat.le_mul_of_pos_right L hc1
  nlinarith
