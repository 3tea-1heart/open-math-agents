import OMAReductions.R_oeis_a239546_R2_H2_R1

-- Step oeis-a239546.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a239546.R2.H2.R1
-- Credit: @huurou
-- H1 := ∀ t d k : ℕ, t ≤ 300 → Odd t → 0 < d → 1 < k → t = d*k →     σ 1 t + d = 2*t → 9 ≤ t.primeFactors.card → ¬ (2*k-1).Prime

-- The distinct prime factors of t are all ≥ 2 and their product divides t,
-- so 2 ^ 9 = 512 ≤ t, contradicting t ≤ 300.
theorem OMA.solution : OMA.R_oeis_a239546_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a239546_R2_H2_R1.H1
  intro t d k ht hodd _ _ _ _ hcard _
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hodd
  have h1 : 2 ^ t.primeFactors.card ≤ ∏ p ∈ t.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ t.primeFactors, p ≤ t :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) (Nat.prod_primeFactors_dvd t)
  have h3 : 2 ^ 9 ≤ 2 ^ t.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
  have h4 : (2 : ℕ) ^ 9 = 512 := by norm_num
  omega
