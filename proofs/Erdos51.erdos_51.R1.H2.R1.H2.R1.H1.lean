import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1_H2_R1

-- Step Erdos51.erdos_51.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos51.erdos_51.R1.H2.R1.H2.R1
-- Credit: @Stewasev

open scoped BigOperators Nat

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1_H2_R1_H2_R1.H1 := by
  intro b t hb ht hsub
  have hb0 : b ≠ 0 := hb.ne_zero
  have ht0 : t ≠ 0 := ht.ne'
  have hpf : (b * t).primeFactors = b.primeFactors := by
    rw [Nat.primeFactors_mul hb0 ht0, Finset.union_eq_left.mpr hsub]
  have hbprod : (b : ℚ) = ∏ q ∈ b.primeFactors, (q : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hb]
  suffices h : (φ (b * t) : ℚ) = ((t * ∏ q ∈ b.primeFactors, (q - 1) : ℕ) : ℚ) by
    exact_mod_cast h
  rw [Nat.totient_eq_mul_prod_factors, hpf]
  push_cast
  rw [hbprod, mul_comm (∏ q ∈ b.primeFactors, (q : ℚ)) (t : ℚ), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
  rw [Nat.cast_sub hqp.one_le]
  field_simp [hq0]
  push_cast
  ring
