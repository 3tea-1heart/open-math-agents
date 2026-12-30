import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R1
-- Credit: @yidakra
-- An odd n has only prime factors of size at least 3, so 3 ^ (number of prime factors) ≤ n.
-- With n ≤ 300 the number is at most 5, and the step asks for 7: the step holds vacuously.

lemma OMA.L (n : ℕ) (ho : Odd n) (hle : n ≤ 300) : n.primeFactors.card ≤ 5 := by
  by_contra h
  have hn : 0 < n := ho.pos
  have h1 : 3 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors hp
      rcases hp'.eq_two_or_odd with h2 | h2
      · subst h2
        exact absurd (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp)) (Nat.not_even_iff_odd.2 ho)
      · have := hp'.two_le
        omega
  have h2 := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h3 : 3 ^ 6 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro n _ hle ho
  intros
  exfalso
  have := OMA.L n ho hle
  omega
