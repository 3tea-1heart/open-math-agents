import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A056777 and the formal reduction by @walterreade.
-- The two tests below do not require the divisor-sum hypothesis.

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem odd_endpoint (n : ℕ) (hn : n ≤ 300) (ho : Odd n)
    (hc : 3 ≤ (n + 12).primeFactors.card) (ht : n.totient % 8 = 4) :
    n = 93 := by
  have classify : ∀ i : Fin 150, 3 ≤ (2 * i.val + 1 + 12).primeFactors.card →
      (2 * i.val + 1).totient % 8 = 4 → 2 * i.val + 1 = 93 := by
    decide +kernel
  obtain ⟨i, rfl⟩ := ho
  exact classify ⟨i, by omega⟩ hc ht

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n p q a hn ho _ hc _ ht _ hp _ _ _ _ ha he
  have hs : Squarefree n := by
    rw [odd_endpoint n hn ho hc ht]
    decide +kernel
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  rw [he, ← pow_two]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) q
