import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A076495
-- Credit: @PythonProgrammer77

private theorem odd_size275 (n : ℕ) (ho : Odd n) : 3 ^ n.primeFactors.card ≤ n := by
  have hpos : 0 < n := by obtain ⟨a, ha⟩ := ho; omega
  have lower (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := ho
    by_contra! h
    have : p = 2 := by omega
    subst p
    omega
  exact (Finset.pow_card_le_prod n.primeFactors id 3 lower).trans
    (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n))

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n k hn ho _ hc
  have h : 3 ^ 54 ≤ n :=
    (Nat.pow_le_pow_right (by decide) hc).trans (odd_size275 n ho)
  omega
