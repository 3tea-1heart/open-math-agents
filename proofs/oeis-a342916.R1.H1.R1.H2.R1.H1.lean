import OMAReductions.R_oeis_a342916_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A342916
-- Credit: @PythonProgrammer77

private theorem size280 (n : ℕ) (ho : Odd n) (h3 : ¬ 3 ∣ n) :
    5 ^ n.primeFactors.card ≤ n := by
  have hpos : 0 < n := by obtain ⟨a, ha⟩ := ho; omega
  have lower (p : ℕ) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hn : ¬ 2 ∣ p := by
      intro h
      have := h.trans hd
      obtain ⟨a, ha⟩ := ho
      omega
    have hne : p ≠ 3 := by rintro rfl; exact h3 hd
    omega
  exact (Finset.pow_card_le_prod n.primeFactors id 5 lower).trans
    (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n))

theorem OMA.solution : OMA.R_oeis_a342916_R1_H1_R1_H2_R1.H1 := by
  intro n hn _ ho hc h3
  have h : 5 ^ 11 ≤ n :=
    (Nat.pow_le_pow_right (by decide) hc).trans (size280 n ho h3)
  omega
