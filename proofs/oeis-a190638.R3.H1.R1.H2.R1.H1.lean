import OMAReductions.R_oeis_a190638_R3_H1_R1_H2_R1

-- Source: https://oeis.org/A190638
-- Credit: @PythonProgrammer77

-- The stronger obstruction holds even for composite bases.
set_option maxRecDepth 4096 in
private theorem squares272 : ∀ n ∈ List.range 1093,
    2 ≤ n → ¬ n ^ 2 ∣ 2 ^ (n - 1) - 1 := by
  decide +kernel

private theorem powers272 {p e : ℕ} (hp : p ≤ 1092) (prime : p.Prime)
    (he : 2 ≤ e) : ¬ p ^ e ∣ 2 ^ (p - 1) - 1 := by
  intro h
  exact squares272 p (List.mem_range.mpr (by omega)) prime.two_le ((pow_dvd_pow p he).trans h)

theorem OMA.solution : OMA.R_oeis_a190638_R3_H1_R1_H2_R1.H1 := by
  intro p e hp prime he hd _ _
  exact (powers272 (by omega : p ≤ 1092) prime (by omega : 2 ≤ e) hd).elim
