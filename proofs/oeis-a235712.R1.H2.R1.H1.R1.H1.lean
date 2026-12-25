import OMAReductions.R_oeis_a235712_R1_H2_R1_H1_R1

-- Step oeis-a235712.R1.H2.R1.H1.R1.H1: among primes 7 ≤ q ≤ 300 with q % 5 = 4 only q = 149 meets the hypotheses (squares mod q
-- checked by decide); for q = 149, a = 11 works: 137 is prime and jacobiSym 2049 149 = 1.

theorem OMA.solution : OMA.R_oeis_a235712_R1_H2_R1_H1_R1.H1 := by
  intro q h1 h2 h3 h4 h5 h6 h7 h8
  interval_cases q
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h6 (by decide +kernel)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd (by norm_num) h8
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h6 (by decide +kernel)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd (by decide +kernel) h5
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd (by decide +kernel) h5
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h6 (by decide +kernel)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h6 (by decide +kernel)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨11, by decide, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h6 (by decide +kernel)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd (by decide +kernel) h5
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd (by norm_num) h8
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd (by decide +kernel) h5
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h6 (by decide +kernel)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · omega
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
