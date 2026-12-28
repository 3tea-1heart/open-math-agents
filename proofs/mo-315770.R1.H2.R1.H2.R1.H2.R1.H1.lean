import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H2_R1

-- Step mo-315770.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-315770.R1.H2.R1.H2.R1.H2.R1
-- Credit: @SultanovIlnur
-- Every n ≤ 300 other than 210 is a prime power, not squarefree, or a product of two or three
-- distinct primes, each refuted by a hypothesis with an explicit witness. For n = 210, n + 1 = 211
-- is prime and the prime-power bound fails at p = 211, since 211 ^ 2 > 211.

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4 h5 h6 h7 _
  interval_cases n
  · exact (h3 2 0 Nat.prime_two (by norm_num)).elim
  · exact (h3 2 1 (by norm_num) (by norm_num)).elim
  · exact (h3 3 1 (by norm_num) (by norm_num)).elim
  · exact (h3 2 2 (by norm_num) (by norm_num)).elim
  · exact (h3 5 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 7 1 (by norm_num) (by norm_num)).elim
  · exact (h3 2 3 (by norm_num) (by norm_num)).elim
  · exact (h3 3 2 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 11 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 13 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 2 4 (by norm_num) (by norm_num)).elim
  · exact (h3 17 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h3 19 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 23 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 5 2 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 3 3 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 29 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 31 1 (by norm_num) (by norm_num)).elim
  · exact (h3 2 5 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 37 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 41 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 43 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 47 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 7 2 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 5 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 53 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 59 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 61 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h3 2 6 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨5, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 67 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 71 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 73 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 5 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨7, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 79 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 3 4 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 83 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 89 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨7, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨5, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 97 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 7 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 101 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 103 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h7 ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 107 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 109 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 113 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨7, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 11 2 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 5 3 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h3 127 1 (by norm_num) (by norm_num)).elim
  · exact (h3 2 7 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 131 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨7, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 137 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 139 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 7 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 149 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 5 (by norm_num))) (by norm_num)
  · exact (h3 151 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h7 ⟨2, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 157 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h3 163 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h7 ⟨3, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 167 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 13 2 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 173 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 5 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 179 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 181 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨11, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h7 ⟨2, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 191 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 193 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨3, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 197 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h3 199 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨7, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨11, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · have h := h4 211 (by norm_num)
    norm_num [Nat.Prime.factorization_self (show Nat.Prime 211 by norm_num)] at h
  · exact (h3 211 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨5, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨13, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 223 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨2, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 227 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 229 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 233 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 239 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 241 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 11 (by norm_num))) (by norm_num)
  · exact (h3 3 5 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 7 (by norm_num))) (by norm_num)
  · exact (h7 ⟨2, 3, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨13, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 5 (by norm_num))) (by norm_num)
  · exact (h3 251 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨11, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨3, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 2 8 (by norm_num) (by norm_num)).elim
  · exact (h3 257 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨7, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 263 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 269 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h3 271 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h7 ⟨3, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨2, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 5 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 277 1 (by norm_num) (by norm_num)).elim
  · exact (h6 ⟨2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 281 1 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h3 283 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h7 ⟨3, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h7 ⟨2, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨7, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 17 2 (by norm_num) (by norm_num)).elim
  · exact (h7 ⟨2, 5, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact (h3 293 1 (by norm_num) (by norm_num)).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 7 (by norm_num))) (by norm_num)
  · exact (h6 ⟨5, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
  · exact absurd (Nat.isUnit_iff.mp (h5 3 (by norm_num))) (by norm_num)
  · exact (h6 ⟨2, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact (h6 ⟨13, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩).elim
  · exact absurd (Nat.isUnit_iff.mp (h5 2 (by norm_num))) (by norm_num)
