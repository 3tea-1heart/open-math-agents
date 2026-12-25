import OMAReductions.R_mo_301039_R2_H2_R1

-- Step mo-301039.R2.H2.R1.H1: for each odd prime p ≤ 300 (outside the excluded cases) explicit k, m with C(2k,k) + C(2m,m) < p a primitive root mod p; order checked via Nat powers mod p.

private theorem ord_of_check (q p : ℕ) (hp : 1 < p) (h1 : q ^ (p - 1) % p = 1)
    (h2 : ∀ m, m < p - 1 → 0 < m → q ^ m % p ≠ 1) : orderOf (q : ZMod p) = p - 1 := by
  rw [orderOf_eq_iff (by omega)]
  constructor
  · have := (ZMod.natCast_eq_natCast_iff' (q ^ (p - 1)) 1 p).2 (by rw [h1, Nat.one_mod_eq_one.mpr (by omega)])
    simpa using this
  · intro m hm hm0 h
    have h' : ((q ^ m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)] at h'
    exact h2 m hm hm0 h'

theorem OMA.solution : OMA.R_mo_301039_R2_H2_R1.H1 := by
  intro p h1 h2 h3 h4
  interval_cases p
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd rfl h3
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 3 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd ⟨by norm_num, 2, by norm_num⟩ h4
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 7 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 11 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 13 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd ⟨by norm_num, 4, by norm_num⟩ h4
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 19 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 23 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 29 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 31 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 37 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 41 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 43 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨1, 3, by decide +kernel, by rw [show Nat.centralBinom 1 + Nat.centralBinom 3 = 22 from by decide +kernel]; exact ord_of_check 22 47 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 53 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 59 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 61 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 67 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 71 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨2, 3, by decide +kernel, by rw [show Nat.centralBinom 2 + Nat.centralBinom 3 = 26 from by decide +kernel]; exact ord_of_check 26 73 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 79 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 83 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 89 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 97 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 101 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 3, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 3 = 21 from by decide +kernel]; exact ord_of_check 21 103 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 107 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨1, 4, by decide +kernel, by rw [show Nat.centralBinom 1 + Nat.centralBinom 4 = 72 from by decide +kernel]; exact ord_of_check 72 109 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 113 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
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
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 127 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 131 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 137 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 139 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 149 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 151 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 3, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 3 = 21 from by decide +kernel]; exact ord_of_check 21 157 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 163 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 4, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 4 = 71 from by decide +kernel]; exact ord_of_check 71 167 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 173 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 179 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 181 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 3, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 3 = 21 from by decide +kernel]; exact ord_of_check 21 191 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨1, 3, by decide +kernel, by rw [show Nat.centralBinom 1 + Nat.centralBinom 3 = 22 from by decide +kernel]; exact ord_of_check 22 193 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 197 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 199 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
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
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 211 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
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
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 223 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 227 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 229 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 233 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 239 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 241 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 4, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 4 = 71 from by decide +kernel]; exact ord_of_check 71 251 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd ⟨by norm_num, 8, by norm_num⟩ h4
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 2, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 2 = 7 from by decide +kernel]; exact ord_of_check 7 263 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 269 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 3, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 3 = 21 from by decide +kernel]; exact ord_of_check 21 271 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 5, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 5 = 253 from by decide +kernel]; exact ord_of_check 253 277 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 281 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 1, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 1 = 3 from by decide +kernel]; exact ord_of_check 3 283 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact ⟨0, 0, by decide +kernel, by rw [show Nat.centralBinom 0 + Nat.centralBinom 0 = 2 from by decide +kernel]; exact ord_of_check 2 293 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
  · exact absurd h2 (by norm_num)
