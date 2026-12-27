import OMAStatements.S_oeis_a225577

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a225577.lean (via LTS Wiki)

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a225577.lean#L6-L41 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225577.main) := by
  intro H
  have p : Nat.Prime 3203431780337 := by
    refine lucas_primality 3203431780337 3 (by reduce_mod_char) ?_
    intro r hr hd
    rw [show 3203431780337 - 1 = 2 * 2 * 2 * 2 * 59 * 421 * 8060489 by decide] at hd
    simp only [hr.dvd_mul, or_self] at hd
    have eq {p} (d : r ∣ p) (h : p.Prime) := (Nat.prime_dvd_prime_iff_eq hr h).mp d
    rcases hd with ((d | d) | d) | d <;>
      rw [eq d (by norm_num)] <;> reduce_mod_char <;> decide
  obtain ⟨m, ⟨_,u⟩, ⟨⟨_,hM,t⟩,_⟩⟩ := H (2^30) (by decide)
  have a : m ≤ 59 := u ⟨by decide, by
    intro j k hj hjk hk h
    have e : 3203431780337 ∣ _ := dvd_trans (by decide) ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hjk.le 2)).mp h)
    rw [Nat.sq_sub_sq, p.dvd_mul] at e
    rcases e with e | e <;> have := Nat.le_of_dvd (by omega) e <;> omega⟩
  have b : 32 ≤ m := (Nat.pow_lt_pow_iff_right one_lt_two).mp
    (by omega : 2 ^ 31 < 2 ^ m)
  interval_cases m <;> norm_num at hM
