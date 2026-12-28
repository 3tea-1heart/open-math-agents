import OMAReductions.R_oeis_a358082_R1

-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_oeis_a358082 ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a358082_R1.H1 := by
  have inv (n : ℕ) : (terms n).length = n + 2 ∧
      1 < ((terms n).map fun x => sigma 1 x).sum ∧ ∀ x ∈ terms n, 0 < x := by
    induction n with
    | zero =>
      have h : sigma 1 2 = 3 := by
        simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) Nat.prime_two
      simp [terms, h]
    | succ n ih =>
      obtain ⟨hl, hs, hp⟩ := ih
      rw [terms, List.length_cons, hl, List.map_cons, List.sum_cons]
      refine ⟨rfl, by omega, List.forall_mem_cons.mpr ⟨?_, hp⟩⟩
      let s := ((terms n).map fun x => sigma 1 x).sum
      change 1 < s at hs
      have h : (terms n).sum < s * ((terms n).sum + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact (Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms n ∧ 1 < x.gcd s})
        ⟨s * ((terms n).sum + 1), by omega, fun e => h.not_ge (List.le_sum_of_mem e),
          by rwa [Nat.gcd_eq_right (dvd_mul_right _ _)]⟩).1
  intro n hn
  change 1 ≤ n at hn
  obtain ⟨hl, _, hp⟩ := inv n
  change 0 < a n
  rw [a, if_neg (by omega : n ≠ 0), List.getD_eq_getElem _ _ (by rw [List.length_reverse, hl]; omega)]
  exact hp _ (List.mem_reverse.mp (List.getElem_mem _))
