import OMAReductions.R_oeis_a358082_R1

-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_oeis_a358082 ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a358082_R1.H2 := by
  have inv (n : ℕ) : (terms n).length = n + 2 ∧
      1 < ((terms n).map fun x => sigma 1 x).sum ∧ (terms n).Nodup := by
    induction n with
    | zero =>
      have h : sigma 1 2 = 3 := by
        simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) Nat.prime_two
      simp [terms, h]
    | succ n ih =>
      obtain ⟨hl, hs, hp⟩ := ih
      rw [terms, List.length_cons, hl, List.map_cons, List.sum_cons]
      refine ⟨rfl, by omega, List.nodup_cons.mpr ⟨?_, hp⟩⟩
      let s := ((terms n).map fun x => sigma 1 x).sum
      change 1 < s at hs
      have h : (terms n).sum < s * ((terms n).sum + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact (Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms n ∧ 1 < x.gcd s})
        ⟨s * ((terms n).sum + 1), by omega, fun e => h.not_ge (List.le_sum_of_mem e),
          by rwa [Nat.gcd_eq_right (dvd_mul_right _ _)]⟩).2.1
  have readAt (i n : ℕ) (hi : 1 ≤ i) (h : i ≤ n) :
      a i = (terms n).reverse.getD (i - 1) 0 := by
    induction n, h using Nat.le_induction with
    | base => exact if_neg (by omega : i ≠ 0)
    | succ n h ih =>
      rw [ih, terms, List.reverse_cons, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left
          (by rw [List.length_reverse, (inv n).1]; omega)]
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have len := (inv (i+j)).1
  rw [readAt i (i+j) hi (by omega), readAt j (i+j) hj (by omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega)] at eq
  have := (List.nodup_reverse.mpr (inv (i+j)).2.2).getElem_inj_iff.mp eq
  omega
