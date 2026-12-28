import OMAReductions.R_oeis_a253647_R1_H3_R1_H1_R1_H1_R1

-- Source: https://oeis.org/A253647
-- Credit: @PythonProgrammer77
-- Suffix r and next digit d. Record all survivors of the hundreds test
-- for exponents 2 through 6. The prefix above d is unrestricted.
private def suffixes257 : List (ℕ × List ℕ) :=
  [(17, [0, 1, 4, 5, 6, 8, 9]),
   (29, [0, 1, 2, 5, 6, 7]),
   (33, [1, 2, 4, 6, 7, 8, 9])]

private theorem rows257 : ∀ r : Fin 50, r.val % 4 = 1 → ¬ 5 ∣ r.val →
    (∀ k : Fin 7, 1 ≤ k.val → 10 ≤ r.val ^ k.val % 100) →
    ∀ d : Fin 10, (∀ k : Fin 7, 2 ≤ k.val →
      100 ≤ (100*d.val + r.val)^k.val % 1000) →
    ∃ l ∈ suffixes257, l.1 = r.val ∧ d.val ∈ l.2 := by
  decide +kernel

private theorem classify257 (r q : ℕ) (hr : r < 50) (hc : r % 4 = 1) (hf : ¬ 5 ∣ r)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0)
    (hq : ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)) :
    ∃ l ∈ suffixes257, l.1 = r ∧ q % 10 ∈ l.2 := by
  refine rows257 ⟨r, hr⟩ hc hf (fun k hk => (h k.val hk (by omega)).1)
    ⟨q % 10, Nat.mod_lt _ (by decide)⟩ ?_
  intro k hk
  change 100 ≤ (100 * (q % 10) + r) ^ k.val % 1000
  have he : 100 * q + r ≡ 100 * (q % 10) + r [MOD 1000] := by
    unfold Nat.ModEq
    omega
  have hm : (100*q+r)^k.val % 1000 = (100*(q%10)+r)^k.val % 1000 := he.pow _
  rw [← hm]
  have h1 := (h 1 (by decide) (by decide)).1
  rw [pow_one] at h1
  have ht : 10 ≤ 100*q+r := by omega
  have h2 : 10 ^ 2 ≤ (100*q+r)^k.val :=
    le_trans (Nat.pow_le_pow_left ht _) (Nat.pow_le_pow_right (by omega) hk)
  have hz := hq k.val (by omega) (by omega)
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)] at hz
  by_contra! hsmall
  exact hz (List.mem_cons.mpr (.inl (by omega)))

theorem OMA.solution : OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro r hbig hr _ hc hf h
  apply Set.finite_empty.subset
  intro q hq
  obtain ⟨l, hl, he, _⟩ := classify257 r q hr hc hf h hq
  have hbound : ∀ p ∈ suffixes257, p.1 < 50 := by decide +kernel
  exact (Nat.not_lt_of_ge (by omega : 50 ≤ r) (he ▸ hbound l hl)).elim
