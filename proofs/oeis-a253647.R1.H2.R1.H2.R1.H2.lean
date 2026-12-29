import OMAReductions.R_oeis_a253647_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A253647
-- Credit: @PythonProgrammer77
-- The residue 54 passes the two-digit filter, but the next digit is forced.
private theorem suffix54 (q : ℕ) :
    0 ∈ Nat.digits 10 ((100 * q + 54) ^ 5 / 100) := by
  have congr : 100 * q + 54 ≡ 100 * (q % 10) + 54 [MOD 1000] := by
    unfold Nat.ModEq
    omega
  have hmod : (100 * q + 54) ^ 5 % 1000 = 24 := by
    refine Eq.trans (show (100 * q + 54) ^ 5 % 1000 = (100 * (q % 10) + 54) ^ 5 % 1000 from congr.pow 5) ?_
    have h : q % 10 < 10 := Nat.mod_lt _ (by decide)
    generalize q % 10 = d at h ⊢
    interval_cases d <;> decide
  have hlo : 54 ^ 5 ≤ (100 * q + 54) ^ 5 := Nat.pow_le_pow_left (by omega) _
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)]
  exact List.mem_cons.mpr (.inl (by omega))

private theorem no_prefix_54 (r : ℕ) (hr : r = 54 ∨ 300 < r) (h : r < 100) :
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)} := by
  have : r = 54 := by omega
  subst r
  apply Set.finite_empty.subset
  intro q hq
  exact (hq 5 (by decide) (by decide) (suffix54 q)).elim

theorem OMA.solution : OMA.R_oeis_a253647_R1_H2_R1_H2_R1.H2 := by
  intro r hr h _ _ _ _
  exact no_prefix_54 r (.inr hr) h
