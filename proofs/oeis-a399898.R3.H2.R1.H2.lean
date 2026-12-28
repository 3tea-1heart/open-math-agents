import OMAReductions.R_oeis_a399898_R3_H2_R1

-- Credit: @SultanovIlnur
-- Step oeis-a399898.R3.H2.R1.H2: vacuous. On row 0 every positive value is fresh and
-- available, so the first helper g 0 0 is at most 2 (1 or 2, whichever differs from the target),
-- against 300 < g 0 0.

theorem OMA.solution : OMA.R_oeis_a399898_R3_H2_R1.H2 := by
  intro g h1 hc
  exfalso
  obtain ⟨k, -, hk2, -⟩ := hc 0 0
  have key : ∀ x, 0 < x → x ≠ k → g 0 (2 * 0) ≤ x := by
    intro x hx hxk
    apply hk2.2
    show OMA.S_oeis_a399898.Helper g 0 (2 * 0) k x
    unfold OMA.S_oeis_a399898.Helper OMA.S_oeis_a399898.Fresh OMA.S_oeis_a399898.Available
    exact ⟨⟨hx, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, hxk,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [Nat.mul_zero] at key
  by_cases hk : k = 1
  · have := key 2 (by norm_num) (by omega)
    omega
  · have := key 1 (by norm_num) (by omega)
    omega
