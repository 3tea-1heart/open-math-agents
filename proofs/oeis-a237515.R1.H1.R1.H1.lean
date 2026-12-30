import OMAReductions.R_oeis_a237515_R1_H1_R1

-- Problem: oeis-a237515.R1.H1.R1.H1
-- Credit: @parton69
-- Uses: @Zihanbubu's spacing split, PR #386222, for @sturdy4days's R1.
-- Source: https://oeis.org/A237515 (Zhi-Wei Sun)

theorem OMA.solution : OMA.R_oeis_a237515_R1_H1_R1.H1 := by
  intro r
  -- Two powers of two have the same remainder on division by the denominator.
  let f : ℕ → Fin r.den := fun i => ⟨2 ^ i % r.den, Nat.mod_lt _ r.den_pos⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  have hc : 2 ^ i ≡ 2 ^ j [MOD r.den] := congrArg Fin.val heq
  obtain ⟨k, hk⟩ := hc.dvd
  refine ⟨i, j, hij, k * r.num, ?_⟩
  have hq : (2 : ℚ)^j - 2^i = (r.den : ℚ) * (k : ℚ) := by
    exact_mod_cast hk
  have hdr : r * (r.den : ℚ) = r.num :=
    (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp r.num_div_den |>.symm
  rw [hq, Int.cast_mul, ← hdr]
  ring
