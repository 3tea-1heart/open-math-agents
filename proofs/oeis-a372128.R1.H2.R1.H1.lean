import OMAReductions.R_oeis_a372128_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/220149
-- Shorter proof using finiteness of the preimage of an initial interval.

open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

theorem OMA.solution : OMA.R_oeis_a372128_R1_H2_R1.H1 := by
  intro m
  -- Only finitely many parents at most m can contribute right children.
  have inj : Function.Injective (fun k => a (k+1)) :=
    fun i j e => Nat.succ.inj (seq_injective (Nat.succ_pos i) (Nat.succ_pos j) e)
  obtain ⟨B, bound⟩ :=
    (((Set.finite_Iic m).preimage inj.injOn).image fun k => a (2*k+3)).bddAbove
  refine ⟨max (max B m) (a 1), ?_⟩
  intro r t i large first _ early hit
  rcases Nat.even_or_odd i with h | ⟨k, rfl⟩
  · exact h
  cases k with
  | zero => change a 1 = _ at hit; omega
  | succ k =>
    -- The parent precedes the power, so reducing modulo it preserves the parent.
    have low : a (k+1) < 2^r := by
      by_contra! ge
      have old : a (k+1) ∈ terms t := history_mem.mpr ⟨k, by omega, rfl⟩
      obtain ⟨j, hj, e⟩ := history_mem.mp (power_mem_of_large ⟨_, old, ge⟩)
      have := seq_injective (Nat.succ_pos j) (Nat.succ_pos _) (e.trans first.symm)
      omega
    rw [show 2*(k+1)+1 = 2*k+3 by omega] at hit
    have eq := congrArg (fun x => x % 2^r) hit
    rw [right_value, Nat.or_mod_two_pow, Nat.mod_eq_of_lt low, Nat.add_mod_left,
      Nat.mod_eq_of_lt (show m < 2^r by omega)] at eq
    have small : a (k+1) ≤ m := eq ▸ Nat.right_le_or
    have : a (2*k+3) ≤ B := bound ⟨k, small, rfl⟩
    omega
