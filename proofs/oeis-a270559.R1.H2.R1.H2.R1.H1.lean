import OMAReductions.R_oeis_a270559_R1_H2_R1_H2_R1

-- Credit: @Interne52105110 (first solution)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/222193
-- Credit: @iKzN (bitset proof)

/-!
Represent a set of sums by its indicator bits. Each additional summand
shifts the current set once per possible value and takes the union.
A kernel check covers [1,50000], including the interval of this step.
-/

namespace QuarticSums

private def shifts (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => shifts b f k ||| (b <<< f k)

private theorem extract {b n : ℕ} {f : ℕ → ℕ} {k : ℕ}
    (h : (shifts b f k).testBit n = true) :
    ∃ i j, b.testBit j = true ∧ n = f i + j := by
  induction k with
  | zero => simp [shifts] at h
  | succ k ih =>
    rw [shifts, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k, _, h.2, Nat.add_sub_of_le h.1 |>.symm⟩

private def signedX (i : ℕ) : ℤ := if i < 15 then (i : ℤ) - 15 else (i : ℤ) - 14

private def sums : ℕ :=
  shifts (shifts (shifts 1 (fun z => (z+1)*(z+2)/2) 315)
    (fun y => y^2) 224) (fun i => (signedX i ^ 4 + signedX i ^ 3).toNat) 30

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem complete : (sums ||| 1) % 2^50001 = 2^50001 - 1 := by
  decide +kernel

private theorem represents (n : ℕ) (lo : 0 < n) (hi : n ≤ 50000) :
    ∃ x : ℤ, x ≠ 0 ∧ ∃ y z : ℕ, 0 < z ∧
      (n : ℤ) = x^4 + x^3 + (y : ℤ)^2 + (z * (z + 1) / 2 : ℕ) := by
  have one (j : ℕ) : Nat.testBit 1 j = decide (0 = j) := Nat.testBit_two_pow (n := 0)
  have h := congrArg (fun b => Nat.testBit b n) complete
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_or, one, show n < 50001 by omega, lo.ne, decide_true, decide_false,
    Bool.true_and, Bool.or_false] at h
  unfold sums at h
  obtain ⟨i, u, hu, rfl⟩ := extract h
  obtain ⟨y, v, hv, rfl⟩ := extract hu
  obtain ⟨z, j, hj, rfl⟩ := extract hv
  rw [one, decide_eq_true_eq] at hj
  subst j
  have hx : signedX i ≠ 0 := by unfold signedX; split <;> omega
  have hp : 0 ≤ signedX i ^ 4 + signedX i ^ 3 := by
    rw [pow_succ, ← mul_add_one]
    rcases lt_or_gt_of_ne hx with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le)
        (by omega)
    · positivity
  refine ⟨signedX i, hx, y, z+1, by omega, ?_⟩
  rw [Nat.add_zero, Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg hp, Nat.cast_pow]
  ring

end QuarticSums

theorem OMA.solution : OMA.R_oeis_a270559_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact QuarticSums.represents n (by omega)
