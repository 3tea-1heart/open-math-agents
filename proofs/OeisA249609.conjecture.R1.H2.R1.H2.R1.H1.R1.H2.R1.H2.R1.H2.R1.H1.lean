import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A249609 and the merged residue reductions.
-- At q = 38 the exponent is 123665. Column 21 has even binary weight.

open Finset

-- Count only the low b bits. This lets the high bits stay in the word
-- while each XOR cuts in half the number of bits we still need.
private def weight (n b : ℕ) : ℕ :=
  ∑ i ∈ range b, (n.testBit i).toNat

private theorem weight_full {n b : ℕ} (h : n < 2^b) :
    weight n b = (Nat.digits 2 n).count 1 := by
  induction b generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, weight]
  | succ b ih =>
    by_cases hn : n = 0
    · simp [hn, weight]
    have ht : n / 2 < 2^b := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [pow_succ] at h)
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn), List.count_cons,
        ← ih ht]
    unfold weight
    rw [sum_range_succ']
    by_cases he : n % 2 = 1 <;>
      simp [Nat.testBit_succ, Nat.testBit_zero, he, add_comm]

private theorem halves (n b : ℕ) :
    weight (n ^^^ (n >>> b)) b ≡ weight n (b+b) [MOD 2] := by
  unfold weight
  rw [sum_range_add, ← sum_add_distrib]
  apply Nat.ModEq.sum
  intro i _
  rw [Nat.testBit_xor, Nat.testBit_shiftRight]
  cases n.testBit i <;> cases n.testBit (b+i) <;> decide

private def parity : ℕ → ℕ → ℕ
  | 0, n => n % 2
  | k+1, n => parity k (n ^^^ (n >>> (2^k)))

private theorem parity_eq (k n : ℕ) : parity k n = weight n (2^k) % 2 := by
  induction k generalizing n with
  | zero =>
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> simp [parity, weight, Nat.testBit_zero, h]
  | succ k ih =>
    rw [parity, ih, pow_succ, mul_two]
    exact halves n (2^k)

private theorem column21 : OeisA249609.isEvil ((2^123665 : ℕ).choose 21) = true := by
  have h : (2^123665 : ℕ).choose 21 < 2^(2^22) := by
    apply (Nat.choose_le_pow _ _).trans_lt
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 123665 * 21 < 2^22)
  rw [OeisA249609.isEvil, beq_iff_eq, ← weight_full h, ← parity_eq,
      Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q hq hr
  rw [Nat.mod_eq_of_lt (show q < 9450 by omega)] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have he : q = 38 := by omega
  subst q
  refine ⟨21, List.mem_range'.mpr ⟨20, ?_, by decide⟩, column21⟩
  exact lt_of_lt_of_le (by decide : 20 < 2^5)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 3240*38+545))
