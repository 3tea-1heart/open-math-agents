import OMAReductions.R_oeis_a284024_R2_H3_R1_H1_R1

-- Step oeis-a284024.R2.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a284024.R2.H3.R1.H1.R1
-- Credit: @bdolan02 (specializing the Rule 782 bitset grid verification to cell 782 29 8 3 = false)
-- Reduction oeis-a284024.R2.H3.R1.H1.R1 by @Zihanbubu (PR #385740).
-- Adapted from the bitset grid certificate in reductions/oeis-a284024.R2.H3.R1.lean by @dchaplinsky
-- (https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean),
-- originally developed for Rule 782 in reductions/oeis-a284027.R3.lean (@drdedge, @qu1r0ra,
-- @NOELOO6, @AvPrince26, @ipt01titus, @thehalvo, @Rakushiroii, @alan008).
-- Sequence: OEIS A284024 (Chai Wah Wu, https://oeis.org/A284024).
-- H1 := cell 782 29 8 3 = false

open OMA.S_oeis_a284024 (cell)

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a284024_R2_H3_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a284024_R2_H3_R1_H1_R1.H1
  let gate (x a b c d : ℕ) : ℕ :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : ℕ) :
      (gate x a b c d).testBit k = (782 : ℕ).testBit
        ((x.testBit k).toNat + 2 * ((a.testBit k).toNat + (b.testBit k).toNat +
          (c.testBit k).toNat + (d.testBit k).toNat)) := by
    simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize x.testBit k = p
    generalize a.testBit k = q
    generalize b.testBit k = r
    generalize c.testBit k = s
    generalize d.testBit k = t
    revert p q r s t
    decide +kernel
  let idx (n : ℕ) (i j : ℤ) := (n + i).toNat + (n + j).toNat * (2 * n + 1)
  let grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2 * n + 1)) (x <<< (2 * n + 1)))
  have gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : ℕ) : grid n (t + 1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2 * n + 1)) (grid n t <<< (2 * n + 1)) := rfl
  have exact_grid (n t : ℕ) (i j : ℤ)
      (hi : -(n : ℤ) + t ≤ i ∧ i + t ≤ n)
      (hj : -(n : ℤ) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n + i).toNat ≤ 2 * n := by omega
      constructor
      · intro e
        have eq : (n + j).toNat = (n + (0 : ℤ)).toNat := by
          rcases lt_trichotomy (n + j).toNat (n + (0 : ℤ)).toNat with l | l | l
          · have := Nat.mul_le_mul_right (2 * n + 1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
          · exact l
          · have := Nat.mul_le_mul_right (2 * n + 1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at e
        omega
      · rintro ⟨rfl, rfl⟩
        rfl
    | succ t ih =>
      have v : (n + j).toNat = (n + (j - 1)).toNat + 1 := by omega
      have w : (n + (j + 1)).toNat = (n + j).toNat + 1 := by omega
      have e : idx n i j = idx n i (j - 1) + (2 * n + 1) := by
        unfold idx
        rw [v, Nat.add_mul, one_mul, add_assoc]
      have f : 2 * n + 1 + idx n i j = idx n i (j + 1) := by
        unfold idx
        rw [w, Nat.add_mul, one_mul]
        omega
      have g : 1 + idx n i j = idx n (i + 1) j := by unfold idx; omega
      have h : idx n i j = idx n (i - 1) j + 1 := by unfold idx; omega
      rw [gs]
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
        decide_eq_true (show idx n i j ≥ 1 by omega),
        decide_eq_true (show idx n i j ≥ 2 * n + 1 by omega),
        show idx n i j - 1 = idx n (i - 1) j by omega,
        show idx n i j - (2 * n + 1) = idx n i (j - 1) by omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i + 1) j (by omega) (by omega), ih (i - 1) j (by omega) (by omega),
        ih i (j + 1) (by omega) (by omega), ih i (j - 1) (by omega) (by omega), cell]
  rw [← exact_grid 37 29 8 3 (by omega) (by omega)]
  decide +kernel
