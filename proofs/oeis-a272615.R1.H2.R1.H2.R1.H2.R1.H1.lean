import OMAReductions.R_oeis_a272615_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a272615.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a272615.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156177
open OMA.S_oeis_a272615 (DigitsDescending)

-- Digits are stored least significant first. Look for an adjacent drop.
private def dropFound : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, n =>
    if n < 3 then false
    else if n % 3 > n / 3 % 3 then true
    else dropFound fuel (n / 3)

private theorem ordered (k n : ℕ) (h : (Nat.digits 3 n).Pairwise (· ≤ ·)) :
    dropFound k n = false := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [dropFound]
    split
    · rfl
    · rw [Nat.digits_eq_cons_digits_div (by decide) (by omega), List.pairwise_cons] at h
      have m : n / 3 % 3 ∈ Nat.digits 3 (n / 3) := by
        rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)]
        exact List.mem_cons_self
      rw [if_neg (not_lt_of_ge (h.1 _ m))]
      exact ih _ h.2

-- Avoid sharing a large decision tree across all 67,650 even-row cases.
private def row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b+1 => dropFound 14 (2^a - 2^b) && row a b

private theorem entry (a n b : ℕ) (lt : b < n) (ok : row a n = true) :
    dropFound 14 (2^a - 2^b) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row, Bool.and_eq_true] at ok
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with h | rfl
    · exact ih h ok.2
    · exact ok.1

private def block (j : ℕ) : Prop :=
  ∀ i : Fin 10, row (2 * (151 + j*10 + i.val)) (2 * (151 + j*10 + i.val)) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part0 : block 0 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part1 : block 1 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part2 : block 2 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part3 : block 3 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part4 : block 4 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part5 : block 5 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part6 : block 6 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part7 : block 7 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part8 : block 8 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part9 : block 9 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part10 : block 10 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part11 : block 11 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part12 : block 12 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part13 : block 13 := by
  unfold block
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem part14 : block 14 := by
  unfold block
  decide +kernel

private theorem allBlocks (j : Fin 15) : block j.val := by
  fin_cases j
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14

set_option maxRecDepth 4096 in
private theorem adjacentPowers : ∀ i : Fin 300,
    dropFound 14 (2 ^ (i.val+301) - 2 ^ (i.val+300)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a272615_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b lo hi _ le size cond h
  have lt : b < a := by
    apply lt_of_le_of_ne le
    intro e
    subst b
    simp at size
  unfold DigitsDescending at h
  rw [List.pairwise_reverse] at h
  have test : dropFound 14 (2 ^ a - 2 ^ b) = true := by
    rcases cond with ⟨r, hr⟩ | hb
    · have part := allBlocks ⟨(r-151)/10, by omega⟩ ⟨(r-151)%10, by omega⟩
      dsimp only at part
      rw [show 2 * (151 + (r-151)/10*10 + (r-151)%10) = a by omega] at part
      exact entry a a b lt part
    · have adj := adjacentPowers ⟨a-301, by omega⟩
      dsimp only at adj
      rw [show a-301+301 = a by omega, show a-301+300 = b by omega] at adj
      exact adj
  rw [ordered _ _ h] at test
  contradiction
