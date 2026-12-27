import OMAReductions.R_oeis_a161460_R2_H4_R1

-- Credit: @yi908478-oss
-- OEIS A161460, composite-composite branch. The proof uses an explicit
-- witness lookup and checks every required equality in the kernel.
namespace AdjacentWitness
noncomputable section

/-- The default covers the remaining occurrences of (12,4). Values at
inputs that do not satisfy the premises are immaterial. -/
private def partner : ℕ → ℕ
  | 84 => 90
  | 95 => 125
  | 111 => 161
  | 119 => 209
  | 125 | 155 | 159 | 203 | 219 | 259 => 95
  | 161 => 111
  | 175 => 207
  | 176 => 208
  | 207 => 175
  | 208 => 176
  | 209 | 215 => 119
  | 216 => 264
  | 252 => 300
  | 260 => 315
  | 264 => 216
  | 272 => 405
  | 275 => 363
  | 279 => 639
  | 287 => 299
  | 299 => 287
  | 300 => 252
  | _ => 84

private def count (n : ℕ) := (Nat.divisors n).card

private def suitable (k : ℕ) : Bool :=
  decide (count k % 2 = 0) && decide (count (k + 1) % 2 = 0) &&
  decide (4 ≤ count k) && decide (4 ≤ count (k + 1)) &&
  decide (8 < max (count k) (count (k + 1)))

private def pass (k : ℕ) : Bool :=
  if suitable k then
    decide (0 < partner k) && decide (partner k ≠ k) &&
    decide (count (partner k) = count k) &&
    decide (count (partner k + 1) = count (k + 1))
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem checked : ∀ i : Fin 301, pass i.val = true := by decide +kernel

private theorem parity {n : ℕ} (h : 0 < n) (hs : ¬ IsSquare n) :
    count n % 2 = 0 := by
  have ho : ¬ Odd (Nat.divisors n).card :=
    fun he => hs ((OMA.R_oeis_a161460_R2.odd_card_divisors_iff_isSquare h.ne').mp he)
  exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)

theorem repeated (k : ℕ) (hk : 0 < k) (hu : k ≤ 300)
    (h : ¬ IsSquare k) (h' : ¬ IsSquare (k + 1))
    (hl : 4 ≤ count k) (hl' : 4 ≤ count (k + 1))
    (hb : 8 < max (count k) (count (k + 1))) :
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ count m = count k ∧ count (m + 1) = count (k + 1) := by
  have hq : suitable k = true := by
    simp only [suitable, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨parity hk h, parity (by omega) h'⟩, hl⟩, hl'⟩, hb⟩
  have he : pass k = true := checked ⟨k, by omega⟩
  rw [pass, if_pos hq] at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨partner k, he.1.1.1, he.1.1.2, he.1.2, he.2⟩

end
end AdjacentWitness

theorem OMA.solution : OMA.R_oeis_a161460_R2_H4_R1.H1 := by
  intro k hk hu h h' hl hl' hb
  exact AdjacentWitness.repeated k hk hu h h' hl hl' hb
