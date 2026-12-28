import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: OEIS A002450, bounded strict descent step.
-- The smallest listed residue is 6399, above the cutoff 301.
-- We cover all 300 starts in the initial interval and separately all
-- 2432 starts in the block where the residue mask first applies.

open OMA.S_oeis_a002450
namespace A002450Descent

private def test (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | k+1, x => if x < n then true else test n k (collatz x)

private theorem sound (n k x : ℕ) (h : test n k x = true) :
    ∃ t ≤ k, collatz^[t] x < n := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, le_rfl, of_decide_eq_true (show decide (x < n) = true from h)⟩
  | succ k ih =>
    rw [test] at h
    split at h
    · rename_i hx
      exact ⟨0, Nat.zero_le _, hx⟩
    · obtain ⟨t, ht, hx⟩ := ih _ h
      exact ⟨t+1, Nat.succ_le_succ ht, by rw [Function.iterate_succ_apply]; exact hx⟩

def residues : List ℕ :=
  [6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423,
   7647, 7663, 7679, 7919, 7935, 8175, 8191]

private def row (r : ℕ) : Bool :=
  (List.range 128).all fun q =>
    let n := r + 131072 * q
    test n 300 n

set_option maxHeartbeats 6000000 in
private theorem table : residues.all row = true := by decide +kernel

private theorem initial : (List.range' 2 300).all (fun n => test n 300 n) = true := by
  decide +kernel

/-- Uniform descent on the initial interval and a full period of
the residue/quotient test, irrespective of the value of any mask bit. -/
theorem descent (n : ℕ)
    (h : (1 < n ∧ n ≤ 301) ∨ (n < 16777216 ∧ n % 131072 ∈ residues)) :
    ∃ t ≤ 300, collatz^[t] n < n := by
  apply sound
  rcases h with ⟨hl, hu⟩ | ⟨hu, hr⟩
  · exact List.all_eq_true.mp initial n (List.mem_range'_1.mpr ⟨hl, by omega⟩)
  · have hrow := List.all_eq_true.mp table _ hr
    unfold row at hrow
    have hq : n / 131072 ∈ List.range 128 := List.mem_range.mpr (by omega)
    have htest := List.all_eq_true.mp hrow _ hq
    dsimp only at htest
    rw [Nat.mod_add_div] at htest
    exact htest

end A002450Descent

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn hu _ _ _
  obtain ⟨t, _, h⟩ := A002450Descent.descent n (.inl ⟨hn, hu⟩)
  exact ⟨t, h⟩
