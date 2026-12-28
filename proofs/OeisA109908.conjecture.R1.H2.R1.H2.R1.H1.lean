import OMAReductions.R_OeisA109908_conjecture_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A109908
-- Credit: @PythonProgrammer77

private def checkOffsets (m : ℕ) : List ℕ → Bool
  | [] => true
  | s :: ss =>
    let p := (2*m+1)^2 - ((2*s+1)^2+1)
    decide (s < m ∧ 2*m+1 < p ∧ p.minFac = p) && checkOffsets (m+1) ss

private lemma offsets_sound {m : ℕ} {ss : List ℕ} (hc : checkOffsets m ss = true)
    (n : ℕ) (lo : m ≤ n) (hi : n < m + ss.length) :
    ∃ s < n, ∀ q : ℕ, q.Prime → q < 2*n+1 →
      ((2*s+1)^2+1) % q ≠ (2*n+1)^2 % q := by
  induction ss generalizing m with
  | nil => simp at hi; omega
  | cons s ss ih =>
    simp only [checkOffsets, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hs, hl, hp⟩, tail⟩ := hc
    rcases lo.eq_or_lt with he | hlt
    · subst n
      refine ⟨s, hs, ?_⟩
      intro q hq hqm heq
      have hd := (Nat.modEq_iff_dvd' (show (2*s+1)^2+1 ≤ (2*m+1)^2 by omega)).mp heq
      have hprime := Nat.prime_def_minFac.mpr ⟨by omega, hp⟩
      exact (ne_of_lt (hqm.trans hl)) ((Nat.dvd_prime_two_le hprime hq.two_le).mp hd)
    · simp only [List.length_cons] at hi
      exact ih tail (by omega) (by omega)

-- Entry i supplies the offset 2s+1 for m = 64+i.
private def offsets : List ℕ :=
  [1, 0, 6, 0, 2, 0, 5, 3, 0, 1, 5, 3, 1, 0, 2, 6, 0, 6, 4, 5,
   0, 1, 0, 15, 0, 3, 15, 0, 9, 3, 3, 0, 2, 7, 2, 3, 3, 2, 0, 1,
   8, 0, 2, 2, 0, 1, 9, 0, 2, 2, 3, 0, 0, 5, 0, 0, 3, 2, 2, 0,
   1, 9, 0, 9, 0, 0, 1, 2, 0, 0, 9, 9, 0, 5, 3, 0, 5, 3, 0, 9,
   3, 3, 0, 12, 10, 0, 0, 0, 12, 6, 0, 3, 0, 0, 15, 9, 6, 0, 5, 2,
   3, 6, 1, 0, 0, 5, 0, 11, 5, 2, 6, 1, 9, 0, 0, 0, 5, 1, 5, 3,
   3, 0, 3, 9, 5, 5, 10, 3, 2, 0, 9, 0, 1, 9, 3, 0, 3, 3, 0, 5,
   5, 8, 5, 0, 3, 6, 0, 2, 0, 3, 0, 3, 2, 0, 9, 8, 0, 0, 15, 0,
   0, 3, 7, 12, 3, 1, 15, 9, 5, 0, 0, 1, 3, 5, 1, 11, 0, 1, 2, 2,
   0, 0, 3, 0, 0, 5, 3, 2, 0, 4, 5, 3, 0, 12, 5, 1, 9, 0, 0, 2,
   8, 0, 8, 2, 1, 3, 0, 3, 0, 5, 4, 3, 2, 5, 2, 6, 0, 3, 0, 5,
   0, 8, 0, 0, 2, 13, 3, 0, 4, 0, 6, 4, 3, 0, 1, 15, 56]

set_option maxHeartbeats 3000000 in
private theorem offsets_checked : checkOffsets 64 offsets = true := by decide +kernel

private theorem interval_result (m : ℕ) (hi : m ≤ 300) (lo : 128 < 2*m+1) :
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m+1 →
      ((2*s+1)^2+1) % q ≠ (2*m+1)^2 % q := by
  have len : offsets.length = 237 := by decide +kernel
  exact offsets_sound offsets_checked m (by omega) (by rw [len]; omega)

theorem OMA.solution : OMA.R_OeisA109908_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro m hi lo _ _
  exact interval_result m hi lo
