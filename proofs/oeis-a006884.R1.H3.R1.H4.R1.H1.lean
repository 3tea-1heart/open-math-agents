import OMAReductions.R_oeis_a006884_R1_H3_R1_H4_R1

-- Source: https://oeis.org/A006884
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a006884

private def checkTimes (n : ℕ) : List ℕ → Bool
  | [] => true
  | t :: ts => decide (collatz^[t] n = 1) && checkTimes (n+16) ts

private lemma times_sound {n : ℕ} {ts : List ℕ} (h : checkTimes n ts = true)
    {i : ℕ} (hi : i < ts.length) : ∃ t : ℕ, collatz^[t] (n+16*i) = 1 := by
  induction ts generalizing n i with
  | nil => simp at hi
  | cons t ts ih =>
    simp only [checkTimes, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons] at hi
    cases i with
    | zero => exact ⟨t, by simpa using h.1⟩
    | succ i =>
      rw [show n+16*(i+1) = n+16+16*i by omega]
      exact ih h.2 (by omega)

-- Hitting times for the progression starting at 65551.
private def initial : List ℕ :=
  [55, 130, 99, 99, 236, 148, 86, 86, 86, 236, 99, 223, 122, 192, 122,
   161, 161, 161, 267, 99, 161, 148, 55, 122, 99, 161, 161, 148, 117, 73,
   73, 99, 161, 161, 99, 161, 143, 192, 143, 148, 192, 161, 117, 99, 99,
   99, 99, 99, 117, 143, 130, 130, 117, 42, 192, 130, 99, 99, 68, 267,
   192, 91]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem initial_checked : checkTimes 65551 initial = true := by decide +kernel

-- Hitting times for the progression starting at 196623.
private def aligned : List ℕ :=
  [98, 160, 297, 98, 72, 129, 129, 191, 98, 147, 98, 98, 147, 147, 222,
   222, 121, 54, 85, 160, 85, 85, 98, 85, 160, 85, 98, 121, 121, 235,
   98, 121, 98, 98, 98, 222, 222, 160, 160, 121, 191, 191, 160, 121, 121,
   160, 147, 121, 98, 191, 160, 191, 147, 160, 160, 121, 266, 266, 54, 129,
   98, 121]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem aligned_checked : checkTimes 196623 aligned = true := by decide +kernel

private theorem windows (n : ℕ)
    (hrange : (65536 ≤ n ∧ n ≤ 66536) ∨ (196608 ≤ n ∧ n ≤ 197608))
    (hr : n % 16 = 15) : ∃ k : ℕ, collatz^[k] n = 1 := by
  rcases hrange with h | h
  · have cert := times_sound initial_checked (i := (n-65551)/16)
      (by rw [show initial.length = 62 by decide]; omega)
    rwa [show 65551+16*((n-65551)/16) = n by omega] at cert
  · have cert := times_sound aligned_checked (i := (n-196623)/16)
      (by rw [show aligned.length = 62 by decide]; omega)
    rwa [show 196623+16*((n-196623)/16) = n by omega] at cert

theorem OMA.solution : OMA.R_oeis_a006884_R1_H3_R1_H4_R1.H1 := by
  intro n lo hi hr _ _
  exact windows n (.inl ⟨lo,hi⟩) hr
