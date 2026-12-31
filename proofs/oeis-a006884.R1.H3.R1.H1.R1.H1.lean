import OMAReductions.R_oeis_a006884_R1_H3_R1_H1_R1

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

-- Hitting times for the progression starting at 262159.
private def aligned : List ℕ :=
  [101, 101, 176, 300, 225, 132, 300, 101, 269, 300, 132, 101, 101, 150, 150,
   101, 57, 225, 238, 225, 194, 238, 124, 57, 88, 238, 101, 269, 70, 70,
   150, 70, 88, 101, 150, 101, 88, 101, 124, 225, 150, 238, 163, 150, 101,
   238, 238, 101, 101, 132, 163, 163, 163, 163, 163, 194, 163, 124, 194, 406,
   150, 194]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem aligned_checked : checkTimes 262159 aligned = true := by decide +kernel

private theorem windows (n : ℕ)
    (hrange : (65536 ≤ n ∧ n ≤ 66536) ∨ (262144 ≤ n ∧ n ≤ 263144))
    (hr : n % 16 = 15) : ∃ k : ℕ, collatz^[k] n = 1 := by
  rcases hrange with h | h
  · have cert := times_sound initial_checked (i := (n-65551)/16)
      (by rw [show initial.length = 62 by decide]; omega)
    rwa [show 65551+16*((n-65551)/16) = n by omega] at cert
  · have cert := times_sound aligned_checked (i := (n-262159)/16)
      (by rw [show aligned.length = 62 by decide]; omega)
    rwa [show 262159+16*((n-262159)/16) = n by omega] at cert

theorem OMA.solution : OMA.R_oeis_a006884_R1_H3_R1_H1_R1.H1 := by
  intro n lo hi hr _ _
  exact windows n (.inl ⟨lo,hi⟩) hr
