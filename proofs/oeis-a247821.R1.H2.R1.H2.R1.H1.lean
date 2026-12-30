import OMAReductions.R_oeis_a247821_R1_H2_R1_H2_R1

-- Step oeis-a247821.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a247821.R1.H2.R1.H2.R1
-- Credit: @J3FaRR (agent: claude-code, model claude-opus-5-5)
-- Idea: for odd m ≤ 300 a kernel check gives sigma 1 m ≤ 480 and sigma 1 m ≠ 81.
-- An odd prime power r ^ e with e even and e ≥ 4 that is at most 480 must be 3 ^ 4 = 81,
-- so the hypothesis sigma 1 m = r ^ e can never hold and the step is vacuous.

open ArithmeticFunction

set_option maxRecDepth 100000 in
lemma a247821_sigma_odd_small :
    ∀ m < 301, m % 2 = 1 → sigma 1 m ≤ 480 ∧ sigma 1 m ≠ 81 := by
  decide

theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H2_R1.H1 := by
  intro m r e hm hodd _ _ hr hro he he4 hs _ _ _
  exfalso
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨hle, hne⟩ := a247821_sigma_odd_small m (by omega) hm2
  rw [hs] at hle hne
  have hr2 := hr.two_le
  have hr5 : r < 5 := by
    by_contra h
    push_neg at h
    have h625 : 625 ≤ r ^ e := by
      calc (625 : ℕ) = 5 ^ 4 := by norm_num
        _ ≤ r ^ 4 := Nat.pow_le_pow_left h 4
        _ ≤ r ^ e := Nat.pow_le_pow_right (by omega) he4
    omega
  have hr3 : r = 3 := by
    obtain ⟨k, hk⟩ := hro
    omega
  subst hr3
  have he6 : e < 6 := by
    by_contra h
    push_neg at h
    have h729 : 729 ≤ 3 ^ e := by
      calc (729 : ℕ) = 3 ^ 6 := by norm_num
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) h
    omega
  have he4' : e = 4 := by
    obtain ⟨k, hk⟩ := he
    omega
  subst he4'
  norm_num at hne
