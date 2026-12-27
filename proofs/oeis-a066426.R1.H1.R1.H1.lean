import OMAReductions.R_oeis_a066426_R1_H1_R1

-- Step oeis-a066426.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a066426.R1.H1.R1
-- Credit: @J3FaRR
-- H1 := ∀ k p a : ℕ, k ≤ 300 → 3 ≤ k → p.Prime → p % 4 = 3 →     (k = p ^ a ∨ k = 2 * p ^ a ∨ 3 + k = p ^ a ∨ 3 + k = 2 * p ^ a) →       Nat.totient (3 + k) ≠ Nat.totient 3 + Nat.totient k

-- Every k with 3 ≤ k ≤ 300 already satisfies the inequality; checked by evaluation.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma totient_ne_upto :
    ∀ k : ℕ, k < 301 → 3 ≤ k → Nat.totient (3 + k) ≠ Nat.totient 3 + Nat.totient k := by
  decide

theorem OMA.solution : OMA.R_oeis_a066426_R1_H1_R1.H1 := by
  intro k p a hk h3 _ _ _
  exact totient_ne_upto k (by omega) h3
