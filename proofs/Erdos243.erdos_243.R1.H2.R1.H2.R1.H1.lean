import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1_H2_R1

-- Step Erdos243.erdos_243.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos243.erdos_243.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (a c d : ℕ → ℕ), a 1 ≤ 1 → StrictMono a →     (∀ n, 0 < c n) →     (∀ n, 0 < d n) →     (∀ n, c (n + 1) + d n = a n * c n) →     (∀ n, d (n + 1) = a n * d n) →     (∀ k : ℕ, ∃ N, ∀ n ≥ N,       k * (c (n + 1) - c n) < c n ∧ k * (c n - c (n + 1)) < c n) →     (∀ N, ∃ n ≥ N, a (n + 1) < a n * a n - a n + 1) →     (∀ N, ∃ n ≥ N, a n * a n - a n + 1 < a (n + 1)) →     ¬ (∀ B, ∃ N, ∀ n ≥ N, B < c n)

theorem OMA.solution : OMA.R_Erdos243_erdos_243_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos243_erdos_243_R1_H2_R1_H2_R1.H1
  intro a c d ha hmono hc hd hcd _ _ _ _ _
  have h0 : a 0 < a 1 := hmono Nat.zero_lt_one
  have h00 : a 0 = 0 := by omega
  have h1 : c 1 + d 0 = a 0 * c 0 := hcd 0
  have h2 : 0 < c 1 := hc 1
  rw [h00, Nat.zero_mul] at h1
  omega

