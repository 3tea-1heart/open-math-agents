import OMAReductions.R_Erdos873_erdos_873_R4_H1_R1

-- Step Erdos873.erdos_873.R4.H1.R1.H1: hypothesis H1 of reduction Erdos873.erdos_873.R4.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (a : ℕ → ℕ) (ε : ℝ), a 1 ≤ 1 → 0 < ε → 0 < a 0 → StrictMono a →     (∀ D : ℕ, ∃ t : ℕ, a t + D < a (t + 1)) →     ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R4_H1_R1.H1 := by
  intro a ε h1 _ h0 hmono _
  have h : a 0 < a 1 := hmono Nat.zero_lt_one
  omega

