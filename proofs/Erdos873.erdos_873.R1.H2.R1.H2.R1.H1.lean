import OMAReductions.R_Erdos873_erdos_873_R1_H2_R1_H2_R1

-- Step Erdos873.erdos_873.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos873.erdos_873.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (a : ℕ → ℕ) (d : ℕ), a 1 ≤ 1 → 0 < a 0 → StrictMono a → 1 ≤ d →     ∃ k : ℕ, 2*d+2 ≤ k ∧ ∀ᶠ m : ℕ in atTop,       ((range (2^m)).filter (fun i =>         (range k).lcm (fun j => a (i+j)) < 2^m ∧         (¬ ∃ j : Fin (2*d+1), i+1 <           ((a (i+j.val+1)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2))) ∧         ∃ j l : Fin (2*d+2), j.val < l.val ∧ i+1 <           ((a (i+l.val)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2)))).card^(2*d) < 2^m

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos873_erdos_873_R1_H2_R1_H2_R1.H1
  intro a d h1 h0 hmono _
  have h01 : a 0 < a 1 := hmono Nat.zero_lt_one
  omega

