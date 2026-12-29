import OMAReductions.R_Erdos873_erdos_873_R1_H2_R1

/-!
Split H2 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_Erdos873_erdos_873_R1_H2_R1_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (d : ℕ), a 1 ≤ 1 → 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, 2*d+2 ≤ k ∧ ∀ᶠ m : ℕ in atTop,
      ((range (2^m)).filter (fun i =>
        (range k).lcm (fun j => a (i+j)) < 2^m ∧
        (¬ ∃ j : Fin (2*d+1), i+1 <
          ((a (i+j.val+1)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2))) ∧
        ∃ j l : Fin (2*d+2), j.val < l.val ∧ i+1 <
          ((a (i+l.val)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2)))).card^(2*d) < 2^m

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (d : ℕ), 1 < a 1 → 0 < a 0 → StrictMono a → 1 ≤ d →
    ∃ k : ℕ, 2*d+2 ≤ k ∧ ∀ᶠ m : ℕ in atTop,
      ((range (2^m)).filter (fun i =>
        (range k).lcm (fun j => a (i+j)) < 2^m ∧
        (¬ ∃ j : Fin (2*d+1), i+1 <
          ((a (i+j.val+1)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2))) ∧
        ∃ j l : Fin (2*d+2), j.val < l.val ∧ i+1 <
          ((a (i+l.val)).gcd (a (i+j.val)))^((2*d+2)*(2*d+2)))).card^(2*d) < 2^m

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R1_H2_R1.H2 := by
  intro h1 h2 a d
  by_cases h : a 1 ≤ 1
  · exact h1 a d h
  · exact h2 a d (Nat.lt_of_not_ge h)

end OMA.R_Erdos873_erdos_873_R1_H2_R1_H2_R1
