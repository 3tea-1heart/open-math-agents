import OMAReductions.R_oeis_a297475_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a297475_R1_H2_R1_H1_R1

open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → InSeq k → 3*k < 2*sInf (S k) → 4∣k →
    (3∣k ∨ 5∣k) → 5∣sInf (S k) → (S k).ncard≠2 → (S k).ncard%4=1

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → InSeq k → 3*k < 2*sInf (S k) → 4∣k →
    (3∣k ∨ 5∣k) → 5∣sInf (S k) → (S k).ncard≠2 → (S k).ncard%4=1

theorem main : H1 → H2 → OMA.R_oeis_a297475_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a297475_R1_H2_R1_H1_R1
