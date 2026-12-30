import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → 8 ≤ n → 4*n ≤ k^2 →
    (∀ i : Fin k, (n + i.val).Composite) →
    ∀ T : Finset (Fin k), T.card = 3 →
      (T.biUnion (fun i => (n + i.val).primeFactors)).card ≠ 2

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → 8 ≤ n → 4*n ≤ k^2 →
    (∀ i : Fin k, (n + i.val).Composite) →
    ∀ T : Finset (Fin k), T.card = 3 →
      (T.biUnion (fun i => (n + i.val).primeFactors)).card ≠ 2

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1
