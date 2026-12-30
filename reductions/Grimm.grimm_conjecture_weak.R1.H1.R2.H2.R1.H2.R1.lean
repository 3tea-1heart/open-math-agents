import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → 8 ≤ k → Nat.log 2 n < k → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
    114 ≤ n → k < n → 4 ≤ Nat.primeCounting k →
    n ≤ (Finset.Ico 1 k).lcm id →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    (∀ i : Fin k, (n + i).Composite) →
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤
      Nat.primeCounting k

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → 8 ≤ k → Nat.log 2 n < k → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
    114 ≤ n → k < n → 4 ≤ Nat.primeCounting k →
    n ≤ (Finset.Ico 1 k).lcm id →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    (∀ i : Fin k, (n + i).Composite) →
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤
      Nat.primeCounting k

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H2_R1_H2_R1
