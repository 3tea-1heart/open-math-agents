import OMAReductions.R_arxiv_2611_17855_R1_H2_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_arxiv_2611_17855_R1_H2_R2_H3_R1

open OMA.S_arxiv_2611_17855
open Finset

def H1 : Prop :=
  ∀ (n k : ℕ), n ≤ 300 → 3 ≤ n → n-1 = 3*k → ∀ (A : Finset (Equiv.Perm (Fin n))),
    IsIndexOneArray A → (∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) → 4*A.card ≤ n^2+8

variable {n : ℕ}

def H2 : Prop :=
  ∀ (n k : ℕ), 300 < n → 3 ≤ n → n-1 = 3*k → ∀ (A : Finset (Equiv.Perm (Fin n))),
    IsIndexOneArray A → (∀ i j : Fin n, (A.filter fun τ => τ i = j).card ≠ 0 → (A.filter fun τ => τ i = j).card = k) → 4*A.card ≤ n^2+8

variable {n : ℕ}

theorem main : H1 → H2 → OMA.R_arxiv_2611_17855_R1_H2_R2.H3 := by
  intro h1 h2 n k
  by_cases h : n ≤ 300
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2611_17855_R1_H2_R2_H3_R1
