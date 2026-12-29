import OMAReductions.R_arxiv_2504_16205_R1_H2_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (S : Finset (ZMod (n+1))),
    0 ∈ S → S.card = 3 → AddSubgroup.closure (S : Set (ZMod (n+1))) = ⊤ →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → a - b = c - e → a = c) →
    ∀ d : ZMod (n+1), ∃ L : Fin (n+1) ≃ ZMod (n+1),
      L 0 = 0 ∧ d - L (Fin.last n) ∈ S ∧
      ∀ z, z ≠ d → ∃ i : Fin n, z - L i.castSucc ∈ S ∧ z - L i.succ ∈ S

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (S : Finset (ZMod (n+1))),
    0 ∈ S → S.card = 3 → AddSubgroup.closure (S : Set (ZMod (n+1))) = ⊤ →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → a - b = c - e → a = c) →
    ∀ d : ZMod (n+1), ∃ L : Fin (n+1) ≃ ZMod (n+1),
      L 0 = 0 ∧ d - L (Fin.last n) ∈ S ∧
      ∀ z, z ≠ d → ∃ i : Fin n, z - L i.castSucc ∈ S ∧ z - L i.succ ∈ S

theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R1_H1_R1
