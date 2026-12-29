import OMAReductions.R_arxiv_2509_13432_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2509_13432_R3_H2_R1

open OMA.S_arxiv_2509_13432

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (_ : 0 < n) (F : Fin 2 → Equiv.Perm (Fin n)),
    (∀ v, F 0 v ≠ F 1 v) →
      (∀ (i : Fin 2) (v : Fin n), F i v ≠ v) →
        (∀ v u : Fin n, ∃ p ∈ Subgroup.closure (Set.range F), p v = u) →
          (∃ p ∈ Subgroup.closure (Set.range F), p ≠ 1 ∧ ∃ v, p v = v) →
            ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
              ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (_ : 0 < n) (F : Fin 2 → Equiv.Perm (Fin n)),
    (∀ v, F 0 v ≠ F 1 v) →
      (∀ (i : Fin 2) (v : Fin n), F i v ≠ v) →
        (∀ v u : Fin n, ∃ p ∈ Subgroup.closure (Set.range F), p v = u) →
          (∃ p ∈ Subgroup.closure (Set.range F), p ≠ 1 ∧ ∃ v, p v = v) →
            ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
              ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R3.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2509_13432_R3_H2_R1
