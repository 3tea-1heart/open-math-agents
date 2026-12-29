import OMAReductions.R_mo_203962_R1_H1_R1

/-!
Split H2 by D.card ≤ 20 vs 20 < D.card.
-/

namespace OMA.R_mo_203962_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (D : YoungDiagram), D.card ≤ 20 → 3 ≤ D.colLen 0 → 2 ≤ D.rowLen 0 →
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i

def H2 : Prop :=
  ∀ (D : YoungDiagram), 20 < D.card → 3 ≤ D.colLen 0 → 2 ≤ D.rowLen 0 →
    ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
      0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
      (∃ w : D.cells → Fin N → ℕ,
          (∀ a, ∑ i, w a i = d) ∧
          (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
          (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
          (∀ i, ∑ a, w a i = d * profile i.val)) ∧
      ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
        ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
          ∑ i ∈ Finset.range k, profile i

theorem main : H1 → H2 → OMA.R_mo_203962_R1_H1_R1.H2 := by
  intro h1 h2 D
  by_cases h : D.card ≤ 20
  · exact h1 D h
  · exact h2 D (Nat.lt_of_not_ge h)

end OMA.R_mo_203962_R1_H1_R1_H2_R1
