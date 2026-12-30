import OMAReductions.R_mo_480370_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_480370_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : Finset (Finset (Fin n))), 1 < G.card → ∅ ∈ G →
    (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
    (∀ i : Fin n, ∃ U ∈ G, ∃ V ∈ G, U \ V = {i}) →
    ∃ i : Fin n, G.card ≤ 2 * (G.filter (fun U => i ∈ U)).card

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : Finset (Finset (Fin n))), 1 < G.card → ∅ ∈ G →
    (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
    (∀ i : Fin n, ∃ U ∈ G, ∃ V ∈ G, U \ V = {i}) →
    ∃ i : Fin n, G.card ≤ 2 * (G.filter (fun U => i ∈ U)).card

theorem main : H1 → H2 → OMA.R_mo_480370_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_480370_R1_H2_R1
