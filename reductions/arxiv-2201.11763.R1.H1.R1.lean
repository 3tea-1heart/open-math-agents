import OMAReductions.R_arxiv_2201_11763_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2201_11763_R1_H1_R1

open Finset MvPolynomial OMA.S_arxiv_2201_11763
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    (∀ p : Fin n →₀ ℕ,
      #{c : Fin n → Fin n | (∀ u v, G.Adj u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} =
      #{c : Fin n → Fin n | (∀ u v, H.Adj u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p}) →
    Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    (∀ p : Fin n →₀ ℕ,
      #{c : Fin n → Fin n | (∀ u v, G.Adj u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} =
      #{c : Fin n → Fin n | (∀ u v, H.Adj u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p}) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_arxiv_2201_11763_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2201_11763_R1_H1_R1
