import OMAReductions.R_arxiv_2504_16205_R2

/-!
Split H3 at m = 300.
-/

namespace OMA.R_arxiv_2504_16205_R2_H3_R1

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    1 < m → ¬ Nat.Prime m →
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧
      Nonempty (G ≃g OMA.S_arxiv_2504_16205.GP2 m')) →
    (∃ c₁ c₂ : ZMod m, c₁ ≠ c₂ ∧ G.Adj (0, 0) (c₁, 1) ∧ G.Adj (0, 0) (c₂, 1)) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    1 < m → ¬ Nat.Prime m →
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧
      Nonempty (G ≃g OMA.S_arxiv_2504_16205.GP2 m')) →
    (∃ c₁ c₂ : ZMod m, c₁ ≠ c₂ ∧ G.Adj (0, 0) (c₁, 1) ∧ G.Adj (0, 0) (c₂, 1)) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R2.H3 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2504_16205_R2_H3_R1
