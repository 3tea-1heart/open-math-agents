import OMAReductions.R_arxiv_2407_01198_R1

/-!
Split H2 at Fintype.card A = 10.
-/

namespace OMA.R_arxiv_2407_01198_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A), Fintype.card A ≤ 10 → G.Connected →
    3 ≤ Fintype.card A →
    Fintype.card A + 1 ≤ G.minDegree →
    G.minDegree + 2 ≤ 2 * Fintype.card A →
    ∃ (u : Fin n) (c : G.Walk u u),
      c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0

def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A), 10 < Fintype.card A → G.Connected →
    3 ≤ Fintype.card A →
    Fintype.card A + 1 ≤ G.minDegree →
    G.minDegree + 2 ≤ 2 * Fintype.card A →
    ∃ (u : Fin n) (c : G.Walk u u),
      c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0

theorem main : H1 → H2 → OMA.R_arxiv_2407_01198_R1.H2 := by
  intro h1 h2 A _ _ n G _ wv we
  by_cases h : Fintype.card A ≤ 10
  · exact h1 A n G wv we h
  · exact h2 A n G wv we (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2407_01198_R1_H2_R1
