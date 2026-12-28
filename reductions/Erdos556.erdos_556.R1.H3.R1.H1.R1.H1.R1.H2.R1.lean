import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1

/-!
Split H2 at m = 305.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 305 → ∀ G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin (2 * m) ⊕ Fin (2 * m), (G.induce {w | w ≠ v}).Connected) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * m ^ 2 - 1

def H2 : Prop :=
  ∀ m : ℕ, 305 < m → ∀ G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin (2 * m) ⊕ Fin (2 * m), (G.induce {w | w ≠ v}).Connected) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * m ^ 2 - 1

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 305
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1_H2_R1
