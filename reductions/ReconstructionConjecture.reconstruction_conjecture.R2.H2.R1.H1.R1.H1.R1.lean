import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1

/-!
Split H1 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1_H1_R1

open SimpleGraph ReconstructionConjecture Finset Classical

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], Fintype.card V ≤ 10 → 7 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ),
      2 ≤ d → 2 * d + 2 ≤ Fintype.card V →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, G.degree v = d ∨ G.degree v = d + 1) →
      (∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = d + 1) →
      (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w ∧ G.degree w = d) →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card →
      Even (Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card) →
      (∃ v : V, ¬ (G.induce {v}ᶜ).Connected) →
      Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 10 < Fintype.card V → 7 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ),
      2 ≤ d → 2 * d + 2 ≤ Fintype.card V →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, G.degree v = d ∨ G.degree v = d + 1) →
      (∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = d + 1) →
      (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w ∧ G.degree w = d) →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card →
      Even (Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card) →
      (∃ v : V, ¬ (G.induce {v}ᶜ).Connected) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 V W _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1  h
  · exact h2  (Nat.lt_of_not_ge h)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1_H1_R1
