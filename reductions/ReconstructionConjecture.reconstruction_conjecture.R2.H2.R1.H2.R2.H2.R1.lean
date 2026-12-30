import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R2

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R2_H2_R1

open SimpleGraph ReconstructionConjecture
open Classical

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], Fintype.card V ≤ 10 → 12 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      3 ≤ (Finset.univ.image (fun v : V => G.degree v)).card → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 10 < Fintype.card V → 12 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      3 ≤ (Finset.univ.image (fun v : V => G.degree v)).card → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 V W _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1  h
  · exact h2  (Nat.lt_of_not_ge h)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R2_H2_R1
