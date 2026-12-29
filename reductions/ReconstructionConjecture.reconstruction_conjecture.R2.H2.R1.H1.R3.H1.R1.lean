import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3

/-!
Split H1 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3_H1_R1

open SimpleGraph ReconstructionConjecture
open Classical

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], Fintype.card V ≤ 10 → 3 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2 → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 10 < Fintype.card V → 3 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2 → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3.H1 := by
  intro h1 h2 V W _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1  h
  · exact h2  (Nat.lt_of_not_ge h)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3_H1_R1
