import OMAReductions.R_positional_nash_reachability_games_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_positional_nash_reachability_games_R2_H1_R1
open OMA.S_positional_nash_reachability_games

def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (U : Set (Fin m)),
    G.start ∈ U →
    (∀ v ∈ U, ∀ w, G.E v w → w ∈ U) →
    (∀ S : Set _, G.start ∈ S → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) → U ⊆ S) →
    (∀ S : Set _, S ⊆ U → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) →
      ∀ h ∈ S, ∃ A : Set _, A ⊆ S ∧ A.Nonempty ∧ h ∉ A ∧
        ∀ v ∈ A, ∃ w ∈ A, G.E v w) →
    ¬ (∃ A B : Set _, A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, G.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, G.E v w)) →
    ∃ (n : ℕ) (B : Game n k) (V : Set (Fin n)),
      B.start ∈ V ∧ (∀ v ∈ V, ∀ w, B.E v w → w ∈ V) ∧
      (∀ S : Set _, B.start ∈ S → (∀ v ∈ S, ∀ w, B.E v w → w ∈ S) → V ⊆ S) ∧
      (∀ S : Set _, S ⊆ V → (∀ v ∈ S, ∀ w, B.E v w → w ∈ S) →
        ∀ h ∈ S, ∃ A : Set _, A ⊆ S ∧ A.Nonempty ∧ h ∉ A ∧
          ∀ v ∈ A, ∃ w ∈ A, B.E v w) ∧
      (¬ ∃ A D : Set _, A ⊆ V ∧ D ⊆ V ∧ A.Nonempty ∧ D.Nonempty ∧ Disjoint A D ∧
        (∀ v ∈ A, ∃ w ∈ A, B.E v w) ∧ (∀ v ∈ D, ∃ w ∈ D, B.E v w)) ∧
      (∀ v, ∃ a b, ∀ w, B.E v w → w = a ∨ w = b) ∧
      ((∃ σ, (∀ v, B.E v (σ v)) ∧ ∀ i, Wins B i (play B σ) ∨
        ∃ C : Set _, B.start ∈ C ∧ ∀ v ∈ C, v ∉ B.target i ∧
          σ v ∈ C ∧ (B.owner v = i → ∀ w, B.E v w → w ∈ C)) →
        ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
          ∃ C : Set _, G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
            σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C))

-- Each state has at most one alternative to its chosen move.
-- For each owned state in a deviation certificate,
-- only one alternative successor needs a separate closure check.
def H2 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (U : Set (Fin m)),
    G.start ∈ U →
    (∀ v ∈ U, ∀ w, G.E v w → w ∈ U) →
    (∀ S : Set _, G.start ∈ S → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) → U ⊆ S) →
    (∀ S : Set _, S ⊆ U → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) →
      ∀ h ∈ S, ∃ A : Set _, A ⊆ S ∧ A.Nonempty ∧ h ∉ A ∧
        ∀ v ∈ A, ∃ w ∈ A, G.E v w) →
    ¬ (∃ A B : Set _, A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, G.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, G.E v w)) →
    (∀ v, ∃ a b, ∀ w, G.E v w → w = a ∨ w = b) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set _, G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
        σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)

theorem main : H1 → H2 → OMA.R_positional_nash_reachability_games_R2.H1 := by
  intro h₁ h₂ m k G U hs hc hm hh hd
  obtain ⟨n, B, V, bs, bc, bm, bh, bd, hb, pull⟩ := h₁ m k G U hs hc hm hh hd
  exact pull (h₂ n k B V bs bc bm bh bd hb)

end OMA.R_positional_nash_reachability_games_R2_H1_R1
