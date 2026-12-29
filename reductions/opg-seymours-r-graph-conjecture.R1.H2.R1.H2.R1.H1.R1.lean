import OMAReductions.R_opg_seymours_r_graph_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V), Fintype.card V ≤ 10 → (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 5 ≤ k →
      4 ≤ Fintype.card V → Fintype.card V % 2 = 0 → k + 1 ≤ Fintype.card E →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      (∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e => u ∈ ends e).card +
          (Finset.univ.filter fun e => w ∈ ends e).card) →
      (∃ e f : E, e ≠ f ∧ ends e = ends f) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V), 10 < Fintype.card V → (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 5 ≤ k →
      4 ≤ Fintype.card V → Fintype.card V % 2 = 0 → k + 1 ≤ Fintype.card E →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      (∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e => u ∈ ends e).card +
          (Finset.univ.filter fun e => w ∈ ends e).card) →
      (∃ e f : E, e ≠ f ∧ ends e = ends f) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

theorem main : H1 → H2 → OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 V E _ _ _ ends
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E ends h
  · exact h2 V E ends (Nat.lt_of_not_ge h)

end OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1_H2_R1_H1_R1
