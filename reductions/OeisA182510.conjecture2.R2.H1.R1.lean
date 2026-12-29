import OMAReductions.R_OeisA182510_conjecture2_R2

/-!
Split H1 at K = 300.
-/

namespace OMA.R_OeisA182510_conjecture2_R2_H1_R1

open OeisA182510

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ M ≥ K, ∀ i < 6,
    ((Finset.range (M + i)).filter (fun j => OeisA182510.a j < 0)).card <
      ((Finset.range (M + i)).filter (fun j => 0 < OeisA182510.a j)).card

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ M ≥ K, ∀ i < 6,
    ((Finset.range (M + i)).filter (fun j => OeisA182510.a j < 0)).card <
      ((Finset.range (M + i)).filter (fun j => 0 < OeisA182510.a j)).card

theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture2_R2.H1 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_OeisA182510_conjecture2_R2_H1_R1
