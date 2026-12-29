import OMAReductions.R_oeis_a085495_R3_H1_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a085495_R3_H1_R2_H2_R1

open Matrix

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (n = 8 ∨ n = 10) →
    ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →
    (∀ x : G, GeneralLinearGroup.det x.val = 1) →
    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →
    (∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
    Nat.card G ≤ 28800

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (n = 8 ∨ n = 10) →
    ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →
    (∀ x : G, GeneralLinearGroup.det x.val = 1) →
    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →
    (∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
    Nat.card G ≤ 28800

theorem main : H1 → H2 → OMA.R_oeis_a085495_R3_H1_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a085495_R3_H1_R2_H2_R1
