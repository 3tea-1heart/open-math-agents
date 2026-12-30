import OMAReductions.R_opg_olsons_conjecture_R1_H2_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_opg_olsons_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), Fintype.card G ≤ 10 → Fintype.card G = m →
    6 ≤ m → ¬ m.Prime → (¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2) →
    (¬ ∀ x y : G, x * y = y * x) → ¬ Group.IsSolvable G →
    ∀ a : Fin (2 * m - 1) → G,
      (∀ x : G, ∀ [DecidableEq G], (Finset.univ.filter fun i => a i = x).card < m) →
      ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ), 10 < Fintype.card G → Fintype.card G = m →
    6 ≤ m → ¬ m.Prime → (¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2) →
    (¬ ∀ x y : G, x * y = y * x) → ¬ Group.IsSolvable G →
    ∀ a : Fin (2 * m - 1) → G,
      (∀ x : G, ∀ [DecidableEq G], (Finset.univ.filter fun i => a i = x).card < m) →
      ∃ j : Fin m → Fin (2 * m - 1), StrictMono j ∧ (List.ofFn fun i => a (j i)).prod = 1

theorem main : H1 → H2 → OMA.R_opg_olsons_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ m
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G m h
  · exact h2 G m (Nat.lt_of_not_ge h)

end OMA.R_opg_olsons_conjecture_R1_H2_R1_H2_R1
