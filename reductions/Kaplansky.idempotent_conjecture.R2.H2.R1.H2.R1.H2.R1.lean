import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ (k : Type) [Field k] [Finite k] [CharP k p] (G : Type) [Group G] [Group.FG G],
    p.Prime → Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra k G, IsIdempotentElem b →
      (b.coeff 1) ^ p = b.coeff 1 → b.coeff 1 ≠ 0 → b.coeff 1 = 1

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ (k : Type) [Field k] [Finite k] [CharP k p] (G : Type) [Group G] [Group.FG G],
    p.Prime → Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra k G, IsIdempotentElem b →
      (b.coeff 1) ^ p = b.coeff 1 → b.coeff 1 ≠ 0 → b.coeff 1 = 1

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1_H2_R1
