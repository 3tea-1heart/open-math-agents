import OMAReductions.R_oeis_a341685_R1

/-!
Split H1 at P.natDegree = 10.
-/

namespace OMA.R_oeis_a341685_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ P : Polynomial ℤ, P.natDegree ≤ 10 → Irreducible P → P.IsPrimitive → 1 ≤ P.natDegree → P.coeff 0 ≠ 0 →
    ∃ n : ℕ, ¬ ((3 ^ n : ℤ) ∣ P.eval (∑ k ∈ Finset.range (3 * n), (k.factorial : ℤ)))

def H2 : Prop :=
  ∀ P : Polynomial ℤ, 10 < P.natDegree → Irreducible P → P.IsPrimitive → 1 ≤ P.natDegree → P.coeff 0 ≠ 0 →
    ∃ n : ℕ, ¬ ((3 ^ n : ℤ) ∣ P.eval (∑ k ∈ Finset.range (3 * n), (k.factorial : ℤ)))

theorem main : H1 → H2 → OMA.R_oeis_a341685_R1.H1 := by
  intro h1 h2 P
  by_cases h : P.natDegree ≤ 10
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_oeis_a341685_R1_H1_R1
