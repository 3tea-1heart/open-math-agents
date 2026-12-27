import OMAReductions.R_mo_121104_R1

/-!
Split H2 at f.natDegree = 10.
-/

namespace OMA.R_mo_121104_R1_H2_R1

open Filter Topology
open scoped Classical
open OMA.S_mo_121104 (solubleTwists)

def H1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree ≤ 10 → Irreducible f → 4 < f.natDegree →
    Tendsto (fun h : ℕ =>
        (((Finset.Icc 1 h).filter
          (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ))
      atTop (𝓝 0)

def H2 : Prop :=
  ∀ f : Polynomial ℤ, 10 < f.natDegree → Irreducible f → 4 < f.natDegree →
    Tendsto (fun h : ℕ =>
        (((Finset.Icc 1 h).filter
          (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ))
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_121104_R1.H2 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 10
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_mo_121104_R1_H2_R1
