import OMAReductions.R_arxiv_1911_00168_R1

/-!
Split H3 by f.natDegree ≤ 3 vs 3 < f.natDegree.
-/

namespace OMA.R_arxiv_1911_00168_R1_H3_R1

open Polynomial Filter Finset Asymptotics
open scoped Classical
open OMA.S_arxiv_1911_00168 (lcmValues rad)

def H1 : Prop :=
  ∀ (f : ℤ[X]), f.natDegree ≤ 3 → 3 ≤ f.natDegree → f.natDegree ≤ 4 →
    Irreducible (f.map (Int.castRingHom ℚ)) → ∃ C : ℕ, 0 < C ∧
      (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
        p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =o[atTop]
        (fun N ↦ (N : ℝ))

def H2 : Prop :=
  ∀ (f : ℤ[X]), 3 < f.natDegree → 3 ≤ f.natDegree → f.natDegree ≤ 4 →
    Irreducible (f.map (Int.castRingHom ℚ)) → ∃ C : ℕ, 0 < C ∧
      (fun N : ℕ ↦ (((Icc 1 N).filter fun n : ℕ ↦ ∃ p : ℕ,
        p.Prime ∧ C * N < p ∧ p ^ 2 ∣ (f.eval (n : ℤ)).natAbs).card : ℝ)) =o[atTop]
        (fun N ↦ (N : ℝ))

theorem main : H1 → H2 → OMA.R_arxiv_1911_00168_R1.H3 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 3
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1911_00168_R1_H3_R1
