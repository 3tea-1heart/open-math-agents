import OMAReductions.R_arxiv_1911_00168_R1

/-!
Split H2 by f.natDegree ≤ 3 vs 3 < f.natDegree.
-/

namespace OMA.R_arxiv_1911_00168_R1_H2_R1

open Polynomial Filter Finset Asymptotics
open scoped Classical
open OMA.S_arxiv_1911_00168 (lcmValues rad)

def H1 : Prop :=
  ∀ (f : ℤ[X]), f.natDegree ≤ 3 → 3 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
    (fun N : ℕ ↦ Real.log (lcmValues f N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ))

def H2 : Prop :=
  ∀ (f : ℤ[X]), 3 < f.natDegree → 3 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
    (fun N : ℕ ↦ Real.log (lcmValues f N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ))

theorem main : H1 → H2 → OMA.R_arxiv_1911_00168_R1.H2 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 3
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1911_00168_R1_H2_R1
