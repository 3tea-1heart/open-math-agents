import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1

/-!
Split H2 by p.natDegree ≤ 3 vs 3 < p.natDegree.
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ (p : ℤ[X]), p.natDegree ≤ 3 → p.Monic → Irreducible p → Even p.natDegree →
    2 ≤ p.natDegree → p.natDegree ≤ 40 →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ p → p.reverse = p →
    LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.lehmerPolynomial ≤
      LehmerMahlerMeasureProblem.mahlerMeasureZ p

def H2 : Prop :=
  ∀ (p : ℤ[X]), 3 < p.natDegree → p.Monic → Irreducible p → Even p.natDegree →
    2 ≤ p.natDegree → p.natDegree ≤ 40 →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ p → p.reverse = p →
    LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.lehmerPolynomial ≤
      LehmerMahlerMeasureProblem.mahlerMeasureZ p

theorem main : H1 → H2 → OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1.H2 := by
  intro h1 h2 p
  by_cases h : p.natDegree ≤ 3
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1_H2_R1
