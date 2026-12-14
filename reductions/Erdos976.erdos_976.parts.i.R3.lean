import FormalConjectures.ErdosProblems.«976»

/-!
# Quadratic vs Higher-Degree Split of Erdos Problem 976 (Part i)

Splits the polynomial greatest-prime-factor bound `n^(1 + c) =O F f n` for irreducible
`f : ℤ[X]` of degree `d ≥ 2` into quadratic polynomials (`d = 2`) and higher-degree
polynomials (`d ≥ 3`).
-/

namespace OMA.R_Erdos976_erdos_976_parts_i_R3

open Filter Asymptotics Polynomial Erdos976

/-- Irreducible quadratic integer polynomials (`f.natDegree = 2`). -/
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → f.natDegree = 2 →
    ∃ c > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) ^ (1 + c)) =O[atTop] fun n ↦ (F f n : ℝ)

/-- Irreducible integer polynomials of degree at least 3 (`3 ≤ f.natDegree`). -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 3 ≤ f.natDegree →
    ∃ c > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) ^ (1 + c)) =O[atTop] fun n ↦ (F f n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos976.erdos_976.parts.i := by
  intro h1 h2 f hf hd
  by_cases hd2 : f.natDegree = 2
  · exact h1 f hf hd2
  · exact h2 f hf (by omega)

end OMA.R_Erdos976_erdos_976_parts_i_R3
