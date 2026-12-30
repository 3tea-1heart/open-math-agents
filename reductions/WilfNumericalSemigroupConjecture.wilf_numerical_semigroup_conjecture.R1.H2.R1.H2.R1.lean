import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1
import Mathlib

/-!
# Low Embedding-Dimension Separation (e ∈ {2, 3} vs. 4 ≤ e < m) for Wilf's Conjecture

Refines `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R1.H2`
(`3 * m < S.conductor`, `4 ≤ m`, `2 ≤ S.embeddingDim < m`) by separating the classically settled
low embedding dimensions (`e = 2`, `H1`; `e = 3`, `H2`, both proved by Froberg-Gottlieb-Haggkvist)
from the general regime `4 ≤ S.embeddingDim < m` (`H3`, which automatically forces `5 ≤ m`).
-/

open AddSubmonoid WilfNumericalSemigroupConjecture

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1

/-- Two-generated numerical semigroups (`S.embeddingDim = 2`, `4 ≤ m`, `3 * m < S.conductor`). -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    3 * m < S.conductor → 4 ≤ m → S.embeddingDim = 2 →
    S.conductor ≤ 2 * sporadicCount S

/-- Three-generated numerical semigroups (`S.embeddingDim = 3`, `4 ≤ m`, `3 * m < S.conductor`). -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    3 * m < S.conductor → 4 ≤ m → S.embeddingDim = 3 →
    S.conductor ≤ 3 * sporadicCount S

/-- Higher non-maximal embedding dimension (`4 ≤ S.embeddingDim < m`, forcing `5 ≤ m`). -/
def H3 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    3 * m < S.conductor → 5 ≤ m → 4 ≤ S.embeddingDim → S.embeddingDim < m →
    S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 → H3 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3
  dsimp only [OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1.H2]
  intro S hnum hc hm4 he2 hem
  by_cases he2eq : S.embeddingDim = 2
  · rw [he2eq]
    exact h1 S hnum hc hm4 he2eq
  · by_cases he3eq : S.embeddingDim = 3
    · rw [he3eq]
      exact h2 S hnum hc hm4 he3eq
    · exact h3 S hnum hc (by omega) (by omega) hem

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1
