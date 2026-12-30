import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1
open AddSubmonoid WilfNumericalSemigroupConjecture

/- H1 removes the full linear range of Eliahou and a quadratic range by
   counting all ordered Apéry splits and progressions of each generator.
   H2 uses two conductor bounds from the weighted downset estimates of Tanaka.
   The integral Wilf surplus improves the fixed multiplicity cutoff by almost 2m.

   H3 is smaller in two ways. Each fixed e has only finitely many conductors
   left, and S is determined by its prefix below the conductor. Even at fixed
   ratio m/e ≤ r we have e + 3 < 4r, m ≤ re and c < m(e-2)(m-1).
   Thus for any bounded ratio the entire remaining search is finite, with a
   polynomial bound in r on the length of each prefix. -/

def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let e := S.embeddingDim
    3 * m < S.conductor → 4 ≤ e →
    (m ≤ 3 * e ∨ 4 * m ≤ e * (e + 3)) →
    S.conductor ≤ e * sporadicCount S

def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let e := S.embeddingDim
    3 * e < m → 4 ≤ e →
    (m * (e - 2) * (m - 1) < S.conductor + m - 1 + 2 * m ∨
      (1 + 256 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1))^e ≤ S.conductor) →
    S.conductor ≤ e * sporadicCount S

def H3 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let e := S.embeddingDim
    4 ≤ e → 3 * e < m → e * (e + 3) < 4 * m →
    3 * m < S.conductor →
    S.conductor + m - 1 + 2 * m ≤ m * (e - 2) * (m - 1) →
    S.conductor < (1 + 256 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1))^e →
    S.conductor ≤ e * sporadicCount S

theorem main : H1 → H2 → H3 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 S hS m hc _ he _
  let e := S.embeddingDim
  by_cases h : m ≤ 3 * e ∨ 4 * m ≤ e * (e + 3)
  · exact h1 S hS hc he h
  obtain ⟨hm, hm'⟩ := not_or.mp h
  have ht := lt_of_not_ge hm
  by_cases k : m * (e - 2) * (m - 1) < S.conductor + m - 1 + 2 * m ∨
      (1 + 256 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1))^e ≤ S.conductor
  · exact h2 S hS ht he k
  obtain ⟨hk,hk'⟩ := not_or.mp k
  exact h3 S hS he ht (lt_of_not_ge hm') hc (le_of_not_gt hk) (lt_of_not_ge hk')

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1
