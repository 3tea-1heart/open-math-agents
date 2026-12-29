import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1
-- Credit: @NotoriousPyro

/-!
# Further reduction: peel the sampler-existence construction from the separation core

The step bundles two independent claims about two poly-time length-preserving
samplers `A`, `B`: (i) an overlap x collision-count bound on their images, and
(ii) a separation condition against every poly-time test `D`. This reduction
splits them:

* `H1`: sampler existence with the overlap bound — a positive construction
  (head-replacement samplers have disjoint images, so the bound holds trivially).
* `H2`: the separation condition, now under the overlap bound as a hypothesis
  (the residual core).

`main` re-assembles the bundle from `H1` and `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R1

open ComplexityTheory Turing BitstringEncoding Finset
open scoped BigOperators

/-- Sampler existence with the overlap x collision bound (positive construction). -/
def H1 : Prop :=
  ∃ A B : List Bool → List Bool, IsPolyTime A ∧ IsPolyTime B ∧
    (∀ x, (A x).length = x.length) ∧ (∀ x, (B x).length = x.length) ∧
    (∃ N : ℕ, ∀ n ≥ N,
      let a := fun s : Fin n → Bool => A (List.ofFn s)
      let b := fun s : Fin n → Bool => B (List.ofFn s)
      let U := univ.image a
      let V := univ.image b
      4 * (U ∩ V).card * (∑ y ∈ V, (univ.filter fun s => b s = y).card ^ 2) ≤
        (2 ^ n : ℕ) ^ 2)

/-- Separation under the overlap bound (residual core). -/
def H2 : Prop :=
  ∀ A B : List Bool → List Bool, IsPolyTime A → IsPolyTime B →
    (∀ x, (A x).length = x.length) → (∀ x, (B x).length = x.length) →
    (∃ N : ℕ, ∀ n ≥ N,
      let a := fun s : Fin n → Bool => A (List.ofFn s)
      let b := fun s : Fin n → Bool => B (List.ofFn s)
      let U := univ.image a
      let V := univ.image b
      4 * (U ∩ V).card * (∑ y ∈ V, (univ.filter fun s => b s = y).card ^ 2) ≤
        (2 ^ n : ℕ) ^ 2) →
    ∀ D : List Bool → Bool, IsPolyTime D → ∀ m : ℕ, ∃ n ≥ m,
      2 * (univ.filter fun s : Fin n → Bool => D (A (List.ofFn s)) = true).card <
        2 * (univ.filter fun s : Fin n → Bool => D (B (List.ofFn s)) = true).card + 2 ^ n

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2.H1
  obtain ⟨A, B, hA, hB, hla, hlb, hov⟩ := h1
  exact ⟨A, B, hA, hB, hla, hlb, hov, h2 A B hA hB hla hlb hov⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R1
