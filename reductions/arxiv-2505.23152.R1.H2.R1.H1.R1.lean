import OMAReductions.R_arxiv_2505_23152_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2505_23152_R1_H2_R1_H1_R1

open Matrix
open scoped Kronecker MatrixOrder

def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    3 ≤ n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    (1 - σ / (n : ℝ))^2 ≤ 1 - 1 / (n : ℝ) →
    (n ≤ 5 ∨ (∀ i, hA.isHermitian.eigenvalues i ≤ 3) ∨
      let F := A - 1
      let J := (1/3 : ℝ) • (F * Fᵀ) + (1/6 : ℝ) • diagonal (fun i => (F * Fᵀ) i i)
      let q := (1 - 1 / (n : ℝ)) ^ n
      ∀ v, (1 - q) * (v ⬝ᵥ (J *ᵥ v)) ≤ q * (v ⬝ᵥ (A *ᵥ v))) →
    let B := CFC.sqrt A
    let P (i : Fin n) :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - 1 / (n : ℝ)) ^ n

-- The remaining case starts in dimension six. It requires a large
-- eigenvalue and failure of an explicit quadratic form test. This removes
-- the whole bounded spectrum region with upper endpoint three, including
-- arbitrarily large dimensions and matrices of large total correlation.
def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    6 ≤ n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    (1 - σ / (n : ℝ))^2 ≤ 1 - 1 / (n : ℝ) →
    (∃ i, 3 < hA.isHermitian.eigenvalues i) →
    (let F := A - 1
      let J := (1/3 : ℝ) • (F * Fᵀ) + (1/6 : ℝ) • diagonal (fun i => (F * Fᵀ) i i)
      let q := (1 - 1 / (n : ℝ)) ^ n
      ∃ v, q * (v ⬝ᵥ (A *ᵥ v)) < (1 - q) * (v ⬝ᵥ (J *ᵥ v))) →
    let B := CFC.sqrt A
    let P (i : Fin n) :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - 1 / (n : ℝ)) ^ n

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_arxiv_2505_23152_R1_H2_R1.H1 := by
  intro h1 h2 n A hA σ hn hd hs hs1 hmin hdom
  by_cases hn' : n ≤ 5
  · exact h1 n A hA σ hn hd hs hs1 hmin hdom (Or.inl hn')
  by_cases he : ∀ i, hA.isHermitian.eigenvalues i ≤ 3
  · exact h1 n A hA σ hn hd hs hs1 hmin hdom (Or.inr (Or.inl he))
  let F := A - 1
  let J := (1/3 : ℝ) • (F * Fᵀ) + (1/6 : ℝ) • diagonal (fun i => (F * Fᵀ) i i)
  let q := (1 - 1 / (n : ℝ)) ^ n
  by_cases hm : ∀ v, (1 - q) * (v ⬝ᵥ (J *ᵥ v)) ≤ q * (v ⬝ᵥ (A *ᵥ v))
  · exact h1 n A hA σ hn hd hs hs1 hmin hdom (Or.inr (Or.inr hm))
  push Not at he hm
  exact h2 n A hA σ (by omega) hd hs hs1 hmin hdom he hm

end OMA.R_arxiv_2505_23152_R1_H2_R1_H1_R1
