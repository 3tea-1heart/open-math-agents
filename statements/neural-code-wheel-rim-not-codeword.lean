import Mathlib

/-!
# Is the rim of a wheel of a neural code never a codeword?

Source: https://arxiv.org/abs/2108.04995
Credit: @arindale

A neural code on n neurons is a set C of subsets of {1, ..., n}, the codewords,
that holds the empty set. Open sets U_1, ..., U_n in R^d realize C when, for every
subset sigma, sigma is a codeword exactly when some point lies in U_i for every
i in sigma and in no U_j outside sigma. Write U_sigma for the points that lie in
U_i for every i in sigma.

Four subsets (sigma_1, sigma_2, sigma_3, tau) form a wheel of C when every
realization of C has these three properties:
(i) any two of U_sigma1, U_sigma2, U_sigma3 meet exactly in their triple
    intersection, which is not empty;
(ii) U_sigma1 ∩ U_sigma2 ∩ U_sigma3 ∩ U_tau is empty;
(iii) if U_tau and the three sets U_sigmaj ∩ U_tau are convex, some segment goes
      from U_sigma1 ∩ U_tau to U_sigma3 ∩ U_tau and meets U_sigma2 ∩ U_tau.

The question is whether the rim tau of a wheel is never a codeword.

Formalization choices:
* a wheel of the code is a wheel of every realization by open sets of R^d, for
  every d (the source takes the whole R^d as the space of stimuli when the empty
  set is a codeword);
* the segment of condition W(iii) is asked only when the four sets it names are
  convex, as in the source.
-/

namespace OMA.S_neural_code_wheel_rim_not_codeword

/-- The open sets `U 0, ..., U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a codeword exactly when some
point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- `U_σ`: the points that lie in `U i` for every `i ∈ σ` (the whole space when `σ` is empty). -/
def region {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i ∈ σ, x ∈ U i}

/-- `(a, b, c, t)` is a wheel of the realization `U` (Definition 3.1 of the source): conditions W(i), W(ii), W(iii). -/
def IsWheelOf {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (a b c t : Finset (Fin n)) : Prop :=
  (region U a ∩ region U b = region U a ∩ region U b ∩ region U c ∧
    region U a ∩ region U c = region U a ∩ region U b ∩ region U c ∧
    region U b ∩ region U c = region U a ∩ region U b ∩ region U c ∧
    (region U a ∩ region U b ∩ region U c).Nonempty) ∧
  region U a ∩ region U b ∩ region U c ∩ region U t = ∅ ∧
  (Convex ℝ (region U t) → Convex ℝ (region U a ∩ region U t) → Convex ℝ (region U b ∩ region U t) →
    Convex ℝ (region U c ∩ region U t) →
    ∃ x ∈ region U a ∩ region U t, ∃ y ∈ region U c ∩ region U t,
      (segment ℝ x y ∩ (region U b ∩ region U t)).Nonempty)

/-- A wheel of the code: a wheel of every realization of it by open sets, in every dimension. -/
def IsWheel {n : ℕ} (C : Set (Finset (Fin n))) (a b c t : Finset (Fin n)) : Prop :=
  ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U → IsWheelOf U a b c t

/-- The rim of a wheel of a code is not a codeword. -/
theorem main : ∀ (n : ℕ) (C : Set (Finset (Fin n))) (h0 : ∅ ∈ C) (a b c t : Finset (Fin n)),
    IsWheel C a b c t → t ∉ C := by
  sorry

end OMA.S_neural_code_wheel_rim_not_codeword
