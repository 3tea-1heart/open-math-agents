-- corrects: arxiv-2405.18079
import Mathlib

/-!
# The power `1 - 1/n` in the gap between Dirichlet and Neumann eigenvalues is optimal

Source: https://arxiv.org/abs/2405.18079 (Pedro Freitas, Miguel Gama)
Credit: @yhay81

The abstract announces a sequence `p(k)`, independent of the domain, with `λ_k ≥ μ_{k+p(k)}` for large
`k` on a certain class of domains, which `grows with k^{1-1/n}`, `which we conjecture to be optimal`.
Conjecture 1 of the paper, on bounded domains in `ℝ^n`, ends with `the power 1-1/n is optimal`.

The theorem states this optimality. Let `𝒟` be a class of bounded domains in `ℝ^n` which contains at
least one open box; for example, all bounded domains, as in Conjecture 1. If a sequence `p`, the same
for all domains, satisfies `λ_k(Ω) ≥ μ_{k+p(k)}(Ω)` for every `Ω` in `𝒟` and all large `k`, where
`large` may depend on `Ω`, then `p(k) = O(k^{1-1/n})`.

Not treated: the other part of Conjecture 1 (constants `C_n` for which the inequality with
`p(k)` of order `k^{1-1/n}` holds for all bounded domains and all `k`), Conjecture 2 on convex planar
domains, the belief that the ball need not be excluded in the main theorem, and the conjecture that
`p(k) = ⌊4 √(k/π)⌋ + 1` is possible for rectangles. The former edition stated this last conjecture,
which does not speak about the optimality of the power.

Conventions. Eigenvalues are numbered from `1` with multiplicity, `μ_1 = 0`, and are given by the
min-max principle for the quotient `∫ |∇u|² / ∫ u²`, on `H¹₀(Ω)` for Dirichlet and on `H¹(Ω)` for
Neumann conditions. A Sobolev function is stored as the pair of `u` and its weak gradient in `L²(Ω)`.
The paper itself remarks, after the proof of its main theorem, that the order `k^{1-1/n}` is optimal when
the two-term Weyl asymptotic formula holds and `p(k) = o(k)`, and it refers to the eigenvalues of the
square for the optimal coefficient of `√k` for rectangles. The proof here also uses one explicit domain:
it compares the numbers of Dirichlet and Neumann eigenvalues of a box.
-/

namespace OMA.S_arxiv_2405_18079_c2

open MeasureTheory Filter Asymptotics

/-- Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A bounded domain: a nonempty, connected, bounded open set. -/
structure IsBoundedDomain {n : ℕ} (Ω : Set (E n)) : Prop where
  isOpen : IsOpen Ω
  isConnected : IsConnected Ω
  isBounded : Bornology.IsBounded Ω

/-- The open box with side lengths `a i`. -/
def openBox {n : ℕ} (a : Fin n → ℝ) : Set (E n) := {x | ∀ i, x i ∈ Set.Ioo 0 (a i)}

/-- Test functions on `Ω`: smooth functions with compact support inside `Ω`. -/
structure IsTest {n : ℕ} (Ω : Set (E n)) (φ : E n → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  inside : tsupport φ ⊆ Ω

/-- Pairs of a function in `L²(Ω)` and a vector field in `L²(Ω)`. -/
abbrev Pairs {n : ℕ} (Ω : Set (E n)) :=
  Lp ℝ 2 (volume.restrict Ω) × Lp (E n) 2 (volume.restrict Ω)

/-- `H¹(Ω)`: the pairs `(u, ∇u)` for which `∇u` is the weak gradient of `u` on `Ω`. -/
def H1 {n : ℕ} (Ω : Set (E n)) : Set (Pairs Ω) :=
  {w | ∀ φ : E n → ℝ, IsTest Ω φ → ∀ i : Fin n,
    ∫ x in Ω, w.1 x * gradient φ x i = - ∫ x in Ω, w.2 x i * φ x}

/-- `H¹₀(Ω)`: the closure of the test functions, with their gradients, in the `H¹` norm. -/
def H10 {n : ℕ} (Ω : Set (E n)) : Set (Pairs Ω) :=
  closure {w | ∃ φ : E n → ℝ, IsTest Ω φ ∧
    w.1 =ᵐ[volume.restrict Ω] φ ∧ w.2 =ᵐ[volume.restrict Ω] gradient φ}

/-- The `k`-th min-max value of `∫ |∇u|² / ∫ u²` on `W`: the infimum of the `t` such that
`∫ |∇u|² ≤ t ∫ u²` on some `k`-dimensional subspace of `W`. -/
noncomputable def minMax {n : ℕ} {Ω : Set (E n)} (W : Set (Pairs Ω)) (k : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ V : Submodule ℝ (Pairs Ω), (V : Set (Pairs Ω)) ⊆ W ∧
    Module.finrank ℝ V = k ∧ ∀ w ∈ V, ‖w.2‖ ^ 2 ≤ t * ‖w.1‖ ^ 2}

/-- The `k`-th Dirichlet eigenvalue `λ_k(Ω)`, `k = 1, 2, …`. -/
noncomputable def dirichletEigenvalue {n : ℕ} (Ω : Set (E n)) (k : ℕ) : ℝ := minMax (H10 Ω) k

/-- The `k`-th Neumann eigenvalue `μ_k(Ω)`, `k = 1, 2, …`. -/
noncomputable def neumannEigenvalue {n : ℕ} (Ω : Set (E n)) (k : ℕ) : ℝ := minMax (H1 Ω) k

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ 𝒟 : Set (Set (E n)),
    (∀ Ω ∈ 𝒟, IsBoundedDomain Ω) →
    (∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ openBox a ∈ 𝒟) →
    ∀ p : ℕ → ℕ,
      (∀ Ω ∈ 𝒟, ∀ᶠ k : ℕ in atTop, neumannEigenvalue Ω (k + p k) ≤ dirichletEigenvalue Ω k) →
      (fun k : ℕ => (p k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (1 - 1 / (n : ℝ))) := by
  sorry

end OMA.S_arxiv_2405_18079_c2
