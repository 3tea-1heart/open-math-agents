import Mathlib

/-!
# PPT-squared conjecture in dimension 4

Source: https://arxiv.org/abs/2612.02372
Credit: @sbkoth

Open problem (IQOQI Open Quantum Problem 38, Christandl 2012): is the composition `Ψ ∘ Φ` of
any two PPT (positive partial transpose) completely positive linear maps `Φ, Ψ : M₄(ℂ) → M₄(ℂ)`
always entanglement breaking (i.e., having a separable Choi matrix)?

Conventions:
* `M4 := Matrix (Fin 4) (Fin 4) ℂ` and `M16 := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ`.
* `choi Φ` is the Choi matrix `∑ i, k, E_{i,k} ⊗ Φ(E_{i,k})`, with entry
  `choi Φ (i, j) (k, l) = Φ (Matrix.single i k 1) j l`.
* `partialTranspose C` transposes the second tensor factor: `(i, j), (k, l) ↦ (i, l), (k, j)`.
* `IsPPT Φ` asserts that both `choi Φ` and `partialTranspose (choi Φ)` are positive
  semidefinite (`Matrix.PosSemidef`).
* `IsSeparable C` asserts that `C` is a finite sum `∑ t, A t ⊗ B t` of tensor products of
  positive semidefinite `4 × 4` complex matrices (exact for finite-dimensional bipartite cones
  by Carathéodory's theorem).
* `main` states the affirmative answer for `d = 4`. (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_ppt_squared_dim4

open scoped ComplexOrder

/-- `4 × 4` complex matrices. -/
abbrev M4 : Type := Matrix (Fin 4) (Fin 4) ℂ

/-- `16 × 16` complex matrices indexed as `M₄(ℂ) ⊗ M₄(ℂ)`. -/
abbrev M16 : Type := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

/-- Choi matrix of a linear map `Φ : M₄(ℂ) → M₄(ℂ)`:
`C_Φ = ∑ i k, E_{i,k} ⊗ Φ(E_{i,k})`. -/
def choi (Φ : M4 →ₗ[ℂ] M4) : M16 :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Partial transpose on the second tensor factor of `M₄(ℂ) ⊗ M₄(ℂ)`. -/
def partialTranspose (C : M16) : M16 :=
  fun p q => C (p.1, q.2) (q.1, p.2)

/-- A linear map `Φ : M₄(ℂ) → M₄(ℂ)` is PPT iff its Choi matrix and its partial transpose
are both positive semidefinite. -/
def IsPPT (Φ : M4 →ₗ[ℂ] M4) : Prop :=
  (choi Φ).PosSemidef ∧ (partialTranspose (choi Φ)).PosSemidef

/-- A bipartite matrix on `ℂ⁴ ⊗ ℂ⁴` is separable iff it is a finite sum of tensor products
of positive semidefinite `4 × 4` matrices. -/
def IsSeparable (C : M16) : Prop :=
  ∃ (r : ℕ) (A B : Fin r → M4),
    (∀ t : Fin r, (A t).PosSemidef ∧ (B t).PosSemidef) ∧
    ∀ i j k l : Fin 4, C (i, j) (k, l) = ∑ t : Fin r, A t i k * B t j l

/-- A linear map is entanglement breaking iff its Choi matrix is separable. -/
def IsEntanglementBreaking (Φ : M4 →ₗ[ℂ] M4) : Prop :=
  IsSeparable (choi Φ)

/-- PPT-squared conjecture in dimension 4: for all PPT linear maps `Φ, Ψ : M₄(ℂ) → M₄(ℂ)`,
is `Ψ ∘ Φ` always entanglement breaking? (A proof of either this statement or its negation
resolves the problem.) -/
theorem main :
    ∀ Φ Ψ : M4 →ₗ[ℂ] M4,
      IsPPT Φ → IsPPT Ψ → IsEntanglementBreaking (Ψ.comp Φ) := by
  sorry

end OMA.S_ppt_squared_dim4
