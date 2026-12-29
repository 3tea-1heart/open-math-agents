-- corrects: mo-312624
import Mathlib

/-!
# Comparison of two `GL_N(ℤ_ℓ)` Galois representations

Source: https://mathoverflow.net/questions/312624
Credit: @yhay81

The question: let `ρ₁, ρ₂ : Gal(ℚ̄/ℚ) → GL_N(ℤ_ℓ)` be irreducible and not isomorphic. Let `a` be the
largest integer with `tr ρ₁ ≡ tr ρ₂ (mod ℓ^a)`, and `b` the largest integer such that
`ρ₁ = ρ₂ (mod ℓ^b)` up to conjugation by an element of `GL_N(ℤ_ℓ)`. Which conditions ensure `b = a`?

The condition stated here is that the reduction of `ρ₁` modulo `ℓ` is absolutely irreducible. For all
primes `ℓ`, all `N` and all continuous `ρ₁, ρ₂`, the theorem says that under this condition both
largest integers exist and are equal. Nothing is assumed on the reduction of `ρ₂`, and the
irreducibility over `ℚ_ℓ` assumed in the source is not needed as a hypothesis.

The answer by user130124 on that page says that `b < a` can happen for residually reducible
representations. This edition does not formalize that remark, does not claim that the condition is
necessary for `b = a`, and does not treat other possible conditions. No originality is claimed: that a
residually absolutely irreducible representation over a local ring is determined by its trace is a
known theorem, usually credited to Carayol.

The former edition assumed instead a subgroup on which the two representations are already
conjugate over `ℤ_ℓ` and whose image spans all matrices. The source has no such assumption.

Conventions: representations are continuous homomorphisms on the absolute Galois group of `ℚ`.
`Not isomorphic` is read as not conjugate under `GL_N(ℤ_ℓ)`; this holds in particular when the
representations are not isomorphic over `ℚ_ℓ`. Absolutely irreducible means irreducible over an
algebraic closure of `𝔽_ℓ`; irreducible representations are nonzero, which excludes `N = 0`.
-/

namespace OMA.S_mo_312624_c2

/-- Continuous representations of the absolute Galois group of `ℚ` with values in `GL_N(ℤ_ℓ)`. -/
abbrev GaloisRep (ℓ N : ℕ) [Fact ℓ.Prime] :=
  Field.absoluteGaloisGroup ℚ →ₜ* Matrix.GeneralLinearGroup (Fin N) ℤ_[ℓ]

/-- The reduction of `ρ` modulo `ℓ`, acting on `N`-dimensional space over an algebraic closure
of `𝔽_ℓ`. -/
noncomputable def geometricReduction {ℓ N : ℕ} [Fact ℓ.Prime] (ρ : GaloisRep ℓ N) :
    Representation (AlgebraicClosure (ZMod ℓ)) (Field.absoluteGaloisGroup ℚ)
      (Fin N → AlgebraicClosure (ZMod ℓ)) where
  toFun g := Matrix.toLin' ((ρ g : Matrix (Fin N) (Fin N) ℤ_[ℓ]).map
    ((algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))).comp PadicInt.toZMod))
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    rw [map_mul, Units.val_mul, Matrix.map_mul, Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The reduction of `ρ` modulo `ℓ` is absolutely irreducible. -/
def ResiduallyAbsolutelyIrreducible {ℓ N : ℕ} [Fact ℓ.Prime] (ρ : GaloisRep ℓ N) : Prop :=
  (geometricReduction ρ).IsIrreducible

/-- `ρ₁` and `ρ₂` are conjugate by an element of `GL_N(ℤ_ℓ)`. -/
def Conjugate {ℓ N : ℕ} [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ N) : Prop :=
  ∃ U : Matrix.GeneralLinearGroup (Fin N) ℤ_[ℓ], ∀ g, ρ₁ g = U * ρ₂ g * U⁻¹

/-- `tr ρ₁ ≡ tr ρ₂ (mod ℓ^a)`. -/
def TraceCongr {ℓ N : ℕ} [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ N) (a : ℕ) : Prop :=
  ∀ g, (ℓ : ℤ_[ℓ]) ^ a ∣
    (ρ₁ g : Matrix (Fin N) (Fin N) ℤ_[ℓ]).trace - (ρ₂ g : Matrix (Fin N) (Fin N) ℤ_[ℓ]).trace

/-- Up to conjugation by an element of `GL_N(ℤ_ℓ)`, `ρ₁ = ρ₂ (mod ℓ^b)`. -/
def ConjCongr {ℓ N : ℕ} [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ N) (b : ℕ) : Prop :=
  ∃ U : Matrix.GeneralLinearGroup (Fin N) ℤ_[ℓ], ∀ g i j, (ℓ : ℤ_[ℓ]) ^ b ∣
    (ρ₁ g : Matrix (Fin N) (Fin N) ℤ_[ℓ]) i j -
      ((U * ρ₂ g * U⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℤ_[ℓ]) :
        Matrix (Fin N) (Fin N) ℤ_[ℓ]) i j

/-- If `ρ₁` is residually absolutely irreducible and `ρ₁, ρ₂` are not conjugate, then the largest
`a` with `tr ρ₁ ≡ tr ρ₂ (mod ℓ^a)` and the largest `b` with `ρ₁ = ρ₂ (mod ℓ^b)` up to conjugation
exist and are equal. -/
theorem main : ∀ (ℓ N : ℕ) [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ N),
    ResiduallyAbsolutelyIrreducible ρ₁ → ¬ Conjugate ρ₁ ρ₂ →
    ∃ a b : ℕ, IsGreatest {k | TraceCongr ρ₁ ρ₂ k} a ∧ IsGreatest {k | ConjCongr ρ₁ ρ₂ k} b ∧
      b = a := by
  sorry

end OMA.S_mo_312624_c2
