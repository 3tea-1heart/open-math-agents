-- corrects: arxiv-2610.22629
import Mathlib

/-!
# Transposed brackets of every degree, and the Schouten-Rinehart bracket

Source: https://arxiv.org/abs/2610.22629
Credit: @yhay81

The paper (Gianmarco La Rosa) asks whether the transposed Leibniz rule
`2z·[x,y] = [z·x,y] + [x,z·y]` survives the passage to brackets of arbitrary degree, in particular
to Gerstenhaber algebras (degree `-1`), and the passage to algebroids. Its introduction poses three
problems. This file states the paper's answers to the first two (over a unital base, as there).

* First problem: does the rule have graded counterparts in every degree, and what are they?
  `A` is a `ℤ`-graded, graded commutative, unital algebra over a field of characteristic zero.
  For even `k`, `B ↦ [1,·]` is a bijection from the transposed brackets of degree `k` onto the
  graded derivations of degree `k`, and `[x,y] = x·[1,y] - [1,x]·y`. For odd `k`, `B ↦ [1,1]` is a
  bijection from the transposed brackets of degree `k` onto `A^k`, and
  `[x,y] = (-1)^|y| (x·y)·[1,1]`. So for odd `k < 0` a non-negatively graded `A` has only the zero
  bracket.
* Second problem: which transposed Gerstenhaber brackets can be placed on the exterior algebra
  `Λ_A L`, and when is the Schouten-Rinehart bracket of a Lie-Rinehart algebra `(A, L)` one of
  them? Only the zero bracket is transposed, and the Schouten-Rinehart bracket is transposed if
  and only if the anchor and the bracket of `L` both vanish.

The former edition states only the case of an ordinary commutative algebra, with trivial grading
and `k = 0`. It has no brackets of other degrees, no Gerstenhaber algebras and no Lie-Rinehart
algebras.

Not treated: the third problem of the introduction (transposed `F`-algebroids), the description by
gauge derivations for the exterior algebra of a vector bundle, algebras without a unit, and the
open problems in the last section of the paper.

Conventions, as in the paper: a graded Lie bracket of degree `k` satisfies
`[x,y] = -(-1)^((|x|+k)(|y|+k)) [y,x]` and
`[x,[y,z]] = [[x,y],z] + (-1)^((|x|+k)(|y|+k)) [y,[x,z]]`, and it is transposed if
`2z[x,y] = [zx,y] + (-1)^(|z|(|x|+k)) [x,zy]`, all for homogeneous elements. The
Schouten-Rinehart bracket enters through the properties by which the paper introduces it: a
Gerstenhaber bracket on `Λ_A L` that extends the bracket of `L` and the action of `L` on `A`. Its
existence and uniqueness, which the paper quotes from Huebschmann, are not part of the theorem.

The results and the main arguments are those of the paper.
-/

namespace OMA.S_arxiv_2610_22629_c2

section Graded

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- `x y = (-1)^(|x||y|) y x` for homogeneous `x`, `y`. -/
def IsGradedCommutative (𝒜 : ℤ → Submodule K A) : Prop :=
  ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → x * y = (a * b).negOnePow • (y * x)

/-- Graded Lie brackets of degree `k`. -/
structure IsGradedLieBracket (𝒜 : ℤ → Submodule K A) (k : ℤ) (B : A →ₗ[K] A →ₗ[K] A) : Prop where
  degree : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → B x y ∈ 𝒜 (a + b + k)
  skew : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b →
    B x y = -(((a + k) * (b + k)).negOnePow • B y x)
  jacobi : ∀ (a b c : ℤ) (x y z : A), x ∈ 𝒜 a → y ∈ 𝒜 b → z ∈ 𝒜 c →
    B x (B y z) = B (B x y) z + ((a + k) * (b + k)).negOnePow • B y (B x z)

/-- Transposed brackets of degree `k`: graded Lie brackets of degree `k` that satisfy the graded
transposed Leibniz rule. For `k = -1` these are the transposed Gerstenhaber brackets. -/
structure IsTransposedBracket (𝒜 : ℤ → Submodule K A) (k : ℤ) (B : A →ₗ[K] A →ₗ[K] A) : Prop
    extends IsGradedLieBracket 𝒜 k B where
  transposed : ∀ (a b c : ℤ) (x y z : A), x ∈ 𝒜 a → y ∈ 𝒜 b → z ∈ 𝒜 c →
    2 * (z * B x y) = B (z * x) y + (c * (a + k)).negOnePow • B x (z * y)

/-- Homogeneous (graded) derivations of degree `k`. -/
structure IsGradedDerivation (𝒜 : ℤ → Submodule K A) (k : ℤ) (D : A →ₗ[K] A) : Prop where
  degree : ∀ (a : ℤ) (x : A), x ∈ 𝒜 a → D x ∈ 𝒜 (a + k)
  leibniz : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b →
    D (x * y) = D x * y + (k * a).negOnePow • (x * D y)

/-- Gerstenhaber brackets: graded Lie brackets of degree `-1` that satisfy the graded (ordinary)
Leibniz rule. -/
structure IsGerstenhaberBracket (𝒜 : ℤ → Submodule K A) (B : A →ₗ[K] A →ₗ[K] A) : Prop
    extends IsGradedLieBracket 𝒜 (-1) B where
  leibniz : ∀ (a b c : ℤ) (x y z : A), x ∈ 𝒜 a → y ∈ 𝒜 b → z ∈ 𝒜 c →
    B x (y * z) = B x y * z + ((a + -1) * b).negOnePow • (y * B x z)

end Graded

section LieRinehart

variable (K A L : Type*) [Field K] [CommRing A] [Algebra K A] [LieRing L] [LieAlgebra K L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra K A L]

/-- The grading of the exterior algebra `Λ_A L` by exterior degree, indexed by `ℤ` (zero in
negative degrees). -/
def exteriorGrading : ℤ → Submodule K (ExteriorAlgebra A L)
  | Int.ofNat n => (⋀[A]^n L).restrictScalars K
  | Int.negSucc _ => ⊥

/-- The Schouten-Rinehart bracket of `(A, L)`: the Gerstenhaber bracket on `Λ_A L` that extends
the anchor (`[X, a] = X(a)`, in Mathlib `⁅X, a⁆`) and the bracket of `L`. -/
structure IsSchoutenRinehartBracket
    (B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L) : Prop
    extends IsGerstenhaberBracket (exteriorGrading K A L) B where
  anchor : ∀ (X : L) (a : A),
    B (ExteriorAlgebra.ι A X) (algebraMap A _ a) = algebraMap A _ ⁅X, a⁆
  bracket : ∀ X Y : L,
    B (ExteriorAlgebra.ι A X) (ExteriorAlgebra.ι A Y) = ExteriorAlgebra.ι A ⁅X, Y⁆

end LieRinehart

universe u v w

/-- Classification of the transposed brackets of every degree on a unital graded commutative
algebra, and its consequences for the exterior algebra of a Lie-Rinehart algebra. -/
theorem main :
    (∀ (K : Type u) (A : Type v) [Field K] [CharZero K] [Ring A] [Algebra K A]
        (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜], IsGradedCommutative 𝒜 → ∀ k : ℤ,
      (Even k →
        Set.BijOn (fun B : A →ₗ[K] A →ₗ[K] A => B 1)
          {B | IsTransposedBracket 𝒜 k B} {D | IsGradedDerivation 𝒜 k D} ∧
        ∀ B : A →ₗ[K] A →ₗ[K] A, IsTransposedBracket 𝒜 k B →
          ∀ x y : A, B x y = x * B 1 y - B 1 x * y) ∧
      (Odd k →
        Set.BijOn (fun B : A →ₗ[K] A →ₗ[K] A => B 1 1)
          {B | IsTransposedBracket 𝒜 k B} (𝒜 k) ∧
        ∀ B : A →ₗ[K] A →ₗ[K] A, IsTransposedBracket 𝒜 k B →
          ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b →
            B x y = b.negOnePow • (x * y * B 1 1)) ∧
      (Odd k → k < 0 → (∀ i < 0, 𝒜 i = ⊥) →
        ∀ B : A →ₗ[K] A →ₗ[K] A, IsTransposedBracket 𝒜 k B ↔ B = 0)) ∧
    (∀ (K : Type u) (A : Type v) (L : Type w) [Field K] [CharZero K] [CommRing A] [Algebra K A]
        [LieRing L] [LieAlgebra K L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
        [LieRinehartAlgebra K A L]
        (B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L),
      (IsTransposedBracket (exteriorGrading K A L) (-1) B ↔ B = 0) ∧
      (IsSchoutenRinehartBracket K A L B →
        (IsTransposedBracket (exteriorGrading K A L) (-1) B ↔
          (∀ (X : L) (a : A), ⁅X, a⁆ = 0) ∧ ∀ X Y : L, ⁅X, Y⁆ = 0))) := by
  sorry

end OMA.S_arxiv_2610_22629_c2
