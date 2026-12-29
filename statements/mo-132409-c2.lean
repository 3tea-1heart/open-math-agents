-- corrects: mo-132409
import Mathlib

/-!
# Encoding min-over-a-binary constraints by linear constraints

Source: https://mathoverflow.net/questions/132409
Credit: @yhay81

The question: a linear objective in real variables `x_i` is maximized under several constraints
`min_{y in {0,1}} (sum_{i in A} α_i x_i + sum_{i in B} β_i x_i y) = Const`, with `α_i, β_i` in
`{0,1}` and `A`, `B` disjoint. The asker rewrites each one as two inequalities `>= Const`
together with an OR of two equalities, and asks how to encode this OR by linear constraints.

The former edition only states that this rewriting of the minimum is correct. It does not treat
the question of how, or whether, the OR can be encoded.

This edition states an answer in three parts. An encoding is a finite system of non-strict linear
inequalities in `x`, finitely many further real variables and `q` further variables with values
in `{0,1}`, such that `x` is feasible exactly when the further variables can be chosen to satisfy
the system. An equality counts as two inequalities, and `q = 0` is the case of a plain LP.

1. For `x` ranging over all of `ℝ^n`, a single constraint has an encoding, with any number `q`
   of binary variables, only if all `α_i` with `i` in `A` vanish or all `β_i` with `i` in `B`
   vanish. In these two degenerate cases a plain LP encoding (`q = 0`) exists.
2. If `x` is restricted to a box `|x_i| <= R` with `R > |Const|`, a single constraint has a plain
   LP encoding only in the same two degenerate cases.
3. On a box `|x_i| <= R`, any number `K` of such constraints is encoded with one binary variable
   per constraint and any `M >= |Const_k| + n R`, by the four inequalities per constraint written
   out below.

The encoding in part 3 is the one with a large constant `M` from the answer by Ben, who asks for
`M` to be large enough; two of his four inequalities are implied by the two inequalities
`>= Const` and are left out. By part 1, no `M` works for all of `ℝ^n` in the non-degenerate case.
An encoding has the same feasible `x`, so the objective of the question plays no role here.
Not treated: which systems of several constraints have, taken together, a plain LP encoding, and
encodings with integer variables of unbounded range.
-/

namespace OMA.S_mo_132409_c2

/-- The data of one constraint of the question, in the real variables `x_0, ..., x_(n-1)`. -/
structure MinConstraint (n : ℕ) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  disjoint : Disjoint A B
  α : Fin n → ℝ
  β : Fin n → ℝ
  α_mem : ∀ i, α i = 0 ∨ α i = 1
  β_mem : ∀ i, β i = 0 ∨ β i = 1
  const : ℝ

/-- The sum over `A` of `α_i x_i`. -/
def MinConstraint.sumA {n : ℕ} (C : MinConstraint n) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ C.A, C.α i * x i

/-- The sum over `B` of `β_i x_i`. -/
def MinConstraint.sumB {n : ℕ} (C : MinConstraint n) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ C.B, C.β i * x i

/-- The constraint itself: the minimum over `y` in `{0,1}` of
`sum_{i in A} α_i x_i + sum_{i in B} β_i x_i y` is equal to `const`. -/
def MinConstraint.Holds {n : ℕ} (C : MinConstraint n) (x : Fin n → ℝ) : Prop :=
  IsLeast ((fun y : ℝ => ∑ i ∈ C.A, C.α i * x i + ∑ i ∈ C.B, C.β i * x i * y) '' {0, 1}) C.const

/-- One of the two sums has only zero coefficients. -/
def MinConstraint.Degenerate {n : ℕ} (C : MinConstraint n) : Prop :=
  (∀ i ∈ C.A, C.α i = 0) ∨ (∀ i ∈ C.B, C.β i = 0)

/-- `F` is the set of all `x` that can be completed, by real variables `u` and `q` variables `z`
with values in `{0,1}`, to a solution of a finite system of linear inequalities
`G x + H u + L z <= h`. For `q = 0` this is a plain LP encoding of `F`. -/
def Encodable {n : ℕ} (q : ℕ) (F : Set (Fin n → ℝ)) : Prop :=
  ∃ (p r : ℕ) (G : Matrix (Fin r) (Fin n) ℝ) (H : Matrix (Fin r) (Fin p) ℝ)
    (L : Matrix (Fin r) (Fin q) ℝ) (h : Fin r → ℝ),
    ∀ x : Fin n → ℝ, x ∈ F ↔
      ∃ (u : Fin p → ℝ) (z : Fin q → ℝ), (∀ j, z j = 0 ∨ z j = 1) ∧
        G.mulVec x + H.mulVec u + L.mulVec z ≤ h

theorem main : ∀ n : ℕ,
    (∀ C : MinConstraint n,
      ((∃ q : ℕ, Encodable q {x | C.Holds x}) ↔ C.Degenerate) ∧
      (Encodable 0 {x | C.Holds x} ↔ C.Degenerate)) ∧
    (∀ (C : MinConstraint n) (R : ℝ), |C.const| < R →
      (Encodable 0 {x | C.Holds x ∧ ∀ i, |x i| ≤ R} ↔ C.Degenerate)) ∧
    (∀ (K : ℕ) (C : Fin K → MinConstraint n) (R M : ℝ),
      (∀ k, |(C k).const| + n * R ≤ M) →
      ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ R) →
        ((∀ k, (C k).Holds x) ↔
          ∃ y : Fin K → ℝ, (∀ k, y k = 0 ∨ y k = 1) ∧
            ∀ k, (C k).const ≤ (C k).sumA x ∧
              (C k).const ≤ (C k).sumA x + (C k).sumB x ∧
              (C k).sumA x ≤ (C k).const + M * y k ∧
              (C k).sumA x + (C k).sumB x ≤ (C k).const + M * (1 - y k))) := by
  sorry

end OMA.S_mo_132409_c2
