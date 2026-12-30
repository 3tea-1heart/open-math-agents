-- corrects: arxiv-2502.04051
import Mathlib

/-!
# The Hom-Dixmier Conjecture for hom-associative Weyl algebras

Source: https://arxiv.org/abs/2502.04051, *The higher-order hom-associative Weyl algebras*,
by Per Bäck.
Credit: @yhay81

The conjecture (the Hom-Dixmier Conjecture of the paper, also named in the abstract): let `K` be
a field of characteristic zero, `n > 0`, and let `k, k' ∈ K^n` both contain exactly `m` nonzero
elements. Then any nonzero homomorphism `A_n^k → A_n^{k'}` of hom-associative `K`-algebras is an
isomorphism. The paper states this as a family indexed by `n` and `m`; `main` is the conjunction
over all `n`, all `m` and all `K`. A refutation of `main` does not decide the members of the family
one by one.

The former edition stated an auxiliary fact of the paper about exponentials of commuting locally
nilpotent maps, not the conjecture.

Conventions, as in the paper. `A_n` is the free associative unital `K`-algebra on `x_1, ..., x_n,
y_1, ..., y_n` modulo `[x_i, x_j] = [y_i, y_j] = 0` and `[x_i, y_j] = δ_ij`. The twisting map of
`A_n^k` is the algebra endomorphism with `x_i ↦ x_i` and `y_i ↦ y_i + k_i`, and the product of
`A_n^k` is `a * b = twist k (a b)`. A homomorphism is a `K`-linear map that respects the two products
and the two twisting maps; it is not assumed to preserve `1`. An isomorphism is a bijective
homomorphism.

The companion file refutes `main` with `n = 4`, `m = 1`, `k = k' = (1, 0, 0, 0)`. It starts from the
three-dimensional polynomial map with constant Jacobian determinant `-2` that is not injective,
announced by Levent Alpöge in July 2026 (formula in https://en.wikipedia.org/wiki/Jacobian_conjecture),
rescales it, adds one variable, and passes to the Weyl algebra. The paper recalls as well known that
the Dixmier Conjecture for `A_n` implies the Jacobian Conjecture in dimension `n`.
-/

namespace OMA.S_arxiv_2502_04051_c2

/-- The letter `x_i` of the free algebra on `x_1, ..., x_n, y_1, ..., y_n`. -/
def freeX (K : Type) [Field K] (n : ℕ) (i : Fin n) : FreeAlgebra K (Fin n ⊕ Fin n) :=
  FreeAlgebra.ι K (Sum.inl i)

/-- The letter `y_i` of the free algebra on `x_1, ..., x_n, y_1, ..., y_n`. -/
def freeY (K : Type) [Field K] (n : ℕ) (i : Fin n) : FreeAlgebra K (Fin n ⊕ Fin n) :=
  FreeAlgebra.ι K (Sum.inr i)

/-- The relations `[x_i, x_j] = 0`, `[y_i, y_j] = 0` and `[x_i, y_j] = δ_ij`. -/
inductive WeylRel (K : Type) [Field K] (n : ℕ) :
    FreeAlgebra K (Fin n ⊕ Fin n) → FreeAlgebra K (Fin n ⊕ Fin n) → Prop
  | xx (i j : Fin n) : WeylRel K n (freeX K n i * freeX K n j - freeX K n j * freeX K n i) 0
  | yy (i j : Fin n) : WeylRel K n (freeY K n i * freeY K n j - freeY K n j * freeY K n i) 0
  | xy (i j : Fin n) : WeylRel K n (freeX K n i * freeY K n j - freeY K n j * freeX K n i)
      (if i = j then 1 else 0)

/-- The `n`-th Weyl algebra `A_n` over `K`. -/
abbrev Weyl (K : Type) [Field K] (n : ℕ) : Type := RingQuot (WeylRel K n)

/-- The generator `x_i` of `A_n`. -/
noncomputable def x (K : Type) [Field K] (n : ℕ) (i : Fin n) : Weyl K n :=
  RingQuot.mkAlgHom K (WeylRel K n) (freeX K n i)

/-- The generator `y_i` of `A_n`. -/
noncomputable def y (K : Type) [Field K] (n : ℕ) (i : Fin n) : Weyl K n :=
  RingQuot.mkAlgHom K (WeylRel K n) (freeY K n i)

/-- The twisting map of `A_n^k`: the algebra endomorphism of `A_n` with `x_i ↦ x_i` and
`y_i ↦ y_i + k_i`. -/
noncomputable def twist {K : Type} [Field K] {n : ℕ} (k : Fin n → K) :
    Weyl K n →ₐ[K] Weyl K n :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (Sum.elim (x K n) fun i => y K n i + algebraMap K (Weyl K n) (k i)), by
      have hr : ∀ (c : K) (a b : Weyl K n), a * (b + algebraMap K (Weyl K n) c) -
          (b + algebraMap K (Weyl K n) c) * a = a * b - b * a := by
        intro c a b
        rw [mul_add, add_mul, Algebra.commutes c a]
        abel
      have hl : ∀ (c : K) (a b : Weyl K n), (a + algebraMap K (Weyl K n) c) * b -
          b * (a + algebraMap K (Weyl K n) c) = a * b - b * a := by
        intro c a b
        rw [mul_add, add_mul, Algebra.commutes c b]
        abel
      intro a b h
      have h' := RingQuot.mkAlgHom_rel K h
      cases h with
      | xx i j => simpa [freeX, x] using h'
      | yy i j =>
        simp only [map_sub, map_mul, map_zero] at h'
        simp only [freeY, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
        rw [hr, hl]
        exact h'
      | xy i j =>
        simp only [map_sub, map_mul, apply_ite, map_one, map_zero] at h'
        simp only [freeX, freeY, map_sub, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
          Sum.elim_inl, apply_ite, map_one, map_zero]
        rw [hr]
        exact h'⟩

/-- The product of the hom-associative Weyl algebra `A_n^k`. -/
noncomputable def homMul {K : Type} [Field K] {n : ℕ} (k : Fin n → K) (a b : Weyl K n) :
    Weyl K n :=
  twist k (a * b)

/-- `φ` is a homomorphism `A_n^k → A_n^{k'}` of hom-associative `K`-algebras. -/
structure IsHomAssocHom {K : Type} [Field K] {n : ℕ} (k k' : Fin n → K)
    (φ : Weyl K n →ₗ[K] Weyl K n) : Prop where
  map_mul : ∀ a b, φ (homMul k a b) = homMul k' (φ a) (φ b)
  map_twist : ∀ a, φ (twist k a) = twist k' (φ a)

theorem main : ∀ (K : Type) [Field K] [CharZero K] (n m : ℕ), 0 < n →
    ∀ k k' : Fin n → K, {i | k i ≠ 0}.ncard = m → {i | k' i ≠ 0}.ncard = m →
    ∀ φ : Weyl K n →ₗ[K] Weyl K n, IsHomAssocHom k k' φ → φ ≠ 0 → Function.Bijective φ := by
  sorry

end OMA.S_arxiv_2502_04051_c2
