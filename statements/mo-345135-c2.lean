-- corrects: mo-345135
import Mathlib

/-!
# Rational torus invariants

Source: https://mathoverflow.net/questions/345135
Credit: @yhay81

The torus element `t ∈ ℂˣ` acts on the variables by `x_i ↦ t ^ (a_i) x_i` for given integer
weights `a_1, ..., a_n`. The question recalls the polynomial invariants of this action and then asks:

Question 1. What is the algebra of rational invariants `ℂ(x_1, x_2, x_3)^T` for
`T = diag(t, t, t^(-2))`?

Question 2. What do we know about a (minimal) generating set of the algebra of rational torus
invariants, for general weights?

The former edition stated only the Hilbert basis of the monoid `k_1 + k_2 = 2 k_3`, which the source
gives as background, and neither of the two questions. Here both are answered.

* Answer to Question 1: `ℂ(x_1, x_2, x_3)^T = ℂ(x_1 / x_2, x_1 x_2 x_3)`.
* Answer to Question 2, for all `n` and all integer weights `a`: let `L` be the lattice of all
  `k ∈ ℤ^n` with `a_1 k_1 + ... + a_n k_n = 0`. It has a finite `ℤ`-basis, and for every
  `ℤ`-basis `b_1, ..., b_r` of `L` the Laurent monomials `x^(b_1), ..., x^(b_r)` generate the
  invariants, they are algebraically independent over `ℂ`, no generating set has fewer than `r`
  elements, and `r = n - 1` unless all weights are zero (the trivial action).

Conventions. The invariants form a field between `ℂ` and `ℂ(x_1, ..., x_n)`, and generation is meant
as a field extension of `ℂ`. The source calls `T` the `n`-dimensional torus, but its formula for the
action and its equation for the exponents have one parameter `t`; that action is the one used here.
The indices run from `0` to `n - 1` in the code.

That a basis of the lattice should suffice is suggested in a comment of Dima Pasechnik under the
question. In another comment he says, from memory, that this can be found in the book of
B. Sturmfels, Gröbner Bases and Convex Polytopes.
-/

namespace OMA.S_mo_345135_c2

open MvPolynomial Module

/-- The field `ℂ(x_1, ..., x_n)` of rational functions. -/
abbrev K (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℂ)

/-- The variable `x_i` as a rational function. -/
noncomputable def x {n : ℕ} (i : Fin n) : K n :=
  algebraMap (MvPolynomial (Fin n) ℂ) (K n) (X i)

/-- The action of `t` on polynomials: the `ℂ`-algebra automorphism with `x_i ↦ t ^ (a_i) x_i`. -/
noncomputable def scale {n : ℕ} (a : Fin n → ℤ) (t : ℂˣ) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom
    (aeval fun i => C ((t ^ a i : ℂˣ) : ℂ) * X i)
    (aeval fun i => C ((t⁻¹ ^ a i : ℂˣ) : ℂ) * X i)
    (by
      ext1 i
      simp only [AlgHom.comp_apply, aeval_X, map_mul, AlgHom.id_apply, algHom_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, C_1,
        one_mul])
    (by
      ext1 i
      simp only [AlgHom.comp_apply, aeval_X, map_mul, AlgHom.id_apply, algHom_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, ← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one, C_1,
        one_mul])

/-- The action of `t` on rational functions: the extension of `scale a t` to the field of
fractions. -/
noncomputable def act {n : ℕ} (a : Fin n → ℤ) (t : ℂˣ) : K n ≃ₐ[ℂ] K n :=
  IsFractionRing.fieldEquivOfAlgEquiv ℂ (K n) (K n) (scale a t)

/-- The field `ℂ(x_1, ..., x_n)^T` of rational invariants. -/
noncomputable def invariants {n : ℕ} (a : Fin n → ℤ) : IntermediateField ℂ (K n) where
  carrier := {f | ∀ t : ℂˣ, act a t f = f}
  mul_mem' hf hg t := by rw [map_mul, hf t, hg t]
  add_mem' hf hg t := by rw [map_add, hf t, hg t]
  algebraMap_mem' c t := (act a t).commutes c
  inv_mem' f hf t := by rw [map_inv₀, hf t]

/-- The Laurent monomial `x^k = x_1 ^ (k_1) ... x_n ^ (k_n)` for `k ∈ ℤ^n`. -/
noncomputable def mon {n : ℕ} (k : Fin n → ℤ) : K n := ∏ i, x i ^ k i

/-- The lattice of all `k ∈ ℤ^n` with `a_1 k_1 + ... + a_n k_n = 0`. -/
def lattice {n : ℕ} (a : Fin n → ℤ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {k | ∑ i, a i * k i = 0}
  add_mem' {k l} hk hl := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *
    rw [hk, hl, add_zero]
  zero_mem' := by simp
  smul_mem' c k hk := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      ← Finset.mul_sum] at *
    rw [hk, mul_zero]

/-- Question 1: the invariants of `diag(t, t, t^(-2))` are `ℂ(x_1 / x_2, x_1 x_2 x_3)`.
Question 2: for all weights, every `ℤ`-basis of the lattice of exponents gives a generating set of
Laurent monomials; it is algebraically independent and of the least possible size, which is
`n - 1` for a nontrivial action. -/
theorem main :
    invariants ![1, 1, -2] = IntermediateField.adjoin ℂ {x 0 / x 1, x 0 * x 1 * x 2} ∧
    ∀ (n : ℕ) (a : Fin n → ℤ),
      (∃ r : ℕ, Nonempty (Basis (Fin r) ℤ (lattice a))) ∧
      ∀ (r : ℕ) (b : Basis (Fin r) ℤ (lattice a)),
        invariants a =
          IntermediateField.adjoin ℂ (Set.range fun j => mon (b j : Fin n → ℤ)) ∧
        AlgebraicIndependent ℂ (fun j => mon (b j : Fin n → ℤ)) ∧
        (∀ S : Finset (K n),
          invariants a = IntermediateField.adjoin ℂ (S : Set (K n)) → r ≤ S.card) ∧
        (a ≠ 0 → r + 1 = n) := by
  sorry

end OMA.S_mo_345135_c2
