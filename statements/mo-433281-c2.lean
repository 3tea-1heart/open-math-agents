-- corrects: mo-433281
import Mathlib

/-!
# Dual Clifford module

Source: https://mathoverflow.net/questions/433281
Credit: @yhay81

For a left module `M` over the Clifford algebra `Cl(V)` of a quadratic space `(V, Q)` over a field `k`, the source compares
the linear dual `M^* = Hom_k(M, k)` with `M^∨ = Hom_{Cl(V)}(M, Cl(V))`. It writes an isomorphism `M^* ≅ M^∨` by means of an
orthonormal basis and asks: i) can the isomorphism be given in an intrinsic way, without an orthonormal basis (which would
possibly give an isomorphism over an arbitrary field)? ii) if not, is the isomorphism independent of the orthonormal basis?

The former edition asked for some linear isomorphism `M^* ≅ M^∨` with a compatibility, for every quadratic space. It had no
finiteness and no nondegeneracy hypothesis, and it did not express intrinsic or basis independent.

This edition states the positive answer to both questions, for finite-dimensional `V`.

* If `2 ≠ 0` in `k` and `Q` is nondegenerate, let `π(x) = 2^(-dim V) * trace(y ↦ x * y)` (`scalarPart`), which uses no basis.
  For every `M` there is an isomorphism `e : M^* → M^∨` with `π(e φ m) = φ m`. For every orthogonal basis `b` of `V`, `π`
  sends `1` to `1` and the other basis products to `0`, and `e` is given by the formula of the source,
  `e φ m = ∑ φ(g⁻¹ m) g`, the sum being over the ordered products `g` of distinct basis vectors (`basisProd`).
  Orthonormal bases are a special case, so the formula gives the same map for all of them.
* If `2 = 0` in `k`, the form `Q` is arbitrary, and `π` is replaced by any nonzero linear form `τ` on `Cl(V)` that vanishes on
  all products of fewer than `dim V` vectors. Such `τ` exist, and each gives an isomorphism `e` with `τ(e φ m) = φ m`.
  The description of `τ` uses no basis; `e` depends on the choice of `τ`.

In both cases `e` is an isomorphism of right modules, for `(φ · g)(m) = φ(g m)` and `(ψ · g)(m) = ψ(m) g`. The left module
structures of the source are these right structures composed with the reversion of `Cl(V)`, so `e` is also an isomorphism of
left modules. Degenerate forms with `2 ≠ 0` are not treated; they have no orthonormal basis.

The trace formula for `π` and the isomorphism `ψ ↦ π ∘ ψ` for `2 ≠ 0` are in the answer of Nicholas Todoroff; the independence
of `π` from the basis is also in the answer of domenico fiorenza. The answer of Nicholas Todoroff does not handle characteristic 2.
-/

namespace OMA.S_mo_433281_c2

open Module

universe u v w

/-- The normalised trace `x ↦ 2^(-dim V) * trace(y ↦ x * y)` on the Clifford algebra. -/
noncomputable def scalarPart {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) : CliffordAlgebra Q →ₗ[k] k :=
  ((2 : k) ^ finrank k V)⁻¹ • (LinearMap.trace k (CliffordAlgebra Q) ∘ₗ LinearMap.mul k (CliffordAlgebra Q))

/-- The product in `Cl(V)` of the vectors `b i`, `i ∈ s`, in increasing order of `i`. -/
noncomputable def basisProd {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) {n : ℕ} (b : Basis (Fin n) k V) (s : Finset (Fin n)) : CliffordAlgebra Q :=
  ((s.sort (· ≤ ·)).map fun i => CliffordAlgebra.ι Q (b i)).prod

theorem main : ∀ (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V),
    ((2 : k) ≠ 0 → (QuadraticMap.polarBilin Q).Nondegenerate →
      (∀ (n : ℕ) (b : Basis (Fin n) k V), (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) →
        scalarPart Q 1 = 1 ∧ ∀ s : Finset (Fin n), s ≠ ∅ → scalarPart Q (basisProd Q b s) = 0) ∧
      ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module (CliffordAlgebra Q) M]
        [IsScalarTower k (CliffordAlgebra Q) M],
        ∃ e : Dual k M ≃ₗ[k] (M →ₗ[CliffordAlgebra Q] CliffordAlgebra Q),
          (∀ (φ : Dual k M) (m : M), scalarPart Q (e φ m) = φ m) ∧
          (∀ (φ : Dual k M) (g : CliffordAlgebra Q), e (φ ∘ₗ Algebra.lsmul k k M g) = MulOpposite.op g • e φ) ∧
          ∀ (n : ℕ) (b : Basis (Fin n) k V), (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) →
            ∀ (φ : Dual k M) (m : M), e φ m = ∑ s : Finset (Fin n), φ (Ring.inverse (basisProd Q b s) • m) • basisProd Q b s) ∧
    ((2 : k) = 0 →
      (∃ τ : CliffordAlgebra Q →ₗ[k] k, τ ≠ 0 ∧
        ∀ l : List V, l.length < finrank k V → τ (l.map (CliffordAlgebra.ι Q)).prod = 0) ∧
      ∀ τ : CliffordAlgebra Q →ₗ[k] k, τ ≠ 0 →
        (∀ l : List V, l.length < finrank k V → τ (l.map (CliffordAlgebra.ι Q)).prod = 0) →
        ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module (CliffordAlgebra Q) M]
          [IsScalarTower k (CliffordAlgebra Q) M],
          ∃ e : Dual k M ≃ₗ[k] (M →ₗ[CliffordAlgebra Q] CliffordAlgebra Q),
            (∀ (φ : Dual k M) (m : M), τ (e φ m) = φ m) ∧
            ∀ (φ : Dual k M) (g : CliffordAlgebra Q), e (φ ∘ₗ Algebra.lsmul k k M g) = MulOpposite.op g • e φ) := by
  sorry

end OMA.S_mo_433281_c2
