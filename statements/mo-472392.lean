import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# A few questions about Priddy's construction of BP

Source: https://mathoverflow.net/questions/472392

Partial formalization of the homological and obstruction-theoretic foundations
behind Priddy's cellular construction of the Brown-Peterson spectrum `BP` and
the multiplication/associativity/commutativity questions in MO 472392:

1. Iterative killing of odd-degree homology by attaching even cells (Question 1):
   given any connective chain complex `C` over a commutative ring `R` and any
   odd-degree cycle `z ∈ Z_{2m+1}(C)`, attaching a free `(2m+2)`-cell along `z`
   produces a chain complex `C'` such that:
   - `H_n(C) ≃ₗ[R] H_n(C')` for every `n ∉ {2m+1, 2m+2}` (all lower degrees
     and all higher odd degrees are untouched), and
   - the induced map `H_{2m+1}(C) →ₗ[R] H_{2m+1}(C')` is surjective with kernel
     precisely `R · [z]` (killing the odd class `[z]`).
2. Even-degree concentration, Künneth parity preservation, and complete collapse
   of Atiyah-Hirzebruch differentials (Question 2):
   - even-degree concentration is preserved under the graded Künneth tensor product
     `⨁_{a+b=n} H_a ⊗_R π_b`;
   - for all even `s, t` and every page `r ≥ 2`, at least one of `s + r` and
     `t + r - 1` is odd, forcing every Atiyah-Hirzebruch differential `d_r`
     (`r ≥ 2`) and every existence obstruction group `Hom(H_{t+1}, π_t)` to vanish.
3. Failure of obstruction theory alone to prove associativity/commutativity (Question 2):
   - uniqueness obstruction groups `Hom(H_{2k}, π_{2k})` are nontrivial;
   - explicitly, there exists an even-concentrated `ℕ`-graded free `ℤ`-module
     equipped with a graded unital bilinear multiplication that is NEITHER
     associative NOR commutative.
4. Homology-detection (Hurewicz) rescue of associativity & commutativity (Question 2):
   when homotopy classes `[X^{\wedge m}, X]` inject faithfully into graded
   multilinear maps on an associative commutative homology algebra (as for `BP`,
   where `BP_* ↪ H_*(BP)` is injective and AHSS collapses at `E_2`), any
   multiplication realizing the homology product is automatically associative
   and commutative.
-/

namespace OMA.S_mo_472392

open scoped TensorProduct

/-- A connective `ℕ`-graded chain complex of `R`-modules. -/
structure ConnectiveComplex (R : Type*) [CommRing R] where
  obj : ℕ → Type
  addCommGroup : ∀ n, AddCommGroup (obj n)
  module : ∀ n, @Module R (obj n) _ (addCommGroup n).toAddCommMonoid
  d : ∀ n, @LinearMap R R _ _ (RingHom.id R) (obj (n + 1)) (obj n)
    (addCommGroup (n + 1)).toAddCommMonoid (addCommGroup n).toAddCommMonoid
    (module (n + 1)) (module n)
  d_comp_d : ∀ n x, d n (d (n + 1) x) = @Zero.zero (obj n) (addCommGroup n).toZero

/-- The `n`-th cycle submodule `Z_n(C) ⊆ C_n`. -/
def cycles {R : Type*} [CommRing R] (C : ConnectiveComplex R) (n : ℕ) :
    @Submodule R (C.obj n) _ (C.addCommGroup n).toAddCommMonoid (C.module n) :=
  letI := C.addCommGroup
  letI := C.module
  match n with
  | 0 => ⊤
  | k + 1 => LinearMap.ker (C.d k)

/-- The `n`-th boundary submodule `B_n(C) ⊆ Z_n(C)`. -/
def boundaries {R : Type*} [CommRing R] (C : ConnectiveComplex R) (n : ℕ) :
    letI := C.addCommGroup n
    letI := C.module n
    Submodule R (cycles C n) :=
  letI := C.addCommGroup n
  letI := C.module n
  letI := C.addCommGroup (n + 1)
  letI := C.module (n + 1)
  Submodule.comap (cycles C n).subtype (LinearMap.range (C.d n))

/-- The `n`-th homology module `H_n(C) = Z_n(C) / B_n(C)`. -/
abbrev Homology {R : Type*} [CommRing R] (C : ConnectiveComplex R) (n : ℕ) : Type :=
  letI := C.addCommGroup n
  letI := C.module n
  (cycles C n) ⧸ (boundaries C n)

/-- An `ℕ`-graded family of types is concentrated in even degrees if every odd
degree is a `Subsingleton`. -/
def EvenConcentrated (M : ℕ → Type*) : Prop :=
  ∀ n : ℕ, Odd n → Subsingleton (M n)

/-- Four-part theorem formalizing Priddy's even-cell killing, AHSS parity collapse,
non-associativity of arbitrary unital even-graded products, and homology detection. -/
theorem main :
    -- (1) Attaching a `(2m+2)`-cell along an odd cycle `z ∈ Z_{2m+1}(C)` kills `[z]` and preserves `H_n` for `n ∉ {2m+1, 2m+2}`.
    (∀ (R : Type) [CommRing R] (C : ConnectiveComplex R) (m : ℕ)
      (z : C.obj (2 * m + 1)),
      letI := C.addCommGroup
      letI := C.module
      (hz : C.d (2 * m) z = 0) →
      ∃ (C' : ConnectiveComplex R),
        letI := C'.addCommGroup
        letI := C'.module
        (∀ n : ℕ, n ≠ 2 * m + 1 → n ≠ 2 * m + 2 →
          Nonempty (Homology C n ≃ₗ[R] Homology C' n)) ∧
        (∃ (q : Homology C (2 * m + 1) →ₗ[R] Homology C' (2 * m + 1)),
          Function.Surjective q ∧
          LinearMap.ker q =
            Submodule.span R ({Submodule.Quotient.mk (⟨z, hz⟩ : cycles C (2 * m + 1))} :
              Set (Homology C (2 * m + 1))))) ∧
    -- (2) Even-degree concentration: Künneth tensor parity preservation, AHSS differential collapse, and vanishing existence obstructions.
    (∀ (R : Type) [CommRing R] (H π : ℕ → Type)
      [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
      [∀ n, AddCommGroup (π n)] [∀ n, Module R (π n)],
      EvenConcentrated H → EvenConcentrated π →
      (EvenConcentrated (fun n => ∀ p : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, H p.1.1 ⊗[R] π p.1.2)) ∧
      (∀ t : ℕ, Subsingleton (H (t + 1) →ₗ[R] π t)) ∧
      (∀ s t r : ℕ, 2 ≤ r → Even s → Even t →
        Odd (s + r) ∨ Odd (t + r - 1)) ∧
      (∀ s t r : ℕ, 2 ≤ r →
        ∀ (dr : (H s →ₗ[R] π t) →ₗ[R] (H (s + r) →ₗ[R] π (t + r - 1))), dr = 0)) ∧
    -- (3) Uniqueness obstructions do NOT vanish in even degrees, and there exists an even-concentrated unital graded algebra over ℤ that is neither associative nor commutative.
    (Nontrivial (ℤ →ₗ[ℤ] ℤ) ∧
      ∃ (M : ℕ → Type) (_ : ∀ n, AddCommGroup (M n))
        (e : M 0)
        (μ : ∀ i j, M i →+ M j →+ M (i + j)),
        EvenConcentrated M ∧
        (∀ n (x : M n), (Nat.zero_add n) ▸ (μ 0 n e x) = x) ∧
        (∀ n (x : M n), μ n 0 x e = x) ∧
        (∃ (x y : M 2), μ 2 2 x y ≠ μ 2 2 y x) ∧
        (∃ (x y z : M 2),
          μ 4 2 (μ 2 2 x y) z ≠ μ 2 4 x (μ 2 2 y z))) ∧
    -- (4) Homology-detection rescue: if homotopy classes inject into graded multilinear maps on a commutative associative algebra, any multiplication lifting the algebra product is associative and commutative.
    (∀ (H2 H3 A : Type) [CommMonoid A]
      (twist : H2 → H2) (assocL assocR : H2 → H3)
      (hur2 : H2 → (A × A → A)) (hur3 : H3 → (A × A × A → A)),
      Function.Injective hur2 → Function.Injective hur3 →
      (∀ f a b, hur2 (twist f) (a, b) = hur2 f (b, a)) →
      (∀ f a b c, hur3 (assocL f) (a, b, c) = hur2 f (hur2 f (a, b), c)) →
      (∀ f a b c, hur3 (assocR f) (a, b, c) = hur2 f (a, hur2 f (b, c))) →
      ∀ μ : H2, (∀ a b, hur2 μ (a, b) = a * b) →
        twist μ = μ ∧ assocL μ = assocR μ) := by
  sorry

end OMA.S_mo_472392
