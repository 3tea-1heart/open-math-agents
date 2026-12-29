import Mathlib

/-!
# Watatani's theorem for tensor categories

Source: https://mathoverflow.net/questions/441136
Left to Solve: https://lefttosolve.com/p/mo-441136

Prove Watatani's theorem directly in the framework of tensor categories, and determine to what
extent the unitary assumption can be relaxed:

* **Theorem (Watatani's theorem, reformulated by D. Penneys)**: A connected unitary Frobenius
  algebra in a unitary tensor category has only finitely many unitary Frobenius subalgebras, and
  they form a finite lattice.
* **Non-unitary relaxation**: The unitary (dagger) structure on the tensor category is not
  required; finiteness holds for any connected symmetric Frobenius algebra in a `ℂ`-linear
  monoidal category with simple unit and finite-dimensional endomorphism algebra, for any
  meet-closed family of Frobenius subalgebra biprojections whose idempotent joins satisfy
  trace modularity and whose real span carries a positive-definite real Frobenius trace
  (with total positivity on idempotents).

Formalization notes:
* We work directly in Mathlib's `CategoryTheory.MonoidalCategory` with `Preadditive`,
  `Linear ℂ`, `MonoidalPreadditive`, `MonoidalLinear ℂ`, `MonObj`, and `ComonObj`.
* `DaggerMonoidalCategory` axiomatizes a unitary (`C*`-)monoidal structure over `ℂ` with
  faithful positive dagger and unitary monoidal coherence isomorphisms.
* `FrobeniusObj A` is an internal Frobenius algebra (`MonObj A`, `ComonObj A`, left and right
  Frobenius laws). `IsConnected A` is `Module.finrank ℂ (𝟙_ C ⟶ A) = 1`.
* Unitary Frobenius subalgebras `i : B ⟶ A` correspond faithfully (up to subobject equivalence)
  to unitary biprojections `p = i† ≫ i : A ⟶ A` (`IsUnitaryBiprojection A p`).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace OMA.S_mo_441136

/-- A `ℂ`-linear dagger monoidal category with unitary coherence isomorphisms,
faithful dagger, and positivity on `𝟙_ C ⟶ Y`. -/
class DaggerMonoidalCategory (C : Type*) [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] where
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  dagger_id : ∀ (X : C), dagger (𝟙 X) = 𝟙 X
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f
  dagger_add : ∀ {X Y : C} (f g : X ⟶ Y), dagger (f + g) = dagger f + dagger g
  dagger_smul : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y),
    dagger (c • f) = (starRingEnd ℂ c) • dagger f
  dagger_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator : ∀ (X Y Z : C), dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor : ∀ (X : C), dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor : ∀ (X : C), dagger (ρ_ X).hom = (ρ_ X).inv
  dagger_faithful : ∀ {X Y : C} (f : X ⟶ Y), f ≫ dagger f = 0 → f = 0
  dagger_pos_unit : ∀ {Y : C} (f : 𝟙_ C ⟶ Y),
    ∃ r : ℝ, 0 ≤ r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 (𝟙_ C)

/-- A Frobenius algebra object in a monoidal category: an internal monoid and comonoid
satisfying the left and right Frobenius laws. -/
class FrobeniusObj {C : Type*} [Category* C] [MonoidalCategory C] (A : C)
    extends MonObj A, ComonObj A where
  frob_left : (A ◁ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ▷ A) = μ[A] ≫ Δ[A]
  frob_right : (Δ[A] ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ[A]) = μ[A] ≫ Δ[A]

/-- The Frobenius trace of an endomorphism `f : A ⟶ A` as an endomorphism of `𝟙_ C`. -/
def frobTraceEnd {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
    (f : A ⟶ A) : 𝟙_ C ⟶ 𝟙_ C :=
  η[A] ≫ Δ[A] ≫ (f ▷ A) ≫ μ[A] ≫ ε[A]

/-- Extract the complex scalar of an endomorphism of `𝟙_ C` (equals `c` when `f = c • 𝟙 (𝟙_ C)`). -/
noncomputable def unitScalar {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] (f : 𝟙_ C ⟶ 𝟙_ C) : ℂ :=
  open Classical in
  if h : ∃ c : ℂ, f = c • 𝟙 (𝟙_ C) then Classical.choose h else 0

/-- The complex-valued Frobenius trace of an endomorphism `f : A ⟶ A`. -/
noncomputable def frobTrace {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] (A : C) [FrobeniusObj A] (f : A ⟶ A) : ℂ :=
  unitScalar (frobTraceEnd A f)

/-- A Frobenius algebra `A` is symmetric if its Frobenius trace is tracial. -/
def IsSymmetricFrobenius {C : Type*} [Category* C] [MonoidalCategory C]
    (A : C) [FrobeniusObj A] : Prop :=
  ∀ f g : A ⟶ A, frobTraceEnd A (f ≫ g) = frobTraceEnd A (g ≫ f)

/-- An object `A` is connected if `dim_ℂ Hom(𝟙_ C, A) = 1`. -/
def IsConnected {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] (A : C) : Prop :=
  Module.finrank ℂ (𝟙_ C ⟶ A) = 1

/-- A unitary symmetric Frobenius algebra (standard Q-system) in a dagger monoidal category. -/
class UnitaryFrobeniusObj {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerMonoidalCategory C] (A : C) extends FrobeniusObj A where
  comul_eq_dagger_mul : Δ[A] = DaggerMonoidalCategory.dagger μ[A]
  counit_eq_dagger_one : ε[A] = DaggerMonoidalCategory.dagger η[A]
  trace_comm : ∀ f g : A ⟶ A, frobTraceEnd A (f ≫ g) = frobTraceEnd A (g ≫ f)

/-- The standard partial order on idempotents in `A ⟶ A`: `p ≤ q ↔ p ≫ q = p ∧ q ≫ p = p`. -/
def IdemLE {C : Type*} [Category* C] {A : C} (p q : A ⟶ A) : Prop :=
  p ≫ q = p ∧ q ≫ p = p

/-- A unitary Frobenius subalgebra inclusion `i : B ⟶ A` (an isometric algebra morphism whose
dagger adjoint is a `B`-bimodule conditional expectation). -/
structure IsUnitaryFrobeniusSubalgebra {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerMonoidalCategory C] {B A : C} [UnitaryFrobeniusObj B] [UnitaryFrobeniusObj A]
    (i : B ⟶ A) : Prop where
  isometry : i ≫ DaggerMonoidalCategory.dagger i = 𝟙 B
  map_one : η[B] ≫ i = η[A]
  map_mul : μ[B] ≫ i = (i ⊗ₘ i) ≫ μ[A]
  left_condExp : (i ▷ A) ≫ μ[A] ≫ DaggerMonoidalCategory.dagger i =
    (B ◁ DaggerMonoidalCategory.dagger i) ≫ μ[B]
  right_condExp : (A ◁ i) ≫ μ[A] ≫ DaggerMonoidalCategory.dagger i =
    (DaggerMonoidalCategory.dagger i ▷ B) ≫ μ[B]

/-- A unitary biprojection in `End_C(A)`, corresponding to a unitary Frobenius subalgebra
via `p = i† ≫ i`. -/
structure IsUnitaryBiprojection {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerMonoidalCategory C] (A : C) [UnitaryFrobeniusObj A] (p : A ⟶ A) : Prop where
  idem : p ≫ p = p
  selfAdj : DaggerMonoidalCategory.dagger p = p
  unit : η[A] ≫ p = η[A]
  left_exchange : (p ▷ A) ≫ μ[A] ≫ p = (p ⊗ₘ p) ≫ μ[A]
  right_exchange : (A ◁ p) ≫ μ[A] ≫ p = (p ⊗ₘ p) ≫ μ[A]

/-- A general (non-unitary) biprojection in `End_C(A)` for a Frobenius algebra `A`. -/
structure IsBiprojection {C : Type*} [Category* C] [MonoidalCategory C]
    (A : C) [FrobeniusObj A] (p : A ⟶ A) : Prop where
  idem : p ≫ p = p
  unit : η[A] ≫ p = η[A]
  counit : p ≫ ε[A] = ε[A]
  left_exchange : (p ▷ A) ≫ μ[A] ≫ p = (p ⊗ₘ p) ≫ μ[A]
  right_exchange : (A ◁ p) ≫ μ[A] ≫ p = (p ⊗ₘ p) ≫ μ[A]
  left_coexchange : p ≫ Δ[A] ≫ (p ▷ A) = Δ[A] ≫ (p ⊗ₘ p)
  right_coexchange : p ≫ Δ[A] ≫ (A ◁ p) = Δ[A] ≫ (p ⊗ₘ p)

/-- **Watatani's theorem for tensor categories and its non-unitary relaxation**:
1. In any unitary tensor category over `ℂ`, a connected unitary symmetric Frobenius algebra `A`
   has only finitely many unitary biprojections (and hence finitely many unitary Frobenius
   subalgebras up to subobject equivalence), and they form a finite lattice (with bottom
   element, top element `𝟙 A`, and binary meets).
2. In any `ℂ`-linear monoidal category with simple unit (no dagger/unitary structure), for any
   connected symmetric Frobenius algebra `A` with `η[A] ≫ ε[A] ≠ 0` and finite-dimensional
   `End_C(A)`, any meet-closed family `S` of biprojections whose idempotent joins satisfy trace
   modularity and whose real span carries a positive-definite real Frobenius trace (with total
   positivity on idempotents) is finite. -/
theorem main :
    (∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
        [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C],
        Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) = 1 →
        ∀ (A : C) [UnitaryFrobeniusObj A] [FiniteDimensional ℂ (A ⟶ A)],
          IsConnected A →
          ({p : A ⟶ A | IsUnitaryBiprojection A p}.Finite ∧
           (∀ {B : C} [UnitaryFrobeniusObj B] (i : B ⟶ A),
              IsUnitaryFrobeniusSubalgebra i →
              IsUnitaryBiprojection A (DaggerMonoidalCategory.dagger i ≫ i)) ∧
           IsUnitaryBiprojection A (𝟙 A) ∧
           (∃ e₀ : A ⟶ A, IsUnitaryBiprojection A e₀ ∧
              ∀ p, IsUnitaryBiprojection A p → IdemLE e₀ p) ∧
           (∀ p q, IsUnitaryBiprojection A p → IsUnitaryBiprojection A q →
              ∃ s, IsUnitaryBiprojection A s ∧ IdemLE s p ∧ IdemLE s q ∧
                ∀ w, IsUnitaryBiprojection A w → IdemLE w p → IdemLE w q → IdemLE w s))) ∧
    (∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
        [MonoidalPreadditive C] [MonoidalLinear ℂ C],
        Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) = 1 →
        ∀ (A : C) [FrobeniusObj A] [FiniteDimensional ℂ (A ⟶ A)],
          IsConnected A →
          IsSymmetricFrobenius A →
          η[A] ≫ ε[A] ≠ 0 →
          ∀ (S : Set (A ⟶ A)),
            (∀ p ∈ S, IsBiprojection A p) →
            (∀ e : A ⟶ A, e ≫ e = e → e ≠ 0 →
              (frobTrace A e).im = 0 ∧ 0 < (frobTrace A e).re) →
            (∀ x ∈ Submodule.span ℝ S,
              (frobTrace A (x ≫ x)).im = 0 ∧ (x ≠ 0 → 0 < (frobTrace A (x ≫ x)).re)) →
            (∀ p ∈ S, ∀ q ∈ S,
              ∃ s ∈ S, IdemLE s p ∧ IdemLE s q ∧
                (∀ w ∈ S, IdemLE w p → IdemLE w q → IdemLE w s) ∧
                ∃ j : A ⟶ A, j ≫ j = j ∧ IdemLE p j ∧ IdemLE q j ∧
                  (∀ r : A ⟶ A, r ≫ r = r → IdemLE p r → IdemLE q r → IdemLE j r) ∧
                  frobTrace A j = frobTrace A p + frobTrace A q - frobTrace A s) →
            S.Finite) := by
  sorry

end OMA.S_mo_441136
