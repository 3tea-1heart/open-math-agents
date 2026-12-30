-- corrects: mo-226832
import Mathlib

/-!
# The integral Steenrod squares satisfy the Adem relations with the sum over odd `c`

Source: https://mathoverflow.net/questions/226832
Credit: @yhay81

The question. For odd `a` one defines the integral refinement `Sq_ℤ^a = β Sq^(a-1) ρ₂` of the
Steenrod square `Sq^a`, where `ρ₂` is reduction mod 2 and `β` is the Bockstein of
`0 → ℤ → ℤ → ℤ/2 → 0` (first map: multiplication by 2). Do these operations satisfy
`Sq_ℤ^a Sq_ℤ^b = ∑_{c odd} binom(b - c - 1, a - 2c) Sq_ℤ^(a+b-c) Sq_ℤ^c` ?

The answer is yes, and this is what is stated here: for every topological space `X`, all odd
`a`, `b` in the range `a < 2b` of the Adem relations, and every degree `n`, as an equality of
homomorphisms `H^n(X; ℤ) → H^(n+a+b)(X; ℤ)`.

What was wrong with the former edition: it stated only a side remark of the source (that
`binom(b - c - 1, a - 2c)` is even for odd `a`, `b` and even `c`), and nothing about cohomology
operations.

What is defined and what is assumed.
* `H X A n` is singular cohomology: the cohomology of the complex of all functions from the
  singular simplices of `X` to `A`, with the alternating sum of the cofaces as differential.
* `rho X n` is induced by the reduction `ℤ → ℤ/2`, and `beta X i j` is the connecting
  homomorphism of the short exact sequence of cochain complexes
  `0 → C(X; ℤ) → C(X; ℤ) → C(X; ℤ/2) → 0`. It is meaningful for `j = i + 1`, and it is put equal
  to `0` for all other pairs `(i, j)`, as is done for the differentials of a complex in Mathlib.
* Mathlib has no Steenrod squares. The standard facts about them that are needed are therefore the
  hypotheses on a family `Sq` (structure `IsSteenrod`): the mod 2 Adem relations, which the source
  recalls as well known; `Sq^1 = ρ₂ β`, which is the case `a = 1` of the formula
  `ρ₂ β Sq^(a-1) = Sq^a` (odd `a`) recalled in the source; and the standard axiom that `Sq^0` is
  the identity, which the source uses tacitly. (The formula for the other odd `a` is not assumed;
  it follows from these.) Here `Sq i m n` stands
  for `Sq^i : H^m(X; ℤ/2) → H^n(X; ℤ/2)`; it is meaningful only for `n = m + i`, and nothing is
  assumed or used about other values of `n`. The classical Steenrod squares form such a family, so
  the theorem applies to them. Naturality, the Cartan formula and the values of `Sq^i` in low
  degrees are not needed, hence not assumed.

Conventions. Composition `f ≫ g` means first `f`, then `g`, so `Sq^a Sq^b` is
`Sq b _ _ ≫ Sq a _ _`. In the Adem relations `0 < a < 2b` and the summation index satisfies
`0 ≤ c ≤ a / 2`, hence `c < b`, and the subtractions of natural numbers in the statement are the
integer ones. For `a = 1` there is no odd `c` in the range, and the relation says
`Sq_ℤ^1 Sq_ℤ^b = 0`.

Where the argument comes from. Mark Grant suggests in a comment to write
`Sq_ℤ^a Sq_ℤ^b = β Sq^(a-1) Sq^b ρ₂` and to apply the Adem relation to `Sq^(a-1) Sq^b`. Sebastian
Goette remarks in another comment that `β` takes values in 2-torsion classes, so that only the
parity of the binomial coefficients matters; the asker (Daniel Grady) agrees, and expects the
formula to hold. We fill in the remaining details: the terms with even `c` vanish because `Sq^e`
followed by `β` is zero for odd `e`, the terms with odd `c` are `Sq_ℤ^(a+b-c) Sq_ℤ^c`, and
`binom(b - c - 1, a - 1 - 2c)` has the parity of `binom(b - c - 1, a - 2c)`.
-/

namespace OMA.S_mo_226832_c2

open CategoryTheory AlgebraicTopology

/-- The functor `S ↦ (S → A)`: all functions from the set `S` to the abelian group `A`. -/
def functions (A : AddCommGrpCat.{0}) : (Type)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj S := AddCommGrpCat.of (S.unop → A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g x => g (f.unop x), map_zero' := rfl, map_add' := fun _ _ => rfl }

/-- A homomorphism `φ : A → B` acts on functions by `g ↦ φ ∘ g`. -/
def functionsMap {A B : AddCommGrpCat.{0}} (φ : A ⟶ B) : functions A ⟶ functions B where
  app S := AddCommGrpCat.ofHom
    { toFun := fun g x => φ (g x), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }

/-- The singular cochain complex `C(X; A)`: in degree `n` the functions from the singular
`n`-simplices of `X` to `A`, with differential the alternating sum of the cofaces. -/
noncomputable def cochains (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  (alternatingCofaceMapComplex AddCommGrpCat.{0}).obj ((TopCat.toSSet.obj X).rightOp ⋙ functions A)

/-- The map `C(X; A) → C(X; B)` induced by a homomorphism `A → B` of coefficients. -/
noncomputable def cochainsMap (X : TopCat.{0}) {A B : AddCommGrpCat.{0}} (φ : A ⟶ B) :
    cochains X A ⟶ cochains X B :=
  (alternatingCofaceMapComplex AddCommGrpCat.{0}).map
    (Functor.whiskerLeft (TopCat.toSSet.obj X).rightOp (functionsMap φ))

/-- The coefficient group `ℤ`. -/
noncomputable abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- The coefficient group `ℤ/2`. -/
noncomputable abbrev F2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

/-- Multiplication by 2 on `ℤ`. -/
noncomputable def two : Z ⟶ Z := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft 2)

/-- Reduction mod 2, `ℤ → ℤ/2`. -/
noncomputable def red : Z ⟶ F2 := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))

/-- The sequence of complexes `C(X; ℤ) → C(X; ℤ) → C(X; ℤ/2)`, multiplication by 2 followed by
reduction mod 2. -/
noncomputable def coefficientSequence (X : TopCat.{0}) :
    ShortComplex (CochainComplex AddCommGrpCat.{0} ℕ) :=
  ShortComplex.mk (cochainsMap X two) (cochainsMap X red) (by
    ext n g
    funext x
    change ((2 * (g x : ℤ) : ℤ) : ZMod 2) = 0
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul])

/-- Singular cohomology `H^n(X; A)`. -/
noncomputable abbrev H (X : TopCat.{0}) (A : AddCommGrpCat.{0}) (n : ℕ) : AddCommGrpCat.{0} :=
  (cochains X A).homology n

/-- Reduction mod 2 in cohomology, `ρ₂ : H^n(X; ℤ) → H^n(X; ℤ/2)`. -/
noncomputable def rho (X : TopCat.{0}) (n : ℕ) : H X Z n ⟶ H X F2 n :=
  HomologicalComplex.homologyMap (cochainsMap X red) n

/-- The integral Bockstein `β : H^i(X; ℤ/2) → H^j(X; ℤ)` for `j = i + 1`: the connecting
homomorphism of the short exact sequence `coefficientSequence X` (exactness is proved inside the
definition). For `j ≠ i + 1` it is `0` by convention. -/
noncomputable def beta (X : TopCat.{0}) (i j : ℕ) : H X F2 i ⟶ H X Z j :=
  if h : i + 1 = j then
    ShortComplex.ShortExact.δ (S := coefficientSequence X) (by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
      · rw [ShortComplex.ab_exact_iff]
        intro g hg
        have hg' : ∀ x, ((g x : ℤ) : ZMod 2) = 0 := fun x => congrFun hg x
        refine ⟨fun x => (g x : ℤ) / 2, ?_⟩
        funext x
        change 2 * ((g x : ℤ) / 2) = g x
        exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd (g x) 2).1 (hg' x))
      · rw [AddCommGrpCat.mono_iff_injective]
        intro f g h
        funext x
        have : 2 * (f x : ℤ) = 2 * g x := congrFun h x
        exact mul_left_cancel₀ two_ne_zero this
      · rw [AddCommGrpCat.epi_iff_surjective]
        intro g
        choose f hf using fun x => ZMod.intCast_surjective (n := 2) (g x)
        exact ⟨f, funext hf⟩) i j (by simpa using h)
  else 0

/-- The standard facts about the Steenrod squares on `H^*(X; ℤ/2)` that are assumed:
`Sq^0 = 1`, `Sq^1 = ρ₂ β`, and the Adem relations
`Sq^a Sq^b = ∑_c binom(b - c - 1, a - 2c) Sq^(a+b-c) Sq^c` for `0 < a < 2b`.
Here `Sq i m n` is `Sq^i : H^m → H^n`, meaningful for `n = m + i` only. -/
structure IsSteenrod (X : TopCat.{0}) (Sq : ∀ _ m n : ℕ, H X F2 m ⟶ H X F2 n) : Prop where
  zero : ∀ n, Sq 0 n n = 𝟙 _
  one : ∀ n, Sq 1 n (n + 1) = beta X n (n + 1) ≫ rho X (n + 1)
  adem : ∀ a b n : ℕ, 0 < a → a < 2 * b →
    Sq b n (n + b) ≫ Sq a (n + b) (n + b + a) =
      ∑ c ∈ Finset.range (a / 2 + 1), (b - c - 1).choose (a - 2 * c) •
        (Sq c n (n + c) ≫ Sq (a + b - c) (n + c) (n + b + a))

/-- The integral Steenrod square `Sq_ℤ^a = β Sq^(a-1) ρ₂ : H^m(X; ℤ) → H^n(X; ℤ)`, for odd `a`
and `n = m + a`. -/
noncomputable def SqZ (X : TopCat.{0}) (Sq : ∀ _ m n : ℕ, H X F2 m ⟶ H X F2 n) (a m n : ℕ) :
    H X Z m ⟶ H X Z n :=
  rho X m ≫ Sq (a - 1) m (n - 1) ≫ beta X (n - 1) n

/-- The integral Steenrod squares satisfy the Adem relations with the sum over odd `c`:
`Sq_ℤ^a Sq_ℤ^b = ∑_{c odd} binom(b - c - 1, a - 2c) Sq_ℤ^(a+b-c) Sq_ℤ^c` for odd `a`, `b` with
`a < 2b`. -/
theorem main :
    ∀ (X : TopCat.{0}) (Sq : ∀ _ m n : ℕ, H X F2 m ⟶ H X F2 n), IsSteenrod X Sq →
      ∀ a b n : ℕ, Odd a → Odd b → a < 2 * b →
        SqZ X Sq b n (n + b) ≫ SqZ X Sq a (n + b) (n + b + a) =
          ∑ c ∈ (Finset.range (a / 2 + 1)).filter Odd, (b - c - 1).choose (a - 2 * c) •
            (SqZ X Sq c n (n + c) ≫ SqZ X Sq (a + b - c) (n + c) (n + b + a)) := by
  sorry

end OMA.S_mo_226832_c2
