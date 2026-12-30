-- corrects: mo-322350
import Mathlib

/-!
# Homogeneity of the projectivisation of a homogeneous vector bundle

Source: https://mathoverflow.net/questions/322350
Credit: @yhay81

The source takes a homogeneous complex vector bundle `E = (G × V)/∼` over `G/K`, where
`(gk, v) ∼ (g, φ(k) v)`, puts `ℙ(E) = (E ∖ 0)/ℂ*`, and calls `ℙ(E)` homogeneous when `G` acts
transitively on it. It asks:

* Question 1: when is `ℙ(E)` homogeneous? Transitivity of `K` on `V` seems sufficient; is it
  equivalent?
* Question 2: when is `ℙ(T*M)` homogeneous, for `M = G/K` compact Kähler homogeneous? Is it, for
  example, for every compact Hermitian symmetric space, and is irreducibility of `φ` then not only
  necessary but also sufficient?

The theorem below says:

* for every group `G`, subgroup `K` and complex representation `φ` of `K` on `V`: `ℙ(E)` is
  homogeneous if and only if `K` permutes the lines of `V` transitively. Transitivity of `K` on
  `V ∖ {0}` is sufficient, and (for `V ≠ 0`) irreducibility of `φ` is necessary;
* for the complex Grassmannians `M = U(p+q)/(U(p) × U(q))`, `p, q ≥ 1`, with `E = T*M`: `φ` is always
  irreducible, but `ℙ(T*M)` is homogeneous if and only if `p = 1` or `q = 1`. Moreover `K` is never
  transitive on `V ∖ {0}`.

So transitivity on `V ∖ {0}` is not equivalent to homogeneity (take `p = 1`, a projective space),
and for compact Hermitian symmetric spaces irreducibility is not sufficient (take `p = q = 2`).

What was wrong before: the former edition demanded that `K` be transitive on all of `V`, zero vector
included, which forces `V = 0`; it did not treat Question 2.

Conventions. No topology is used, since the source defines homogeneity by transitivity of the action.
`Transitive on V` is read as transitive on the nonzero vectors, because `0` is fixed; if it is read as
transitive on the lines of `V`, the first clause says that the equivalence holds. The tangent space of the
Grassmannian at the base point is `𝔲(p+q)/(𝔲(p) × 𝔲(q))` with the adjoint action of `K`, as in the
source's example; it is identified with the complex `p × q` matrices by taking the upper right block,
and this gives its complex structure. `T*M` is the complex dual.

Not treated: a list of all compact Kähler homogeneous `M` with `ℙ(T*M)` homogeneous. For these the
theorem only gives the general criterion.

The answer of abx on the source page gives a different example, `Sp(V)` acting on the projective space
of `V`; abx agrees in a comment that this is not its standard presentation as a Hermitian symmetric
space.
-/

namespace OMA.S_mo_322350_c2

section Bundle

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {K : Subgroup G}

/-- The relation `(gk, v) ∼ (g, φ(k) v)` on `G × V`. -/
def bundleSetoid (φ : Representation ℂ K V) : Setoid (G × V) where
  r x y := ∃ k : K, x.1 = y.1 * k ∧ y.2 = φ k x.2
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := by
        rintro x y ⟨k, h1, h2⟩
        exact ⟨k⁻¹, by simp [h1], by simp [h2]⟩
      trans := by
        rintro x y z ⟨k, h1, h2⟩ ⟨l, h3, h4⟩
        exact ⟨l * k, by simp [h1, h3, mul_assoc], by simp [h2, h4]⟩ }

/-- The homogeneous vector bundle `E = (G × V)/∼` over `G/K`. -/
def Bundle (φ : Representation ℂ K V) : Type _ := Quotient (bundleSetoid φ)

/-- The class of `(g, v)` in `E`. -/
def Bundle.mk (φ : Representation ℂ K V) (g : G) (v : V) : Bundle φ :=
  Quotient.mk (bundleSetoid φ) (g, v)

/-- The action of `G` on `E`: `h • [g, v] = [h g, v]`. -/
def Bundle.act {φ : Representation ℂ K V} (h : G) : Bundle φ → Bundle φ :=
  Quotient.map (fun x => (h * x.1, x.2)) (by
    rintro x y ⟨k, h1, h2⟩
    exact ⟨k, by simp [h1, mul_assoc], h2⟩)

/-- Scalar multiplication in the fibres of `E`: `c • [g, v] = [g, c v]`. -/
def Bundle.scale {φ : Representation ℂ K V} (c : ℂˣ) : Bundle φ → Bundle φ :=
  Quotient.map (fun x => (x.1, c • x.2)) (by
    rintro x y ⟨k, h1, h2⟩
    exact ⟨k, h1, by simp [h2, Units.smul_def]⟩)

/-- The complement `E ∖ 0` of the zero section. -/
def Bundle.Nonzero (φ : Representation ℂ K V) : Type _ :=
  {e : Bundle φ // ∀ g : G, e ≠ Bundle.mk φ g 0}

/-- Two points of `E ∖ 0` are identified when they differ by a scalar in `ℂ*`. -/
def projSetoid (φ : Representation ℂ K V) : Setoid (Bundle.Nonzero φ) where
  r x y := ∃ c : ℂˣ, x.1.scale c = y.1
  iseqv :=
    { refl := by
        rintro ⟨⟨x⟩, hx⟩
        exact ⟨1, congrArg (Quotient.mk (bundleSetoid φ)) (by simp)⟩
      symm := by
        rintro ⟨⟨x⟩, hx⟩ ⟨y, hy⟩ ⟨c, h⟩
        replace h : _ = y := h
        subst h
        refine ⟨c⁻¹, ?_⟩
        exact congrArg (Quotient.mk (bundleSetoid φ)) (by simp)
      trans := by
        rintro ⟨⟨x⟩, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨c, h⟩ ⟨d, h'⟩
        replace h : _ = y := h
        subst h
        replace h' : _ = z := h'
        subst h'
        refine ⟨d * c, ?_⟩
        exact congrArg (Quotient.mk (bundleSetoid φ)) (by simp [mul_smul]) }

/-- The projectivisation `ℙ(E) = (E ∖ 0)/ℂ*`. -/
def ProjBundle (φ : Representation ℂ K V) : Type _ := Quotient (projSetoid φ)

/-- The action of `G` on `ℙ(E)` induced by its action on `E`. -/
def ProjBundle.act {φ : Representation ℂ K V} (h : G) : ProjBundle φ → ProjBundle φ :=
  Quotient.map
    (fun x => ⟨x.1.act h, by
      obtain ⟨⟨x⟩, hx⟩ := x
      intro g hg
      obtain ⟨k, h1, h2⟩ := Quotient.exact hg
      exact hx (h⁻¹ * g) (Quotient.sound ⟨k, by
        change h * x.1 = g * k at h1
        change x.1 = h⁻¹ * g * k
        rw [mul_assoc, ← h1, inv_mul_cancel_left], h2⟩)⟩)
    (by
      rintro ⟨⟨x⟩, hx⟩ ⟨y, hy⟩ ⟨c, h'⟩
      replace h' : _ = y := h'
      subst h'
      exact ⟨c, rfl⟩)

/-- `ℙ(E)` is `G`-homogeneous: the action of `G` on `ℙ(E)` is transitive. -/
def IsHomogeneous (φ : Representation ℂ K V) : Prop :=
  ∀ x y : ProjBundle φ, ∃ g : G, x.act g = y

/-- `K` acts transitively on the lines of `V`, that is, on `ℙ(V)`. -/
def TransitiveOnLines (φ : Representation ℂ K V) : Prop :=
  ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ (k : K) (c : ℂˣ), φ k v = c • w

/-- `K` acts transitively on the nonzero vectors of `V`. -/
def TransitiveOnNonzero (φ : Representation ℂ K V) : Prop :=
  ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ k : K, φ k v = w

end Bundle

section Grassmannian

open Matrix

variable (p q : ℕ)

/-- The subgroup `U(p) × U(q)` of block diagonal matrices in `U(p+q)`. -/
def blockUnitary : Subgroup (unitaryGroup (Fin p ⊕ Fin q) ℂ) where
  carrier := {g | g.1.toBlocks₁₂ = 0 ∧ g.1.toBlocks₂₁ = 0}
  one_mem' := by
    constructor <;> ext i j <;> simp [toBlocks₁₂, toBlocks₂₁]
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    have ha := fromBlocks_toBlocks a.1
    have hb := fromBlocks_toBlocks b.1
    rw [h1, h2] at ha
    rw [h3, h4] at hb
    constructor <;> rw [UnitaryGroup.mul_val, ← ha, ← hb, fromBlocks_multiply] <;> simp
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    have ha := fromBlocks_toBlocks a.1
    rw [h1, h2] at ha
    constructor <;> rw [UnitaryGroup.inv_val, ← ha, star_eq_conjTranspose,
      fromBlocks_conjTranspose] <;> simp

/-- The skew-Hermitian matrix in `𝔲(p+q)` with upper right block `X` and zero diagonal blocks. It
represents a class in `𝔲(p+q)/(𝔲(p) × 𝔲(q))`. -/
def offDiag {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  fromBlocks 0 X (-Xᴴ) 0

/-- The isotropy representation of `U(p) × U(q)` on the tangent space of the Grassmannian: the
adjoint action `Y ↦ k Y k⁻¹` on `𝔲(p+q)/(𝔲(p) × 𝔲(q))`, read off in the upper right block. -/
def tangentRep : Representation ℂ (blockUnitary p q) (Matrix (Fin p) (Fin q) ℂ) where
  toFun k :=
    { toFun := fun X => (k.1.1 * offDiag X * (k.1⁻¹).1).toBlocks₁₂
      map_add' := by
        intro X Y
        obtain ⟨⟨k, hk⟩, h1, h2⟩ := k
        obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, k = fromBlocks A B C D :=
          ⟨_, _, _, _, (fromBlocks_toBlocks k).symm⟩
        simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h1 h2
        subst h1 h2
        simp [offDiag, UnitaryGroup.inv_val, star_eq_conjTranspose, fromBlocks_conjTranspose,
          fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c X
        obtain ⟨⟨k, hk⟩, h1, h2⟩ := k
        obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, k = fromBlocks A B C D :=
          ⟨_, _, _, _, (fromBlocks_toBlocks k).symm⟩
        simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h1 h2
        subst h1 h2
        simp [offDiag, UnitaryGroup.inv_val, star_eq_conjTranspose, fromBlocks_conjTranspose,
          fromBlocks_multiply] }
  map_one' := by
    ext X i j
    simp [offDiag]
  map_mul' := by
    intro k l
    refine LinearMap.ext fun X => ?_
    obtain ⟨⟨k, hk⟩, h1, h2⟩ := k
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, k = fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks k).symm⟩
    obtain ⟨⟨l, hl⟩, h3, h4⟩ := l
    obtain ⟨A', B', C', D', rfl⟩ : ∃ A B C D, l = fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks l).symm⟩
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h1 h2 h3 h4
    subst h1 h2 h3 h4
    simp [offDiag, UnitaryGroup.inv_val, star_eq_conjTranspose,
      fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_assoc]

/-- The representation defining `T*M` for the Grassmannian `M = U(p+q)/(U(p) × U(q))`. -/
def cotangentRep : Representation ℂ (blockUnitary p q) (Module.Dual ℂ (Matrix (Fin p) (Fin q) ℂ)) :=
  (tangentRep p q).dual

end Grassmannian

theorem main :
    (∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (K : Subgroup G)
      (φ : Representation ℂ K V),
        (IsHomogeneous φ ↔ TransitiveOnLines φ) ∧
        (TransitiveOnNonzero φ → IsHomogeneous φ) ∧
        (Nontrivial V → IsHomogeneous φ → φ.IsIrreducible)) ∧
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
        (cotangentRep p q).IsIrreducible ∧
        (IsHomogeneous (cotangentRep p q) ↔ p = 1 ∨ q = 1) ∧
        ¬ TransitiveOnNonzero (cotangentRep p q)) := by
  sorry

end OMA.S_mo_322350_c2
