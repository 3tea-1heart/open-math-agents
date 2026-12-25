import Mathlib

/-!
# What is the spectral decomposition of L²(G(ℚ)\G(𝔸)) for compact quotient?

Source: https://mathoverflow.net/questions/272800
Credit: @SirMacke

The source takes `G` adjoint and anisotropic over `ℚ`, recalls the decomposition of
`L²(G(ℚ)\G(𝔸))` into the spaces `V_ρ` (`ρ` irreducible unitary, `V_ρ` a finite number of copies of
`ρ`), and asks how Arthur's description (A trace formula for reductive groups I, Duke 1978,
pp. 924-927) specialises to it when `G = P = M`:
1. how Arthur's `L²(G(ℚ)\G(𝔸))_ρ` depends on `ρ`;
2. whether `L²(G(ℚ)\G(𝔸))` is the completion of the space of the functions
   `∑_π ∑_ρ ∑_i ⟨F_π, φ_{π,ρ,i}⟩ φ_{π,ρ,i}`;
3. how this agrees with the direct sum of the cuspidal representations.

Answers, as stated in `main`:
1. Arthur's functions `ψ` are smooth, transform under `K_ℝ` by an irreducible `W`, and moreover
   `ψ`, as a function of `m ∈ M = G`, belongs to `V_ρ`. The source leaves out this last condition,
   which carries the dependence on `ρ`. The closed span of these `ψ` is `V_ρ`.
2. Yes: `L²` is the Hilbert sum of the `H_G(π)`, that is `F ↦ ∑_π F_π` is a unitary map from
   Arthur's `L̂_G` onto `L²`, and each `f` in `L²` is the sum of its expansion in the
   `φ_{π,ρ,i}`, for all orthonormal bases of the spaces `H_G(π)_ρ`.
3. `H_G(π) = V_π`; `H_G(π)_ρ` is `V_π` if `ρ ≅ π` and `0` otherwise. So the sum over `ρ` has one
   term, and the sum over `π` is the sum of the cuspidal representations.

Conventions.
* `G` is given by its Hopf algebra `H` over `ℚ`, of finite type; `G(A) = Hom_{ℚ-alg}(H, A)`.
  `G` is connected (`H` is geometrically integral), has trivial centre as a group scheme, and has no
  nontrivial homomorphism from `𝔾_m` (anisotropic) or from `𝔾_a`, over `ℚ`. In characteristic zero
  the last condition forces the unipotent radical to be trivial, and it holds for every anisotropic
  reductive group: so these are exactly the anisotropic adjoint groups. They have no proper
  parabolic subgroup over `ℚ`, so that every function in `L²` is cuspidal: `L² = L²_cusp`.
* `G(𝔸)` has the topology of pointwise convergence on `H`, which is that of a closed subset of `𝔸ⁿ`.
* `L²` is taken for any right invariant measure on `G(ℚ)\G(𝔸)` which is finite on compact sets.
* `K = K_ℝ K_f` with `K_ℝ` a maximal compact subgroup of `G(ℝ)` and `K_f` any open compact subgroup
  of the points over the finite adeles. Arthur's `K` is of this form.
* In the definition of `H⁰_G(π)` Arthur asks that `m ↦ φ(m x)` be a matrix coefficient of `π`. For
  `M = G` the function is invariant under `G(ℚ)`, and this means that `φ` generates a multiple of
  `π` under right translation, that is `φ ∈ V_π`. This is the reading used here.
-/

open MeasureTheory TopologicalSpace
open scoped TensorProduct ENNReal LaurentPolynomial

namespace OMA.S_mo_272800

noncomputable section

/-! ### Unitary representations -/

/-- A unitary representation of a topological group on a Hilbert space, strongly continuous. -/
structure URep (S : Type) [Group S] [TopologicalSpace S] where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  act : S →* (V ≃ₗᵢ[ℂ] V)
  cont : ∀ v : V, Continuous fun g => act g v

instance {S : Type} [Group S] [TopologicalSpace S] (σ : URep S) : NormedAddCommGroup σ.V := σ.normed
instance {S : Type} [Group S] [TopologicalSpace S] (σ : URep S) : InnerProductSpace ℂ σ.V := σ.inner
instance {S : Type} [Group S] [TopologicalSpace S] (σ : URep S) : CompleteSpace σ.V := σ.complete

section Rep

variable {S : Type} [Group S] [TopologicalSpace S]

/-- `σ` is irreducible: nonzero, without proper nonzero closed invariant subspace. -/
def URep.Irreducible (σ : URep S) : Prop :=
  Nontrivial σ.V ∧ ∀ E : Submodule ℂ σ.V, IsClosed (E : Set σ.V) →
    (∀ g, ∀ v ∈ E, σ.act g v ∈ E) → E = ⊥ ∨ E = ⊤

/-- Unitary equivalence. -/
def URep.Equivalent (σ τ : URep S) : Prop :=
  ∃ e : σ.V ≃ₗᵢ[ℂ] τ.V, ∀ g v, e (σ.act g v) = τ.act g (e v)

end Rep

/-! ### Functions on `Γ\S` -/

section Quotient

variable {S : Type} [Group S] [TopologicalSpace S] (Γ : Subgroup S)

/-- The space `Γ\S` of the cosets `Γ g`, with the quotient topology and its Borel sets. -/
abbrev Quo : Type := Quotient (QuotientGroup.rightRel Γ)

instance : MeasurableSpace (Quo Γ) := borel _

/-- Right translation `Γ x ↦ Γ x g` of `Γ\S`. -/
def rt (g : S) : Quo Γ → Quo Γ :=
  Quotient.map (· * g) fun a b h => by
    have h' := QuotientGroup.rightRel_apply.1 h
    exact QuotientGroup.rightRel_apply.2 (by simpa [mul_assoc] using h')

variable (μ : Measure (Quo Γ)) (hμ : ∀ g, MeasurePreserving (rt Γ g) μ μ)

/-- The right regular representation on `L²(Γ\S)`: `(R g f)(x) = f(x g)`. -/
def R (g : S) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (rt Γ g) (hμ g)

/-- The bounded linear maps `ρ → L²(Γ\S)` which commute with `S`. -/
def homs (ρ : URep S) : Submodule ℂ (ρ.V →L[ℂ] Lp ℂ 2 μ) where
  carrier := {T | ∀ g v, T (ρ.act g v) = R Γ μ hμ g (T v)}
  add_mem' := by intro a b ha hb g v; simp [ha g v, hb g v]
  zero_mem' := by intro g v; simp
  smul_mem' := by intro c a ha g v; simp [ha g v]

/-- `V_ρ`: the closed subspace of `L²(Γ\S)` spanned by all copies of `ρ`. -/
def isotypic (ρ : URep S) : Submodule ℂ (Lp ℂ 2 μ) :=
  (⨆ T ∈ homs Γ μ hμ ρ, LinearMap.range (T : ρ.V →ₗ[ℂ] Lp ℂ 2 μ)).topologicalClosure

/-- The complex function `φ` on `Γ\S` is `K`-finite: its right translates by `K` span a finite
dimensional space. -/
def KFinite (K : Subgroup S) (φ : Quo Γ → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => φ ∘ rt Γ k))

/-- `ψ` transforms under the subgroup `C` according to the representation `W` of `C`: it is a sum of
values of `C`-equivariant linear maps from `W` to the functions on `Γ\S`. -/
def TransformsBy (C : Subgroup S) (W : URep C) (ψ : Quo Γ → ℂ) : Prop :=
  ψ ∈ ⨆ T ∈ {T : W.V →ₗ[ℂ] (Quo Γ → ℂ) | ∀ (c : C) (w : W.V), T (W.act c w) = T w ∘ rt Γ c},
    LinearMap.range T

/-- `φ` is smooth, where `fin` is the subgroup of the points over the finite adeles and `arch`
that of the points over `ℝ`: it is right invariant under a neighbourhood of `1` in `fin`, and it has
continuous derivatives of all orders along the one-parameter subgroups of `arch`. -/
def Smooth (arch fin : Subgroup S) (φ : Quo Γ → ℂ) : Prop :=
  (∃ O : Set S, IsOpen O ∧ 1 ∈ O ∧ ∀ u ∈ O, u ∈ fin → φ ∘ rt Γ u = φ) ∧
  ∃ D : Set (Quo Γ → ℂ), φ ∈ D ∧ ∀ h ∈ D, Continuous h ∧
    ∀ c : ℝ → S, Continuous c → (∀ s t, c (s + t) = c s * c t) → (∀ t, c t ∈ arch) →
      ∃ h' ∈ D, ∀ x, HasDerivAt (fun t => h (rt Γ (c t) x)) (h' x) 0

/-- Arthur's `L²(G(ℚ)\G(𝔸))_ρ`: the closed span of the smooth `ψ` which transform under `K_ℝ`
according to some irreducible `W` and which, as functions of `m`, belong to `V_ρ`. -/
def arthurL2 (arch fin Kr : Subgroup S) (ρ : URep S) : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {f : Lp ℂ 2 μ | ∃ ψ : Quo Γ → ℂ, Smooth Γ arch fin ψ ∧
    (∃ W : URep Kr, W.Irreducible ∧ TransformsBy Γ Kr W ψ) ∧
    f =ᵐ[μ] ψ ∧ ∀ x, R Γ μ hμ x f ∈ isotypic Γ μ hμ ρ}).topologicalClosure

/-- Arthur's `H_G(π)`: the completion, that is the closure in `L²`, of the space `H⁰_G(π)` of the
smooth right `K`-finite functions `φ` which generate a multiple of `π`. -/
def arthurH (arch fin K : Subgroup S) (π : URep S) : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {f : Lp ℂ 2 μ | ∃ φ : Quo Γ → ℂ, Smooth Γ arch fin φ ∧ KFinite Γ K φ ∧
    f =ᵐ[μ] φ ∧ ∀ x, R Γ μ hμ x f ∈ isotypic Γ μ hμ π}).topologicalClosure

/-- Arthur's `H_G(π)_ρ`: the `φ` in `H_G(π)` such that for all `x` the function `m ↦ φ(m x)` belongs
to `V_ρ`. -/
def arthurHr (arch fin K : Subgroup S) (π ρ : URep S) : Submodule ℂ (Lp ℂ 2 μ) :=
  arthurH Γ μ hμ arch fin K π ⊓
    ⨅ x, (isotypic Γ μ hμ ρ).comap (R Γ μ hμ x).toLinearMap

end Quotient

/-! ### The group -/

/-- The adele ring of `ℚ`. -/
abbrev Ad : Type := NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ

section Group

variable (H : Type) [CommRing H] [HopfAlgebra ℚ H]

/-- `G(A)`, the group of the `ℚ`-algebra homomorphisms `H → A` under convolution. -/
abbrev Pt (A : Type) [CommRing A] [Algebra ℚ A] : Type := WithConv (H →ₐ[ℚ] A)

/-- `G(A)` is a group: the product is Mathlib's convolution product, `g⁻¹` is `g` composed with the
antipode. -/
instance (A : Type) [CommRing A] [Algebra ℚ A] : Group (Pt H A) :=
  { (inferInstance : Monoid (Pt H A)) with
    inv := fun g => WithConv.toConv (g.ofConv.comp (HopfAlgebra.antipodeAlgHom ℚ H))
    inv_mul_cancel := fun g => by
      apply WithConv.ofConv_injective
      ext h
      have key := congrArg g.ofConv (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℚ) h)
      rw [AlgHom.commutes] at key
      refine (AlgHom.convMul_apply _ _ h).trans (Eq.trans ?_ key)
      generalize Coalgebra.comul (R := ℚ) h = z
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp }

/-- The map `G(A) → G(B)` given by `f : A → B`. -/
def Pt.map {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (g : Pt H A) : Pt H B := WithConv.toConv (f.comp g.ofConv)

/-- The topology of `G(𝔸)`: pointwise convergence on `H`. -/
instance : TopologicalSpace (Pt H Ad) :=
  TopologicalSpace.induced (fun g (h : H) => g.ofConv h) inferInstance

/-- `G` is an adjoint group which is anisotropic over `ℚ`. -/
structure IsAnisotropicAdjoint : Prop where
  finiteType : Algebra.FiniteType ℚ H
  connected : IsDomain (AlgebraicClosure ℚ ⊗[ℚ] H)
  centre : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (z : Pt H A),
    (∀ (B : Type) [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (g : Pt H B),
      Pt.map H f z * g = g * Pt.map H f z) → z = 1
  noGm : ∀ (c : H →ₐc[ℚ] ℚ[T;T⁻¹]) (h : H), c h = algebraMap ℚ _ (Coalgebra.counit (R := ℚ) h)
  noGa : ∀ (c : H →ₐc[ℚ] SymmetricAlgebra ℚ ℚ) (h : H),
    c h = algebraMap ℚ _ (Coalgebra.counit (R := ℚ) h)

/-- `G(ℚ)` as a subgroup of `G(𝔸)`: the points with values in the principal adeles.
(This set and the two sets below are already closed under the group operations.) -/
def ratPts : Subgroup (Pt H Ad) :=
  Subgroup.closure (Set.range (Pt.map H (Algebra.ofId ℚ Ad)))

/-- `G(ℝ)` as a subgroup of `G(𝔸)`: the points with trivial finite component. -/
def archPts : Subgroup (Pt H Ad) :=
  Subgroup.closure {g | ∀ h, (g.ofConv h).2 = (algebraMap ℚ Ad (Coalgebra.counit (R := ℚ) h)).2}

/-- The points over the finite adeles as a subgroup of `G(𝔸)`: trivial real component. -/
def finPts : Subgroup (Pt H Ad) :=
  Subgroup.closure {g | ∀ h, (g.ofConv h).1 = (algebraMap ℚ Ad (Coalgebra.counit (R := ℚ) h)).1}

end Group

theorem main :
    ∀ (H : Type) [CommRing H] [HopfAlgebra ℚ H], IsAnisotropicAdjoint H →
    ∀ (μ : Measure (Quo (ratPts H))) [IsFiniteMeasureOnCompacts μ]
      (hμ : ∀ g, MeasurePreserving (rt (ratPts H) g) μ μ)
      (Kr Kf : Subgroup (Pt H Ad)),
      -- `K_ℝ` is a maximal compact subgroup of `G(ℝ)`
      Kr ≤ archPts H → IsCompact (Kr : Set (Pt H Ad)) →
      (∀ C : Subgroup (Pt H Ad), C ≤ archPts H → IsCompact (C : Set (Pt H Ad)) → Kr ≤ C → C = Kr) →
      -- `K_f` is an open compact subgroup of the points over the finite adeles
      Kf ≤ finPts H → IsCompact (Kf : Set (Pt H Ad)) →
      (∃ O : Set (Pt H Ad), IsOpen O ∧ 1 ∈ O ∧ ∀ u ∈ O, u ∈ finPts H → u ∈ Kf) →
      -- each `V_ρ` is a finite number of copies of `ρ`
      (∀ ρ : URep (Pt H Ad), ρ.Irreducible →
        FiniteDimensional ℂ (homs (ratPts H) μ hμ ρ)) ∧
      -- 1. Arthur's `L²(G(ℚ)\G(𝔸))_ρ` is `V_ρ`
      (∀ ρ : URep (Pt H Ad), ρ.Irreducible →
        arthurL2 (ratPts H) μ hμ (archPts H) (finPts H) Kr ρ = isotypic (ratPts H) μ hμ ρ) ∧
      -- 3. `H_G(π)` is `V_π`, and `H_G(π)_ρ` is `V_π` or `0`
      (∀ π : URep (Pt H Ad), π.Irreducible →
        arthurH (ratPts H) μ hμ (archPts H) (finPts H) (Kr ⊔ Kf) π = isotypic (ratPts H) μ hμ π) ∧
      (∀ π ρ : URep (Pt H Ad), π.Irreducible → ρ.Irreducible →
        (π.Equivalent ρ → arthurHr (ratPts H) μ hμ (archPts H) (finPts H) (Kr ⊔ Kf) π ρ =
          isotypic (ratPts H) μ hμ π) ∧
        (¬ π.Equivalent ρ → arthurHr (ratPts H) μ hμ (archPts H) (finPts H) (Kr ⊔ Kf) π ρ = ⊥)) ∧
      -- 2. for every set of representatives of the classes of irreducible unitary representations
      (∀ (I : Type 1) (π : I → URep (Pt H Ad)), (∀ i, (π i).Irreducible) →
        (∀ i j, (π i).Equivalent (π j) → i = j) →
        (∀ ρ : URep (Pt H Ad), ρ.Irreducible → ∃ i, (π i).Equivalent ρ) →
        -- `F ↦ ∑_π F_π` is a unitary map of the Hilbert sum of the `H_G(π)` onto `L²`
        IsHilbertSum ℂ
          (fun i => arthurH (ratPts H) μ hμ (archPts H) (finPts H) (Kr ⊔ Kf) (π i))
          (fun i => (arthurH (ratPts H) μ hμ (archPts H) (finPts H) (Kr ⊔ Kf) (π i)).subtypeₗᵢ) ∧
        -- and every `f` in `L²` is the sum of its expansion in the `φ_{π,ρ,i}`
        ∀ (B : I → I → Type) (φ : ∀ i j, HilbertBasis (B i j) ℂ
            (arthurHr (ratPts H) μ hμ (archPts H) (finPts H) (Kr ⊔ Kf) (π i) (π j)))
          (f : Lp ℂ 2 μ),
          HasSum (fun b : Σ i, Σ j, B i j =>
            inner ℂ (φ b.1 b.2.1 b.2.2 : Lp ℂ 2 μ) f • (φ b.1 b.2.1 b.2.2 : Lp ℂ 2 μ)) f) := by
  sorry

end

end OMA.S_mo_272800
