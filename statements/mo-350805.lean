import Mathlib

/-!
# Minimal extension of local systems

Source: https://mathoverflow.net/questions/350805
Credit: @SirMacke

The source: `M` is a complex manifold of dimension `2`, `D ⊂ M` a connected simple normal crossings
divisor, `L` a local system of complex vector spaces on `M \ D`, `j : M \ D → M` and `i : D → M` the
inclusions, `j_{!*} L` the minimal extension. Is there a necessary and sufficient condition for
`i⁻¹ (j_{!*} L)` to be a local system on `D`?

Conventions.
* `j_{!*}` is the minimal (= intermediate) extension of the theory of perverse sheaves: the image of
  `j_! L → j_* L` is taken in the category of perverse sheaves (up to the shift by `2 = dim M`, i.e.
  `j_{!*} L` below is `(j_{!*} (L[2]))[-2]`, so that it extends `L` itself). It is not the image in the
  category of sheaves, which is just `j_! L` and restricts to `0` on `D` for every `L`.
  Mathlib has no perverse t-structure, so `j_{!*} L` is defined by Deligne's formula
  (Beilinson, Bernstein, Deligne, Faisceaux pervers, 2.1.11) for the stratification of `M` by
  `M \ D`, the smooth part of `D` and the crossing points `S`:
  `j_{!*} L = τ_{≤ 1} R(j₂)_* τ_{≤ 0} R(j₁)_* L`, with `j₁ : M \ D → M \ S` and `j₂ : M \ S → M`.
* `i⁻¹ (j_{!*} L)` is an object of the derived category of `D`. It is a local system if it is
  isomorphic to a locally constant sheaf in degree `0`.
* Local systems are locally constant sheaves of complex vector spaces; finite rank is not imposed, so
  the statement contains the finite rank case.

The condition. The source asks for a condition and gives none; the one stated is this. At a crossing
point of `D` let `T₀`, `T₁` be the commuting monodromies of `L` around the two branches. For every
crossing point, `ker (T₀ - 1) = ker (T₁ - 1) = ker ((T₀ - 1) (T₁ - 1))`.
(The stalk of `H⁰` is `ker (T₀ - 1) ∩ ker (T₁ - 1)` at the crossing and `ker (T_k - 1)` on the
branches near it; the stalk of `H¹` at the crossing is
`ker ((T₀ - 1) (T₁ - 1)) / (ker (T₀ - 1) + ker (T₁ - 1))`.) There is no condition if `D` is smooth.
-/

namespace OMA.S_mo_350805

open CategoryTheory TopologicalSpace Manifold ContDiff

section Sheaves

/-- Sheaves of complex vector spaces on a topological space `X`. -/
abbrev Sh (X : Type) [TopologicalSpace X] := TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)

noncomputable instance (X : Type) [TopologicalSpace X] : HasDerivedCategory (Sh X) :=
  HasDerivedCategory.standard _

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The (exact) inverse image functor `f⁻¹` on sheaves of complex vector spaces. -/
noncomputable abbrev inverseImage (f : C(X, Y)) : Sh Y ⥤ Sh X :=
  TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) (TopCat.ofHom f)

/-- The (left exact) direct image functor `f_*` on sheaves of complex vector spaces. -/
noncomputable abbrev directImage (f : C(X, Y)) : Sh X ⥤ Sh Y :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (TopCat.ofHom f)

instance (f : C(X, Y)) : (directImage f).Additive := ⟨fun {_ _ _ _} => rfl⟩

instance (f : C(X, Y)) : (inverseImage f).Additive :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ)
    (TopCat.ofHom f)).left_adjoint_additive

instance {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Limits.PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f) := by
  have h : RepresentablyFlat (Opens.map f) := inferInstance
  have : Limits.ReflectsLimits (forget (ModuleCat.{0} ℂ)) :=
    Limits.reflectsLimits_of_reflectsIsomorphisms
  have : Limits.PreservesFiniteLimits ((Opens.map f).op.lan :
      (_ ⥤ _ ⥤ ModuleCat.{0} ℂ)) := lan_preservesFiniteLimits_of_flat _ _
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

/-- The inclusion of a subset, as a continuous map. -/
def incl (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of a subset in a larger subset, as a continuous map. -/
def inclOfLE {S T : Set X} (h : S ⊆ T) : C(S, T) := ⟨Set.inclusion h, continuous_inclusion h⟩

/-- A local system of complex vector spaces on `X`: a locally constant sheaf, i.e. every point has
an open neighbourhood `U` such that the restriction of the sheaf to `U` is a constant sheaf. -/
def IsLocalSystem (F : Sh X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧
    Sheaf.IsConstant (Opens.grothendieckTopology (TopCat.of (U : Set X)))
      ((inverseImage (incl (U : Set X))).obj F)

/-- An object of the derived category of sheaves on `X` *is a local system* if it is isomorphic to
a locally constant sheaf placed in degree `0`. -/
def IsLocalSystemInDegreeZero (K : DerivedCategory (Sh X)) : Prop :=
  ∃ E : Sh X, IsLocalSystem E ∧
    Nonempty (K ≅ (DerivedCategory.singleFunctor (Sh X) 0).obj E)

/-- The truncation functor `τ_{≤ n}` on the bounded below derived category of sheaves on `X`. -/
noncomputable abbrev tau (n : ℤ) : DerivedCategory.Plus (Sh X) ⥤ DerivedCategory.Plus (Sh X) :=
  DerivedCategory.Plus.TStructure.t.truncLE n

end Sheaves

section Divisors

/-- The model space `ℂ²`. -/
abbrev E := EuclideanSpace ℂ (Fin 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- The open polydisc of radius `r` centred at `p` in the coordinates `φ`. -/
def polydisc (φ : OpenPartialHomeomorph M E) (p : M) (r : ℝ) : Set M :=
  {x | x ∈ φ.source ∧ ∀ k, ‖φ x k - φ p k‖ < r}

/-- `φ` is a holomorphic coordinate system at `p` whose image contains the polydisc of radius
`r > 0` centred at `φ p`. -/
structure IsCoordPolydisc (φ : OpenPartialHomeomorph M E) (p : M) (r : ℝ) : Prop where
  mem_atlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M
  mem_source : p ∈ φ.source
  pos : 0 < r
  subset_target : {z : E | ∀ k, ‖z k - φ p k‖ < r} ⊆ φ.target

/-- `D` is a simple normal crossings divisor in the complex surface `M`: it is closed, and it is a
union of curves `C i` such that around every point of `D` there are holomorphic coordinates
`(z₀, z₁)`, centred at that point, in which either exactly one `C i` is present and it is `z₀ = 0`,
or exactly two are present and they are `z₀ = 0` and `z₁ = 0`. In particular every `C i` is a closed
smooth curve. -/
def IsSNCDivisor (D : Set M) : Prop :=
  IsClosed D ∧ ∃ (ι : Type) (C : ι → Set M), D = ⋃ i, C i ∧
    ∀ p ∈ D, ∃ (φ : OpenPartialHomeomorph M E) (r : ℝ), IsCoordPolydisc φ p r ∧
      ((∃ i, (∀ x ∈ polydisc φ p r, x ∈ C i ↔ φ x 0 = φ p 0) ∧
          ∀ k, k ≠ i → Disjoint (C k) (polydisc φ p r)) ∨
        ∃ i j, i ≠ j ∧ (∀ x ∈ polydisc φ p r, x ∈ C i ↔ φ x 0 = φ p 0) ∧
          (∀ x ∈ polydisc φ p r, x ∈ C j ↔ φ x 1 = φ p 1) ∧
          ∀ k, k ≠ i → k ≠ j → Disjoint (C k) (polydisc φ p r))

/-- `φ` is a coordinate system at `p` in which `D` is the crossing `z₀ z₁ = 0`, on the polydisc of
radius `r`. -/
def IsCrossingChart (D : Set M) (φ : OpenPartialHomeomorph M E) (p : M) (r : ℝ) : Prop :=
  IsCoordPolydisc φ p r ∧ ∀ x ∈ polydisc φ p r, x ∈ D ↔ φ x 0 = φ p 0 ∨ φ x 1 = φ p 1

/-- The set of crossing points (singular points) of `D`. -/
def crossings (D : Set M) : Set M := {p | ∃ φ r, IsCrossingChart D φ p r}

/-- The loop based at `q` which turns once, counterclockwise, around the branch `z_k = 0` of the
crossing at `p`, the other coordinate being fixed. -/
noncomputable def meridian (φ : OpenPartialHomeomorph M E) (p q : M) (k : Fin 2)
    (t : unitInterval) : M :=
  φ.symm (WithLp.toLp 2 (Function.update (WithLp.ofLp (φ q)) k
    (φ p k + Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) * (φ q k - φ p k))))

/-- The minimal extension `j_{!*} L = τ_{≤ 1} R(j₂)_* τ_{≤ 0} R(j₁)_* L` (Deligne's formula), where
`S = D ∩ crossings D` (which is `crossings D`), `j₁ : M \ D → M \ S` and `j₂ : M \ S → M`. -/
noncomputable def minimalExtension (D : Set M) (L : Sh (Dᶜ : Set M)) :
    DerivedCategory.Plus (Sh M) :=
  (tau 1).obj ((directImage (incl (D ∩ crossings D)ᶜ)).rightDerivedFunctorPlus.obj
    ((tau 0).obj ((directImage (inclOfLE (Set.compl_subset_compl.2
      (Set.inter_subset_left : D ∩ crossings D ⊆ D)))).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (Sh (Dᶜ : Set M)) 0).obj L))))

/-- The restriction `i⁻¹ (j_{!*} L)` of the minimal extension to `D`. -/
noncomputable def restrictedMinimalExtension (D : Set M) (L : Sh (Dᶜ : Set M)) :
    DerivedCategory (Sh D) :=
  (inverseImage (incl D)).mapDerivedCategory.obj
    (DerivedCategory.Plus.ι.obj (minimalExtension D L))

/-- `T_k a = b`, where `T_k` is the monodromy of `L` along the meridian `meridian φ p q k`: the
meridian lifts to a path in the etale space of `L` which goes from the germ `a` to the germ `b`. -/
def Monodromy (D : Set M) (L : Sh (Dᶜ : Set M)) (φ : OpenPartialHomeomorph M E) (p : M)
    (q : (Dᶜ : Set M)) (k : Fin 2)
    (a b : ↑(TopCat.Presheaf.stalk (X := TopCat.of (Dᶜ : Set M)) L.obj q)) : Prop :=
  ∃ s : C(unitInterval, TopCat.Presheaf.EtaleSpace (X := TopCat.of (Dᶜ : Set M)) L.obj),
    (∀ t, ((s t).base : (Dᶜ : Set M)).1 = meridian φ p q k t) ∧ s 0 = ⟨q, a⟩ ∧ s 1 = ⟨q, b⟩

/-- The condition on `L`: at every crossing point of `D`, for the monodromies `T₀`, `T₁` around the
two branches, `ker (T₀ - 1) = ker (T₁ - 1)` and `ker ((T₀ - 1) (T₁ - 1)) ⊆ ker (T₀ - 1)`. -/
def MonodromyCondition (D : Set M) (L : Sh (Dᶜ : Set M)) : Prop :=
  ∀ (p : M) (φ : OpenPartialHomeomorph M E) (r : ℝ), IsCrossingChart D φ p r →
    ∀ q : (Dᶜ : Set M), (q : M) ∈ polydisc φ p r →
      ∀ a, (Monodromy D L φ p q 0 a a ↔ Monodromy D L φ p q 1 a a) ∧
        ∀ b, Monodromy D L φ p q 1 a b → Monodromy D L φ p q 0 (b - a) (b - a) →
          Monodromy D L φ p q 0 a a

end Divisors

theorem main : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] (D : Set M), IsSNCDivisor D → IsConnected D →
    ∀ L : Sh (Dᶜ : Set M), IsLocalSystem L →
      (IsLocalSystemInDegreeZero (restrictedMinimalExtension D L) ↔ MonodromyCondition D L) := by
  sorry

end OMA.S_mo_350805
