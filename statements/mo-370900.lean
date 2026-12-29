import Mathlib

/-!
# Sheaves with specified singular support at infinity coming from hyperplane arrangements

Source: https://mathoverflow.net/questions/370900 (Hugh Thomas)
Credit: @SirMacke

The source takes a hyperplane arrangement in R^n with conormals chosen consistently (one tangent
direction v on which all of them are positive), lets Lambda be the union of the lifts of the
hyperplanes to the cocircle bundle in the direction of the chosen conormals, and asks what the
category of complexes of sheaves with singular support at infinity contained in Lambda looks like.
It recalls the answer for two crossing lines (arXiv:1512.08942): the stalks on the four regions form
a commuting square S, E, W, N whose total complex S -> E + W -> N is acyclic.

The source gives no candidate answer in general. The answer stated here is the direct generalization
of its example. It is PROPOSED BY THE FORMALIZER, not quoted from the source or from a paper:

* Order the regions by R <= R' when every hyperplane with R on its positive side has R' on its
  positive side. Data on the regions is an object M of the derived category of sheaves on the finite
  poset of regions, whose open sets are the lower sets. Such a sheaf is the same thing as a
  representation of the poset: the module at R is the sections over {Q <= R}, with a map from the
  module at R' to the module at R for R <= R', and all diagrams commute.
* Exactness: let x be a point where the conormals of the hyperplanes through x span a plane
  (a point of a codimension 2 face). Let T and B be the regions at x on the positive, respectively
  negative, side of all hyperplanes through x, and L, R two regions at x opposite to each other.
  Then the total complex M_T -> M_L + M_R -> M_B is acyclic. As {<= L} and {<= R} meet in {<= B},
  Mayer-Vietoris turns this into: restriction from {<= T} to {<= L} union {<= R} is an isomorphism
  on hypercohomology, which is the form used below. For two crossing lines this is one square.
* main: pullback along the map sending a point x to the region containing x + e v for small e > 0
  is fully faithful on derived categories, and the sheaves with singular support at infinity in
  Lambda are exactly the pullbacks of the M satisfying the exactness condition. So the category
  asked for is equivalent to the full subcategory of those M.

Conventions. Coefficients: any commutative ring k (in Type). Complexes are unbounded: objects of the
derived category of sheaves of k-modules. Singular support is that of Kashiwara and Schapira,
Sheaves on Manifolds, Definition 5.1.2. With the opposite sign convention for singular support, apply
the statement to the negatives of the conormals, constants and v. The arrangement is finite and affine;
the source's side question, whether the literature has such a description, is not a formal statement.
-/

namespace OMA.S_mo_370900

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

/-- Sheaves of `k`-modules on `X`. -/
abbrev Sh (k : Type) [CommRing k] (X : TopCat.{0}) : Type 1 :=
  TopCat.Sheaf (ModuleCat.{0} k) X

noncomputable instance (k : Type) [CommRing k] (X : TopCat.{0}) :
    HasDerivedCategory (Sh k X) :=
  HasDerivedCategory.standard _

/-- The (unbounded) derived category of sheaves of `k`-modules on `X`. -/
abbrev DSh (k : Type) [CommRing k] (X : TopCat.{0}) := DerivedCategory (Sh k X)

/-- The sheaf `k_U`, extension by zero of the constant sheaf on the open set `U`, as the
sheafification of the free presheaf on `U`. It represents sections over `U`. -/
noncomputable def freeSheaf (k : Type) [CommRing k] (X : TopCat.{0}) : Opens X ⥤ Sh k X :=
  (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free k)) ⋙
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)

/-- Hypercohomology `H^i(U, F) = Hom(k_U, F[i])` of a complex of sheaves `F` on an open set `U`. -/
noncomputable def HH {k : Type} [CommRing k] {X : TopCat.{0}} (F : DSh k X) (i : ℤ)
    (U : Opens X) : Type 1 :=
  (DerivedCategory.singleFunctor (Sh k X) 0).obj ((freeSheaf k X).obj U) ⟶ F⟦i⟧

noncomputable instance {k : Type} [CommRing k] {X : TopCat.{0}} (F : DSh k X) (i : ℤ)
    (U : Opens X) : AddCommGroup (HH F i U) :=
  inferInstanceAs (AddCommGroup (_ ⟶ _))

/-- The restriction map `H^i(U, F) → H^i(U', F)` for `U' ≤ U`. -/
noncomputable def res {k : Type} [CommRing k] {X : TopCat.{0}} (F : DSh k X) (i : ℤ)
    {U' U : Opens X} (h : U' ≤ U) (a : HH F i U) : HH F i U' :=
  (DerivedCategory.singleFunctor (Sh k X) 0).map ((freeSheaf k X).map (homOfLE h)) ≫ a

/-- The space `ℝ^n`. -/
abbrev V (n : ℕ) : TopCat.{0} := TopCat.of (EuclideanSpace ℝ (Fin n))

/-- Covectors on `ℝ^n`; the cotangent bundle is `ℝ^n × Cov n`. -/
abbrev Cov (n : ℕ) := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ

/-- The open set where `ψ` is negative. -/
def below {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) : Opens (V n) :=
  ⟨{y | ψ y < 0}, isOpen_lt hψ.continuous continuous_const⟩

/-- The stalk at `x` of `RΓ_{ψ ≥ 0}(F)` is zero. Equivalently, the restriction maps
`H^i(U, F) → H^i(U ∩ {ψ < 0}, F)` become an isomorphism in the colimit over the open
neighbourhoods `U` of `x`: the two clauses are injectivity and surjectivity in the colimit. -/
def LocalVanishing {k : Type} [CommRing k] {n : ℕ} (F : DSh k (V n))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (i : ℤ) (U : Opens (V n)), x ∈ U →
    (∀ a : HH F i U, res F i (inf_le_left : U ⊓ below hψ ≤ U) a = 0 →
      ∃ (U' : Opens (V n)) (h : U' ≤ U), x ∈ U' ∧ res F i h a = 0) ∧
    (∀ b : HH F i (U ⊓ below hψ),
      ∃ (U' : Opens (V n)) (h : U' ≤ U), x ∈ U' ∧ ∃ a : HH F i U',
        res F i (inf_le_left : U' ⊓ below hψ ≤ U') a =
          res F i (inf_le_inf_right (below hψ) h) b)

/-- Singular support (Kashiwara-Schapira, Definition 5.1.2): `p` is not in `SS F` when `p` has an open
neighbourhood `W` in the cotangent bundle such that `RΓ_{ψ ≥ 0}(F)` has zero stalk at `x` for all `x`
and all `C^1` functions `ψ` with `ψ x = 0` and `(x, dψ(x)) ∈ W`. -/
def SS {k : Type} [CommRing k] {n : ℕ} (F : DSh k (V n)) :
    Set (EuclideanSpace ℝ (Fin n) × Cov n) :=
  {p | ¬ ∃ W : Set (EuclideanSpace ℝ (Fin n) × Cov n), IsOpen W ∧ p ∈ W ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
      (hψ : ContDiff ℝ 1 ψ), ψ x = 0 → (x, fderiv ℝ ψ x) ∈ W → LocalVanishing F hψ x}

section Arrangement

variable {n : ℕ} {ι : Type}

/-- The cone over the Legendrian: pairs `(x, t α_i)` with `x` on the hyperplane `α_i = c_i`, `t > 0`. -/
def Lam (α : ι → Cov n) (c : ι → ℝ) : Set (EuclideanSpace ℝ (Fin n) × Cov n) :=
  {p | ∃ i, α i p.1 = c i ∧ ∃ t : ℝ, 0 < t ∧ p.2 = t • α i}

/-- Regions of the arrangement `{α_i = c_i}`, each given by the set of indices of the hyperplanes
having the region on their positive side. -/
def Region (α : ι → Cov n) (c : ι → ℝ) : Type :=
  {s : Set ι // ∃ x, (∀ i ∈ s, c i < α i x) ∧ (∀ i ∉ s, α i x < c i)}

instance (α : ι → Cov n) (c : ι → ℝ) : PartialOrder (Region α c) :=
  inferInstanceAs (PartialOrder (Subtype _))

/-- The poset of regions, as a space whose open sets are the lower sets. -/
abbrev P (α : ι → Cov n) (c : ι → ℝ) : TopCat.{0} :=
  TopCat.of (Topology.WithLowerSet (Region α c))

/-- The smallest open set containing the region `R`: all regions below `R`. -/
def down {α : ι → Cov n} {c : ι → ℝ} (R : Region α c) : Opens (P α c) :=
  ⟨{Q | Topology.WithLowerSet.ofLowerSet Q ≤ R}, fun _ _ hab ha => le_trans hab ha⟩

/-- The region containing `x + e v` for all small `e > 0`. -/
def upper [Finite ι] (α : ι → Cov n) (c : ι → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∀ i, 0 < α i v) (x : EuclideanSpace ℝ (Fin n)) : Region α c :=
  ⟨{i | c i ≤ α i x}, by
    have key : ∀ i, ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (c i ≤ α i x → c i < α i (x + e • v)) ∧ (¬ c i ≤ α i x → α i (x + e • v) < c i) := by
      intro i
      by_cases h : c i ≤ α i x
      · filter_upwards [self_mem_nhdsWithin] with e he
        refine ⟨fun _ => ?_, fun h' => absurd h h'⟩
        have : 0 < e * α i v := mul_pos he (hv i)
        simp only [map_add, map_smul, smul_eq_mul]
        linarith
      · have hc : Continuous fun e : ℝ => α i (x + e • v) := by fun_prop
        have h0 : α i (x + (0 : ℝ) • v) < c i := by simpa using h
        filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually_lt
          continuousAt_const h0)] with e he
        exact ⟨fun h' => absurd h' h, fun _ => he⟩
    obtain ⟨e, he⟩ := (Filter.eventually_all.2 key).exists
    exact ⟨x + e • v, fun i hi => (he i).1 hi, fun i hi => (he i).2 hi⟩⟩

/-- The continuous map from `ℝ^n` to the poset of regions, `x ↦ upper x`. -/
def regionMap [Finite ι] (α : ι → Cov n) (c : ι → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∀ i, 0 < α i v) : V n ⟶ P α c :=
  TopCat.ofHom ⟨fun x => Topology.WithLowerSet.toLowerSet (upper α c v hv x), by
    refine continuous_iff_continuousAt.2 fun x => ?_
    intro N hN
    obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
    have hev : ∀ᶠ y in nhds x, ∀ i, ¬ c i ≤ α i x → ¬ c i ≤ α i y := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases h : c i ≤ α i x
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [(α i).continuous.continuousAt.eventually_lt continuousAt_const
          (not_le.1 h)] with y hy _
        exact not_le.2 hy
    refine Filter.mem_map.2 (hev.mono fun y hy => hON (hO ?_ hxO))
    intro i hi
    by_contra h
    exact hy i h hi⟩

instance (k : Type) [CommRing k] {X Y : TopCat.{0}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} k) f) := by
  have := reflectsLimits_of_reflectsIsomorphisms (G := forget (ModuleCat.{0} k))
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) (ModuleCat.{0} k)
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

instance (k : Type) [CommRing k] {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Pullback of complexes of sheaves from the poset of regions to `ℝ^n` (pullback is exact). -/
noncomputable def pull (k : Type) [CommRing k] [Finite ι] (α : ι → Cov n) (c : ι → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ∀ i, 0 < α i v) : DSh k (P α c) ⥤ DSh k (V n) :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} k) (regionMap α c v hv)).mapDerivedCategory

/-- Exactness at every codimension 2 face: for `x` on such a face, `T` the region at `x` on the
positive side of all hyperplanes through `x`, and `L`, `R` opposite regions at `x`, restriction
`H^i({≤ T}, M) → H^i({≤ L} ∪ {≤ R}, M)` is bijective for all `i`. (For `{L, R} = {T, B}` it is trivial.) -/
def CrossingExact {k : Type} [CommRing k] [Finite ι] {α : ι → Cov n} {c : ι → ℝ}
    (M : DSh k (P α c)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (T L R : Region α c)
    (hL : L ≤ T) (hR : R ≤ T),
    Module.finrank ℝ (Submodule.span ℝ (α '' {i | α i x = c i})) = 2 →
    T.1 = {i | c i ≤ α i x} → L.1 ∪ R.1 = T.1 → L.1 ∩ R.1 = {i | c i < α i x} →
    ∀ i : ℤ, Function.Bijective
      (res M i (sup_le (fun _ h => le_trans h hL) (fun _ h => le_trans h hR) :
        down L ⊔ down R ≤ down T))

end Arrangement

theorem main :
    ∀ (k : Type) [CommRing k] (n : ℕ) (ι : Type) [Finite ι] (α : ι → Cov n) (c : ι → ℝ)
      (v : EuclideanSpace ℝ (Fin n)) (hv : ∀ i, 0 < α i v),
      (pull k α c v hv).Full ∧ (pull k α c v hv).Faithful ∧
      ∀ F : DSh k (V n),
        (∀ p ∈ SS F, p.2 ≠ 0 → p ∈ Lam α c) ↔
          ∃ M : DSh k (P α c), CrossingExact M ∧ Nonempty ((pull k α c v hv).obj M ≅ F) := by
  sorry

end OMA.S_mo_370900
