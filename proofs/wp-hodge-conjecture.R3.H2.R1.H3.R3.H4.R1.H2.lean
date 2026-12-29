import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1.H2
-- Credit: @William7743

/-!
# Rational transfer through a finite permutation quotient

A fibre is one orbit. Stabilizers may be nontrivial. We average over
the full permutation group, allowing repeated points. In a small tube
over y each simplex lies near a unique point of that finite fibre.
Retract the straight prism from the simplex to the point. The averaged
constant simplices at all the points agree. Their remaining term bounds
by an explicit calculation on the alternating boundary of a constant
simplex, including the augmentation condition in degree zero.

A Lebesgue number gives uniform control. We lift small chains degree
by degree, with two controlled homotopies comparing the compositions
to the identity below and to the averaging operator above. Iterated
subdivision handles arbitrary finite chains and actual fillings. The
sum of coordinate projections is invariant under averaging.

Statement by @Hennyrick and earlier reductions by @zxcipo753,
@Falcury and @William7743. The chain constructions below are from
@William7743, R3.H2.R1.H2 and R3.H2.R1.H3.R2.H2.R1.H2.
The word subdivision and prism arguments adapt
@tharunekam, R2.H2, commit 076d4e34604bfb386f38f62706b7ad88852ce350.
-/

namespace VerifiedStokes

-- W863SingularSimplex
/- Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q
end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]
end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c

/-- The objects and consecutive differentials are the original definitions. -/
noncomputable abbrev registeredComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (Chain n E)) (fun n => registeredD n E)
    (fun n => boundary_square (E := E) n)

theorem registeredComplex_d (n : ℕ) :
    (registeredComplex E).d (n + 1) n = registeredD n E :=
  ChainComplex.of_d (fun j => ModuleCat.of ℚ (Chain j E)) (fun j => registeredD j E) n

/-- A genuine isomorphism of chain complexes, not only a family of object isomorphisms. -/
noncomputable def chainIso (E : Type) [TopologicalSpace E] :
    rationalComplex E ≅ registeredComplex E :=
  HomologicalComplex.Hom.isoOfComponents (fun n => degreeIso n E) (by
    intro i j h
    change j + 1 = i at h
    subst i
    rw [registeredComplex_d]
    exact (differential_commutes (E := E) j).symm)
end W863SingularHomology

-- W863PrismTransport
/- Transfer the simplicial prism, with its signed generators, to the literal
rational chain and boundary operators of the registered conjecture. -/
namespace W863PrismTransport

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_wp_hodge_conjecture W863SingularSimplex W863SingularChains W863SingularHomology
open scoped BigOperators

variable {E : Type} [TopologicalSpace E]
variable {f g : singularSet E ⟶ singularSet E}

noncomputable def endpointMap (f : singularSet E ⟶ singularSet E) :
    registeredComplex E ⟶ registeredComplex E :=
  ((chainIso E).inv ≫ SSet.chainComplexMap f coefficients) ≫ (chainIso E).hom

noncomputable def endpoint (f : singularSet E ⟶ singularSet E) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E := ((endpointMap f).f j).hom

noncomputable def transported (H : SSet.Homotopy f g) :
    _root_.Homotopy (endpointMap f) (endpointMap g) :=
  ((H.chainComplexMap coefficients).compLeft (chainIso E).inv).compRight (chainIso E).hom

noncomputable def prism (H : SSet.Homotopy f g) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j+1) E := ((transported H).hom j (j+1)).hom

noncomputable def piece (H : SSet.Homotopy f g) {j : ℕ} (i : Fin (j+1))
    (s : Simplex j E) : Simplex (j+1) E :=
  simplexEquiv (j+1) E (H.toSimplicialObjectHomotopy.h i ((simplexEquiv j E).symm s))

private theorem incl_inv {j : ℕ} (s : SingularSimplex j E) :
    registeredι (simplexEquiv j E s) ≫ (degreeIso j E).inv =
      (singularSet E).ιChainComplex (R := coefficients) s := by
  rw [← ι_degreeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem incl_index {p q : ℕ} (u : SingularSimplex p E ⟶ SingularSimplex q E)
    (s : SingularSimplex p E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (sigmaConst.obj coefficients).map u =
      (singularSet E).ιChainComplex (R := coefficients) (u s) := by
  change Sigma.ι (fun _ : SingularSimplex p E => coefficients) s ≫
    Sigma.map' (f := fun _ : SingularSimplex p E => coefficients)
      (g := fun _ : SingularSimplex q E => coefficients) u (fun _ => 𝟙 coefficients) =
    Sigma.ι (fun _ : SingularSimplex q E => coefficients) (u s)
  rw [Sigma.ι_comp_map', Category.id_comp]

theorem endpoint_single (f : singularSet E ⟶ singularSet E) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    endpoint f j (Finsupp.single s a) =
      Finsupp.single (simplexEquiv j E (f.app _ ((simplexEquiv j E).symm s))) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  have h : registeredι (simplexEquiv j E t) ≫ (endpointMap f).f j =
      registeredι (simplexEquiv j E (f.app _ t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (SSet.chainComplexMap f coefficients).f j) ≫
      (degreeIso j E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, SSet.ι_chainComplexMap_f, ι_degreeIso]
  rw [Equiv.symm_apply_apply]
  have value := congrArg (fun u : coefficients ⟶ ModuleCat.of ℚ (Chain j E) => u.hom a) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, endpoint] using value

private theorem signed_comp {A B C D : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (l : A ⟶ B) (m : I → (B ⟶ C)) (r : C ⟶ D) (w : I → ℤ) :
    (l ≫ (-∑ i, w i • m i)) ≫ r = -∑ i, w i • ((l ≫ m i) ≫ r) := by
  rw [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

private theorem signed_apply {A B : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (m : I → (A ⟶ B)) (w : I → ℤ) (a : A) :
    (-∑ i, w i • m i).hom a = -∑ i, w i • (m i).hom a := by
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

theorem prism_single (H : SSet.Homotopy f g) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    prism H j (Finsupp.single s a) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • Finsupp.single (piece H i s) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  let h := H.toSimplicialObjectHomotopy
  have signed : (H.chainComplexMap coefficients).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • (sigmaConst.obj coefficients).map (h.h i) :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq (h.whiskerRight (sigmaConst.obj coefficients)) j
  have eqn : registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • registeredι (simplexEquiv (j+1) E (h.h i t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (H.chainComplexMap coefficients).hom j (j+1)) ≫
      (degreeIso (j+1) E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, signed]
    have dist := signed_comp (A := coefficients)
      (B := (sigmaConst.obj coefficients).obj (SingularSimplex j E))
      (C := (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E))
      ((singularSet E).ιChainComplex (R := coefficients) t)
      (fun i : Fin (j+1) => (sigmaConst.obj coefficients).map (h.h i))
      (degreeIso (j+1) E).hom (fun i => (-1 : ℤ)^i.val)
    calc
      _ = -∑ i : Fin (j+1), (-1 : ℤ)^i.val •
          (((singularSet E).ιChainComplex (R := coefficients) t ≫
            (sigmaConst.obj coefficients).map (h.h i)) ≫ (degreeIso (j+1) E).hom) := dist
      _ = _ := by
        exact congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) => -q)
          (Finset.sum_congr rfl fun i _ =>
            congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) =>
              (-1 : ℤ)^i.val • q)
              ((congrArg (fun q : coefficients ⟶
                  (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E) =>
                    q ≫ (degreeIso (j+1) E).hom)
                (incl_index (h.h i) t)).trans (ι_degreeIso (h.h i t))))
  change (registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1)).hom a = _
  rw [eqn, signed_apply]
  simp only [piece, h, Equiv.symm_apply_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply]

theorem boundary_zero (H : SSet.Homotopy f g) (c : Chain 0 E) :
    boundary 0 (prism H 0 c) = endpoint f 0 c - endpoint g 0 c := by
  have comm := (transported H).comm 0
  rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex,
    registeredComplex_d] at comm
  have eqn : endpoint f 0 c = boundary 0 (prism H 0 c) + endpoint g 0 c := by
    have val := congrArg (fun u : (registeredComplex E).X 0 ⟶ (registeredComplex E).X 0 =>
        u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

theorem boundary_succ (H : SSet.Homotopy f g) (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (prism H (j+1) c) =
      endpoint f (j+1) c - endpoint g (j+1) c - prism H j (boundary j c) := by
  have comm := (transported H).comm (j+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    registeredComplex_d, registeredComplex_d] at comm
  have eqn : endpoint f (j+1) c =
      prism H j (boundary j c) + boundary (j+1) (prism H (j+1) c) + endpoint g (j+1) c := by
    have val := congrArg (fun u : (registeredComplex E).X (j+1) ⟶
          (registeredComplex E).X (j+1) => u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel
end W863PrismTransport

namespace W863PrismCoordinates
open OMA.S_wp_hodge_conjecture Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight segment from x to y at t, followed elsewhere by retraction. -/
def blend (t : ℝ) (x y : E) : E := x + t • (y - x)

theorem blend_zero (x y : E) : blend 0 x y = x := by simp [blend]
theorem blend_one (x y : E) : blend 1 x y = y := by simp [blend, add_comm x]

theorem dist_blend {t : ℝ} (ht : t ∈ Icc 0 1) (x y : E) :
    dist (blend t x y) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have eqn : blend t x y - x = t • (y-x) := by
    unfold blend
    abel
  rw [eqn, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (y-x))

/-- Evaluate the retracted linear homotopy on a barycentric simplex of the
product. The second vertex map supplies the time at every barycentric point. -/
noncomputable def simplex {p q : ℕ} (R : E → E) (hR : Continuous R) (s b : Simplex p E)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => R (blend ((_root_.stdSimplex.map time t).val 1)
    (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t))), by
    have cv := _root_.stdSimplex.continuous_map (S := ℝ) v
    have ct : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map time t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) time))
    exact hR.comp ((s.continuous.comp cv).add
      (ct.smul ((b.continuous.comp cv).sub (s.continuous.comp cv))))⟩

theorem stays_in {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ X := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩
end W863PrismCoordinates

-- W863BernsteinNatural
/- Naturality of the ordered-word Bernstein operator for every map of
vertices, including non-injective degeneracies. A coarse word has weight
equal to the sum of the weights of all its lifts. -/

namespace W863BernsteinNatural


open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual bundled affine vertex map of the barycentric domains. -/
noncomputable def vertexMap {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) :
    C(BarySimplex j, BarySimplex l) :=
  ⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map u⟩
end W863BernsteinNatural

-- W863NaturalCylinder
/- A natural family of simplex replacements gives a retracted simplicial cylinder,
also on degenerate singular simplices. Its standard prisms have explicit affine
coordinates, so smoothness and support can be checked separately. -/
namespace W863NaturalCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A replacement commutes with affine pushforward along every map of vertices. -/
structure Transform (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  obj {p : ℕ} : Simplex p E → Simplex p E
  map_obj {q p : ℕ} (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    (obj s).comp (vertexMap v) = obj (s.comp (vertexMap v))

noncomputable def evaluate (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  simplex R hR s (A.obj s) id time

theorem evaluate_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate A R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (A.obj s y)) := by
  change R (blend _ (s (_root_.stdSimplex.map id y)) _) = _
  rw [_root_.stdSimplex.map_id_apply]

theorem evaluate_pulled (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) time =
      simplex R hR s (A.obj s) v time := by
  apply ContinuousMap.ext
  intro y
  calc
    _ = R (blend ((_root_.stdSimplex.map time y).val 1) ((s.comp (vertexMap v)) y)
        (A.obj (s.comp (vertexMap v)) y)) := evaluate_apply ..
    _ = _ := congrArg (fun b : Simplex q E => R (blend ((_root_.stdSimplex.map time y).val 1)
      ((s.comp (vertexMap v)) y) (b y))) (A.map_obj v s).symm

theorem evaluate_map (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate A R hR s time).comp (vertexMap v) := by
  apply ContinuousMap.ext
  intro y
  change evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) y =
    evaluate A R hR s time (_root_.stdSimplex.map v y)
  rw [evaluate_apply, evaluate_apply, ← A.map_obj, _root_.stdSimplex.map_comp_apply]
  rfl

/-- The time coordinate of the cylinder comes from the second simplicial factor. -/
noncomputable def cylinder (A : Transform E) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E where
  app q := ↾fun st => (simplexEquiv q.unop.len E).symm
    (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro st
    apply (simplexEquiv V.unop.len E).injective
    change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate A R hR
      (simplexEquiv _ E ((singularSet E).map θ st.1)) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom (θ.unop.toOrderHom k)))) =
      simplexEquiv _ E ((singularSet E).map θ ((simplexEquiv _ E).symm
        (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))))
    rw [Equiv.apply_symm_apply]
    have leftMap := simplexEquiv_map (E := E) θ.unop st.1
    have rightMap := simplexEquiv_map (E := E) θ.unop
      ((simplexEquiv U.unop.len E).symm
        (evaluate A R hR (simplexEquiv U.unop.len E st.1)
          (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k)))
    let s : Simplex U.unop.len E := simplexEquiv U.unop.len E st.1
    let v : Fin (V.unop.len+1) → Fin (U.unop.len+1) := θ.unop.toOrderHom
    let τ : Fin (U.unop.len+1) → Fin 2 := (SSet.stdSimplex.objEquiv st.2).toOrderHom
    have l : evaluate A R hR (simplexEquiv V.unop.len E ((singularSet E).map θ st.1))
        (τ ∘ v) = evaluate A R hR (s.comp (vertexMap v)) (τ ∘ v) :=
      congrArg (fun b : Simplex V.unop.len E => evaluate A R hR b (τ ∘ v)) leftMap
    have r : simplexEquiv V.unop.len E ((singularSet E).map θ
        ((simplexEquiv U.unop.len E).symm (evaluate A R hR s τ))) =
        (evaluate A R hR s τ).comp (vertexMap v) :=
      rightMap.trans (congrArg (fun b : Simplex U.unop.len E => b.comp (vertexMap v))
        ((simplexEquiv U.unop.len E).apply_symm_apply (evaluate A R hR s τ)))
    exact l.trans ((evaluate_map A R hR s v τ).trans r.symm)

private theorem cylinder_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (x : SingularSimplex p E) (τ : Δ[1] _⦋p⦌) :
    simplexEquiv p E ((cylinder A R hR).app (op ⦋p⦌) (x, τ)) =
      evaluate A R hR (simplexEquiv p E x) (fun k => τ k) :=
  (simplexEquiv p E).apply_symm_apply _

noncomputable def homotopy (A : Transform E) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder A R hR) (SSet.ι₁ ≫ cylinder A R hR) where
  h := cylinder A R hR
  h₀ := rfl
  h₁ := rfl
  rel := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.2

noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1 k

noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2 k

/-- The signed sum uses exactly these standard affine simplices. -/
theorem piece_eq (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy A R hR) i s =
      simplex R hR s (A.obj s) (spatial i) (temporal i) := by
  let α := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1
  let τ := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2
  change simplexEquiv (p+1) E ((cylinder A R hR).app _
    ((SSet.yonedaEquiv.symm ((simplexEquiv p E).symm s)).app _ α, τ)) = _
  rw [cylinder_apply, ← SSet.stdSimplex.map_objEquiv_op_apply, simplexEquiv_map,
    Equiv.apply_symm_apply]
  exact evaluate_pulled A R hR s (spatial i) (temporal i)

private theorem constant_mass {q : ℕ} (a : Fin 2) (y : BarySimplex q) :
    (_root_.stdSimplex.map (fun _ : Fin (q+1) => a) y).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a = 1 <;> simp [h, y.property.2]

theorem zero_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₀ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₀_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (0 : Fin 2) :=
    funext (SSet.ι₀_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (0 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [hn, if_false, blend_zero, ContinuousMap.comp_apply]

theorem one_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (A.obj s) := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₁ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₁_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (1 : Fin 2) :=
    funext (SSet.ι₁_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (1 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  change R (blend 1 (s t) (A.obj s t)) = R (A.obj s t)
  exact congrArg R (blend_one (s t) (A.obj s t))
end W863NaturalCylinder

-- W863RipsRealization
/- A finite flag complex of centers, with its barycentric carrier inside a
standard simplex. Its defining radius is strict at vertices; the carrier
is nevertheless closed because it is a finite union of closed faces. -/

namespace W863RipsRealization

open scoped BigOperators
open Set OMA.S_wp_hodge_conjecture W863PrismCoordinates

variable {ι : Type*} [Fintype ι]

abbrev Point (ι : Type*) [Fintype ι] := ↥(_root_.stdSimplex ℝ ι)

section Faces

variable {E : Type*} [PseudoMetricSpace E]

theorem positive_coordinate (t : Point ι) : ∃ i, 0 < t.val i := by
  by_contra! nonpos
  have zero : (∑ i, t.val i) = 0 :=
    Finset.sum_eq_zero fun i _ => (nonpos i).antisymm (t.property.1 i)
  rw [t.property.2] at zero
  exact one_ne_zero zero
end Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def barycenter (c : ι → E) (t : Point ι) : E := ∑ i, t.val i • c i

theorem continuous_barycenter (c : ι → E) : Continuous (barycenter c) := by
  unfold barycenter
  exact continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- Only positive coordinates constrain the centers. At least one coordinate
is positive, which makes the distance estimate strict. -/
theorem dist_barycenter_lt (c : ι → E) (t : Point ι) (x : E) {δ : ℝ}
    (near : ∀ i, 0 < t.val i → dist (c i) x < δ) :
    dist (barycenter c t) x < δ := by
  have diff : (∑ i, t.val i • (c i - x)) = barycenter c t - x := by
    simp only [barycenter, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      t.property.2, one_smul]
  have leterm (i : ι) : t.val i * dist (c i) x ≤ t.val i * δ := by
    by_cases hi : 0 < t.val i
    · exact mul_le_mul_of_nonneg_left (near i hi).le hi.le
    · rw [(le_of_not_gt hi).antisymm (t.property.1 i), zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := positive_coordinate t
  calc
    dist (barycenter c t) x = ‖∑ i, t.val i • (c i - x)‖ := by rw [dist_eq_norm, diff]
    _ ≤ ∑ i, ‖t.val i • (c i - x)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (c i) x := Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i), dist_eq_norm]
    _ < ∑ i, t.val i * δ := Finset.sum_lt_sum (fun i _ => leterm i)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (near j hj) hj⟩
    _ = δ := by rw [← Finset.sum_mul, t.property.2, one_mul]
end W863RipsRealization

-- W863VertexRounding
/- Rounding the vertices of a sufficiently small simplex produces one of a
finite list of affine simplices. The selection of a center at a vertex may be
discontinuous; interpolation has continuous barycentric coefficients. -/

namespace W863VertexRounding

open OMA.S_wp_hodge_conjecture W863BernsteinNatural W863RipsRealization
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

noncomputable def affineSimplex {j : ℕ} (a : Fin (j+1) → E) : Simplex j E :=
  ⟨barycenter a, continuous_barycenter a⟩

theorem affine_map {p q : ℕ} (a : Fin (p+1) → E) (v : Fin (q+1) → Fin (p+1)) :
    (affineSimplex a).comp (vertexMap v) = affineSimplex (a ∘ v) := by
  classical
  apply ContinuousMap.ext
  intro x
  change (∑ i, ((_root_.stdSimplex.map v x).val i) • a i) = ∑ k, x.val k • a (v k)
  simp only [map_coord, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

noncomputable def labels {j : ℕ} (Q : E → ι) (s : Simplex j E) (i : Fin (j+1)) : ι :=
  Q (s (_root_.stdSimplex.vertex i))

omit [NormedSpace ℝ E] in
theorem labels_map {p q : ℕ} (Q : E → ι) (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    labels Q (s.comp (vertexMap v)) = labels Q s ∘ v := by
  funext i
  change Q (s (_root_.stdSimplex.map v (_root_.stdSimplex.vertex i))) = Q (s (_root_.stdSimplex.vertex (v i)))
  rw [_root_.stdSimplex.map_vertex]

noncomputable def transform (c : ι → E) (Q : E → ι) : W863NaturalCylinder.Transform E where
  obj s := affineSimplex (c ∘ labels Q s)
  map_obj v s := by
    rw [affine_map, labels_map, Function.comp_assoc]

theorem close {j : ℕ} (c : ι → E) (Q : E → ι) {X : Set E} {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (s : Simplex j E) (inside : ∀ x, s x ∈ X)
    (small : ∀ x y, dist (s x) (s y) < δ / 2) (x : BarySimplex j) :
    dist ((transform c Q).obj s x) (s x) < δ := by
  change dist (barycenter (c ∘ labels Q s) x) (s x) < δ
  refine dist_barycenter_lt (c ∘ labels Q s) x (s x) ?_
  intro i _
  let v : BarySimplex j := _root_.stdSimplex.vertex i
  calc
    dist (c (Q (s v))) (s x) ≤ dist (c (Q (s v))) (s v) + dist (s v) (s x) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (near _ (inside v)) (small v x)
    _ = δ := add_halves _

variable [Fintype ι]

/-- The family is fixed in degree j and independent of the input chain. -/
noncomputable def templates (j : ℕ) (c : ι → E) (R : C(E,E)) : Finset (Simplex j E) := by
  classical
  exact (Finset.univ : Finset (Fin (j+1) → ι)).image (fun v => R.comp (affineSimplex (c ∘ v)))

theorem mem_templates {j : ℕ} (c : ι → E) (Q : E → ι) (R : C(E,E)) (s : Simplex j E) :
    R.comp ((transform c Q).obj s) ∈ templates j c R := by
  classical
  exact Finset.mem_image.mpr ⟨labels Q s, Finset.mem_univ _, rfl⟩
end W863VertexRounding

-- W863SupportClasses
/- Supported representatives for the chain model in the registered Hodge statement. -/

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker
end W863SupportClasses

-- W863OrdinaryPrismSupport
/- Support and boundary of the simplicial prism on ordinary rational chains. -/

namespace W863PrismSupport

open OMA.S_wp_hodge_conjecture W863SingularSimplex W863PrismTransport
open W863SupportClasses
open CategoryTheory
open scoped BigOperators

section Linear
variable {E V : Type*} [TopologicalSpace E] [AddCommGroup V] [Module ℚ V]

theorem sum_on_support {j : ℕ} (L : Chain j E →ₗ[ℚ] V) (c : Chain j E) :
    L c = ∑ s ∈ c.support, L (Finsupp.single s (c s)) := by
  classical
  rw [← map_sum]
  exact congrArg L (Finsupp.sum_single c).symm

theorem agree_on_support {j : ℕ} (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (agree : ∀ s ∈ c.support, L (Finsupp.single s (c s)) = M (Finsupp.single s (c s))) :
    L c = M c := by
  rw [sum_on_support L c, sum_on_support M c]
  exact Finset.sum_congr rfl agree
end Linear

variable {E : Type} [TopologicalSpace E] {f g : singularSet E ⟶ singularSet E}

theorem prism_mem (H : SSet.Homotopy f g) {j : ℕ} (V : Submodule ℚ (Chain (j+1) E))
    (c : Chain j E)
    (h : ∀ s ∈ c.support, ∀ i : Fin (j+1), Finsupp.single (piece H i s) (c s) ∈ V) :
    prism H j c ∈ V := by
  classical
  rw [sum_on_support (prism H j) c]
  apply V.sum_mem
  intro s hs
  rw [prism_single]
  exact V.neg_mem (V.sum_mem fun i _ => V.toAddSubgroup.zsmul_mem (h s hs i) _)

theorem inside_prism (H : SSet.Homotopy f g) {j : ℕ} (X : Set E) (c : Chain j E)
    (inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X) :
    ChainIn X (prism H j c) := by
  apply (mem_supportedChains X _).mp
  exact prism_mem H _ c (fun s hs i => Finsupp.single_mem_supported ℚ _ (inside s hs i))

theorem boundary_on_cycle (H : SSet.Homotopy f g) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (prism H j c) = endpoint f j c - endpoint g j c := by
  cases j with
  | zero => exact boundary_zero H c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_succ, hc, map_zero, sub_zero]
end W863PrismSupport

-- W863OrdinaryRounding
/- Vertex rounding and its explicit supported filling for ordinary rational chains. -/

namespace W863SmallRepresentatives

open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem cycle_of_boundary_sub {c a : Chain j E} (hz : IsCycle c) (P : Chain (j+1) E)
    (hp : boundary j P = c - a) : IsCycle a := by
  have origin := (W863SupportClasses.mem_cycles c).mpr hz
  have boundary_mem := (W863SupportClasses.mem_cycles (boundary j P)).mpr (isCycle_boundary j P)
  apply (W863SupportClasses.mem_cycles a).mp
  have h := (W863SupportClasses.cycles E j).sub_mem origin boundary_mem
  have back : c - (c - a) = a := by abel
  rwa [hp, back] at h

noncomputable def rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E)) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => R.comp ((transform c Q).obj s))

theorem rounded_single {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (s : Simplex j E) (v : ℚ) : rounded c Q R j (Finsupp.single s v) =
      Finsupp.single (R.comp ((transform c Q).obj s)) v := Finsupp.mapDomain_single

theorem rounded_preimage {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain j E) (s : Simplex j E) (hs : s ∈ (rounded c Q R j a).support) :
    ∃ t ∈ a.support, R.comp ((transform c Q).obj t) = s := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j E => R.comp ((transform c Q).obj t))
      (s := a) hs)

/-- The explicit vertex-rounded chain comes with a filling in X. Tracking
the rounded chain identifies the actual words surviving cancellation. -/
theorem rounded_filling {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    ChainIn X (rounded c Q R j a) ∧ IsCycle (rounded c Q R j a) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = a - rounded c Q R j a := by
  classical
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have boundary_eq : boundary j (prism H j a) = a - z :=
    (boundary_on_cycle H a hz).trans (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  have cy := cycle_of_boundary_sub hz _ boundary_eq
  exact ⟨inside, cy, prism H j a, in_prism, boundary_eq⟩
end W863SmallRepresentatives

-- W863SubdivisionMesh
/- Mesh loss for a simplex of barycenters of nested faces. All sets index
vertex positions; the vertex map itself need not be injective. -/

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi
end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single
end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam
end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))
end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c
end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])
end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)
end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)
end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c
end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)
end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r
end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel
end W863RegisteredSubdivision

end VerifiedStokes

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section

variable {E F D : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D]
    {j : ℕ}

def atom (s : Simplex j E) := Finsupp.single s (1 : ℚ)

def mass (j : ℕ) : Chain j E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => 1)

def push (p : C(E,F)) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => p.comp s)

lemma decompose {V : Type} [AddCommGroup V] [Module ℚ V]
    (L : Chain j E →ₗ[ℚ] V) (c : Chain j E) :
    L c = ∑ s ∈ c.support, c s • L (atom s) := by
  rw [sum_on_support]
  apply Finset.sum_congr rfl
  intro s _
  rw [← map_smul,atom,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma from_atoms {V : Type} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (e : ∀ s ∈ c.support, L (atom s) = M (atom s)) : L c = M c := by
  rw [decompose L,decompose M]
  exact Finset.sum_congr rfl fun s t => congrArg (fun v => c s • v) (e s t)

lemma atom_in {U : Set E} {s : Simplex j E} (h : ∀ t, s t ∈ U) :
    ChainIn U (atom s) := by
  intro t e
  by_cases k : s=t
  · rw [← k]; exact h
  exact (e (Finsupp.single_eq_of_ne (Ne.symm k))).elim

lemma in_atom {U : Set E} {s : Simplex j E} (h : ChainIn U (atom s)) :
    ∀ t, s t ∈ U := h s (by simp [atom])

lemma inside {U V : Set E} (h : U ⊆ V) {c : Chain j E} (i : ChainIn U c) :
    ChainIn V c := fun s t a => h (i s t a)

lemma inside_edge {U : Set E} {c : Chain (j+1) E} (h : ChainIn U c) :
    ChainIn U (boundary j c) := by
  rw [← mem_supportedChains,decompose]
  apply Submodule.sum_mem
  intro s e
  apply Submodule.smul_mem
  rw [atom,boundary,Finsupp.linearCombination_single,one_smul]
  apply Submodule.sum_mem
  intro i _
  have hs : ChainIn U (atom (simplexFace s i)) := atom_in fun x =>
    h s (Finsupp.mem_support_iff.mp e) (_root_.stdSimplex.map i.succAbove x)
  have t := (supportedChains j U).smul_mem ((-1:ℚ)^i.val) ((mem_supportedChains U _).mpr hs)
  simpa only [atom,Finsupp.smul_single,smul_eq_mul,mul_one] using t

@[simp] lemma mass_atom (s : Simplex j E) : mass j (atom s)=1 := by
  simp [mass,atom]

lemma mass_edge (c : Chain 1 E) : mass 0 (boundary 0 c)=0 := by
  rw [decompose (boundary 0),map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [atom,boundary,Finsupp.linearCombination_single,one_smul,Fin.sum_univ_two]
  simp [mass]

@[simp] lemma push_atom (p : C(E,F)) (s : Simplex j E) :
    push p j (atom s)=atom (p.comp s) := Finsupp.mapDomain_single

lemma push_inside {p : C(E,F)} {U : Set E} {V : Set F} (h : MapsTo p U V)
    {c : Chain j E} (i : ChainIn U c) : ChainIn V (push p j c) := by
  rw [← mem_supportedChains,decompose]
  apply Submodule.sum_mem
  intro s e
  apply Submodule.smul_mem
  rw [push_atom,mem_supportedChains]
  exact atom_in fun t => h (i s (Finsupp.mem_support_iff.mp e) t)

lemma mass_push (p : C(E,F)) (c : Chain j E) : mass j (push p j c) = mass j c := by
  rw [decompose (push p j),decompose (mass j) c,map_sum]
  simp only [map_smul,push_atom,mass_atom]

lemma push_twice (q : C(F,D)) (p : C(E,F)) (c : Chain j E) :
    push q j (push p j c)=push (q.comp p) j c := by
  rw [decompose (push p j),decompose (push (q.comp p) j),map_sum]
  simp only [map_smul,push_atom]
  rfl

lemma push_edge (p : C(E,F)) (c : Chain (j+1) E) :
    boundary j (push p (j+1) c)=push p j (boundary j c) := by
  change ((boundary j).comp (push p (j+1))) c = ((push p j).comp (boundary j)) c
  apply from_atoms
  intro s _
  simp only [LinearMap.comp_apply,push_atom]
  simp only [atom,boundary,Finsupp.linearCombination_single,one_smul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  symm
  exact Finsupp.mapDomain_single

lemma push_closed (p : C(E,F)) {c : Chain j E} (h : IsCycle c) :
    IsCycle (push p j c) := by
  cases j with
  | zero => exact trivial
  | succ j =>
    change boundary j c=0 at h
    change boundary j (push p (j+1) c)=0
    rw [push_edge,h,map_zero]

def point (j : ℕ) (x : E) : Simplex j E := ContinuousMap.const _ x

def tip (j : ℕ) (x : E) : Chain j E := atom (point j x)

lemma tip_in {U : Set E} {x : E} (h : x ∈ U) : ChainIn U (tip j x) := atom_in fun _ => h

def coeff (j : ℕ) : ℚ := ∑ i : Fin (j+1), (-1:ℚ)^i.val

lemma tip_edge (j : ℕ) (x : E) :
    boundary j (tip (j+1) x) = coeff (j+1) • tip j x := by
  rw [tip,atom,boundary,Finsupp.linearCombination_single,one_smul,coeff,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [tip,atom,Finsupp.smul_single,smul_eq_mul,mul_one]
  rfl

lemma coeff_add (j : ℕ) : coeff (j+1) + coeff j = 1 := by
  rw [coeff,coeff,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,Finset.sum_neg_distrib]
  abel

lemma fill_tip {j : ℕ} (x : E) (m : ℚ) (z : IsCycle (m • tip j x)) (h : j=0 → m=0) :
    boundary j (m • tip (j+1) x) = m • tip j x := by
  cases j with
  | zero => rw [h rfl,zero_smul,zero_smul,map_zero]
  | succ j =>
    change boundary j (m • tip (j+1) x)=0 at z
    rw [map_smul,tip_edge,smul_smul] at z
    have a := congrArg (mass j) z
    rw [map_smul,tip,mass_atom,smul_eq_mul,mul_one,map_zero] at a
    rw [map_smul,tip_edge,smul_smul,show m * coeff (j+1+1)=m from by
      rw [← sub_eq_iff_eq_add.mpr (coeff_add (j+1)).symm,mul_sub,mul_one,a,sub_zero]]

end

variable {E F D : Type} [TopologicalSpace E] [MetricSpace F] [TopologicalSpace D]
    {j : ℕ}

def patch (T : Set E) (p : C(E,F)) (y : F) (r : ℝ) := {x∈T | dist (p x) y < r}

def cell (T : Set E) (p : C(E,F)) (j : ℕ) (y : F) (r : ℝ) :=
  supportedChains j (patch T p y r)

def smallOver (T : Set E) (p : C(E,F)) (Y : Set F) (r : ℝ) (c : Chain j E) :=
  ∀ s∈c.support, ∃ y∈Y, ∀ x, s x ∈ patch T p y r

variable {T : Set E} {p : C(E,F)} {Y : Set F} {r r' : ℝ} {y y' : F}

lemma cell_weaken (h : r ≤ r') : cell T p j y r ≤ cell T p j y r' := by
  intro c hc
  rw [cell,mem_supportedChains] at hc ⊢
  intro s i t
  exact ⟨(hc s i t).1,(hc s i t).2.trans_le h⟩

lemma cell_move (h : dist y y' < r) : cell T p j y r ≤ cell T p j y' (2*r) := by
  intro c hc
  rw [cell,mem_supportedChains] at hc ⊢
  intro s i t
  refine ⟨(hc s i t).1,?_⟩
  exact (dist_triangle (p (s t)) y y').trans_lt (by rw [two_mul]; exact add_lt_add (hc s i t).2 h)

lemma cell_edge {c : Chain (j+1) E} (h : c ∈ cell T p (j+1) y r) :
    boundary j c ∈ cell T p j y r := by
  rw [cell,mem_supportedChains] at h ⊢
  exact inside_edge h

lemma cell_in {c : Chain j E} (h : c ∈ cell T p j y r) : ChainIn T c :=
  inside (show patch T p y r ⊆ T from fun _ u => u.1) ((mem_supportedChains _ _).mp h)

lemma cell_push {c : Chain j E} (h : MapsTo p T Y) (i : c ∈ cell T p j y r) :
    push p j c ∈ cell Y (ContinuousMap.id F) j y r := by
  rw [cell,mem_supportedChains] at i ⊢
  apply push_inside _ i
  exact fun _ s => ⟨h s.1,s.2⟩

lemma local_small {c : Chain j E} (h : c ∈ cell T p j y r) (i : y∈Y) :
    smallOver T p Y r c := fun s hs =>
  ⟨y,i,(mem_supportedChains _ _).mp h s (Finsupp.mem_support_iff.mp hs)⟩

lemma small_mono {c : Chain j E} (h : smallOver T p Y r c) (i : r ≤ r') :
    smallOver T p Y r' c := by
  intro s e
  obtain ⟨y,a,b⟩ := h s e
  exact ⟨y,a,fun x => ⟨(b x).1,(b x).2.trans_le i⟩⟩

lemma small_later (h : MapsTo p T Y) {c : Chain j E} (a : ChainIn T c) (hr : 0<r) :
    ∃ l, ∀ m : ℕ, l ≤ m → smallOver T p Y r (((subdivision j)^[m]) c) := by
  let V : ↥Y → Set E := fun t => p ⁻¹' Metric.ball t.val r
  obtain ⟨l,hl⟩ := eventually_subordinate c V
    (fun _ => Metric.isOpen_ball.preimage p.continuous)
    (fun s hs t => ⟨⟨_,h (a s (Finsupp.mem_support_iff.mp hs) t)⟩, Metric.mem_ball_self hr⟩)
  refine ⟨l,fun m i s e => ?_⟩
  obtain ⟨y,b⟩ := (mem_small V _).mp (hl m i) s e
  exact ⟨y.val,y.property,fun t => ⟨iterate_inside m c a s (Finsupp.mem_support_iff.mp e) t,b t⟩⟩

lemma small_image {V : Type} [AddCommGroup V] [Module ℚ V]
    {c : Chain j E} (sm : smallOver T p Y r c)
    (u : Chain j E →ₗ[ℚ] V) (W : Submodule ℚ V)
    (h : ∀ a, ∀ y∈Y, a∈cell T p j y r → u a ∈ W) : u c ∈ W := by
  rw [decompose]
  apply W.sum_mem
  intro s e
  obtain ⟨y,b,i⟩ := sm s e
  exact W.smul_mem _ (h _ y b ((mem_supportedChains _ _).mpr (atom_in i)))

lemma small_eq {V : Type} [AddCommGroup V] [Module ℚ V]
    {c : Chain j E} (sm : smallOver T p Y r c)
    (u v : Chain j E →ₗ[ℚ] V)
    (h : ∀ a, ∀ y∈Y, a∈cell T p j y r → u a = v a) : u c = v c := by
  apply from_atoms
  intro s e
  obtain ⟨y,b,i⟩ := sm s e
  exact h _ y b ((mem_supportedChains _ _).mpr (atom_in i))

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] {l : ℕ}
    {S : Set D} {q : C(D,F)} {u : ℝ}

def controlled (T : Set E) (p : C(E,F)) (Y : Set F) (S : Set D) (q : C(D,F))
    (r u : ℝ) (L : Chain j E →ₗ[ℚ] Chain l D) : Prop :=
  ∀ c, ∀ y∈Y, c ∈ cell T p j y r → L c ∈ cell S q l y u

lemma controlled_in {L : Chain j E →ₗ[ℚ] Chain l D}
    (h : controlled T p Y S q r u L) {c : Chain j E} (i : smallOver T p Y r c) :
    ChainIn S (L c) := by
  rw [← mem_supportedChains]
  apply small_image i
  exact fun c y a e => (mem_supportedChains _ _).mpr (cell_in (h c y a e))

lemma controlled_mono {L : Chain j E →ₗ[ℚ] Chain l D} {u' : ℝ}
    (h : controlled T p Y S q r u L) (i : r'≤r) (b : u≤u') :
    controlled T p Y S q r' u' L :=
  fun c y a e => cell_weaken b (h c y a (cell_weaken i e))

lemma choose_map (hp : MapsTo p T Y) (hr : 0<r) (hu : 2*r ≤ u)
    (W : Submodule ℚ (Chain l D)) (U : Chain l D →ₗ[ℚ] V) (B : Chain j E →ₗ[ℚ] V)
    (h : ∀ c, ∀ y∈Y, c ∈ cell T p j y (2*r) →
      ∃ d ∈ cell S q l y (u/2), d ∈ W ∧ U d=B c) :
    ∃ L : Chain j E →ₗ[ℚ] Chain l D, controlled T p Y S q r u L ∧
      ∀ c, smallOver T p Y r c → L c ∈ W ∧ U (L c)=B c := by
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  have sel (s : Simplex j E) : ∃ d : Chain l D, ∀ y∈Y, (∀ x, s x ∈ patch T p y r) →
      d ∈ cell S q l y u ∧ d ∈ W ∧ U d = B (atom s) := by
    by_cases a : ∃ y∈Y, ∀ x, s x ∈ patch T p y r
    · obtain ⟨y,b,i⟩ := a
      have f : atom s ∈ cell T p j y r := (mem_supportedChains _ _).mpr (atom_in i)
      have m := cell_move (y':=p (s z)) (by rw [dist_comm]; exact (i z).2) f
      obtain ⟨d,c,v,w⟩ := h _ _ (hp (i z).1) m
      refine ⟨d,fun y' _ t => ⟨?_,v,w⟩⟩
      have e := cell_move ((t z).2.trans_le (by linarith : r ≤ u/2)) c
      rwa [show 2*(u/2)=u by ring] at e
    exact ⟨0,fun y b i => (a ⟨y,b,i⟩).elim⟩
  choose f hf using sel
  let L := Finsupp.linearCombination ℚ f
  have a (s) : L (atom s)=f s := by rw [atom,Finsupp.linearCombination_single,one_smul]
  have data (c : Chain j E) (y : F) (i : y∈Y) (b : c∈cell T p j y r) :
      L c∈cell S q l y u ∧ L c∈W ∧ U (L c)=B c := by
    have t (s) (e : s∈c.support) := hf s y i ((mem_supportedChains _ _).mp b s (Finsupp.mem_support_iff.mp e))
    rw [decompose L,decompose B,map_sum]
    refine ⟨Submodule.sum_mem _ (fun s e => Submodule.smul_mem _ _ ?_),
      W.sum_mem (fun s e => W.smul_mem _ ?_),Finset.sum_congr rfl ?_⟩
    · rw [a]; exact (t s e).1
    · rw [a]; exact (t s e).2.1
    intro s e
    rw [map_smul,a,(t s e).2.2]
  exact ⟨L,fun c y i b => (data c y i b).1,fun c sm =>
    ⟨small_image sm L W (fun a y b t => (data a y b t).2.1),
      small_eq sm (U.comp L) B (fun a y b t => (data a y b t).2.2)⟩⟩
end


end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical


variable {E F : Type} [TopologicalSpace E] [MetricSpace F]
    {p : C(E,F)} {T : Set E} {Y : Set F} {j : ℕ}
    {u r r' : ℝ}

abbrev idF (F : Type) [TopologicalSpace F] := ContinuousMap.id F

def fixSpace (A : ∀ i, Module.End ℚ (Chain i E)) (j : ℕ) :=
  (A j - LinearMap.id).ker

lemma fixed_iff {A : ∀ i, Module.End ℚ (Chain i E)} {c : Chain j E} :
    c∈fixSpace A j ↔ A j c = c := by
  rw [fixSpace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

def localFill (T : Set E) (p : C(E,F)) (Y : Set F)
    (A : ∀ i, Module.End ℚ (Chain i E)) (j : ℕ) (r u : ℝ) : Prop :=
  ∀ c, ∀ y∈Y, c∈cell T p j y r → c∈fixSpace A j → IsCycle c →
    (j=0 → mass j c=0) →
    ∃ d∈cell T p (j+1) y u, d∈fixSpace A (j+1) ∧ boundary j d=c

lemma fill_mono {A : ∀ i, Module.End ℚ (Chain i E)}
    (h : localFill T p Y A j r u) (i : r' ≤ r) :
    localFill T p Y A j r' u :=
  fun c y b t => h c y b (cell_weaken i t)

/-- Chain data on a compact finite quotient. -/
structure Scheme (T : Set E) (p : C(E,F)) (Y : Set F) where
  image : MapsTo p T Y
  A : ∀ i, Module.End ℚ (Chain i E)
  full : ∀ j (c : Chain j E), A j c ∈ fixSpace A j
  norm : ∀ j (c : Chain j E), mass j (A j c)=mass j c
  comm : ∀ j (c : Chain (j+1) E), boundary j (A (j+1) c)=A j (boundary j c)
  localize : ∀ j y r, ∀ c∈cell T p j y r, A j c∈cell T p j y r
  vertex : ∀ y∈Y, ∀ r : ℝ, 0<r →
    ∃ z ∈ cell T p 0 y r, z∈fixSpace A 0 ∧ mass 0 z=1
  shrink : ∀ j, ∀ u : ℝ, 0<u → ∃ r, 0<r ∧ localFill T p Y A j r u

/-- L lifts cycles, H compares the projection with identity,
K compares the lift of a projection with the group average. -/
structure Layer (d : Scheme T p Y) (j : ℕ) (r u : ℝ) where
  L : Chain j F →ₗ[ℚ] Chain j E
  H : Chain j F →ₗ[ℚ] Chain (j+1) F
  K : Chain j E →ₗ[ℚ] Chain (j+1) E
  lift_control : controlled Y (idF F) Y T p r u L
  proj_control : controlled Y (idF F) Y Y (idF F) r u H
  av_control : controlled T p Y T p r u K
  lift_fix : ∀ c, smallOver Y (idF F) Y r c → L c∈fixSpace d.A j
  av_fix : ∀ c, smallOver T p Y r c → K c∈fixSpace d.A (j+1)
  closed : ∀ c, smallOver Y (idF F) Y r c → IsCycle c → IsCycle (L c)
  aug : j=0 → ∀ c, smallOver Y (idF F) Y r c → mass j (L c) = mass j c
  proj : ∀ c, smallOver Y (idF F) Y r c → IsCycle c →
    boundary j (H c)=c-push p j (L c)
  av : ∀ c, smallOver T p Y r c → IsCycle c →
    boundary j (K c)=d.A j c-L (push p j c)

abbrev trivialA (F : Type) [TopologicalSpace F] (j : ℕ) :
    Module.End ℚ (Chain j F) := LinearMap.id

def Acyclic (Y : Set F) :=
  ∀ j, ∀ u : ℝ, 0<u → ∃ r, 0<r ∧ localFill Y (idF F) Y (trivialA F) j r u

lemma smaller (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ∃ r : ℝ, 0<r ∧ 2*r≤a ∧ 2*r≤b := by
  refine ⟨min a b / 2,half_pos (lt_min ha hb),?_,?_⟩
  · rw [show 2*(min a b/2)=min a b by ring]; exact min_le_left _ _
  · rw [show 2*(min a b/2)=min a b by ring]; exact min_le_right _ _

lemma to_Y {c : Chain j E} (d : Scheme T p Y) (h : smallOver T p Y r c) :
    smallOver Y (idF F) Y r (push p j c) := by
  intro s e
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f:=fun w : Simplex j E => p.comp w) (s:=c) e)
  obtain ⟨y,b,v⟩ := h _ hw
  exact ⟨y,b,fun t => ⟨d.image (v t).1,(v t).2⟩⟩

lemma local_to_Y {c : Chain j E} {y : F} (d : Scheme T p Y) (i : y∈Y) (h : c ∈ cell T p j y r) :
    smallOver Y (idF F) Y r (push p j c) :=
  local_small (cell_push d.image h) i

lemma simple_cluster (d : Scheme T p Y) (c : Chain j E) 
    (z : IsCycle c) : IsCycle (d.A j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c=0 at z
    change boundary j (d.A (j+1) c)=0
    rw [d.comm,z,map_zero]


end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical


variable {E F : Type} [TopologicalSpace E] [MetricSpace F]
    {p : C(E,F)} {T : Set E} {Y : Set F} {j : ℕ}
    {u r v b : ℝ}

structure Lift (d : Scheme T p Y) (j : ℕ) (r u : ℝ) where
  L : Chain j F →ₗ[ℚ] Chain j E
  control : controlled Y (idF F) Y T p r u L
  fixed : ∀ c, smallOver Y (idF F) Y r c → L c∈fixSpace d.A j
  closed : ∀ c, smallOver Y (idF F) Y r c → IsCycle c → IsCycle (L c)
  aug : j=0 → ∀ c, smallOver Y (idF F) Y r c → mass j (L c)=mass j c

abbrev EndC (E : Type) [TopologicalSpace E] (j : ℕ) := Module.End ℚ (Chain j E)

def PatchCycle (T : Set E) (p : C(E,F)) (A : ∀ i, EndC E i)
    (j : ℕ) (y : F) (v : ℝ) (a : Chain j E) : Prop :=
  a∈cell T p j y v ∧ a∈fixSpace A j ∧ IsCycle a ∧ (j=0 → mass j a=0)

structure Partial (d : Scheme T p Y) (j : ℕ) (r v : ℝ) extends Lift d j r v where
  B : EndC F j
  C : EndC E j
  pcycle : ∀ a, ∀ y∈Y, a∈cell Y (idF F) j y r → PatchCycle Y (idF F) (trivialA F) j y v (B a)
  acycle : ∀ a, ∀ y∈Y, a∈cell T p j y r → PatchCycle T p d.A j y v (C a)
  proj : ∀ a, IsCycle a → B a=a-push p j (L a)
  av : ∀ a, IsCycle a → C a=d.A j a-L (push p j a)

lemma Partial.complete {d : Scheme T p Y} (g : Partial d j r v)
    (h : localFill T p Y d.A j v (u/2))
    (i : localFill Y (idF F) Y (trivialA F) j v (u/2))
    (hr : 0<r) (hu : r ≤ u) (hv : v ≤ u) :
    Nonempty (Layer d j (r/2) u) := by
  have eq : 2*(r/2)=r := by ring
  obtain ⟨H,k,s⟩ := choose_map (show MapsTo (idF F) Y Y from fun _ a => a)
    (half_pos hr) (eq.le.trans hu) (fixSpace (trivialA F) (j+1))
    (boundary j) g.B (S:=Y) (q:=idF F) (by
      rw [eq]
      intro a y y₀ z
      obtain ⟨u₁,u₂,u₃,u₄⟩ := g.pcycle a y y₀ z
      exact i _ _ y₀ u₁ u₂ u₃ u₄)
  obtain ⟨K,k',s'⟩ := choose_map d.image (half_pos hr) (eq.le.trans hu)
    (fixSpace d.A (j+1)) (boundary j) g.C (S:=T) (q:=p) (by
      rw [eq]
      intro a y y₀ z
      obtain ⟨u₁,u₂,u₃,u₄⟩ := g.acycle a y y₀ z
      exact h _ _ y₀ u₁ u₂ u₃ u₄)
  have a : r/2 ≤ r := by linarith
  refine ⟨⟨g.L,H,K,controlled_mono g.control a hv,k,k',
    fun c e => g.fixed c (small_mono e a),fun c e => (s' c e).1,
    fun c e => g.closed c (small_mono e a), fun z c e => g.aug z c (small_mono e a),
    fun c e z => (s c e).2.trans (g.proj c z),fun c e z => (s' c e).2.trans (g.av c z)⟩⟩

lemma zero_partial (d : Scheme T p Y) (hv : 0<v) :
    ∃ r, 0<r ∧ r≤v ∧ Nonempty (Partial d 0 r v) := by
  obtain ⟨r,hr,b,_⟩ := smaller v v hv hv
  have i : r≤v := by linarith
  obtain ⟨L,k,s⟩ := choose_map (show MapsTo (idF F) Y Y from fun _ a => a) hr b
    (fixSpace d.A 0) (mass 0) (mass 0) (S:=T) (q:=p) (by
      intro c y a _
      obtain ⟨z,u,w,t⟩ := d.vertex _ a _ (half_pos hv)
      exact ⟨mass 0 c • z,Submodule.smul_mem _ _ u,Submodule.smul_mem _ _ w,
        by rw [map_smul,t,smul_eq_mul,mul_one]⟩)
  let l : Lift d 0 r v :=
    ⟨L,k,fun c e => (s c e).1,fun _ _ _ => trivial,fun _ c e => (s c e).2⟩
  refine ⟨r,hr,i,⟨⟨l,LinearMap.id-(push p 0).comp L,d.A 0-L.comp (push p 0),
    ?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩⟩⟩
  · intro a y t e
    simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
    refine ⟨Submodule.sub_mem _ (cell_weaken i e) (cell_push d.image (k _ _ t e)),
      fixed_iff.mpr rfl,trivial,fun _ => ?_⟩
    rw [map_sub,mass_push,(s a (local_small e t)).2,sub_self]
  intro a y t e
  simp only [LinearMap.sub_apply,LinearMap.comp_apply]
  have g := s _ (local_to_Y d t e)
  refine ⟨Submodule.sub_mem _ (cell_weaken i (d.localize _ _ _ _ e)) (k _ _ t (cell_push d.image e)),
    Submodule.sub_mem _ (d.full _ _) g.1,trivial,fun _ => ?_⟩
  rw [map_sub,d.norm,g.2,mass_push,sub_self]


end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical


open VerifiedStokes.W863AffineWords VerifiedStokes.W863WordRealization

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}

def edges (T : Set E) (j : ℕ) := (supportedChains (j+1) T).map (boundary j)

lemma in_edges {T : Set E} {c : Chain j E} :
    c ∈ edges T j ↔ ∃ b, ChainIn T b ∧ boundary j b=c := by
  simp only [edges,Submodule.mem_map,mem_supportedChains]

lemma same_edges (T : Set E) (j : ℕ) :
    span ℚ {c : Chain j E | ∃ b, ChainIn T b ∧ boundary j b=c} = edges T j :=
  le_antisymm (span_le.mpr fun _ h => in_edges.mpr h)
    (fun _ h => Submodule.subset_span (in_edges.mp h))

lemma edges_push {S : Set F} {T : Set E} {p : C(E,F)} (i : MapsTo p T S)
    {c : Chain j E} (h : c ∈ edges T j) : push p j c ∈ edges S j := by
  obtain ⟨a,b,rfl⟩ := in_edges.mp h
  exact in_edges.mpr ⟨_,push_inside i b,push_edge p a⟩

lemma push_realize {n : ℕ} (p : C(E,F)) (s : Simplex n E)
    (v : (Fin (j+1) → BarySimplex n) →₀ ℚ) :
    push p j (realize s j v)=realize (p.comp s) j v := by
  suffices h : (push p j).comp (realize s j) = realize (p.comp s) j from
    LinearMap.congr_fun h v
  apply Finsupp.lhom_ext
  intro t a
  simp only [LinearMap.comp_apply,realize_single]
  exact Finsupp.mapDomain_single

lemma push_subdivision (p : C(E,F)) (c : Chain j E) :
    push p j (subdivision j c)=subdivision j (push p j c) := by
  change ((push p j).comp (subdivision j)) c=((subdivision j).comp (push p j)) c
  apply from_atoms
  intro s _
  simp only [LinearMap.comp_apply,push_atom]
  simp only [subdivision,atom,lift_single,one_smul,push_realize]

lemma iterate_push (p : C(E,F)) (m : ℕ) (c : Chain j E) :
    push p j (((subdivision j)^[m]) c)=((subdivision j)^[m]) (push p j c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',push_subdivision,ih,Function.iterate_succ_apply']

lemma iterate_edge (m : ℕ) (c : Chain (j+1) E) :
    boundary j (((subdivision (j+1))^[m]) c)=((subdivision j)^[m]) (boundary j c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',boundary_subdivision,ih,Function.iterate_succ_apply']

lemma edge_iter {T : Set E} {c : Chain j E} (m : ℕ) (i : ChainIn T c) (z : IsCycle c) :
    c-((subdivision j)^[m]) c ∈ edges T j :=
  in_edges.mpr (iterate_filling m c i z)
end

variable {E F : Type} [TopologicalSpace E] [MetricSpace F]
    {p : C(E,F)} {T : Set E} {Y : Set F} {j : ℕ}
    {u r v b : ℝ}


set_option maxHeartbeats 1600000 in
lemma successor_partial (d : Scheme T p Y) (hv : 0<v)
    (prev : ∀ w, 0<w → ∃ r, 0<r ∧ Nonempty (Layer d j r w)) :
    ∃ r, 0<r ∧ r≤v ∧ Nonempty (Partial d (j+1) r v) := by
  obtain ⟨a,a₀,h⟩ := d.shrink j _ (half_pos hv)
  let w := min a v
  obtain ⟨b,b₀,⟨g⟩⟩ := prev w (lt_min a₀ hv)
  obtain ⟨r,hr,m,t⟩ := smaller b v b₀ hv
  have rb : r ≤ b := by linarith
  have rv : r ≤ v := by linarith
  have wv : w ≤ v := min_le_right _ _
  obtain ⟨L,k,s⟩ := choose_map (show MapsTo (idF F) Y Y from fun _ i => i) hr t
    (fixSpace d.A (j+1)) (boundary j) (g.L.comp (boundary j)) (S:=T) (q:=p) (by
      intro c y i e
      have u := cell_weaken m (cell_edge e)
      have l := local_small u i
      refine h _ _ i (cell_weaken (min_le_left _ _) (g.lift_control _ _ i u))
        (g.lift_fix _ l) (g.closed _ l (isCycle_boundary _ _)) ?_
      intro z
      rw [LinearMap.comp_apply,g.aug z _ l]
      subst j
      exact mass_edge c)
  have close (c) (e : smallOver Y (idF F) Y r c) (z : IsCycle c) : IsCycle (L c) := by
    change boundary j c=0 at z
    change boundary j (L c)=0
    rw [(s c e).2,LinearMap.comp_apply,z,map_zero]
  let l : Lift d (j+1) r v :=
    ⟨L,k,fun c e => (s c e).1,close,fun z => (Nat.succ_ne_zero _ z).elim⟩
  let B : EndC F (j+1) := LinearMap.id - (push p (j+1)).comp L - g.H.comp (boundary j)
  let C : EndC E (j+1) := d.A (j+1) - L.comp (push p (j+1)) - g.K.comp (boundary j)
  have pb (c) (z : IsCycle c) : B c = c - push p (j+1) (L c) := by
    change boundary j c=0 at z
    simp only [B,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,z,map_zero,sub_zero]
  have pc (c) (z : IsCycle c) : C c = d.A (j+1) c - L (push p (j+1) c) := by
    change boundary j c=0 at z
    simp only [C,LinearMap.sub_apply,LinearMap.comp_apply,z,map_zero,sub_zero]
  refine ⟨r,hr,rv,⟨⟨l,B,C,?_,?_,pb,pc⟩⟩⟩
  · intro c y y₀ e
    have f := cell_weaken rb (cell_edge e)
    have x := g.proj _ (local_small f y₀) (isCycle_boundary j c)
    have u := cell_weaken wv (g.proj_control _ _ y₀ f)
    simp only [B,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply]
    refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ (cell_weaken rv e)
        (cell_push d.image (k _ _ y₀ e))) u,fixed_iff.mpr rfl,?_,fun z => (Nat.succ_ne_zero _ z).elim⟩
    change boundary j _=0
    rw [map_sub,map_sub,push_edge,(s _ (local_small e y₀)).2,LinearMap.comp_apply,x,sub_self]
  intro c y y₀ e
  have f := cell_weaken rb (cell_edge e)
  have x := g.av _ (local_small f y₀) (isCycle_boundary j c)
  have u := cell_weaken wv (g.av_control _ _ y₀ f)
  have i := cell_push d.image e
  have q := s _ (local_small i y₀)
  simp only [C,LinearMap.sub_apply,LinearMap.comp_apply]
  refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ (cell_weaken rv (d.localize _ _ _ _ e))
      (k _ _ y₀ i)) u,Submodule.sub_mem _ (Submodule.sub_mem _ (d.full _ _) q.1)
      (g.av_fix _ (local_small f y₀)),?_,fun z => (Nat.succ_ne_zero _ z).elim⟩
  change boundary j _=0
  rw [map_sub,map_sub,d.comm,q.2,LinearMap.comp_apply,push_edge,x,sub_self]

lemma all_layers (d : Scheme T p Y) (y : Acyclic Y) (j : ℕ) :
    ∀ u, 0<u → ∃ r, 0<r ∧ Nonempty (Layer d j r u) := by
  have finish (j : ℕ)
      (partialLayers : ∀ v, 0<v → ∃ r, 0<r ∧ r≤v ∧ Nonempty (Partial d j r v)) :
      ∀ u, 0<u → ∃ r, 0<r ∧ Nonempty (Layer d j r u) := by
    intro u hu
    obtain ⟨a,ha,f⟩ := d.shrink j _ (half_pos hu)
    obtain ⟨b,hb,g⟩ := y j _ (half_pos hu)
    let v := min (min a b) u
    have va : v≤a := (min_le_left _ _).trans (min_le_left _ _)
    have vb : v≤b := (min_le_left _ _).trans (min_le_right _ _)
    have vu : v≤u := min_le_right _ _
    obtain ⟨r,hr,rv,⟨i⟩⟩ := partialLayers v (lt_min (lt_min ha hb) hu)
    exact ⟨r/2,half_pos hr,i.complete (fill_mono f va) (fill_mono g vb) hr (rv.trans vu) vu⟩
  induction j with
  | zero => exact finish 0 (fun _ h => zero_partial d h)
  | succ j ih => exact finish (j+1) (fun _ h => successor_partial d h ih)


end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical


open VerifiedStokes.W863AffineWords VerifiedStokes.W863WordRealization

variable {E F : Type} [TopologicalSpace E] [MetricSpace F]
    {p : C(E,F)} {T : Set E} {Y : Set F} {j : ℕ}
    {u r : ℝ}

lemma local_lift_edge {d : Scheme T p Y} (g : Layer d j r u)
    (h : localFill T p Y d.A j u 1) (c : Chain (j+1) F)
    (sm : smallOver Y (idF F) Y r c) : g.L (boundary j c) ∈ edges T j := by
  change (g.L.comp (boundary j)) c ∈ edges T j
  apply small_image sm
  intro a y i t
  have b := cell_edge t
  have e := local_small b i
  have z (u : j=0) : mass j (g.L (boundary j a))=0 := by
    rw [g.aug u _ e]
    subst j
    exact mass_edge a
  obtain ⟨v,t,_,w⟩ := h _ _ i (g.lift_control _ _ i b)
    (g.lift_fix _ e) (g.closed _ e (isCycle_boundary _ _)) z
  exact in_edges.mpr ⟨v,cell_in t,w⟩

lemma transfer_up (d : Scheme T p Y) (a : Acyclic Y) (c : Chain j F)
    (i : ChainIn Y c) (z : IsCycle c) :
    ∃ b, ChainIn T b ∧ IsCycle b ∧ push p j b-c ∈ edges Y j := by
  obtain ⟨r,h,⟨g⟩⟩ := all_layers d a j 1 zero_lt_one
  obtain ⟨m,k⟩ := small_later (show MapsTo (idF F) Y Y from fun _ t => t) i h
  let v := ((subdivision j)^[m]) c
  have u : IsCycle v := iterate_cycle m c z
  have f := k m le_rfl
  refine ⟨g.L v,controlled_in g.lift_control f,g.closed v f u,?_⟩
  have a₀ : v-push p j (g.L v) ∈ edges Y j :=
    in_edges.mpr ⟨_,controlled_in g.proj_control f,g.proj v f u⟩
  have b₀ := (edges Y j).neg_mem ((edges Y j).add_mem (edge_iter m i z) a₀)
  change -(c-v+(v-push p j (g.L v))) ∈ edges Y j at b₀
  rwa [sub_add_sub_cancel,neg_sub] at b₀

lemma transfer_down (d : Scheme T p Y) (a : Acyclic Y)
    {c : Chain j E} (i : ChainIn T c) (z : IsCycle c)
    (x : push p j c ∈ edges Y j) : d.A j c ∈ edges T j := by
  obtain ⟨b,t,e⟩ := in_edges.mp x
  obtain ⟨u,w,f⟩ := d.shrink j 1 zero_lt_one
  obtain ⟨r,h,⟨g⟩⟩ := all_layers d a j u w
  obtain ⟨l,hl⟩ := small_later d.image i h
  obtain ⟨k,hk⟩ := small_later (show MapsTo (idF F) Y Y from fun _ u => u) t h
  let m := max l k
  let v := ((subdivision j)^[m]) c
  have s := hl m (le_max_left _ _)
  have a₀ : d.A j v-g.L (push p j v) ∈ edges T j :=
    in_edges.mpr ⟨_,controlled_in g.av_control s,g.av v s (iterate_cycle m c z)⟩
  have a₁ := local_lift_edge g f _ (hk m (le_max_right _ _))
  rw [iterate_edge,e,← iterate_push] at a₁
  change g.L (push p j v)∈edges T j at a₁
  have a₂ : d.A j v ∈ edges T j := by
    simpa only [sub_add_cancel] using (edges T j).add_mem a₀ a₁
  obtain ⟨u₀,i₀,e₀⟩ := iterate_filling m c i z
  have t₀ : ChainIn T (d.A (j+1) u₀) := by
    rw [← mem_supportedChains,decompose]
    apply Submodule.sum_mem
    intro q hq
    apply Submodule.smul_mem
    let y := p (q _root_.stdSimplex.barycenter)
    obtain ⟨R,bR⟩ := (isCompact_range (p.comp q).continuous).isBounded.subset_ball y
    apply (mem_supportedChains _ _).mpr
    apply cell_in (p:=p) (y:=y) (r:=R)
    apply d.localize _ y R
    exact (mem_supportedChains _ _).mpr (atom_in (fun x =>
      ⟨i₀ q (Finsupp.mem_support_iff.mp hq) x, bR ⟨x,rfl⟩⟩))
  have t₁ : d.A j c-d.A j v ∈ edges T j := by
    exact in_edges.mpr ⟨_,t₀,by rw [d.comm,e₀,map_sub]⟩
  simpa only [sub_add_cancel] using (edges T j).add_mem t₁ a₂


end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical


section
variable {E F I : Type} [TopologicalSpace E] [MetricSpace F] [Fintype I] [Nonempty I]
    {p : C(E,F)} {T : Set E} {Y : Set F} {j : ℕ}

/-- A finite list of symmetries, closed under right translations of the list.
Repetitions are harmless. -/
structure Cover (T : Set E) (p : C(E,F)) (Y : Set F) (I : Type) where
  img : MapsTo p T Y
  act : I → C(E,E)
  preserve : ∀ i, MapsTo (act i) T T
  fix : ∀ i, ∀ x∈T, p (act i x)=p x
  perm : ∀ i, ∃ e : Equiv.Perm I, ∀ a, act (e a) = (act a).comp (act i)
  onto : ∀ y∈Y, ∃ x∈T, p x=y
  trans : ∀ x∈T, ∀ x'∈T, p x=p x' → ∃ i, act i x=x'

namespace Cover
variable (d : Cover T p Y I)

def mean (j : ℕ) : Module.End ℚ (Chain j E) :=
  (Fintype.card I : ℚ)⁻¹ • ∑ i, push (d.act i) j

lemma mean_apply (c : Chain j E) :
    d.mean j c = (Fintype.card I : ℚ)⁻¹ • ∑ i, push (d.act i) j c := by
  rw [mean,LinearMap.smul_apply,LinearMap.sum_apply]

lemma scalar_sum {V : Type} [AddCommGroup V] [Module ℚ V] (x : V) :
    (Fintype.card I : ℚ)⁻¹ • ∑ _i : I, x = x := by
  have h : (Fintype.card I : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ h]

lemma mean_swap (i : I) (c : Chain j E) :
    d.mean j (push (d.act i) j c)=d.mean j c := by
  obtain ⟨e,h⟩ := d.perm i
  rw [mean_apply,mean_apply,← Equiv.sum_comp e (fun a => push (d.act a) j c)]
  simp only [h,push_twice]

lemma mean_fixed (c : Chain j E) : d.mean j c∈fixSpace d.mean j := by
  apply fixed_iff.mpr
  calc
    _ = d.mean j ((Fintype.card I : ℚ)⁻¹ • ∑ i, push (d.act i) j c) := congrArg (d.mean j) (d.mean_apply c)
    _ = _ := by rw [map_smul,map_sum]; simp only [mean_swap,scalar_sum]

lemma mean_mass (c : Chain j E) : mass j (d.mean j c)=mass j c := by
  rw [mean_apply,map_smul,map_sum]
  simp only [mass_push,scalar_sum]

lemma mean_edge (c : Chain (j+1) E) :
    boundary j (d.mean (j+1) c)=d.mean j (boundary j c) := by
  rw [mean_apply,mean_apply,map_smul,map_sum]
  simp only [push_edge]

lemma mean_cell (y : F) (r : ℝ) (c : Chain j E) (h : c∈cell T p j y r) :
    d.mean j c∈cell T p j y r := by
  rw [mean_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [cell,mem_supportedChains] at h ⊢
  apply push_inside _ h
  exact fun x b => ⟨d.preserve i b.1,by rw [d.fix i x b.1]; exact b.2⟩

lemma mean_tip {x x' : E} (h : x∈T) (t : x'∈T) (e : p x=p x') :
    d.mean j (tip j x)=d.mean j (tip j x') := by
  obtain ⟨i,rfl⟩ := d.trans x h x' t e
  symm
  have u := d.mean_swap i (tip j x)
  rw [tip,push_atom] at u
  exact u

lemma mean_vertex (y : F) (s : y∈Y) (r : ℝ) (i : 0<r) :
    ∃ z∈cell T p 0 y r, z∈fixSpace d.mean 0 ∧ mass 0 z=1 := by
  obtain ⟨x,t,rfl⟩ := d.onto y s
  refine ⟨_,d.mean_cell _ _ (tip 0 x) ?_,d.mean_fixed _,?_⟩
  · exact (mem_supportedChains _ _).mpr (tip_in ⟨t,by rwa [dist_self]⟩)
  rw [mean_mass,tip,mass_atom]

include d in
lemma fin_fiber (y : F) (h : y∈Y) : {x∈T | p x=y}.Finite := by
  obtain ⟨x,i,rfl⟩ := d.onto y h
  refine (Set.finite_range (fun a => d.act a x)).subset ?_
  exact fun t e => d.trans x i t e.1 e.2.symm

lemma mean_cancel {G : Type} [AddCommGroup G] [Module ℚ G]
    (f : Chain j E →ₗ[ℚ] G) (inv : ∀ i c, f (push (d.act i) j c) = f c)
    (c : Chain j E) : f (d.mean j c)=f c := by
  rw [mean_apply,map_smul,map_sum]
  simp only [inv,scalar_sum]

end Cover
end


end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section
open CategoryTheory VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863NaturalCylinder
open VerifiedStokes.W863PrismTransport VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863SmallRepresentatives VerifiedStokes.W863RipsRealization
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {U V : Set E}

lemma local_prism (Q : E → E) (R : C(E,E)) (fixed : ∀ x∈U, R x=x)
    (a : Chain j E) (hx : ChainIn U a) (hz : IsCycle a)
    (tube : ∀ s∈a.support, ∀ x, ∀ t ∈ Icc (0:ℝ) 1,
      R (blend t (s x) ((transform id Q).obj s x))∈V) :
    ∃ b : Chain (j+1) E, ChainIn V b ∧ boundary j b=a-rounded id Q R j a := by
  let A := transform id Q
  let H := homotopy A R R.continuous
  let z := rounded id Q R j a
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded id Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have boundary_eq : boundary j (prism H j a) = a - z :=
    (boundary_on_cycle H a hz).trans (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)
  have in_prism : ChainIn V (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    intro t
    let x := _root_.stdSimplex.map (spatial i) t
    let w := _root_.stdSimplex.map (temporal i) t
    exact tube s hs x (w.val 1) ⟨w.property.1 1,_root_.stdSimplex.le_one w 1⟩
  exact ⟨_,in_prism,boundary_eq⟩

lemma obj_const {s : Simplex j E} {Q : E → E} {v : E} (same : ∀ t, Q (s t)=v) :
    (transform id Q).obj s = point j v := by
  apply ContinuousMap.ext
  intro x
  change (∑ i, x.val i • Q (s (_root_.stdSimplex.vertex i))) = v
  simp only [same,← Finset.sum_smul,x.property.2,one_smul]

lemma push_const (x : E) (c : Chain j E) :
    push (ContinuousMap.const E x) j c = mass j c • tip j x := by
  rw [decompose,decompose (mass j),Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mass_atom,smul_eq_mul,mul_one,push_atom]
  rfl

end

end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section
open Metric
variable {E F : Type} [MetricSpace E] [MetricSpace F] {T : Set E} {Y : Set F}

def near (T : Set E) : Prop := IsCompact T ∧ ∃ O, IsOpen O ∧ T ⊆ O ∧
  ∃ r : E → E, ContinuousOn r O ∧ MapsTo r O T ∧ ∀ x∈T, r x=x

lemma extend_near [TietzeExtension.{0,0} E] (h : near T) :
    ∃ R : C(E,E), (∀ x∈T, R x=x) ∧ ∃ U, IsOpen U ∧ T ⊆ U ∧ MapsTo R U T := by
  obtain ⟨hc,O,ho,ht,r,hr,hf,hx⟩ := h
  obtain ⟨U,hu,hs,i⟩ := normal_exists_closure_subset hc.isClosed ho ht
  let f : C(↥(closure U),E) := ⟨_,continuousOn_iff_continuous_restrict.mp (hr.mono i)⟩
  obtain ⟨R,e⟩ := f.exists_restrict_eq isClosed_closure
  have same (x : E) (m : x∈U) : R x=r x :=
    DFunLike.congr_fun e ⟨x,subset_closure m⟩
  refine ⟨R,fun x m => (same x (hs m)).trans (hx x m),U,hu,hs,?_⟩
  intro x m
  rw [same x m]
  exact hf (i (subset_closure m))

lemma inverse_tube (p : C(E,F)) (h : IsCompact T) {V : Set E} (o : IsOpen V)
    (y : F) (i : ∀ x∈T, p x=y → x∈V) :
    ∃ r : ℝ, 0<r ∧ patch T p y r ⊆ V := by
  have m : y ∈ (p '' (T ∩ Vᶜ))ᶜ := by
    rintro ⟨x,⟨t,k⟩,e⟩
    exact k (i x t e)
  obtain ⟨r,a,b⟩ := Metric.isOpen_iff.mp
    (((h.inter_right o.isClosed_compl).image p.continuous).isClosed.isOpen_compl) y m
  refine ⟨r,a,?_⟩
  intro x c
  by_contra g
  exact b (mem_ball.mpr c.2) ⟨x,⟨c.1,g⟩,rfl⟩

lemma separate_finite {D : Set E} (fin : D.Finite) {U : Set E} (o : IsOpen U)
    (i : D ⊆ U) :
    ∃ r : ↥D → ℝ, (∀ x, 0 < r x) ∧ (∀ x : ↥D, ball (x:E) (r x) ⊆ U) ∧
      ∀ x y : ↥D, ∀ z, z∈ball (x:E) (r x) → z∈ball (y:E) (r y) → x=y := by
  have aux (x : ↥D) : ∃ r : ℝ, 0 < r ∧ ball (x:E) r ⊆ U ∧
      ∀ y : ↥D, x≠y → 2*r ≤ dist (x:E) (y:E) := by
    let V := U ∩ (D \ {(x:E)})ᶜ
    have ov : IsOpen V := o.inter (fin.sdiff.isClosed.isOpen_compl)
    have m : (x:E)∈V := ⟨i x.property, fun b => b.2 rfl⟩
    obtain ⟨t,a,b⟩ := Metric.isOpen_iff.mp ov x m
    refine ⟨t/2,half_pos a,fun z k => (b (ball_subset_ball (half_le_self a.le) k)).1,?_⟩
    intro y e
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),dist_comm]
    exact le_of_not_gt fun h => (b (mem_ball.mpr h)).2 ⟨y.property,fun g => e (Subtype.ext (Eq.symm g))⟩
  choose r a b c using aux
  refine ⟨r,a,b,?_⟩
  intro x y z s t
  by_contra e
  have k := c x y e
  have l := c y x (Ne.symm e)
  rw [dist_comm] at l
  have g := mem_ball.mp s
  rw [dist_comm] at g
  linarith [dist_triangle (x:E) z (y:E),mem_ball.mp t]


lemma names_of_components {D : Set E} {r : ↥D → ℝ}
    (uniq : ∀ x y : ↥D, ∀ z, z∈ball (x:E) (r x) → z∈ball (y:E) (r y) → x=y) :
    ∃ Q : E → E, ∀ j (s : Simplex j E), (∀ t, s t ∈ ⋃ x : ↥D, ball (x:E) (r x)) →
      ∃ x : ↥D, ∀ t, Q (s t)=x ∧ s t∈ball (x:E) (r x) := by
  let U := fun x : ↥D => ball (x:E) (r x)
  let Q := fun z : E => if h : ∃ x, z∈U x then (h.choose:E) else z
  have onB (x : ↥D) (z : E) (i : z∈U x) : Q z=x := by
    have h : ∃ y, z∈U y := ⟨x,i⟩
    rw [show Q z=(h.choose:E) by simp only [Q,dif_pos h]]
    exact congrArg Subtype.val (uniq _ x z h.choose_spec i)
  refine ⟨Q,?_⟩
  intro j s h
  let t₀ := _root_.stdSimplex.vertex (0 : Fin (j+1)) (S:=ℝ)
  obtain ⟨x,hx⟩ := mem_iUnion.mp (h t₀)
  let V := ⋃ y : ↥D, ⋃ _ : y≠x, U y
  have op : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have dj : Disjoint (U x) V := by
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨y,hy⟩ := mem_iUnion.mp hv
    obtain ⟨e,he⟩ := mem_iUnion.mp hy
    exact e (uniq y x z he hz)
  have sub : range s ⊆ U x ∪ V := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨y,hy⟩ := mem_iUnion.mp (h t)
    by_cases e : y=x
    · exact Or.inl (e ▸ hy)
    exact Or.inr (mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨e,hy⟩⟩)
  have a : range s ⊆ U x := (isPreconnected_range s.continuous).subset_left_of_subset_union
    isOpen_ball op dj sub ⟨_,mem_range_self t₀,hx⟩
  exact ⟨x,fun t => ⟨onB x (s t) (a (mem_range_self t)), a (mem_range_self t)⟩⟩
end

end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section
open Metric VerifiedStokes.W863PrismCoordinates
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F]
    {T : Set E} {Y : Set F} {p : C(E,F)} {I : Type} [Fintype I] [Nonempty I]

lemma blend_ball {x z : E} {r t : ℝ} (h : z∈ball x r) (w : t∈Icc (0:ℝ) 1) :
    blend t z x ∈ ball x r := by
  have a : 1-t∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr w.2,sub_le_self _ w.1⟩
  have e : blend t z x=blend (1-t) x z := by
    simp only [blend,sub_smul,smul_sub,one_smul]
    abel
  rw [e,mem_ball]
  exact lt_of_le_of_lt (dist_blend a x z) (mem_ball.mp h)

def Clusters (T : Set E) (p : C(E,F)) (y : F) (r u : ℝ) : Prop :=
  ∃ (R : C(E,E)) (Q : E → E), (∀ z∈T,R z=z) ∧
  ∀ j (s : Simplex j E), (∀ t, s t∈patch T p y r) →
    ∃ x∈T, p x=y ∧ (∀ t,Q (s t)=x) ∧
    ∀ t, ∀ w∈Icc (0:ℝ) 1, R (blend w (s t) x)∈patch T p y u

namespace Cover
variable (d : Cover T p Y I)
include d in
lemma clusters [TietzeExtension.{0,0} E] (h : near T) (y : F) (i : y∈Y)
    (u : ℝ) (hu : 0<u) : ∃ r : ℝ, 0<r ∧ Clusters T p y r u := by
  obtain ⟨R,hx,U,o,k,a⟩ := extend_near h
  let V := U ∩ ((p.comp R) ⁻¹' ball y u)
  have v : IsOpen V := o.inter (isOpen_ball.preimage (p.comp R).continuous)
  let D := {x∈T | p x=y}
  have inc : D ⊆ V := by
    rintro x ⟨e,l⟩
    refine ⟨k e,?_⟩
    change p (R x)∈ball y u
    rw [hx _ e,l]
    exact mem_ball_self hu
  obtain ⟨b,hb,hv,g⟩ := separate_finite (d.fin_fiber y i) v inc
  let W := ⋃ x : ↥D, ball (x:E) (b x)
  have openW : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  obtain ⟨r,hr,hw⟩ := inverse_tube p h.1 openW y (fun x t e =>
    mem_iUnion.mpr ⟨⟨x,t,e⟩,mem_ball_self (hb _)⟩)
  obtain ⟨Q,hq⟩ := names_of_components g
  refine ⟨r,hr,R,Q,hx,?_⟩
  intro j s hs
  obtain ⟨x,hxs⟩ := hq j s (fun t => hw (hs t))
  refine ⟨x,x.property.1,x.property.2,fun t => (hxs t).1,?_⟩
  intro t w m
  have zz := hv x (blend_ball (hxs t).2 m)
  exact ⟨a zz.1, mem_ball.mp zz.2⟩
end Cover
end

end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section
open VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863SmallRepresentatives
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F]
    {T : Set E} {Y : Set F} {p : C(E,F)} {I : Type} [Fintype I] [Nonempty I]
    {j : ℕ} {r u : ℝ} {y : F}

namespace Cover
variable (d : Cover T p Y I)

lemma fill_clusters (m : y∈Y) (hu : 0<u) (a : Clusters T p y r u)
    (c : Chain j E) (i : c∈cell T p j y r) (e : c∈fixSpace d.mean j)
    (z : IsCycle c) (k : j=0 → mass j c=0) :
    ∃ b∈cell T p (j+1) y u, b∈fixSpace d.mean (j+1) ∧ boundary j b=c := by
  obtain ⟨R,Q,hx,g⟩ := a
  obtain ⟨x,xt,xy⟩ := d.onto y m
  have inside := (mem_supportedChains _ _).mp i
  have on_support (s : Simplex j E) (h : s∈c.support) :=
    g j s (inside s (Finsupp.mem_support_iff.mp h))
  obtain ⟨b,hb,bb⟩ := local_prism (V:=patch T p y u) Q R
    (fun _ t => hx _ t.1) c inside z (by
      intro s h t w hw
      obtain ⟨v,_,_,same,step⟩ := on_support s h
      rw [obj_const same]
      exact step t w hw)
  have align : d.mean j (rounded id Q R j c)=d.mean j (push (ContinuousMap.const E x) j c) := by
    apply from_atoms ((d.mean j).comp (rounded id Q R j))
      ((d.mean j).comp (push (ContinuousMap.const E x) j)) c
    intro s h
    obtain ⟨v,t,vy,same,_⟩ := on_support s h
    have a : R.comp (point j v)=point j v := ContinuousMap.ext fun _ => hx v t
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_atom,atom,rounded_single,obj_const same,a]
    exact d.mean_tip t xt (vy.trans xy.symm)
  have cl := push_closed (ContinuousMap.const E x) z
  rw [push_const] at cl align
  have f : tip (j+1) x∈cell T p (j+1) y u :=
    (mem_supportedChains _ _).mpr (tip_in ⟨xt,by rwa [xy,dist_self]⟩)
  have h := (cell T p (j+1) y u).add_mem ((mem_supportedChains _ _).mpr hb)
    ((cell T p (j+1) y u).smul_mem (mass j c) f)
  refine ⟨_,d.mean_cell _ _ _ h,d.mean_fixed _,?_⟩
  rw [mean_edge,map_add,bb,fill_tip x (mass j c) cl k,map_add,map_sub,align,
    sub_add_cancel,fixed_iff.mp e]
end Cover
end

end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section
open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F]
    {T : Set E} {Y : Set F} {p : C(E,F)} {I : Type} [Fintype I] [Nonempty I]
    {j : ℕ} {r u : ℝ} {y : F}

namespace Cover
variable (d : Cover T p Y I)

lemma shrink [TietzeExtension.{0,0} E] (h : near T) (k : IsCompact Y)
    (j : ℕ) (u : ℝ) (hu : 0<u) : ∃ r : ℝ, 0<r ∧ localFill T p Y d.mean j r u := by
  choose a ha b using fun y : ↥Y => d.clusters h y y.property (u/2) (half_pos hu)
  let V := fun y : ↥Y => ball (y:F) (min (a y) (u/2))
  have cover : Y ⊆ ⋃ y, V y := by
    intro y m
    exact mem_iUnion.mpr ⟨⟨y,m⟩,mem_ball_self (lt_min (ha _) (half_pos hu))⟩
  obtain ⟨r,hr,w⟩ := lebesgue_number_lemma_of_metric (c:=V) k (fun _ => isOpen_ball) cover
  refine ⟨r,hr,?_⟩
  intro c y m i e z g
  obtain ⟨v,t⟩ := w y m
  have l : dist y (v:F) < u/2 := (lt_min_iff.mp (mem_ball.mp (t (mem_ball_self hr)))).2
  have inc : patch T p y r ⊆ patch T p (v:F) (a v) :=
    fun _ j => ⟨j.1,(lt_min_iff.mp (mem_ball.mp (t (mem_ball.mpr j.2)))).1⟩
  have n : c∈cell T p j (v:F) (a v) :=
    (mem_supportedChains _ _).mpr (inside inc ((mem_supportedChains _ _).mp i))
  obtain ⟨d',hd,f,q⟩ := d.fill_clusters v.property (half_pos hu) (b v) c n e z g
  rw [dist_comm] at l
  exact ⟨d',cell_weaken (by linarith : 2*(u/2) ≤ u) (cell_move l hd),f,q⟩

def scheme [TietzeExtension.{0,0} E] (h : near T) (k : IsCompact Y) : Scheme T p Y where
  image := d.img
  A := d.mean
  full _ := d.mean_fixed
  norm _ := d.mean_mass
  comm _ := d.mean_edge
  localize _ := d.mean_cell
  vertex := d.mean_vertex
  shrink := d.shrink h k

def trivialCover (T : Set E) : Cover T (idF E) T Unit where
  act _ := idF E
  preserve _ _ t := t
  fix _ _ _ := rfl
  img _ t := t
  perm _ := ⟨Equiv.refl _,fun _ => rfl⟩
  onto x i := ⟨x,i,rfl⟩
  trans _ _ _ _ e := ⟨(),e⟩

lemma acyclic [TietzeExtension.{0,0} E] (h : near T) : Acyclic T := by
  have eqn : (trivialCover T).mean = trivialA E := by
    funext j
    apply LinearMap.ext
    intro c
    rw [mean_apply]
    change (Fintype.card Unit : ℚ)⁻¹ • ∑ _i : Unit, push (idF E) j c = c
    rw [scalar_sum]
    apply from_atoms (push (idF E) j) (LinearMap.id : Module.End ℚ (Chain j E)) c
    intro s _
    rw [push_atom]
    rfl
  unfold Acyclic
  rw [← eqn]
  exact (trivialCover T).shrink h h.1
end Cover
end

end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section
variable {F D : Type} [MetricSpace F] [MetricSpace D] {r j : ℕ}
    {Y : Set F} {T : Set (F × (Fin r → D))}

def ordered (T : Set (F × (Fin r → D))) (Y : Set F) : Prop :=
  (∀ a ∈ T, a.1 ∈ Y) ∧ ∀ y ∈ Y, ∃ z : Fin r → D, ∀ u,
    (y,u) ∈ T ↔ ∃ e : Equiv.Perm (Fin r), u=z ∘ e

def base (F D : Type) [MetricSpace F] [MetricSpace D] (r : ℕ) :
    C(F × (Fin r → D),F) := ⟨Prod.fst,continuous_fst⟩

def letter (F D : Type) [MetricSpace F] [MetricSpace D] (i : Fin r) :
    C(F × (Fin r → D),D) := ⟨fun u => u.2 i,(continuous_apply i).comp continuous_snd⟩

def permute (F D : Type) [MetricSpace F] [MetricSpace D] (e : Equiv.Perm (Fin r)) :
    C(F × (Fin r → D),F × (Fin r → D)) :=
  ⟨fun u => (u.1,u.2 ∘ e), continuous_fst.prodMk <| continuous_pi fun i =>
    (continuous_apply (e i)).comp continuous_snd⟩

def ordering (h : ordered T Y) : Cover T (base F D r) Y (Equiv.Perm (Fin r)) where
  img := fun {_} t => h.1 _ t
  act := permute F D
  preserve e := by
    rintro ⟨y,u⟩ t
    obtain ⟨z,g⟩ := h.2 y (h.1 _ t)
    obtain ⟨a,rfl⟩ := (g u).mp t
    exact (g _).mpr ⟨e.trans a,rfl⟩
  fix _ _ _ := rfl
  perm i := by
    let w : Equiv.Perm (Equiv.Perm (Fin r)) :=
      ⟨fun e => e.trans i,fun e => e.trans i.symm,
       fun e => by ext x; simp, fun e => by ext x; simp⟩
    exact ⟨w,fun _ => rfl⟩
  onto y t := by
    obtain ⟨z,g⟩ := h.2 y t
    exact ⟨(y,z),(g z).mpr ⟨Equiv.refl _,rfl⟩,rfl⟩
  trans := by
    rintro ⟨y,u⟩ t ⟨v,w⟩ t' hv
    change y=v at hv
    subst v
    obtain ⟨z,g⟩ := h.2 y (h.1 _ t)
    obtain ⟨a,rfl⟩ := (g u).mp t
    obtain ⟨b,rfl⟩ := (g w).mp t'
    refine ⟨b.trans a.symm,Prod.ext rfl ?_⟩
    funext i
    change z (a (a.symm (b i)))=z (b i)
    rw [Equiv.apply_symm_apply]

def trace (F D : Type) [MetricSpace F] [MetricSpace D] (r j : ℕ) :=
  ∑ i : Fin r, push (letter F D i) j

lemma trace_invariant (h : ordered T Y) (e : Equiv.Perm (Fin r))
    (c : Chain j (F × (Fin r → D))) :
    trace F D r j (push ((ordering h).act e) j c)=trace F D r j c := by
  rw [trace,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Equiv.sum_comp e (fun i => push (letter F D i) j c)]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_twice]
  rfl

lemma trace_edges {X : Set D} (g : ∀ a∈T, ∀ i, a.2 i∈X)
    {c : Chain j (F × (Fin r → D))} (t : c∈edges T j) :
    trace F D r j c ∈ edges X j := by
  rw [trace,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  exact edges_push (p:=letter F D i) (fun _ m => g _ m i) t

end

end Route04.Transfer
end

noncomputable section
namespace Route04.Transfer
open Set Function Submodule OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SingularHomology
open VerifiedStokes.W863SmallChains VerifiedStokes.W863RegisteredSubdivision
open scoped BigOperators Classical

section
variable {F D : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TietzeExtension.{0,0} F] [TietzeExtension.{0,0} D] {r : ℕ}
    {Y : Set F} {T : Set (F × (Fin r → D))}

lemma quotient_transfer (j : ℕ) (y : near Y) (t : near T) (h : ordered T Y) :
    (∀ b, ChainIn Y b → IsCycle b → ∃ a, ChainIn T a ∧ IsCycle a ∧
      push (base F D r) j a - b ∈ edges Y j) ∧
    ∀ X : Set D, (∀ a∈T, ∀ i, a.2 i ∈ X) →
    ∀ c ∈ span ℚ {a : Chain j (F × (Fin r → D)) | ChainIn T a ∧ IsCycle a},
       push (base F D r) j c ∈ edges Y j → trace F D r j c ∈ edges X j := by
  let d := ordering h
  let s := d.scheme t y.1
  have v := Cover.acyclic y
  refine ⟨fun c i z => transfer_up s v c i z,?_⟩
  intro X g c i w
  have a : span ℚ {a : Chain j (F × (Fin r → D)) | ChainIn T a ∧ IsCycle a} ≤
      supportedChains j T ⊓ cycles _ j := by
    apply span_le.mpr
    intro e b
    exact ⟨(mem_supportedChains _ _).mpr b.1,(mem_cycles _).mpr b.2⟩
  have b := (mem_supportedChains _ _).mp (a i).1
  have z := (mem_cycles _).mp (a i).2
  have f : d.mean j c ∈ edges T j := transfer_down s v b z w
  rw [← d.mean_cancel (trace F D r j) (trace_invariant h) c]
  exact trace_edges g f
end

end Route04.Transfer
end

open Set Submodule OMA.S_wp_hodge_conjecture Route04.Transfer
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1.H2 := by
  intro n k B nr orbit pt images N r Y T _h y t h
  have e := quotient_transfer (F:=HSpace N) (D:=HSpace n) (r:=r) (Y:=Y) (T:=T) (2*k) y t h
  have a (m : ℕ) (X : Set (HSpace m)) : B m X=edges X (2*k) := same_edges _ _
  rw [a N Y]
  refine ⟨e.1,?_⟩
  intro X g c i w
  rw [a n X]
  exact e.2 X g c i w
