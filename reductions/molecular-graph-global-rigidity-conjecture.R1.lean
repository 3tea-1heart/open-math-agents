import OMAStatements.S_molecular_graph_global_rigidity_conjecture

-- Credit: @Katsurado

/-!
# The molecular global rigidity conjecture

This reduction separates two inputs. H1 is a general necessity theorem for
generic global rigidity. H2 asks for a rational rank certificate on one
noncomplete block inside a finite graph of matched distances. It only
applies from seven vertices on. We minimize the original measurement graph,
fill all smaller qualifying squares by induction and prove two extension
rules for the maximal cliques of the enlarged graph.

A small vertex separator yields a reflection. For the partition bound we use
rigid motions on the blocks. At equality the map of motion discrepancies
onto admissible hinge data is surjective. Gluing scalar fields then gives
a nonzero element of the shared kernel with four zeros, contradicting H1.

For sufficiency, project the rational stress into a polynomial family,
transfer its rank bound by genericity, and use algebraic derivations to
identify the rigidity images of equivalent frameworks. The stress equations
propagate the boundary distances over the certified block. Even one
additional distance in this block contradicts the definition of the
graph of all matches.

References
* T. Jordán and S. Tanigawa, Globally rigid powers of graphs, EGRES TR-2021-05,
  Sections 2, 4 and 5, https://egres.elte.hu/tr/egres-21-05.pdf
* R. Connelly, Generic Global Rigidity, Discrete Comput. Geom. 33 (2005).
* S. J. Gortler, A. D. Healy and D. P. Thurston, Characterizing Generic
  Global Rigidity, https://arxiv.org/abs/0710.0926
-/

namespace OMA.R_molecular_graph_global_rigidity_conjecture_R1

open OMA.S_molecular_graph_global_rigidity_conjecture
open scoped RealInnerProductSpace Matrix
open Finset

variable {n : ℕ}

open Cardinal in
/-- Choose a countable independent family from a real transcendence basis. -/
lemma independent_sample (ι : Type) [Countable ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  let f := (Subtype.val : s → ℝ)
  have : Infinite s := by
    constructor
    intro hfin
    have hcard : Cardinal.mk (MvPolynomial s ℚ) ≤ ℵ₀ :=
      MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    have hA : Cardinal.mk (Algebra.adjoin ℚ (Set.range f)) ≤ ℵ₀ :=
      (Cardinal.mk_congr hs.1.aevalEquiv.toEquiv).symm.le.trans hcard
    let : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range f)) ℝ := hs.isAlgebraic
    exact (aleph0_lt_mk_iff.mpr (inferInstance : Uncountable ℝ)).not_ge
      ((Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range f)) ℝ).trans
        (max_le hA le_rfl))
  obtain ⟨e⟩ := (Cardinal.le_def ι s).mp (mk_le_aleph0.trans (aleph0_le_mk s))
  exact ⟨f ∘ e, hs.1.comp e e.injective⟩

/-- The quantifier over generic placements is not vacuous. -/
lemma generic_exists (n : ℕ) : ∃ p : Fin n → EuclideanSpace ℝ (Fin 3), IsGeneric p := by
  obtain ⟨x,hx⟩ := independent_sample (Fin n × Fin 3)
  exact ⟨fun i => WithLp.toLp 2 (fun j => x (i,j)), hx⟩

/-- At a generic placement, a polynomial in the coordinates which vanishes
must vanish at every specialization. -/
lemma specialize_zero {ι R : Type} [CommRing R] [Algebra ℚ R] {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (P : MvPolynomial ι ℚ) (h : MvPolynomial.aeval x P = (0 : ℝ)) (y : ι → R) :
    MvPolynomial.aeval y P = (0 : R) := by
  rw [hx.eq_zero_of_aeval_eq_zero P h, map_zero]

/-- No nonzero vector can be orthogonal to three differences from a fourth
distinct vertex.  To see nonvanishing of the minor, evaluate at a simplex. -/
lemma generic_normal {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (a : Fin n) (b : Fin 3 → Fin n) (hb : Function.Injective b) (ha : ∀ i, b i ≠ a)
    (z : EuclideanSpace ℝ (Fin 3)) (hz : ∀ i, ⟪p (b i) - p a, z⟫ = 0) : z = 0 := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => p (b i) j - p a j
  have hdet : M.det ≠ 0 := by
    intro hd
    let A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n × Fin 3) ℚ) :=
      Matrix.of fun i j => MvPolynomial.X (b i, j) - MvPolynomial.X (a,j)
    let x := fun c : Fin n × Fin 3 => p c.1 c.2
    let y := fun c : Fin n × Fin 3 => if c.1 = b c.2 then (1 : ℝ) else 0
    have hx : (MvPolynomial.aeval x).mapMatrix A = M := by
      ext i j
      simp [A, M, x, AlgHom.mapMatrix_apply]
    have hy : (MvPolynomial.aeval y).mapMatrix A = 1 := by
      ext i j
      simp [A, y, AlgHom.mapMatrix_apply, Matrix.one_apply, hb.eq_iff, (ha j).symm]
    have h := specialize_zero (x := x) hp A.det (by rw [AlgHom.map_det, hx, hd]) y
    rw [AlgHom.map_det, hy, Matrix.det_one] at h
    exact one_ne_zero h
  have hzero : M *ᵥ z.ofLp = 0 := by
    funext i
    simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Real.inner_apply, mul_comm]
      using hz i
  have hh := Matrix.eq_zero_of_mulVec_eq_zero hdet hzero
  ext j
  exact congrFun hh j

/-- Reflection across a hyperplane changes the distance to any other
off-plane point. This includes two points on the same side of the plane. -/
lemma reflect_changes (z u v : EuclideanSpace ℝ (Fin 3)) (hz : z ≠ 0)
    (hu : ⟪u, z⟫ ≠ 0) (hv : ⟪v, z⟫ ≠ 0) :
    dist ((ℝ ∙ z)ᗮ.reflection u) v ≠ dist u v := by
  intro he
  have h := congrArg (fun t : ℝ => t^2) he
  simp only [dist_eq_norm, norm_sub_sq_real, LinearIsometryEquiv.norm_map] at h
  have hh : ⟪(ℝ ∙ z)ᗮ.reflection u, v⟫ = ⟪u, v⟫ := by linarith
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      inner_neg_left, inner_sub_left, two_smul, inner_add_left, real_inner_smul_left,
      real_inner_comm u z, real_inner_comm v z] at hh
  simp only [RCLike.ofReal_real_eq_id,id_eq] at hh
  have hprod : (⟪u, z⟫ / ‖z‖^2) * ⟪v, z⟫ = 0 := by linarith
  exact mul_ne_zero (div_ne_zero hu (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))) hv hprod

/-- Any two vectors in three-space have a common nonzero normal. -/
lemma common_normal (x y : EuclideanSpace ℝ (Fin 3)) :
    ∃ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 ∧ ⟪x,z⟫ = 0 ∧ ⟪y,z⟫ = 0 := by
  classical
  let V := Submodule.span ℝ (↑({x, y} : Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))
  have hlt : V ≠ ⊤ := by
    have hV : Module.finrank ℝ V ≤ 2 := by
      have hf := finrank_span_finset_le_card (R := ℝ)
        ({x, y} : Finset (EuclideanSpace ℝ (Fin 3)))
      have hc := Finset.card_insert_le (x)
        ({y} : Finset (EuclideanSpace ℝ (Fin 3)))
      simpa [Set.finrank, V] using hf.trans (by simpa using hc : _ ≤ 2)
    intro ht
    rw [ht] at hV
    simp at hV
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Vᗮ ≠ ⊥ from fun h => hlt (Submodule.orthogonal_eq_bot_iff.mp h))
  have hb : ⟪x,z⟫ = 0 := hz _ (Submodule.subset_span (by simp))
  have hc : ⟪y,z⟫ = 0 := hz _ (Submodule.subset_span (by simp))
  exact ⟨z,hne,hb,hc⟩

/-- A triangle determines a mirror which fixes each of its vertices and
changes the distance between any two other vertices if only one is reflected. -/
lemma generic_mirror {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ R : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i j, dist (R i) (R j) = dist (p i) (p j)) ∧
      (∀ i ∈ ({a,b,c} : Finset (Fin n)), R i = p i) ∧
      ∀ i ∉ ({a,b,c} : Finset (Fin n)), ∀ j ∉ ({a,b,c} : Finset (Fin n)),
        dist (R i) (p j) ≠ dist (p i) (p j) := by
  classical
  obtain ⟨z,hne,hb,hc⟩ := common_normal (p b - p a) (p c - p a)
  have hoff (i : Fin n) (hi : i ∉ ({a,b,c} : Finset (Fin n))) : ⟪p i - p a,z⟫ ≠ 0 := by
    simp only [mem_insert, mem_singleton, not_or] at hi
    intro he
    apply hne
    refine generic_normal hp a ![b,c,i] ?_ ?_ z ?_
    · intro r t
      fin_cases r <;> fin_cases t <;> simp [hbc, hbc.symm, hi.2.1, hi.2.2, Ne.symm hi.2.1, Ne.symm hi.2.2]
    · intro r
      fin_cases r <;> simp [hab.symm,hac.symm,hi.1]
    · intro r
      fin_cases r
      · exact hb
      · exact hc
      · exact he
  let T := (ℝ ∙ z)ᗮ.reflection
  refine ⟨fun i => T (p i - p a) + p a, ?_, ?_, ?_⟩
  · intro i j
    rw [dist_add_right, T.isometry.dist_eq, dist_sub_right]
  · intro i hi
    have h : ⟪p i - p a,z⟫ = 0 := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp
      · exact hb
      · exact hc
    have hm := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h
    change T (p i - p a) + p a = p i
    rw [show T (p i - p a) = p i - p a from Submodule.reflection_mem_subspace_eq_self hm,
      sub_add_cancel]
  · intro i hi j hj he
    apply reflect_changes z _ _ hne (hoff i hi) (hoff j hj)
    rw [dist_sub_right, ← he]
    exact (dist_add_right (T (p i - p a)) (p j - p a) (p a)).symm.trans
      (by rw [sub_add_cancel])

/-- The connectivity obstruction holds for any simple graph, without a
minimum degree assumption or a graph-square assumption. -/
lemma four_connected (G : SimpleGraph (Fin n)) (hn : 5 ≤ n) (hr : IsGloballyRigid G) :
    IsFourConnected G := by
  classical
  refine ⟨hn, fun S hS => ?_⟩
  let U := (↑S : Set (Fin n))ᶜ
  let B := G.induce U
  obtain ⟨r,hrS⟩ := Finset.card_pos.mp
    (show 0 < Sᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨r, Finset.mem_compl.mp hrS⟩⟩ }
  change B.Reachable x y
  by_contra hxy
  have hne : x.val ≠ y.val := fun h => hxy (by
    have e : x = y := Subtype.ext h
    rw [e])
  let W := ({x.val,y.val} : Finset (Fin n))ᶜ
  have hsub : S ⊆ W := by
    intro i hi
    apply Finset.mem_compl.mpr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact x.property hi
    · exact y.property hi
  have hW : 3 ≤ W.card := by
    have htwo : ({x.val,y.val} : Finset (Fin n)).card = 2 := by simp [hne]
    unfold W
    rw [Finset.card_compl, Fintype.card_fin, htwo]
    omega
  obtain ⟨T, hST, hTW, ht⟩ := Finset.exists_subsuperset_card_eq hsub hS hW
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp ht
  have hxout : x.val ∉ ({a,b,c} : Finset (Fin n)) := fun h =>
    Finset.mem_compl.mp (hTW h) (by simp)
  have hyout : y.val ∉ ({a,b,c} : Finset (Fin n)) := fun h =>
    Finset.mem_compl.mp (hTW h) (by simp)
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨R,hiso,hfix,hmove⟩ := generic_mirror hp a b c hab hac hbc
  let C := fun i : Fin n => ∃ hi : i ∈ U, B.Reachable x ⟨i,hi⟩
  have hcross (i j : Fin n) (e : G.Adj i j) (hi : C i) (hj : ¬C j) : R j = p j := by
    apply hfix j
    apply hST
    by_contra hjS
    obtain ⟨hiU, hiR⟩ := hi
    have e' : B.Adj ⟨i,hiU⟩ ⟨j,hjS⟩ := e
    exact hj ⟨hjS,hiR.trans e'.reachable⟩
  let q := fun i => if C i then R i else p i
  have heq : ∀ i j, G.Adj i j → dist (q i) (q j) = dist (p i) (p j) := by
    intro i j e
    by_cases hi : C i <;> by_cases hj : C j
    · simpa only [q, if_pos hi, if_pos hj] using hiso i j
    · simpa only [q, if_pos hi, if_neg hj, hcross i j e hi hj] using hiso i j
    · simpa only [q, if_neg hi, if_pos hj, hcross j i e.symm hj hi] using hiso i j
    · simp only [q, if_neg hi, if_neg hj]
  have hx : C x.val := ⟨x.property, .rfl⟩
  have hy : ¬ C y.val := fun ⟨_,h⟩ => hxy h
  exact hmove _ hxout _ hyout (by simpa only [q, if_pos hx, if_neg hy] using hr p q hp heq x y)

section Differentials
open Module Polynomial TensorProduct KaehlerDifferential

variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-300429.lean#L458-L487 (via LTS Wiki)
theorem exists_differential_basis {ι : Type} {x : ι → E} (h : IsTranscendenceBasis F x) :
    ∃ b : Basis ι E Ω[E⁄F], ∀ i, b i = D F E (x i) := by
  let P := MvPolynomial ι F
  let Q := FractionRing P
  let T := IntermediateField.adjoin F (Set.range x)
  let e : Q ≃ₐ[F] T := h.1.aevalEquivField
  let : Algebra P T := (e.toRingHom.comp (algebraMap P Q)).toAlgebra
  let : Algebra P E := ((algebraMap T E).comp (algebraMap P T)).toAlgebra
  let e' : Q ≃ₐ[P] T := { e.toRingEquiv with commutes' := fun _ => rfl }
  let : IsFractionRing P T := IsFractionRing.of_algEquiv e'
  let : IsScalarTower P T E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F P E := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap F E a = algebraMap T E (e (algebraMap P Q (algebraMap F P a)))
    rw [← IsScalarTower.algebraMap_apply F P Q a, e.commutes,
      ← IsScalarTower.algebraMap_apply F T E a]
  let : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  let : Algebra.IsAlgebraic T E := h.isAlgebraic_field
  let : Algebra.FormallyEtale P T := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.FormallyEtale T E := Algebra.FormallyEtale.of_isSeparable T E
  let : Algebra.FormallyEtale P E := Algebra.FormallyEtale.comp P T E
  let b := ((mvPolynomialBasis F ι).baseChange E).map
    (tensorKaehlerEquivOfFormallyEtale F P E)
  refine ⟨b, fun i => ?_⟩
  have he : algebraMap P E (MvPolynomial.X i) = x i := by
    change ((e (algebraMap P Q (MvPolynomial.X i)) : T) : E) = x i
    rw [h.1.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  simp only [b, Basis.map_apply, Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply]
  change mapBaseChange F P E (1 ⊗ₜ[P] D F P (MvPolynomial.X i)) = _
  rw [mapBaseChange_tmul, one_smul, map_D, he]

/-- Prescribe the velocity of every member of an independent family by
one (algebraic, generally discontinuous) derivation. -/
lemma prescribe_derivation {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (v : ι → ℝ) : ∃ d : Derivation ℚ ℝ ℝ, ∀ i, d (x i) = v i := by
  classical
  have ht : AlgebraicIndepOn ℚ id (Set.range x) := hx.to_subtype_range
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset ht
  obtain ⟨b,hb⟩ := exists_differential_basis hs
  let j : ι → s := fun i => ⟨x i,hsub (Set.mem_range_self i)⟩
  have hj : Function.Injective j := fun _ _ h => hx.injective (congrArg Subtype.val h)
  let w := Function.extend j v (fun _ => 0)
  let L : Ω[ℝ⁄ℚ] →ₗ[ℝ] ℝ := b.constr ℝ w
  refine ⟨linearMapEquivDerivation ℚ ℝ L, fun i => ?_⟩
  change L (D ℚ ℝ (j i : ℝ)) = v i
  rw [← hb (j i)]
  exact (b.constr_basis ℝ w (j i)).trans (hj.extend_apply v _ i)

end Differentials

open Matrix

/-- The determinant of a Gram matrix witnesses independent columns. -/
lemma gram_ne_zero {α β F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β F} (h : LinearIndependent F A.col) : (Aᵀ * A).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Aᵀ * A).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
  exact Matrix.mulVec_injective_iff.mpr h


lemma eval_gram {α β ι R : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [Algebra ℚ R] (P : Matrix α β (MvPolynomial ι ℚ)) (u : ι → R) :
    MvPolynomial.aeval u (Pᵀ * P).det =
      ((P.map (MvPolynomial.aeval u))ᵀ * P.map (MvPolynomial.aeval u)).det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul]
  rfl

/-- A nonzero Gram minor at one point remains nonzero at any generic point. -/
lemma gram_generic {α β ι R : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [Algebra ℚ R]
    (P : Matrix α β (MvPolynomial ι ℚ)) {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (y : ι → R)
    (h : ((P.map (MvPolynomial.aeval y))ᵀ * P.map (MvPolynomial.aeval y)).det ≠ 0) :
    ((P.map (MvPolynomial.aeval x))ᵀ * P.map (MvPolynomial.aeval x)).det ≠ 0 := by
  intro h0
  apply h
  rw [← eval_gram]
  exact specialize_zero hx _ ((eval_gram P x).trans h0) y

/-- Polynomial matrices have maximal rank at a generic point, since any
independent selection of columns survives there. -/
lemma generic_rank {α β ι F : Type} [Fintype α] [Fintype β]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Algebra ℚ F]
    (P : Matrix α β (MvPolynomial ι ℚ)) {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (y : ι → F) :
    (P.map (MvPolynomial.aeval y)).rank ≤ (P.map (MvPolynomial.aeval x)).rank := by
  classical
  let Y := P.map (MvPolynomial.aeval y)
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' F Y.col
  let : Fintype κ := Fintype.ofInjective a ha
  let X := (P.map (MvPolynomial.aeval x)).submatrix id a
  have hdet : (Xᵀ * X).det ≠ 0 :=
    gram_generic (P.submatrix id a) hx y (gram_ne_zero hli)
  calc
    Y.rank = Fintype.card κ := by
      rw [Matrix.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
    _ = (Xᵀ * X).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ = X.rank := Matrix.rank_transpose_mul_self X
    _ ≤ _ := Matrix.rank_submatrix_le _ id a

/-- A column space determines the space of equilibrium stresses. -/
lemma stress_of_range_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℝ} {B : Matrix α γ ℝ}
    (hle : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin)
    {w : α → ℝ} (hw : Aᵀ *ᵥ w = 0) : Bᵀ *ᵥ w = 0 := by
  have hh (v : γ → ℝ) : v ⬝ᵥ (Bᵀ *ᵥ w) = 0 := by
    obtain ⟨u,hu⟩ := hle (LinearMap.mem_range_self B.mulVecLin v)
    change A *ᵥ u = B *ᵥ v at hu
    rw [Matrix.dotProduct_transpose_mulVec, ← hu, ← Matrix.dotProduct_transpose_mulVec,
      hw, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp (hh _)

/-- A polynomial multiple of the projection of w onto the left nullspace.
No inverses are taken, so this identity works before specialization. -/
lemma project_stress {α β R : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] (K : Matrix α β R) (w : α → R) :
    Kᵀ *ᵥ ((Kᵀ * K).det • w - K *ᵥ ((Kᵀ * K).adjugate *ᵥ (Kᵀ *ᵥ w))) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec _ Kᵀ K,
    Matrix.mulVec_mulVec _ (Kᵀ * K), Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_self]

lemma eval_mulVec {α β R S : Type} [Fintype β] [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (A : Matrix α β R) (z : β → R) :
    φ ∘ (A *ᵥ z) = A.map φ *ᵥ (φ ∘ z) := by
  funext i
  exact φ.toRingHom.map_mulVec A z i

lemma eval_weighted_matrix {α τ R S : Type} [Fintype α] [Fintype τ] [DecidableEq α]
    [DecidableEq τ] [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (B : Matrix α τ R) (z : α → R) :
    (Bᵀ * diagonal z * B).map φ =
      (B.map φ)ᵀ * diagonal (φ ∘ z) * B.map φ := by
  rw [Matrix.map_mul, Matrix.map_mul,
    Matrix.diagonal_map (map_zero φ)]
  rfl

/-- Extend a rational stress to a polynomial family by clearing the
denominator of the orthogonal projection.  At the rational witness the
stress is only rescaled, by a nonzero Gram determinant. -/
lemma polynomial_stress {α κ ι : Type} [Fintype α] [Fintype κ] [DecidableEq κ]
    (K : Matrix α κ (MvPolynomial ι ℚ)) (y : ι → ℚ) (w : α → ℚ)
    (hw : (K.map (MvPolynomial.aeval y))ᵀ *ᵥ w = 0) :
    ∃ z : α → MvPolynomial ι ℚ, Kᵀ *ᵥ z = 0 ∧
      MvPolynomial.aeval y ∘ z = MvPolynomial.aeval y (Kᵀ * K).det • w := by
  let φ := MvPolynomial.aeval (R := ℚ) y
  let W : α → MvPolynomial ι ℚ := fun e => MvPolynomial.C (w e)
  have hW : φ ∘ W = w := by
    funext e
    simp [φ, W]
  have hzero : φ ∘ (Kᵀ *ᵥ W) = 0 := by
    rw [eval_mulVec, hW]
    exact hw
  let V := K *ᵥ ((Kᵀ * K).adjugate *ᵥ (Kᵀ *ᵥ W))
  have hV : φ ∘ V = 0 := by
    unfold V
    rw [eval_mulVec, eval_mulVec, hzero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  refine ⟨(Kᵀ * K).det • W - V, project_stress K W, ?_⟩
  funext e
  change φ ((Kᵀ * K).det * W e - V e) = φ (Kᵀ * K).det * w e
  rw [map_sub, map_mul, show φ (W e) = w e from congrFun hW e,
      show φ (V e) = 0 from congrFun hV e, sub_zero]

/-- Transport a rational certificate to an arbitrary generic placement.
Only the rank of the rigidity matrix needs to be maximal at the witness.
The stress rank can increase. -/
lemma lift_stress {α β τ ι : Type} [Fintype α] [Fintype β] [Fintype τ] [DecidableEq α]
    (P : Matrix α β (MvPolynomial ι ℚ)) (C : Matrix α τ ℚ)
    {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x) (y : ι → ℚ) (w : α → ℚ)
    (hbound : (P.map (MvPolynomial.aeval x)).rank ≤ (P.map (MvPolynomial.aeval y)).rank)
    (hw : (P.map (MvPolynomial.aeval y))ᵀ *ᵥ w = 0) :
    ∃ z : α → ℝ, (P.map (MvPolynomial.aeval x))ᵀ *ᵥ z = 0 ∧
      let B := C.map (algebraMap ℚ ℝ)
      (Cᵀ * diagonal w * C).rank ≤ (Bᵀ * diagonal z * B).rank := by
  classical
  let X := P.map (MvPolynomial.aeval x)
  let Y := P.map (MvPolynomial.aeval y)
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℚ Y.col
  let : Fintype κ := Fintype.ofInjective a ha
  let K := P.submatrix id a
  let A := K.map (MvPolynomial.aeval x)
  have hdet : ((K.map (MvPolynomial.aeval y))ᵀ * K.map (MvPolynomial.aeval y)).det ≠ 0 :=
    gram_ne_zero hli
  have hK : (K.map (MvPolynomial.aeval y))ᵀ *ᵥ w = 0 := by
    funext i
    exact congrFun hw (a i)
  obtain ⟨Z,hZ,hscale⟩ := polynomial_stress K y w hK
  let z := MvPolynomial.aeval x ∘ Z
  have hA : Aᵀ *ᵥ z = 0 := by
    have h := eval_mulVec (MvPolynomial.aeval x) Kᵀ Z
    rw [hZ] at h
    exact h.symm.trans (by funext e; simp)
  have hne : (Aᵀ * A).det ≠ 0 := gram_generic K hx y hdet
  have hr : A.rank = Y.rank := by
    rw [← Matrix.rank_transpose_mul_self, Matrix.rank_of_det_ne_zero hne,
      Matrix.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
  have hsub : LinearMap.range A.mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact Submodule.span_mono (fun _ ⟨i,hi⟩ => ⟨a i,hi⟩)
  have heq := Submodule.eq_of_le_of_finrank_le hsub (hbound.trans_eq hr.symm)
  refine ⟨z, stress_of_range_le heq.ge hA, ?_⟩
  let D : Matrix α τ (MvPolynomial ι ℚ) := C.map MvPolynomial.C
  have hDx : D.map (MvPolynomial.aeval x) = C.map (algebraMap ℚ ℝ) := by
    ext e i
    exact MvPolynomial.aeval_C x _
  have hDy : D.map (MvPolynomial.aeval y) = C := by
    ext e i
    simp [D]
  have hdy : MvPolynomial.aeval y (Kᵀ * K).det ≠ 0 := by
    rw [eval_gram]
    exact hdet
  have h := generic_rank (Dᵀ * diagonal Z * D) hx y
  rw [eval_weighted_matrix, eval_weighted_matrix, hDx, hDy, hscale, Matrix.diagonal_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hdy)] at h
  exact h

/-- A scalar field whose products with arbitrary test fields lie in the
rigidity image is killed by every equilibrium stress. -/
lemma products_in_kernel {E β : Type} [Fintype E] [DecidableEq E] [Fintype β]
    (B : Matrix E (Fin n) ℝ) (R : Matrix E β ℝ) (w : E → ℝ) (hw : Rᵀ *ᵥ w = 0)
    (z : Fin n → ℝ) (hz : ∀ f : Fin n → ℝ, ∃ u : β → ℝ,
        ∀ e, (R *ᵥ u) e = (B *ᵥ z) e * (B *ᵥ f) e) :
    (Bᵀ * diagonal w * B) *ᵥ z = 0 := by
  apply dotProduct_eq_zero
  intro f
  obtain ⟨u,hu⟩ := hz f
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
    Matrix.dotProduct_transpose_mulVec]
  have h : (diagonal w *ᵥ B *ᵥ z) ⬝ᵥ (B *ᵥ f) = w ⬝ᵥ (R *ᵥ u) := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mulVec_diagonal,hu,mul_assoc]
  rw [h, ← Matrix.dotProduct_transpose_mulVec, hw, dotProduct_zero]

/-- A vertex cannot be isolated by deleting three or fewer others. -/
lemma neighbor_off (G : SimpleGraph (Fin n)) (h : IsFourConnected G)
    (x : Fin n) (S : Finset (Fin n)) (hs : S.card ≤ 3) (hx : x ∉ S) :
    ∃ y, G.Adj x y ∧ y ∉ S := by
  have hn := h.1
  obtain ⟨r,_,hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (insert x S).card < (Finset.univ : Finset (Fin n)).card by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hx]
      omega)
  simp only [Finset.mem_insert, not_or] at hr'
  let U := (↑S : Set (Fin n))ᶜ
  let : Nontrivial U := ⟨⟨⟨r,hr'.2⟩,⟨x,hx⟩, fun he => hr'.1 (congrArg Subtype.val he)⟩⟩
  obtain ⟨y,hy⟩ := (h.2 S hs).preconnected.exists_adj_of_nontrivial ⟨x,hx⟩
  exact ⟨y,hy,y.property⟩

lemma bonds {G : SimpleGraph (Fin n)} {i j : Fin n} (h : G.Adj i j) :
    (square G).Adj i j := ⟨h.ne,.inl (.inl h)⟩

lemma angles {G : SimpleGraph (Fin n)} {i j k : Fin n} (h : G.Adj i j)
    (h' : G.Adj j k) (hne : i ≠ k) : (square G).Adj i k :=
  ⟨hne,.inl (.inr ⟨j,h,h'⟩)⟩

lemma square_cases {G : SimpleGraph (Fin n)} {i j : Fin n} (h : (square G).Adj i j) :
    G.Adj i j ∨ ∃ k, G.Adj i k ∧ G.Adj k j := by
  rcases h.2 with h' | h'
  · exact h'
  · rcases h' with h' | ⟨k,hk,hk'⟩
    · exact .inl h'.symm
    · exact .inr ⟨k,hk'.symm,hk.symm⟩

open scoped Classical in
lemma two_neighbors {G : SimpleGraph (Fin n)} (hδ : ∀ v, 2 ≤ G.degree v)
    (a : Fin n) : ∃ b c, G.Adj a b ∧ G.Adj a c ∧ b ≠ c := by
  obtain ⟨b,c,hb,hc,hbc⟩ :=
    Finset.one_lt_card_iff.mp (show 1 < (G.neighborFinset a).card from hδ a)
  exact ⟨b,c,(G.mem_neighborFinset a b).mp hb,(G.mem_neighborFinset a c).mp hc,hbc⟩

open scoped Classical in
/-- Each of two sides of a bond triangle extends to a triangle outside the
first triple. The two new witnesses are allowed to coincide. -/
lemma extend_triangle {G : SimpleGraph (Fin n)} (hδ : ∀ v, 2 ≤ G.degree v)
    (hc : IsFourConnected (square G)) {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    ∃ d, d ∉ ({a,b,c} : Finset (Fin n)) ∧ (square G).Adj a d ∧ (square G).Adj b d := by
  by_cases h : G.Adj b c
  · obtain ⟨d,had,hout⟩ := neighbor_off _ hc a {b,c} (by
      rw [Finset.card_pair_eq_two_iff.mpr hbc]; decide) (by simp [hab.ne,hac.ne])
    have hdb : b ≠ d := fun he => hout (by simp [he])
    have hda : d ∉ ({a,b,c} : Finset (Fin n)) :=
      fun hm => (Finset.mem_insert.mp hm).elim had.ne' hout
    rcases square_cases had with had' | ⟨k,hak,hkd⟩
    · exact ⟨d,hda,had,angles hab.symm had' hdb⟩
    by_cases hkb : k = b
    · subst k
      exact ⟨d,hda,had,bonds hkd⟩
    by_cases hkc : k = c
    · subst k
      exact ⟨d,hda,had,angles h hkd hdb⟩
    exact ⟨k,by simp [hak.ne',hkb,hkc],bonds hak,angles hab.symm hak (Ne.symm hkb)⟩
  · obtain ⟨d,hd,hda⟩ :=
      Finset.exists_mem_ne (show 1 < (G.neighborFinset b).card from hδ b) a
    have hbd := (G.mem_neighborFinset b d).mp hd
    have hdc : d ≠ c := fun he => h (he ▸ hbd)
    exact ⟨d,by simp [hda,hbd.ne',hdc],angles hab hbd hda.symm,bonds hbd⟩

/-- With five vertices, four-connectivity forces every pair to be an edge. -/
lemma five_complete (G : SimpleGraph (Fin n)) (hc : IsFourConnected G) (hn : n = 5) :
    IsGloballyRigid G := by
  intro p q _ h i j
  by_cases hij : i = j
  · simp [hij]
  let S := ({i,j} : Finset (Fin n))ᶜ
  have hs : S.card ≤ 3 := by
    unfold S
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair_eq_two_iff.mpr hij, hn]
  obtain ⟨k,hik,hk⟩ := neighbor_off G hc i S (by exact hs) (by simp [S])
  have he : k = j := by simpa [S,hik.ne'] using hk
  exact h i j (he ▸ hik)

open scoped Classical in
/-- For n > 5 the discrete partition and the handshaking lemma force a
degree-three star. Its four vertices form the required clique in the square. -/
lemma star_exists {G : SimpleGraph (Fin n)} (hn : 5 < n) (ht : IsHighlyTreeConnected G) :
    ∃ (a : Fin n) (b : Fin 3 → Fin n), Function.Injective b ∧ ∀ i, G.Adj a (b i) := by
  have hl : ∃ a, 2 < G.degree a := by
    by_contra! h
    have he : 2 * G.edgeFinset.card ≤ n * 2 := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    let P : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
    have hp : P.parts.card = n := by simp [P]
    have hcross : crossingEdges G P ≤ G.edgeFinset.card := Finset.card_filter_le _ _
    have hineq := ht P (by omega)
    omega
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,c,d,hb,hc,hd,hbc,hbd,hcd⟩ := Finset.two_lt_card_iff.mp
    (show 2 < (G.neighborFinset a).card from ha)
  refine ⟨a,![b,c,d], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hbc,hbd,hcd,hbc.symm,hbd.symm,hcd.symm]
  · intro i
    fin_cases i
    · exact (G.mem_neighborFinset a b).mp hb
    · exact (G.mem_neighborFinset a c).mp hc
    · exact (G.mem_neighborFinset a d).mp hd

/-- A three-star in G gives four mutually measured vertices. -/
lemma star_clique {G : SimpleGraph (Fin n)} (a : Fin n) (b : Fin 3 → Fin n)
    (hb : Function.Injective b) (hab : ∀ i, G.Adj a (b i)) :
    ∃ S : Finset (Fin n), S.card = 4 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (square G).Adj i j := by
  let S := insert a (Finset.univ.image b)
  have ha : a ∉ Finset.univ.image b := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact (hab i).ne' hi
  refine ⟨S,?_,?_⟩
  · unfold S
    rw [Finset.card_insert_of_notMem ha, Finset.card_image_of_injective _ hb,
      Finset.card_univ,Fintype.card_fin]
  intro i hi j hj hij
  simp only [S,mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hi hj
  rcases hi with rfl | ⟨k,rfl⟩ <;> rcases hj with rfl | ⟨m,rfl⟩
  · exact (hij rfl).elim
  · exact bonds (hab m)
  · exact (bonds (hab k)).symm
  · exact angles (hab k).symm (hab m) hij

open scoped Classical in
/-- With at most six vertices the procedure cannot stall at a set of size
at least four. The two remaining vertices would have to share precisely
three neighbours in S, violating four-connectivity. -/
lemma closed_core_size (G : SimpleGraph (Fin n)) (hc : IsFourConnected G)
    (S : Finset (Fin n)) (hs : 4 ≤ S.card) (hne : S ≠ Finset.univ)
    (hstop :
      let N := fun v => S.filter (fun i => G.Adj v i)
      (∀ v ∉ S, (N v).card ≤ 3) ∧
        ∀ x ∉ S, ∀ y ∉ S, G.Adj x y → 3 ≤ (N x).card → 3 ≤ (N y).card → N x ⊆ N y) :
    7 ≤ n := by
  by_contra! hsmall
  let N := fun v => S.filter (fun i => G.Adj v i)
  have hN : ∀ v ∉ S, (N v).card ≤ 3 := hstop.1
  have hex : ∃ x, x ∉ S := by
    by_contra! h
    exact hne (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨x,hx⟩ := hex
  obtain ⟨y,hxy,hyN⟩ := neighbor_off G hc x (N x) (hN x hx)
    (fun h => hx (Finset.mem_filter.mp h).1)
  have hy : y ∉ S := fun h => hyN (Finset.mem_filter.mpr ⟨h,hxy⟩)
  have htwo : ({x,y} : Finset (Fin n)) = Sᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (Finset.mem_compl.mpr hx)
        (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hy))
    · rw [Finset.card_compl,Fintype.card_fin,Finset.card_pair_eq_two_iff.mpr hxy.ne]
      omega
  have hS : S.card ≤ 4 := by
    have h := congrArg Finset.card htwo
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_pair_eq_two_iff.mpr hxy.ne] at h
    omega
  have hthree (u v : Fin n) (hu : u ∉ S) (huv : u ≠ v)
      (he : ({u,v} : Finset (Fin n)) = Sᶜ) : 3 ≤ (N u).card := by
    by_contra! hle
    obtain ⟨w,huw,hw⟩ := neighbor_off G hc u (insert v (N u))
      ((Finset.card_insert_le _ _).trans (by omega))
      (by simp [N,huv,hu])
    have hw' : w ∈ Sᶜ := Finset.mem_compl.mpr fun h =>
      hw (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,huw⟩))
    rw [← he,mem_insert,mem_singleton] at hw'
    exact hw (Finset.mem_insert.mpr (.inl (hw'.resolve_left huw.ne')))
  have hsame : N y ⊆ N x := hstop.2 y hy x hx hxy.symm
    (hthree y x hy hxy.ne' (by rw [Finset.pair_comm]; exact htwo))
    (hthree x y hx hxy.ne htwo)
  obtain ⟨j,hj,hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (hN x hx) (show 3 < S.card from hs))
  obtain ⟨w,hjw,hw⟩ := neighbor_off G hc j (S.erase j)
    (by rw [Finset.card_erase_of_mem hj]; omega) (Finset.notMem_erase _ _)
  have hw' : w ∈ Sᶜ := Finset.mem_compl.mpr fun h =>
    hw (Finset.mem_erase.mpr ⟨hjw.ne',h⟩)
  rw [← htwo,mem_insert,mem_singleton] at hw'
  rcases hw' with rfl | rfl
  · exact hjn (Finset.mem_filter.mpr ⟨hj,hjw.symm⟩)
  · exact hjn (hsame (Finset.mem_filter.mpr ⟨hj,hjw.symm⟩))

open scoped Classical in
/-- A largest clique contains at least four vertices. In a noncomplete
four-connected graph where every maximal clique resists both extensions,
a star in the original bond graph therefore forces at least seven vertices. -/
lemma obstruction_size (G D : SimpleGraph (Fin n)) (hgt : 5 < n)
    (hc : IsFourConnected (square G)) (ht : IsHighlyTreeConnected G) (hle : square G ≤ D)
    (hmiss : ∃ x y, x ≠ y ∧ ¬ D.Adj x y)
    (hstop : ∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.Adj i j) →
      (∀ v ∉ S, ¬ ∀ i ∈ S, D.Adj v i) →
      let N := fun v => S.filter (fun i => D.Adj v i)
      (∀ v ∉ S, (N v).card ≤ 3) ∧
        ∀ x ∉ S, ∀ y ∉ S, D.Adj x y → 3 ≤ (N x).card → 3 ≤ (N y).card → N x ⊆ N y) :
    7 ≤ n := by
  have hD : IsFourConnected D := by
    refine ⟨hc.1,fun T hT => (hc.2 T hT).mono ?_⟩
    exact fun _ _ h => hle h
  obtain ⟨a,b,hb,hab⟩ := star_exists hgt ht
  obtain ⟨T,hT,hcl⟩ := star_clique a b hb hab
  let A := Finset.univ.filter fun U : Finset (Fin n) =>
    ∀ i ∈ U, ∀ j ∈ U, i ≠ j → D.Adj i j
  have hmem : T ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ hi _ hj hij => hle (hcl _ hi _ hj hij)⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image A Finset.card ⟨_,hmem⟩
  have hgood := (Finset.mem_filter.mp hS).2
  refine closed_core_size D hD S (hT ▸ hmax T hmem) ?_ (hstop S hgood ?_)
  · obtain ⟨x,y,hxy,h⟩ := hmiss
    intro he
    subst S
    exact h (hgood _ (Finset.mem_univ _) _ (Finset.mem_univ _) hxy)
  · intro v hv h
    have hnew : insert v S ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hiS <;>
        rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact (hij rfl).elim
      · exact h _ hjS
      · exact (h _ hiS).symm
      · exact hgood _ hiS _ hjS hij
    have hcard := hmax _ hnew
    rw [Finset.card_insert_of_notMem hv] at hcard
    omega

open scoped Classical in
/-- It suffices to treat inclusion-minimal measurement graphs, even when
the underlying bond graphs are not comparable. -/
lemma minimal_square (G : SimpleGraph (Fin n)) (hδ : ∀ v, 2 ≤ G.degree v)
    (hc : IsFourConnected (square G)) (ht : IsHighlyTreeConnected G) :
    ∃ H : SimpleGraph (Fin n), (∀ v, 2 ≤ H.degree v) ∧ IsFourConnected (square H) ∧
      IsHighlyTreeConnected H ∧ square H ≤ square G ∧
      ∀ F : SimpleGraph (Fin n), (∀ v, 2 ≤ F.degree v) → IsFourConnected (square F) →
        IsHighlyTreeConnected F → square F ≤ square H → square H ≤ square F := by
  let A := Finset.univ.filter fun F : SimpleGraph (Fin n) =>
    (∀ v, 2 ≤ F.degree v) ∧ IsFourConnected (square F) ∧ IsHighlyTreeConnected F ∧
      square F ≤ square G
  have hg : G ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hδ,hc,ht,le_rfl⟩
  obtain ⟨H,hH,hm⟩ := Finset.exists_minimalFor square A ⟨G,hg⟩
  obtain ⟨hd,hc',ht',hle⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H,hd,hc',ht',hle,fun F hfδ hfc hft hf => ?_⟩
  exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfδ,hfc,hft,hf.trans hle⟩) hf

/-- If two matrices of anchor vectors have the same Gram matrix, the
inner product of two further vectors is determined by their respective
inner products with the anchors. -/
lemma anchor_dot (P Q : Matrix (Fin 3) (Fin 3) ℝ) (hP : Function.Injective P.mulVec)
    (hG : Q * Qᵀ = P * Pᵀ) (x y u v : Fin 3 → ℝ)
    (hx : Q *ᵥ u = P *ᵥ x) (hy : Q *ᵥ v = P *ᵥ y) : u ⬝ᵥ v = x ⬝ᵥ y := by
  have hp : P.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hP))
  have hq : Q.det ≠ 0 := by
    have h := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose] at h
    exact left_ne_zero_of_mul (h.symm ▸ mul_ne_zero hp hp)
  have hQ : Function.Injective Q.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
  have hsur : Function.Surjective Pᵀ.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_transpose]; exact hp)))
  obtain ⟨c,hc⟩ := hsur y
  have hv : Qᵀ *ᵥ c = v := hQ (by
    rw [Matrix.mulVec_mulVec,hG,← Matrix.mulVec_mulVec,hc,hy])
  rw [← hv, ← hc, Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec,
    hx]

/-- Compare the inner product of two vectors based at a using the three
distances of the corresponding triangle. -/
lemma measured_inner (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (a i j : Fin n)
    (hi : dist (q i) (q a) = dist (p i) (p a))
    (hj : dist (q j) (q a) = dist (p j) (p a))
    (hij : dist (q i) (q j) = dist (p i) (p j)) :
    ⟪q i - q a,q j - q a⟫ = ⟪p i - p a,p j - p a⟫ := by
  rw [← dist_sub_right (q i) (q j) (q a), ← dist_sub_right (p i) (p j) (p a)] at hij
  rw [dist_eq_norm, dist_eq_norm] at hi hj hij
  have h := congrArg (fun t : ℝ => t^2) hij
  rw [norm_sub_sq_real (q i - q a) (q j - q a),
      norm_sub_sq_real (p i - p a) (p j - p a),hi,hj] at h
  linarith


lemma euclidean_dot (u w : EuclideanSpace ℝ (Fin 3)) : u.ofLp ⬝ᵥ w.ofLp = ⟪u,w⟫ := by
  simp [dotProduct,PiLp.inner_apply,mul_comm]

/-- A tetrahedron congruent to a generic one spans three-space,
even in a placement not itself assumed generic. -/
lemma frame_gram (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (a : Fin n) (v : Fin 3 → Fin n) (hinj : Function.Injective v) (hne : ∀ i, v i ≠ a)
    (ha : ∀ i, dist (q (v i)) (q a) = dist (p (v i)) (p a))
    (hb : ∀ i j, dist (q (v i)) (q (v j)) = dist (p (v i)) (p (v j))) :
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (v i) - p a).ofLp
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (v i) - q a).ofLp
    Function.Injective P.mulVec ∧ Q * Qᵀ = P * Pᵀ := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (v i) - p a).ofLp
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (v i) - q a).ofLp
  have hP : Function.Injective P.mulVec := by
    change Function.Injective P.mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro z hz
    have h : (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 3)) = 0 := by
      apply generic_normal hp a v hinj hne
      intro i
      rw [← euclidean_dot]
      exact congrFun hz i
    exact congrArg WithLp.ofLp h
  have hG : Q * Qᵀ = P * Pᵀ := by
    ext i j
    change (q (v i) - q a).ofLp ⬝ᵥ (q (v j) - q a).ofLp =
      (p (v i) - p a).ofLp ⬝ᵥ (p (v j) - p a).ofLp
    rw [euclidean_dot,euclidean_dot]
    exact measured_inner p q a _ _ (ha i) (ha j) (hb i j)
  exact ⟨hP,hG⟩

lemma measured_normal (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (a : Fin n) (v : Fin 3 → Fin n) (hinj : Function.Injective v) (hne : ∀ i, v i ≠ a)
    (ha : ∀ i, dist (q (v i)) (q a) = dist (p (v i)) (p a))
    (hb : ∀ i j, dist (q (v i)) (q (v j)) = dist (p (v i)) (p (v j)))
    (z : EuclideanSpace ℝ (Fin 3)) (hz : ∀ i, ⟪q (v i) - q a,z⟫ = 0) : z = 0 := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (v i) - p a).ofLp
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (v i) - q a).ofLp
  obtain ⟨hP,hG⟩ := frame_gram p q hp a v hinj hne ha hb
  have h : Q *ᵥ z.ofLp = P *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    exact (euclidean_dot _ _).trans (hz i)
  have hzero := anchor_dot P Q hP hG _ _ _ _ h h
  rw [euclidean_dot,zero_dotProduct] at hzero
  exact inner_self_eq_zero.mp hzero

/-- Realign the comparison framework using a tetrahedron of measured
anchors. Every point with the correct distances to the anchors is fixed. -/
lemma align_anchors (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (S : Finset (Fin n)) (hs : S.card = 4)
    (hS : ∀ i ∈ S, ∀ j ∈ S, dist (q i) (q j) = dist (p i) (p j)) :
    ∃ r : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i j, dist (q i) (q j) = dist (r i) (r j)) ∧
      ∀ z, (∀ i ∈ S, dist (q z) (q i) = dist (p z) (p i)) → r z = p z := by
  obtain ⟨a,t,hat,rfl,ht⟩ := Finset.card_eq_succ.mp hs
  obtain ⟨b,c,d,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_three.mp ht
  simp only [mem_insert,mem_singleton,not_or] at hat
  let v : Fin 3 → Fin n := ![b,c,d]
  have hinj : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v,hbc,hbd,hcd,hbc.symm,hbd.symm,hcd.symm]
  have hne (i) : v i ≠ a := by
    fin_cases i <;> simp [v,Ne.symm hat.1,Ne.symm hat.2.1,Ne.symm hat.2.2]
  have hv (i) : v i ∈ ({a,b,c,d} : Finset (Fin n)) := by fin_cases i <;> simp [v]
  have ha : a ∈ ({a,b,c,d} : Finset (Fin n)) := by simp
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (p (v i) - p a).ofLp
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => (q (v i) - q a).ofLp
  obtain ⟨hP,hG⟩ := frame_gram p q hp a v hinj hne (fun i => hS _ (hv i) _ ha)
    (fun i j => hS _ (hv i) _ (hv j))
  have hu (z : Fin n) (hz : ∀ i ∈ ({a,b,c,d} : Finset (Fin n)),
       dist (q z) (q i) = dist (p z) (p i)) :
      Q *ᵥ (q z - q a).ofLp = P *ᵥ (p z - p a).ofLp := by
    funext i
    change (q (v i) - q a).ofLp ⬝ᵥ (q z - q a).ofLp =
      (p (v i) - p a).ofLp ⬝ᵥ (p z - p a).ofLp
    rw [euclidean_dot,euclidean_dot]
    exact measured_inner p q a _ _ (hS _ (hv i) a ha) (hz a ha)
      (by rw [dist_comm, hz _ (hv i), dist_comm])
  have hsur : Function.Surjective P.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hP)
  choose f hf using fun i => hsur (Q *ᵥ (q i - q a).ofLp)
  let r := fun i => (WithLp.toLp 2 (f i) : EuclideanSpace ℝ (Fin 3)) + p a
  refine ⟨r, ?_, ?_⟩
  · intro i j
    have hd : Q *ᵥ (q i - q j).ofLp = P *ᵥ (r i - r j).ofLp := by
      rw [show r i - r j = WithLp.toLp 2 (f i) - WithLp.toLp 2 (f j) by
            simp only [r,add_sub_add_right_eq_sub],
          show q i - q j = (q i - q a) - (q j - q a) by abel]
      change Q *ᵥ ((q i - q a).ofLp - (q j - q a).ofLp) = P *ᵥ (f i - f j)
      rw [Matrix.mulVec_sub,Matrix.mulVec_sub,hf,hf]
    have h := anchor_dot P Q hP hG _ _ _ _ hd hd
    rw [euclidean_dot,euclidean_dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    rw [dist_eq_norm,dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  · intro z hz
    have h : f z = (p z - p a).ofLp := hP ((hf z).trans (hu z hz))
    unfold r
    rw [h]
    exact sub_add_cancel _ _

/-- Four mutually located generic vertices determine the remaining
distance between any two points measured to all four. -/
lemma four_anchors (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (S : Finset (Fin n)) (hs : S.card = 4)
    (hS : ∀ i ∈ S, ∀ j ∈ S, dist (q i) (q j) = dist (p i) (p j))
    (x y : Fin n) (hx : ∀ i ∈ S, dist (q x) (q i) = dist (p x) (p i))
    (hy : ∀ i ∈ S, dist (q y) (q i) = dist (p y) (p i)) :
    dist (q x) (q y) = dist (p x) (p y) := by
  obtain ⟨r,hiso,hfix⟩ := align_anchors p q hp S hs hS
  rw [hiso,hfix x hx,hfix y hy]

open scoped Classical in
/-- Index each unordered crossing edge once, with either choice of orientation. -/
lemma partition_indices (G : SimpleGraph (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∃ (I E : Type) (_ : Fintype I) (_ : Fintype E) (c : Fin n → I) (l r : E → Fin n),
      Fintype.card I = P.parts.card ∧ Fintype.card E = crossingEdges G P ∧
      Function.Surjective c ∧ (∀ e, l e ≠ r e) ∧
      ∀ i j, G.Adj i j → c i ≠ c j →
        ∃ e, (l e = i ∧ r e = j) ∨ (l e = j ∧ r e = i) := by
  let I := {X // X ∈ P.parts}
  let A := G.edgeFinset.filter fun e => ¬ ∃ X ∈ P.parts, ∀ v ∈ e, v ∈ X
  let E := {e // e ∈ A}
  let c : Fin n → I := fun i => ⟨P.part i, (P.part_mem).mpr (Finset.mem_univ _)⟩
  let l : E → Fin n := fun e => e.val.out.1
  let r : E → Fin n := fun e => e.val.out.2
  have hrepr (e : E) : s(l e,r e) = e.val := e.val.out_eq
  refine ⟨I,E,inferInstance,inferInstance,c,l,r, Fintype.card_coe _,Fintype.card_coe _,?_,?_,?_⟩
  · intro X
    obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts X.property
    exact ⟨i,Subtype.ext (P.part_eq_of_mem X.property hi)⟩
  · intro e
    have he : s(l e,r e) ∈ G.edgeFinset := by
      rw [hrepr]
      exact (Finset.mem_filter.mp e.property).1
    exact ((G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)).ne
  · intro i j hij hc
    have hm : s(i,j) ∈ A := by
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        ((G.mem_edgeSet).mpr hij), ?_⟩
      rintro ⟨X,hX,h⟩
      exact hc (Subtype.ext ((P.part_eq_of_mem hX (h i (by simp))).trans
        (P.part_eq_of_mem hX (h j (by simp))).symm))
    exact ⟨⟨s(i,j),hm⟩,Sym2.eq_iff.mp (hrepr ⟨s(i,j),hm⟩)⟩

section Partition

variable {I E : Type} {G : SimpleGraph (Fin n)}
    (c : Fin n → I) (l r : E → Fin n)
    (hcover : ∀ i j, G.Adj i j → c i ≠ c j →
      ∃ e, (l e = i ∧ r e = j) ∨ (l e = j ∧ r e = i))

include hcover in
/-- Agreement across the indexed hinges gives agreement on every closed
neighbourhood, for both scalar fields and vector fields. -/
lemma hinge_agreement {A : Type} (u : I → Fin n → A)
    (hu : ∀ e, u (c (l e)) (l e) = u (c (r e)) (l e) ∧
               u (c (l e)) (r e) = u (c (r e)) (r e))
    (i j : Fin n) (hij : G.Adj i j) : u (c i) j = u (c j) j := by
  by_cases h : c i = c j
  · rw [h]
  obtain ⟨e,h' | h'⟩ := hcover i j hij h
  · simpa only [h'.1,h'.2] using (hu e).2
  · simpa only [h'.1,h'.2] using (hu e).1.symm

/-- Every measured pair is contained in a closed neighbourhood. Hence a
local equation for differences descends to the square. -/
lemma glue_equation {A : Type} (u : I → Fin n → A)
    (hu : ∀ i j, G.Adj i j → u (c i) j = u (c j) j)
    (Q : Fin n → Fin n → A → A → Prop)
    (hQ : ∀ m i j, Q i j (u m i) (u m j)) (i j : Fin n) (hij : (square G).Adj i j) :
    Q i j (u (c i) i) (u (c j) j) := by
  rcases square_cases hij with h | ⟨k,hik,hkj⟩
  · rw [← hu i j h]
    exact hQ _ i j
  · rw [← hu k i hik.symm, ← hu k j hkj]
    exact hQ _ i j

end Partition

/-- Any three position vectors are linearly spanning. The origin need not
be included as a vertex in the framework. -/
lemma generic_triple {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : EuclideanSpace ℝ (Fin 3)) (ha : ⟪p a,z⟫ = 0)
    (hb : ⟪p b,z⟫ = 0) (hc : ⟪p c,z⟫ = 0) : z = 0 := by
  let t : Fin 3 → Fin n := ![a,b,c]
  have ht : Function.Injective t := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [t,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => p (t i) j
  let A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n × Fin 3) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X (t i,j)
  let x := fun u : Fin n × Fin 3 => p u.1 u.2
  let y := fun u : Fin n × Fin 3 => if u.1 = t u.2 then (1 : ℚ) else 0
  have hx : (MvPolynomial.aeval x).mapMatrix A = M := by
    ext i j
    simp [A, M, x, AlgHom.mapMatrix_apply]
  have hy : (MvPolynomial.aeval y).mapMatrix A = 1 := by
    ext i j
    simp [A, y, AlgHom.mapMatrix_apply, Matrix.one_apply, ht.eq_iff]
  have hd : M.det ≠ 0 := by
    intro h
    have h0 := specialize_zero (x := x) hp A.det (by rw [AlgHom.map_det,hx,h]) y
    rw [AlgHom.map_det,hy,Matrix.det_one] at h0
    exact one_ne_zero h0
  have he : M *ᵥ z.ofLp = 0 := by
    funext i
    have hi : ⟪p (t i),z⟫ = 0 := by
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using hi
  ext k
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd he) k

/-- A rigid velocity (a translation plus an infinitesimal rotation) is
determined by its values at any three distinct vertices. -/
lemma rigid_fields {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p) :
    ∃ T : Fin n → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ m i j, ⟪p i - p j, T i m - T j m⟫ = 0) ∧
      ∀ m a b c, a ≠ b → a ≠ c → b ≠ c → T a m = 0 → T b m = 0 → T c m = 0 → m = 0 := by
  let T : Fin n → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun i =>
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
        (LinearMap.fst ℝ _ _ + (crossProduct.flip (p i).ofLp).comp (LinearMap.snd ℝ _ _))
  have hT (i : Fin n) (u r : Fin 3 → ℝ) : (T i (u,r)).ofLp = u + r ⨯₃ (p i).ofLp := rfl
  refine ⟨T,?_,?_⟩
  · rintro ⟨u,r⟩ i j
    have h : (T i (u,r) - T j (u,r)).ofLp = r ⨯₃ ((p i).ofLp - (p j).ofLp) := by
      rw [WithLp.ofLp_sub,hT,hT,map_sub,add_sub_add_left_eq_sub]
    have he : ⟪p i - p j, T i (u,r) - T j (u,r)⟫ =
        ((p i).ofLp - (p j).ofLp) ⬝ᵥ (T i (u,r) - T j (u,r)).ofLp := by
      simp [PiLp.inner_apply,dotProduct,mul_comm]
    rw [he,h,dot_cross_self]
  · rintro ⟨u,r⟩ a b d hab had hbd ha hb hd
    have hzero (i : Fin n) (hi : T i (u,r) = 0) : u + r ⨯₃ (p i).ofLp = 0 := by
      rw [← hT,hi]
      rfl
    have hr : r = 0 := by
      by_contra hr
      obtain ⟨z,hne,haz,hrz⟩ := common_normal (p a) (WithLp.toLp 2 r)
      have hoff (i : Fin n) (hi : T i (u,r) = 0) : ⟪p i,z⟫ = 0 := by
        have he : r ⨯₃ ((p i).ofLp - (p a).ofLp) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr (add_left_cancel ((hzero i hi).trans (hzero a ha).symm))
        have hdep := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr he)
        rw [LinearIndependent.pair_iff' hr, not_forall_not] at hdep
        obtain ⟨d,hd'⟩ := hdep
        have hv : d • (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin 3)) = p i - p a :=
          (WithLp.equiv 2 _).injective hd'
        have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ⟪v,z⟫) hv
        dsimp only at hinner
        rw [real_inner_smul_left,hrz,mul_zero,inner_sub_left,haz,sub_zero] at hinner
        exact hinner.symm
      exact hne (generic_triple hp a b d hab had hbd z haz (hoff b hb) (hoff d hd))
    have hu := hzero a ha
    rw [hr, map_zero, LinearMap.zero_apply, add_zero] at hu
    exact Prod.ext hu hr

/-- Differentiate a measurement as a polynomial identity over the rationals.
There is no assumption of continuity on the derivation. -/
lemma derive_measurement (d : Derivation ℚ ℝ ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    d (dist a b ^ 2) = 2 * ∑ k, (a k - b k) * (d (a k) - d (b k)) := by
  have h : dist a b ^ 2 = ∑ k, (a k - b k) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [h, map_sum, two_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [sq, Derivation.leibniz, map_sub, smul_eq_mul]

section Framework

variable {E : Type} (s t : E → Fin n)
    (B : Matrix E (Fin n) ℝ) (hB : ∀ f : Fin n → ℝ, ∀ e, (B *ᵥ f) e = f (s e) - f (t e))

include hB in
/-- Action of the rigidity matrix on a velocity field. -/
lemma edge_action {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    {R : Matrix E (Fin n × Fin 3) ℝ}
    (hR : ∀ e c, R e c = B e c.1 * (p (s e) c.2 - p (t e) c.2))
    (v : Fin n × Fin 3 → ℝ) (e : E) :
    (R *ᵥ v) e = ∑ k, (p (s e) k - p (t e) k) * (v (s e,k) - v (t e,k)) := by
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hB (fun i => v (i,k)) e, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hR]
  ring

include hB in
/-- For any placement q matching a generic p on the measured edges, every
velocity of p can be differentiated through q. Maximal rank reverses this
inclusion, so all equilibrium stresses of p persist at q. -/
lemma inherit_stress [Fintype E] {p q : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (he : ∀ e, dist (q (s e)) (q (t e)) = dist (p (s e)) (p (t e)))
    (P : Matrix E (Fin n × Fin 3) (MvPolynomial (Fin n × Fin 3) ℚ))
    (hP : ∀ (r : Fin n → EuclideanSpace ℝ (Fin 3)) e c,
      (P.map (MvPolynomial.aeval fun u => r u.1 u.2)) e c =
        B e c.1 * (r (s e) c.2 - r (t e) c.2))
    {w : E → ℝ} (hw : (P.map (MvPolynomial.aeval fun u => p u.1 u.2))ᵀ *ᵥ w = 0) :
    (P.map (MvPolynomial.aeval fun u => q u.1 u.2))ᵀ *ᵥ w = 0 := by
  let x := fun u : Fin n × Fin 3 => p u.1 u.2
  let y := fun u : Fin n × Fin 3 => q u.1 u.2
  let A := P.map (MvPolynomial.aeval x)
  let C := P.map (MvPolynomial.aeval y)
  have hsub : LinearMap.range A.mulVecLin ≤ LinearMap.range C.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨d,hd⟩ := prescribe_derivation (x := x) hp v
    refine ⟨d ∘ y, ?_⟩
    have hv : v = d ∘ x := (funext hd).symm
    rw [hv]
    funext e
    change (C *ᵥ (d ∘ y)) e = (A *ᵥ (d ∘ x)) e
    rw [edge_action s t B hB (p := q) (hP q), edge_action s t B hB (p := p) (hP p)]
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    exact (derive_measurement d (q (s e)) (q (t e))).symm.trans
      ((congrArg (fun r : ℝ => d (r ^ 2)) (he e)).trans
        (derive_measurement d (p (s e)) (p (t e))))
  have hr : C.rank ≤ A.rank := generic_rank P (x := x) hp y
  exact stress_of_range_le (Submodule.eq_of_le_of_finrank_le hsub hr).ge hw

include hB in
/-- Row sums of a stress matrix vanish. -/
lemma stress_constants [Fintype E] [DecidableEq E] (w : E → ℝ) (d : ℝ) :
    (Bᵀ * diagonal w * B) *ᵥ (fun _ => d) = 0 := by
  have hb : B *ᵥ (fun _ => d) = 0 := by
    funext e
    exact (hB _ e).trans (sub_self d)
  rw [← Matrix.mulVec_mulVec,hb,Matrix.mulVec_zero]

include hB in
/-- The stress matrix annihilates each coordinate column in equilibrium. -/
lemma stress_coordinates [Fintype E] [DecidableEq E]
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} {R : Matrix E (Fin n × Fin 3) ℝ}
    (hR : ∀ e c, R e c = B e c.1 * (p (s e) c.2 - p (t e) c.2))
    {w : E → ℝ} (hw : Rᵀ *ᵥ w = 0) (k : Fin 3) :
    (Bᵀ * diagonal w * B) *ᵥ (fun i => p i k) = 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  have h := congrFun hw (i,k)
  rw [Matrix.mulVec_apply_eq_sum] at h ⊢
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mulVec_diagonal, hB, Matrix.transpose_apply, Matrix.transpose_apply, hR]
  ring

include hB in
/-- The three translations and three infinitesimal rotations are independent
on a generic simplex and lie in the kernel of the rigidity matrix. -/
lemma motion_bound {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (a : Fin n) (b : Fin 3 → Fin n) (hb : Function.Injective b) (ha : ∀ i, b i ≠ a)
    {R : Matrix E (Fin n × Fin 3) ℝ}
    (hR : ∀ e c, R e c = B e c.1 * (p (s e) c.2 - p (t e) c.2)) :
    R.rank ≤ 3 * n - 6 := by
  obtain ⟨T,hT,hsep⟩ := rigid_fields hp
  let L : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] (Fin n × Fin 3 → ℝ) :=
    { toFun := fun u c => T c.1 u c.2
      map_add' := by intros; funext c; simp
      map_smul' := by intros; funext c; simp }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro u h
    have ht (i : Fin n) : T i u = 0 := by
      ext j
      exact congrFun h (i,j)
    exact hsep u a (b 0) (b 1) (ha 0).symm (ha 1).symm
      (hb.ne (by decide)) (ht a) (ht _) (ht _)
  have hker : LinearMap.range L ≤ LinearMap.ker R.mulVecLin := by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    rw [Matrix.mulVecLin_apply, edge_action s t B hB (p := p) hR]
    simpa [PiLp.inner_apply,L,mul_comm] using hT u (s e) (t e)
  have hdim := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hinj] at hdim
  have hdim' : 6 ≤ Module.finrank ℝ (LinearMap.ker R.mulVecLin) := by
    simpa [Module.finrank_prod, Module.finrank_pi] using hdim
  have hsum := R.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  unfold Matrix.rank
  omega

end Framework

/-- A measured bridge between two vertices with three anchors apiece
forces both vertices' anchor distances across the bridge. Vary only x,
in the direction of one of its anchors. Although q may be nongeneric,
its anchored y has zero velocity and the measured x has a determined
velocity. The differentiated bridge length supplies the missing angle. -/
lemma linked_anchors (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (S : Finset (Fin n)) (hs : ∀ i ∈ S, q i = p i) (x y : Fin n)
    (hx : x ∉ S) (hy : y ∉ S) (hne : x ≠ y) (A B : Fin 3 ↪ Fin n)
    (ha : ∀ i, A i ∈ S) (hb : ∀ i, B i ∈ S)
    (hax : ∀ i, dist (q (A i)) (q x) = dist (p (A i)) (p x))
    (hby : ∀ i, dist (q (B i)) (q y) = dist (p (B i)) (p y))
    (hyx : dist (q y) (q x) = dist (p y) (p x)) (k : Fin 3) :
    dist (q y) (q (A k)) = dist (p y) (p (A k)) := by
  let u := p (A k) - p x
  obtain ⟨d,hd⟩ := prescribe_derivation (x := fun c : Fin n × Fin 3 => p c.1 c.2) hp
    (fun c => if c.1 = x then u c.2 else 0)
  let V := fun z : EuclideanSpace ℝ (Fin 3) =>
    (WithLp.toLp 2 (fun i => d (z i)) : EuclideanSpace ℝ (Fin 3))
  have vp : V (p x) = u := by
    ext i
    change d (p x i) = u i
    simpa using hd (x,i)
  have vz (i) (hi : i ≠ x) : V (p i) = 0 := by
    ext k
    change d (p i k) = 0
    simpa [hi] using hd (i,k)
  have vs (i) (hi : i ∈ S) : V (q i) = 0 := by
    rw [hs i hi]
    exact vz i (fun he => hx (he ▸ hi))
  have rate (i j) (hij : dist (q i) (q j) = dist (p i) (p j)) :
      ⟪q i - q j,V (q i) - V (q j)⟫ = ⟪p i - p j,V (p i) - V (p j)⟫ := by
    rw [← euclidean_dot,← euclidean_dot]
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    exact (derive_measurement d (q i) (q j)).symm.trans
      ((congrArg (fun r : ℝ => d (r ^ 2)) hij).trans (derive_measurement d (p i) (p j)))
  have hiA (i) : A i ≠ x := fun he => hx (he ▸ ha i)
  have hiB (i) : B i ≠ y := fun he => hy (he ▸ hb i)
  have hAA (i j) : dist (q (A i)) (q (A j)) = dist (p (A i)) (p (A j)) := by
    rw [hs _ (ha i),hs _ (ha j)]
  have vy : V (q y) = 0 := by
    refine measured_normal p q hp y B B.injective hiB hby
      (fun i j => by rw [hs _ (hb i),hs _ (hb j)]) _ ?_
    intro i
    have h := rate _ _ (hby i)
    have hi : B i ≠ x := fun he => hx (he ▸ hb i)
    simpa only [vs _ (hb i), vz _ hi, vz _ hne.symm, sub_zero, zero_sub, inner_neg_right,
      inner_zero_right, neg_eq_zero] using h
  have vx : V (q x) = q (A k) - q x := by
    apply sub_eq_zero.mp
    refine measured_normal p q hp x A A.injective hiA hax hAA _ ?_
    intro i
    have h := rate _ _ (hax i)
    rw [vs _ (ha i), vz _ (hiA i), vp, zero_sub, zero_sub, inner_neg_right,
      inner_neg_right, neg_inj] at h
    rw [inner_sub_right,h, measured_inner p q x _ _ (hax i) (hax k) (hAA i k), sub_self]
  have h := rate _ _ hyx
  rw [vy, vx, vz _ hne.symm, vp, zero_sub, zero_sub, inner_neg_right, inner_neg_right,
    neg_inj] at h
  have hxa := hax k
  rw [dist_eq_norm,dist_eq_norm] at hyx hxa
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← dist_sub_right (q y) (q (A k)) (q x), ← dist_sub_right (p y) (p (A k)) (p x),
      dist_eq_norm,dist_eq_norm,norm_sub_sq_real (q y - q x) (q (A k) - q x),
      norm_sub_sq_real (p y - p x) (p (A k) - p x),hyx,hxa,h]

open scoped Classical in
/-- In the graph of all matched distances every maximal clique is closed
under both four-anchor extensions and linked pair extensions. -/
lemma stalled (D : SimpleGraph (Fin n)) (p q : Fin n → EuclideanSpace ℝ (Fin 3))
    (hp : IsGeneric p)
    (hD : ∀ i j, D.Adj i j ↔ i ≠ j ∧ dist (q i) (q j) = dist (p i) (p j))
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.Adj i j)
    (hmax : ∀ v ∉ S, ¬ ∀ i ∈ S, D.Adj v i) :
    let N := fun v => S.filter (fun i => D.Adj v i)
    (∀ v ∉ S, (N v).card ≤ 3) ∧
      ∀ x ∉ S, ∀ y ∉ S, D.Adj x y → 3 ≤ (N x).card → 3 ≤ (N y).card → N x ⊆ N y := by
  let N := fun v => S.filter (fun i => D.Adj v i)
  have hd (i j) (hij : D.Adj i j) := ((hD i j).mp hij).2
  have hgood (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      dist (q i) (q j) = dist (p i) (p j) := by
    by_cases hij : i = j
    · simp [hij]
    exact hd _ _ (hS _ hi _ hj hij)
  have hle (v) (hv : v ∉ S) : (N v).card ≤ 3 := by
    by_contra! hmore
    obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq
      (show 4 ≤ (N v).card from hmore)
    have hTS (i) (hi : i ∈ T) : i ∈ S := (Finset.mem_filter.mp (hT hi)).1
    apply hmax v hv
    intro j hj
    refine (hD v j).mpr ⟨fun he => hv (he.symm ▸ hj),?_⟩
    exact four_anchors p q hp T ht
      (fun i hi k hk => hgood i (hTS _ hi) k (hTS _ hk)) v j
      (fun i hi => hd _ _ (Finset.mem_filter.mp (hT hi)).2)
      (fun i hi => hgood j hj i (hTS _ hi))
  refine ⟨hle,?_⟩
  intro x hx y hy hxy hNx hNy i hi
  have heX := (hle x hx).antisymm hNx
  have heY := (hle y hy).antisymm hNy
  by_contra hiy
  let T := insert i (N y)
  have hT : T.card = 4 := by rw [show T = insert i (N y) from rfl,
    Finset.card_insert_of_notMem hiy,heY]
  have hTS : T ⊆ S := Finset.insert_subset (Finset.mem_filter.mp hi).1
    (Finset.filter_subset _ _)
  obtain ⟨r,hiso,hfix⟩ := align_anchors p q hp T hT
    (fun a ha b hb => hgood _ (hTS ha) _ (hTS hb))
  have hf (a) (ha : a ∈ S) := hfix a (fun b hb => hgood _ ha _ (hTS hb))
  let X := ((N x).orderEmbOfFin heX).toEmbedding
  let Y := ((N y).orderEmbOfFin heY).toEmbedding
  have ha (j) : X j ∈ N x := Finset.orderEmbOfFin_mem _ _ j
  have hb (j) : Y j ∈ N y := Finset.orderEmbOfFin_mem _ _ j
  have hr : i ∈ Set.range X := by
    change i ∈ Set.range ((N x).orderEmbOfFin heX)
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k,rfl⟩ := hr
  have hlink := linked_anchors p r hp S hf x y hx hy hxy.ne X Y
    (fun j => (Finset.mem_filter.mp (ha j)).1)
    (fun j => (Finset.mem_filter.mp (hb j)).1)
    (fun j => (hiso _ _).symm.trans (hd _ _ (Finset.mem_filter.mp (ha j)).2.symm))
    (fun j => (hiso _ _).symm.trans (hd _ _ (Finset.mem_filter.mp (hb j)).2.symm))
    ((hiso _ _).symm.trans (hd _ _ hxy.symm)) k
  have hk := (Finset.mem_filter.mp (ha k)).1
  exact hiy (Finset.mem_filter.mpr ⟨hk,(hD _ _).mpr
    ⟨fun h => hy (h.symm ▸ hk), (hiso _ _).trans hlink⟩⟩)

section Reconstruction

-- uses note #3268423
open scoped Classical RealInnerProductSpace

/-- Every equilibrium row annihilates differences of squared distances. -/
lemma stress_dist_difference {n : ℕ} (w : Fin n → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 3))
    (hw : ∑ i, w i = 0) (hp : ∑ i, w i • p i = 0) (a b : Fin n) :
    ∑ i, w i * (dist (p i) (p a) ^ 2 - dist (p i) (p b) ^ 2) = 0 := by
  have dot (x : EuclideanSpace ℝ (Fin 3)) : ∑ i, w i * ⟪p i, x⟫ = 0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner, hp, inner_zero_left]
  calc
    _ = ∑ i, (w i * (‖p a‖ ^ 2 - ‖p b‖ ^ 2) +
        2 * (w i * ⟪p i, p b⟫ - w i * ⟪p i, p a⟫)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [dist_eq_norm, norm_sub_sq_real]
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, dot, dot, hw]
      ring

/-- A symmetric zero-diagonal matrix is determined on the anchor block
if each column difference constant on the anchors is constant globally. -/
lemma pinned_matrix {n : ℕ} (D : Fin n → Fin n → ℝ) (A : Set (Fin n))
    (ha : A.Nonempty) (hs : ∀ i j, D i j = D j i) (hd : ∀ i, D i i = 0)
    (block : ∀ i ∈ A, ∀ j ∈ A, D i j = 0)
    (pin : ∀ a b c, (∀ i ∈ A, D i a - D i b = c) → ∀ i, D i a - D i b = c)
    (u v : Fin n) : D u v = 0 := by
  obtain ⟨r, hr⟩ := ha
  have flat (i : Fin n) (a : Fin n) (h : a ∈ A) : D a i = D r i := by
    rw [hs a i, hs r i]
    apply sub_eq_zero.mp
    apply pin a r 0 _ i
    intro j hj
    rw [block j hj a h, block j hj r hr, sub_zero]
  have both := pin u v (D r u - D r v) (by
    intro a h
    rw [flat u a h, flat v a h])
  linarith [both u, both v, hd u, hd v, hs v u]

-- uses note #3268425
/-- A clique with known distances suffices if its scalar data determine
every function annihilated by all common equilibrium rows. -/
lemma stress_reconstruction {n : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin 3))
    (A : Set (Fin n)) (ha : A.Nonempty)
    (agree : ∀ i ∈ A, ∀ j ∈ A, dist (q i) (q j) = dist (p i) (p j))
    (pin : ∀ z : Fin n → ℝ, (∀ i ∈ A, z i = 0) →
      (∀ w : Fin n → ℝ, ∑ i, w i = 0 → ∑ i, w i • p i = 0 →
        ∑ i, w i • q i = 0 → ∑ i, w i * z i = 0) → ∀ i, z i = 0)
    (u v : Fin n) : dist (q u) (q v) = dist (p u) (p v) := by
  let D := fun i j => dist (q i) (q j) ^ 2 - dist (p i) (p j) ^ 2
  have hs (i j) : D i j = D j i := by
    dsimp [D]
    rw [dist_comm (q i), dist_comm (p i)]
  have hd (i) : D i i = 0 := by simp [D]
  have block (i) (hi : i ∈ A) (j) (hj : j ∈ A) : D i j = 0 := by
    exact sub_eq_zero.mpr (congrArg (fun x : ℝ => x ^ 2) (agree i hi j hj))
  have extend (a b : Fin n) (c : ℝ) (h : ∀ i ∈ A, D i a - D i b = c) :
      ∀ i, D i a - D i b = c := by
    let z := fun i => D i a - D i b - c
    have zeros : ∀ i ∈ A, z i = 0 := fun i hi => sub_eq_zero.mpr (h i hi)
    suffices ∀ i, z i = 0 from fun i => sub_eq_zero.mp (this i)
    apply pin z zeros
    intro w hw hp hq
    calc
      _ = ∑ j, (w j * (dist (q j) (q a) ^ 2 - dist (q j) (q b) ^ 2)
          - w j * (dist (p j) (p a) ^ 2 - dist (p j) (p b) ^ 2) - w j * c) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [z, D]
        ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          stress_dist_difference w q hw hq a b,
          stress_dist_difference w p hw hp a b, hw]
        ring
  have hz := pinned_matrix D A ha hs hd block extend u v
  dsimp [D] at hz
  nlinarith [dist_nonneg (x := p u) (y := p v), dist_nonneg (x := q u) (y := q v)]

end Reconstruction

lemma stress_rows (W : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : ∀ k, W *ᵥ (fun i => p i k) = 0)
    (j : Fin n) : ∑ i, W j i • p i = 0 := by
  apply (WithLp.equiv 2 _).injective
  change (∑ i, W j i • p i).ofLp = 0
  rw [WithLp.ofLp_sum]
  funext k
  rw [Finset.sum_apply]
  simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
    Pi.zero_apply] using congrFun (hp k) j

/-- A maximal stress rank leaves room only for the constant column and
the three coordinate columns. Any four vertices determine their combination. -/
lemma unique_from_four (W : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (hconst : ∀ d : ℝ, W *ᵥ (fun _ => d) = 0)
    (hcoord : ∀ k, W *ᵥ (fun i => p i k) = 0)
    (hr : n - 4 ≤ W.rank)
    (S : Finset (Fin n)) (hs : S.card = 4)
    (z : Fin n → ℝ) (hz : W *ᵥ z = 0) (hpin : ∀ i ∈ S, z i = 0) : ∀ i, z i = 0 := by
  obtain ⟨a,t,hat,rfl,ht⟩ := Finset.card_eq_succ.mp hs
  obtain ⟨b,c,d,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_three.mp ht
  simp only [mem_insert,mem_singleton,not_or] at hat
  let L : (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v i => v.1 + ⟪p i,v.2⟫
      map_add' := by intro u v; funext i; simp [inner_add_right]; ring
      map_smul' := by intro r v; funext i; simp [real_inner_smul_right,mul_add] }
  have hloc (v) (h : ∀ i ∈ ({a,b,c,d} : Finset (Fin n)), L v i = 0) : v = 0 := by
    have he (i) (hi : i ∈ ({a,b,c,d} : Finset (Fin n))) : v.1 + ⟪p i,v.2⟫ = 0 := h i hi
    have hv : v.2 = 0 := by
      refine generic_normal hp a ![b,c,d] ?_ ?_ v.2 ?_
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [hbc,hbd,hcd,hbc.symm,hbd.symm,hcd.symm]
      · intro i
        fin_cases i <;> simp [Ne.symm hat.1,Ne.symm hat.2.1,Ne.symm hat.2.2]
      · intro i
        rw [inner_sub_left]
        have hi : ![b,c,d] i ∈ ({a,b,c,d} : Finset (Fin n)) := by fin_cases i <;> simp
        linarith [he _ hi,he a (by simp)]
    exact Prod.ext (by simpa [hv] using he a (by simp)) hv
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => hloc v fun i _ => congrFun hv i
  have hle : LinearMap.range L ≤ LinearMap.ker W.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    have hd : ∑ i, W j i * v.1 = 0 := congrFun (hconst v.1) j
    change ∑ i, W j i * (v.1 + ⟪p i,v.2⟫) = 0
    simp only [mul_add,Finset.sum_add_distrib,hd,zero_add,← real_inner_smul_left]
    rw [← sum_inner,stress_rows W p hcoord,inner_zero_left]
  have hdim := W.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at hdim
  have hL : Module.finrank ℝ (LinearMap.range L) = 4 := by
    rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_prod]
    simp
  unfold Matrix.rank at hr
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hm : z ∈ LinearMap.range L := by rw [heq]; exact LinearMap.mem_ker.mpr hz
  obtain ⟨v,rfl⟩ := hm
  rw [hloc v hpin, map_zero]
  exact fun _ => rfl

/-- Convert the rank criterion into the common-row pinning property used
by the distance reconstruction argument. -/
lemma propagate_congruence (S : Finset (Fin n)) (hs : S.card = 4)
    (W : Matrix (Fin n) (Fin n) ℝ) (hr : n - 4 ≤ W.rank)
    (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (hconst : ∀ d : ℝ, W *ᵥ (fun _ => d) = 0)
    (hpw : ∀ k, W *ᵥ (fun i => p i k) = 0)
    (hqw : ∀ k, W *ᵥ (fun i => q i k) = 0)
    (hd : ∀ i ∈ S, ∀ j ∈ S, dist (q i) (q j) = dist (p i) (p j)) :
    ∀ i j, dist (q i) (q j) = dist (p i) (p j) := by
  have ha : (↑S : Set (Fin n)).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (by omega))
  refine stress_reconstruction p q (↑S) ha hd ?_
  intro z hz h
  refine unique_from_four W p hp hconst hpw hr S hs z ?_ hz
  funext j
  have hw : ∑ i, W j i = 0 := by
    simpa [Matrix.mulVec_apply_eq_sum] using congrFun (hconst 1) j
  exact h (W j) hw (stress_rows W p hpw j) (stress_rows W q hqw j)

open scoped Classical in
/-- Input 1. The general necessity theorem of Gortler, Healy and Thurston
(Characterizing Generic Global Rigidity, Theorem 1.14). A generically
globally rigid graph has a generic placement with a rank n-4 stress.
We include both orientations of each edge. Their weights add in the stress
matrix, so no symmetry constraint on the two copies is needed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)), 5 ≤ n → IsGloballyRigid F →
    let E := {e : Fin n × Fin n // F.Adj e.1 e.2}
    let B : Matrix E (Fin n) ℝ := Matrix.of fun e i =>
      (if e.val.1 = i then 1 else 0) - (if e.val.2 = i then 1 else 0)
    ∃ (p : Fin n → EuclideanSpace ℝ (Fin 3)) (w : E → ℝ),
      let R : Matrix E (Fin n × Fin 3) ℝ := Matrix.of fun e u =>
        B e u.1 * (p e.val.1 u.2 - p e.val.2 u.2)
      IsGeneric p ∧ Rᵀ *ᵥ w = 0 ∧ n - 4 ≤ (Bᵀ * diagonal w * B).rank

open scoped Classical in
/-- Extract just the scalar kernel condition needed by the partition proof. -/
lemma four_pins (h1 : H1) (F : SimpleGraph (Fin n)) (hn : 5 ≤ n)
    (hr : IsGloballyRigid F) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin 3), IsGeneric p ∧
      ∀ (z : Fin n → ℝ),
        (∀ f : Fin n → ℝ, ∃ v : Fin n → EuclideanSpace ℝ (Fin 3),
          ∀ i j, F.Adj i j → ⟪p i - p j, v i - v j⟫ = (z i - z j) * (f i - f j)) →
        ∀ S : Finset (Fin n), S.card = 4 → (∀ i ∈ S, z i = 0) → ∀ i, z i = 0 := by
  let E := {e : Fin n × Fin n // F.Adj e.1 e.2}
  let l : E → Fin n := fun e => e.val.1
  let r : E → Fin n := fun e => e.val.2
  let B : Matrix E (Fin n) ℝ := Matrix.of fun e i =>
    (if l e = i then 1 else 0) - (if r e = i then 1 else 0)
  have hB (f : Fin n → ℝ) (e : E) : (B *ᵥ f) e = f (l e) - f (r e) := by
    simp [Matrix.mulVec_apply_eq_sum,B,sub_mul,ite_mul,Finset.sum_sub_distrib]
  obtain ⟨p,w,hp,hw,hrank⟩ := h1 n F hn hr
  let R : Matrix E (Fin n × Fin 3) ℝ := Matrix.of fun e u =>
    B e u.1 * (p (l e) u.2 - p (r e) u.2)
  have hR (e : E) (u : Fin n × Fin 3) :
      R e u = B e u.1 * (p (l e) u.2 - p (r e) u.2) := rfl
  refine ⟨p,hp,fun z hz S hs hpin => ?_⟩
  refine unique_from_four (Bᵀ * diagonal w * B) p hp (stress_constants l r B hB w)
    (stress_coordinates l r B hB (p := p) hR hw) hrank S hs z
    (products_in_kernel B R w hw z ?_) hpin
  intro f
  obtain ⟨v,hv⟩ := hz f
  refine ⟨fun u => v u.1 u.2,fun e => ?_⟩
  rw [edge_action l r B hB (p := p) hR,hB,hB]
  simpa [PiLp.inner_apply,mul_comm,l,r] using hv (l e) (r e) e.property

/-- Each projection of an infinitesimal flex lies in the shared stress
kernel. Choose the derivation so the product rule produces that projection. -/
lemma flex_projection {F : SimpleGraph (Fin n)} {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGeneric p) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i j, F.Adj i j → ⟪p i - p j, v i - v j⟫ = 0)
    (k : EuclideanSpace ℝ (Fin 3)) (f : Fin n → ℝ) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin 3), ∀ i j, F.Adj i j →
      ⟪p i - p j, u i - u j⟫ = (⟪v i,k⟫ - ⟪v j,k⟫) * (f i - f j) := by
  obtain ⟨d,hd⟩ := prescribe_derivation
    (x := fun c : Fin n × Fin 3 => p c.1 c.2) hp (fun c => -(f c.1 * k c.2))
  have hdk (i : Fin n) (l : Fin 3) : d (p i l) = -(f i * k l) := hd (i,l)
  let u : Fin n → EuclideanSpace ℝ (Fin 3) :=
    fun i => WithLp.toLp 2 (fun l => d (v i l))
  refine ⟨u, fun i j hij => ?_⟩
  have h : d ⟪p i - p j, v i - v j⟫ =
      ⟪p i - p j, u i - u j⟫ - (⟪v i,k⟫ - ⟪v j,k⟫) * (f i - f j) := by
    rw [← inner_sub_left]
    simp only [PiLp.inner_apply, Real.inner_apply, PiLp.sub_apply, map_sum]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, map_sub, map_sub, hdk, hdk, smul_eq_mul, smul_eq_mul]
    change _ = (p i l - p j l) * (d (v i l) - d (v j l)) -
      (v i l - v j l) * k l * (f i - f j)
    ring
  rw [hv i j hij, map_zero] at h
  exact sub_eq_zero.mp h.symm

open scoped Classical in
/-- A flex vanishing on a closed neighbourhood is zero. If the neighbourhood
only has three vertices, use a fourth pin for one projection at a time. -/
lemma flex_zero {G : SimpleGraph (Fin n)} (hδ : ∀ v, 2 ≤ G.degree v)
    (hc : IsFourConnected (square G)) {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGeneric p)
    (hk : ∀ (z : Fin n → ℝ),
        (∀ f : Fin n → ℝ, ∃ v : Fin n → EuclideanSpace ℝ (Fin 3),
          ∀ i j, (square G).Adj i j → ⟪p i - p j, v i - v j⟫ = (z i - z j) * (f i - f j)) →
        ∀ S : Finset (Fin n), S.card = 4 → (∀ i ∈ S, z i = 0) → ∀ i, z i = 0)
    (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i j, (square G).Adj i j → ⟪p i - p j, v i - v j⟫ = 0)
    (a : Fin n) (ha : v a = 0) (hneigh : ∀ i, G.Adj a i → v i = 0) :
    ∀ i, v i = 0 := by
  obtain ⟨b,c,hab,hac,hbc⟩ := two_neighbors hδ a
  have hb := hneigh b hab
  have hc0 := hneigh c hac
  have hpin (j : Fin n) (hj : j ∉ ({a,b,c} : Finset (Fin n)))
      (k : EuclideanSpace ℝ (Fin 3)) (hz : ⟪v j,k⟫ = 0) : ∀ i, ⟪v i,k⟫ = 0 := by
    apply hk (fun i => ⟪v i,k⟫) (flex_projection hp v hv k) {j,a,b,c}
    · rw [Finset.card_insert_of_notMem hj]
      simp [hab.ne,hac.ne,hbc]
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [hz,ha,hb,hc0]
  obtain ⟨d,hd,had,hbd⟩ := extend_triangle hδ hc hab hac hbc
  obtain ⟨e,he,hae,hce⟩ := extend_triangle hδ hc hac hab hbc.symm
  have he' : e ∉ ({a,b,c} : Finset (Fin n)) := by
    simpa only [mem_insert, mem_singleton, or_comm] using he
  have hec : ⟪v e,p c - p a⟫ = 0 := by
    have h1 := hv e a hae.symm
    have h2 := hv e c hce.symm
    rw [ha,sub_zero] at h1
    rw [hc0,sub_zero] at h2
    rw [real_inner_comm, show p c - p a = (p e - p a) - (p e - p c) by abel,
      inner_sub_left,h1,h2,sub_self]
  have hdc : ⟪p c - p a,v d⟫ = 0 := by
    rw [real_inner_comm]
    exact hpin e he' (p c - p a) hec d
  have hda := hv d a had.symm
  have hdb := hv d b hbd.symm
  rw [ha,sub_zero] at hda
  rw [hb,sub_zero] at hdb
  have hba : ⟪p b - p a,v d⟫ = 0 := by
    rw [show p b - p a = (p d - p a) - (p d - p b) by abel,
      inner_sub_left,hda,hdb,sub_self]
  have hd0 : v d = 0 := by
    have h := hd
    simp only [mem_insert, mem_singleton, not_or] at h
    refine generic_normal hp a ![b,c,d] ?_ ?_ (v d) ?_
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hbc,hbc.symm,h.2.1,h.2.2,Ne.symm h.2.1,Ne.symm h.2.2]
    · intro i
      fin_cases i <;> simp [hab.ne',hac.ne',h.1]
    · intro i
      fin_cases i
      · exact hba
      · exact hdc
      · exact hda
  intro i
  exact inner_self_eq_zero.mp (hpin d hd (v i) (by simp [hd0]) i)

section Hinges

variable {I E : Type} {G : SimpleGraph (Fin n)}
    (c : Fin n → I) (l r : E → Fin n)
    (hcover : ∀ i j, G.Adj i j → c i ≠ c j →
      ∃ e, (l e = i ∧ r e = j) ∨ (l e = j ∧ r e = i))
    {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    (T : Fin n → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : ∀ m i j, ⟪p i - p j, T i m - T j m⟫ = 0)

include hcover hT in
open scoped Classical in
/-- Compatible rigid velocities on the blocks are all one rigid velocity.
Indeed, after subtraction of the field on a fixed block they give a flex
vanishing on the closed neighbourhood of a vertex of that block. -/
lemma compatible_constant (hδ : ∀ v, 2 ≤ G.degree v) (hsur : Function.Surjective c)
    (hsep : ∀ m a b d, a ≠ b → a ≠ d → b ≠ d →
      T a m = 0 → T b m = 0 → T d m = 0 → m = 0)
    (hflex : ∀ v : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i j, (square G).Adj i j → ⟪p i - p j, v i - v j⟫ = 0) →
      ∀ a, v a = 0 → (∀ i, G.Adj a i → v i = 0) → ∀ i, v i = 0)
    (a : Fin n) (x : I → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hx : ∀ e, T (l e) (x (c (l e))) = T (l e) (x (c (r e))) ∧
               T (r e) (x (c (l e))) = T (r e) (x (c (r e)))) :
    ∀ m, x m = x (c a) := by
  let u := fun m i => T i (x m - x (c a))
  have hu : ∀ i j, G.Adj i j → u (c i) j = u (c j) j := by
    apply hinge_agreement c l r hcover u
    intro e
    simp only [u,map_sub,(hx e).1,(hx e).2,and_self]
  let v := fun i => u (c i) i
  have hv : ∀ i j, (square G).Adj i j → ⟪p i - p j, v i - v j⟫ = 0 :=
    glue_equation c u hu (fun i j y z => ⟪p i - p j, y - z⟫ = 0)
      (fun m i j => hT (x m - x (c a)) i j)
  have hz : ∀ i, u (c i) i = 0 := hflex v hv a (by simp [v,u]) (by
    intro i hi
    unfold v
    rw [← hu a i hi]
    simp [u])
  intro m
  obtain ⟨i,rfl⟩ := hsur m
  obtain ⟨b,d,hib,hid,hbd⟩ := two_neighbors hδ i
  apply sub_eq_zero.mp
  exact hsep _ i b d hib.ne hid.ne hbd (hz i) ((hu i b hib).trans (hz b))
    ((hu i d hid).trans (hz d))

variable [Fintype I] [Fintype E]

include hT in
/-- Six unknowns per part and five independent endpoint conditions per
hinge. In the only remaining bad-count case every admissible discrepancy
is attainable by a family of rigid velocities. -/
lemma residual_surjection (hp : IsGeneric p) (hne : ∀ e, l e ≠ r e)
    (hi : 2 ≤ Fintype.card I) (hbad : 5 * Fintype.card E + 5 < 6 * Fintype.card I)
    (k : I)
    (hconstant : ∀ x : I → (Fin 3 → ℝ) × (Fin 3 → ℝ),
      (∀ e, T (l e) (x (c (l e))) = T (l e) (x (c (r e))) ∧
            T (r e) (x (c (l e))) = T (r e) (x (c (r e)))) → ∀ i, x i = x k) :
    2 * Fintype.card E + 4 < 3 * Fintype.card I ∧
    ∀ y : E → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      (∀ e, ⟪p (l e) - p (r e), (y e).1 - (y e).2⟫ = 0) →
      ∃ x : I → (Fin 3 → ℝ) × (Fin 3 → ℝ),
        ∀ e, (T (l e) (x (c (l e))) - T (l e) (x (c (r e))),
              T (r e) (x (c (l e))) - T (r e) (x (c (r e)))) = y e := by
  let V := EuclideanSpace ℝ (Fin 3)
  let M := (Fin 3 → ℝ) × (Fin 3 → ℝ)
  let L : (I → M) →ₗ[ℝ] (E → V × V) :=
    { toFun := fun x e => (T (l e) (x (c (l e))) - T (l e) (x (c (r e))),
                            T (r e) (x (c (l e))) - T (r e) (x (c (r e))))
      map_add' := by intro u v; funext e; apply Prod.ext <;> simp <;> abel
      map_smul' := by intro d v; funext e; apply Prod.ext <;> simp [smul_sub] }
  let D := fun e => p (l e) - p (r e)
  let R : (E → V × V) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun y e => ⟪D e,(y e).1 - (y e).2⟫
      map_add' := by
        intro u v
        funext e
        simp [inner_sub_right, inner_add_right]
        ring
      map_smul' := by
        intro d v
        funext e
        simp [← smul_sub, real_inner_smul_right] }
  have hsur : Function.Surjective R := by
    intro b
    refine ⟨fun e => ((b e / ⟪D e,D e⟫) • D e,0),?_⟩
    funext e
    have hd : D e ≠ 0 := by
      intro h
      have h' : p (l e) = p (r e) := sub_eq_zero.mp h
      have he : (l e,(0 : Fin 3)) = (r e,(0 : Fin 3)) :=
        (show AlgebraicIndependent ℚ (fun u : Fin n × Fin 3 => p u.1 u.2)
          from hp).injective (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h')
      exact hne e (congrArg Prod.fst he)
    change ⟪D e,(b e / ⟪D e,D e⟫) • D e - 0⟫ = b e
    rw [sub_zero,real_inner_smul_right,div_mul_cancel₀ _ (inner_self_ne_zero.mpr hd)]
  have hsub : LinearMap.range L ≤ LinearMap.ker R := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    change ⟪D e, (T (l e) (x (c (l e))) - T (l e) (x (c (r e)))) -
        (T (r e) (x (c (l e))) - T (r e) (x (c (r e))))⟫ = 0
    rw [sub_sub_sub_comm,inner_sub_right]
    unfold D
    rw [hT,hT,sub_self]
  let A : M →ₗ[ℝ] (I → M) := LinearMap.pi (fun _ => LinearMap.id)
  have hka : LinearMap.ker L ≤ LinearMap.range A := by
    intro x hx
    have he : ∀ e, T (l e) (x (c (l e))) = T (l e) (x (c (r e))) ∧
                    T (r e) (x (c (l e))) = T (r e) (x (c (r e))) := by
      intro e
      have h := congrFun (LinearMap.mem_ker.mp hx) e
      exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),sub_eq_zero.mp (congrArg Prod.snd h)⟩
    exact ⟨x k,funext fun i => (hconstant x he i).symm⟩
  have hk : Module.finrank ℝ (LinearMap.ker L) ≤ 6 := by
    have h := (Submodule.finrank_mono hka).trans A.finrank_range_le
    simpa [M,Module.finrank_prod,Module.finrank_pi] using h
  have hL := L.finrank_range_add_finrank_ker
  have hR := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,Module.finrank_pi] at hR
  have hI : Module.finrank ℝ (I → M) = Fintype.card I * 6 := by
    simp [M,Module.finrank_pi_fintype,Module.finrank_prod]
  have hE : Module.finrank ℝ (E → V × V) = Fintype.card E * 6 := by
    simp [V,Module.finrank_pi_fintype,Module.finrank_prod]
  rw [hI] at hL
  rw [hE] at hR
  have heq : LinearMap.range L = LinearMap.ker R :=
    Submodule.eq_of_le_of_finrank_le hsub (by omega)
  have hdim := congrArg (fun U : Submodule ℝ (E → V × V) => Module.finrank ℝ U) heq
  have htight : 6 * Fintype.card I = 5 * Fintype.card E + 6 := by omega
  have hedges : 2 ≤ Fintype.card E := by omega
  have hparts : 3 ≤ Fintype.card I := by omega
  refine ⟨by omega,fun y hy => ?_⟩
  have hym : y ∈ LinearMap.range L := heq.symm ▸
    (show y ∈ LinearMap.ker R from LinearMap.mem_ker.mpr (funext hy))
  obtain ⟨x,hx⟩ := hym
  exact ⟨x,congrFun hx⟩

end Hinges

section Scalars

variable {I E : Type} {G : SimpleGraph (Fin n)}
    (c : Fin n → I) (l r : E → Fin n)
    (hcover : ∀ i j, G.Adj i j → c i ≠ c j →
      ∃ e, (l e = i ∧ r e = j) ∨ (l e = j ∧ r e = i))
    {p : Fin n → EuclideanSpace ℝ (Fin 3)}

/-- Three scalar parameters per block suffice. Matching both values at each
hinge and setting four additional values to zero uses at most 2e+4 equations. -/
lemma pinned_scalars [Fintype I] [Fintype E] (p : Fin n → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin n)) (hs : S.card = 4)
    (hcount : 2 * Fintype.card E + 4 < 3 * Fintype.card I) :
    ∃ u : I → EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
      (∀ e, ⟪p (l e),u (c (l e))⟫ = ⟪p (l e),u (c (r e))⟫ ∧
            ⟪p (r e),u (c (l e))⟫ = ⟪p (r e),u (c (r e))⟫) ∧
      ∀ i ∈ S, ⟪p i,u (c i)⟫ = 0 := by
  let A : (I → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ((E → ℝ × ℝ) × (↥S → ℝ)) :=
    { toFun := fun u =>
        (fun e => (⟪p (l e),u (c (l e))⟫ - ⟪p (l e),u (c (r e))⟫,
                   ⟪p (r e),u (c (l e))⟫ - ⟪p (r e),u (c (r e))⟫),
         fun i => ⟪p i,u (c i)⟫)
      map_add' := by
        intro u v
        apply Prod.ext
        · funext e
          apply Prod.ext <;> simp [inner_add_right] <;> ring
        · funext i
          simp [inner_add_right]
      map_smul' := by
        intro d u
        apply Prod.ext
        · funext e
          apply Prod.ext <;> simp [real_inner_smul_right,mul_sub]
        · funext i
          simp [real_inner_smul_right] }
  have hA : ¬ Function.Injective A := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    have h1 : Module.finrank ℝ (I → EuclideanSpace ℝ (Fin 3)) = Fintype.card I * 3 := by
      simp [Module.finrank_pi_fintype]
    have h2 : Module.finrank ℝ ((E → ℝ × ℝ) × (↥S → ℝ)) = Fintype.card E * 2 + 4 := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe, hs]
      simp [Module.finrank_pi_fintype,Module.finrank_prod]
    rw [h1,h2] at hd
    omega
  rw [injective_iff_map_eq_zero] at hA
  push Not at hA
  obtain ⟨u,hu,hne⟩ := hA
  refine ⟨u,hne,fun e => ?_,fun i hi => ?_⟩
  · have h := congrFun (congrArg Prod.fst hu) e
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst h),sub_eq_zero.mp (congrArg Prod.snd h)⟩
  · exact congrFun (congrArg Prod.snd hu) ⟨i,hi⟩

include hcover in
open scoped Classical in
/-- A nonzero compatible tuple of linear forms cannot vanish at every
vertex, since each part sees at least three independent positions. -/
lemma nonzero_gluing (hp : IsGeneric p) (hδ : ∀ v, 2 ≤ G.degree v)
    (hsur : Function.Surjective c) (u : I → EuclideanSpace ℝ (Fin 3))
    (hne : u ≠ 0)
    (hu : ∀ e, ⟪p (l e),u (c (l e))⟫ = ⟪p (l e),u (c (r e))⟫ ∧
               ⟪p (r e),u (c (l e))⟫ = ⟪p (r e),u (c (r e))⟫) :
    ¬ ∀ i, ⟪p i,u (c i)⟫ = 0 := by
  intro hz
  apply hne
  have ha := hinge_agreement c l r hcover (fun m i => ⟪p i,u m⟫) hu
  funext m
  obtain ⟨i,rfl⟩ := hsur m
  obtain ⟨b,d,hib,hid,hbd⟩ := two_neighbors hδ i
  exact generic_triple hp i b d hib.ne hid.ne hbd _ (hz i)
    ((ha i b hib).trans (hz b)) ((ha i d hid).trans (hz d))

include hcover in
/-- Correct the trial velocities f times the local coefficient vectors by
rigid velocities. Their mismatches satisfy the single compatibility equation
on each hinge. The corrected velocities represent the products Δz Δf. -/
lemma scalar_products
    (T : Fin n → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hT : ∀ m i j, ⟪p i - p j, T i m - T j m⟫ = 0)
    (honto : ∀ y : E → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      (∀ e, ⟪p (l e) - p (r e), (y e).1 - (y e).2⟫ = 0) →
      ∃ x : I → (Fin 3 → ℝ) × (Fin 3 → ℝ),
        ∀ e, (T (l e) (x (c (l e))) - T (l e) (x (c (r e))),
              T (r e) (x (c (l e))) - T (r e) (x (c (r e)))) = y e)
    (u : I → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ e, ⟪p (l e),u (c (l e))⟫ = ⟪p (l e),u (c (r e))⟫ ∧
               ⟪p (r e),u (c (l e))⟫ = ⟪p (r e),u (c (r e))⟫)
    (f : Fin n → ℝ) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin 3), ∀ i j, (square G).Adj i j →
      ⟪p i - p j,v i - v j⟫ = (⟪p i,u (c i)⟫ - ⟪p j,u (c j)⟫) * (f i - f j) := by
  let D := fun e => u (c (r e)) - u (c (l e))
  let y := fun e => (f (l e) • D e, f (r e) • D e)
  have hy : ∀ e, ⟪p (l e) - p (r e), (y e).1 - (y e).2⟫ = 0 := by
    intro e
    have hh : ⟪p (l e) - p (r e),D e⟫ = 0 := by
      simp only [D,inner_sub_left,inner_sub_right,(hu e).1,(hu e).2,sub_self]
    simp [y,inner_sub_right,real_inner_smul_right,hh]
  obtain ⟨x,hx⟩ := honto y hy
  let w := fun m i => T i (x m) + f i • u m
  have hw (e) : w (c (l e)) (l e) = w (c (r e)) (l e) ∧
      w (c (l e)) (r e) = w (c (r e)) (r e) := by
    have h := hx e
    simp only [y,D,Prod.mk.injEq,smul_sub] at h
    unfold w
    constructor
    · rw [← sub_add_cancel (T (l e) (x (c (l e)))) (T (l e) (x (c (r e)))), h.1]
      abel
    · rw [← sub_add_cancel (T (r e) (x (c (l e)))) (T (r e) (x (c (r e)))), h.2]
      abel
  let U := fun m i => (w m i, ⟪p i,u m⟫)
  have hg : ∀ i j, G.Adj i j → U (c i) j = U (c j) j := by
    intro i j hij
    exact Prod.ext (hinge_agreement c l r hcover w hw i j hij)
      (hinge_agreement c l r hcover (fun m i => ⟪p i,u m⟫) hu i j hij)
  let Q := fun i j (a b : EuclideanSpace ℝ (Fin 3) × ℝ) =>
    ⟪p i - p j,a.1 - b.1⟫ = (a.2 - b.2) * (f i - f j)
  refine ⟨fun i => w (c i) i,glue_equation c U hg Q ?_⟩
  intro m i j
  dsimp only [Q,U,w]
  rw [add_sub_add_comm,inner_add_right,hT,zero_add,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,inner_sub_left]
  ring

end Scalars

open scoped Classical in
/-- Strict tree-connectivity follows from shared-kernel necessity. The proof
uses the five constraints per crossing bond, including the rank-equality case. -/
lemma strict_count (h1 : H1) (G : SimpleGraph (Fin n)) (hn : 5 ≤ n)
    (hδ : ∀ v, 2 ≤ G.degree v) (hr : IsGloballyRigid (square G))
    (hc : IsFourConnected (square G)) : IsHighlyTreeConnected G := by
  obtain ⟨p,hp,hk⟩ := four_pins h1 (square G) hn hr
  obtain ⟨T,hT,hsep⟩ := rigid_fields hp
  let a : Fin n := ⟨0,by omega⟩
  intro P ht
  obtain ⟨I,E,hI,hE,c,l,r,hni,hne,hsur,hd,hcover⟩ := partition_indices G P
  by_contra! hbad
  have hcon := compatible_constant c l r hcover T hT hδ hsur hsep
    (flex_zero hδ hc hp hk) a
  obtain ⟨hdim,honto⟩ := residual_surjection c l r T hT hp hd
    (by omega) (by omega) (c a) hcon
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
  obtain ⟨u,hu,hmatch,hpin⟩ := pinned_scalars c l r p S hs hdim
  have hzero := hk (fun i => ⟪p i,u (c i)⟫)
    (scalar_products c l r hcover T hT honto u hmatch) S hs hpin
  exact nonzero_gluing c l r hcover hp hδ hsur u hu hmatch hzero

open scoped Classical in
/-- Input 2. A finite certificate on some induced subgraph, possibly much
smaller than the whole graph. Here D is a noncomplete supergraph of a
minimal qualifying square. All smaller qualifying squares embedded in D
span cliques. Maximal cliques admit neither four-neighbour extensions nor
an adjacent outside pair with distinct triples of neighbours in the clique.

It suffices to find ONE noncomplete induced subgraph of D with a four-clique,
and a rational placement with the two rank bounds and equilibrium. These
conditions use only finite graphs and rational matrices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G D : SimpleGraph (Fin n)), 7 ≤ n → (∀ v, 2 ≤ G.degree v) →
    IsFourConnected (square G) → IsHighlyTreeConnected G → square G ≤ D →
    (∃ x y, x ≠ y ∧ ¬ D.Adj x y) →
    (∀ F : SimpleGraph (Fin n), (∀ v, 2 ≤ F.degree v) → IsFourConnected (square F) →
      IsHighlyTreeConnected F → square F ≤ square G → square G ≤ square F) →
    (∀ (m : ℕ) (F : SimpleGraph (Fin m)) (e : Fin m ↪ Fin n), m < n →
      (∀ v, 2 ≤ F.degree v) → IsFourConnected (square F) → IsHighlyTreeConnected F →
      (∀ i j, (square F).Adj i j → D.Adj (e i) (e j)) →
      ∀ i j, i ≠ j → D.Adj (e i) (e j)) →
    (∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.Adj i j) →
      (∀ v ∉ S, ¬ ∀ i ∈ S, D.Adj v i) →
      let N := fun v => S.filter (fun i => D.Adj v i)
      (∀ v ∉ S, (N v).card ≤ 3) ∧
        ∀ x ∉ S, ∀ y ∉ S, D.Adj x y → 3 ≤ (N x).card → 3 ≤ (N y).card → N x ⊆ N y) →
    ∃ (m : ℕ) (e : Fin m ↪ Fin n) (S : Finset (Fin m)), S.card = 4 ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.Adj (e i) (e j)) ∧
      (∃ i j, i ≠ j ∧ ¬ D.Adj (e i) (e j)) ∧
      let E := {u : Fin m × Fin m // D.Adj (e u.1) (e u.2)}
      let B : Matrix E (Fin m) ℚ := Matrix.of fun u i =>
        (if u.val.1 = i then 1 else 0) - (if u.val.2 = i then 1 else 0)
      ∃ (y : Fin m × Fin 3 → ℚ) (w : E → ℚ),
        let R : Matrix E (Fin m × Fin 3) ℚ := Matrix.of fun u v =>
          B u v.1 * (y (u.val.1,v.2) - y (u.val.2,v.2))
        3*m - 6 ≤ R.rank ∧ Rᵀ *ᵥ w = 0 ∧ m - 4 ≤ (Bᵀ * diagonal w * B).rank

/-- A rational witness suffices for all generic realizations. -/
lemma certify_lengths {E : Type} [Fintype E] [DecidableEq E]
    (l r : E → Fin n) (B : Matrix E (Fin n) ℚ)
    (hB : ∀ f : Fin n → ℝ, ∀ e, (B.map (algebraMap ℚ ℝ) *ᵥ f) e = f (l e) - f (r e))
    (S : Finset (Fin n)) (hs : S.card = 4) (a : Fin n) (b : Fin 3 → Fin n)
    (hb : Function.Injective b) (hba : ∀ k, b k ≠ a)
    (y : Fin n × Fin 3 → ℚ) (w : E → ℚ)
    (hcert :
      let R : Matrix E (Fin n × Fin 3) ℚ := Matrix.of fun e u =>
        B e u.1 * (y (l e,u.2) - y (r e,u.2))
      3*n - 6 ≤ R.rank ∧ Rᵀ *ᵥ w = 0 ∧ n - 4 ≤ (Bᵀ * diagonal w * B).rank)
    (p q : Fin n → EuclideanSpace ℝ (Fin 3)) (hp : IsGeneric p)
    (he : ∀ e, dist (q (l e)) (q (r e)) = dist (p (l e)) (p (r e)))
    (hd : ∀ i ∈ S, ∀ j ∈ S, dist (q i) (q j) = dist (p i) (p j)) :
    ∀ i j, dist (q i) (q j) = dist (p i) (p j) := by
  let A := B.map (algebraMap ℚ ℝ)
  let P : Matrix E (Fin n × Fin 3) (MvPolynomial (Fin n × Fin 3) ℚ) :=
    Matrix.of fun e v => MvPolynomial.C (B e v.1) *
      (MvPolynomial.X (l e,v.2) - MvPolynomial.X (r e,v.2))
  have hP (t : Fin n → EuclideanSpace ℝ (Fin 3)) (e : E) (v : Fin n × Fin 3) :
      (P.map (MvPolynomial.aeval fun j => t j.1 j.2)) e v =
        A e v.1 * (t (l e) v.2 - t (r e) v.2) := by
    simp [P,A]
  let Y : Matrix E (Fin n × Fin 3) ℚ :=
    Matrix.of fun e v => B e v.1 * (y (l e,v.2) - y (r e,v.2))
  have hY : P.map (MvPolynomial.aeval y) = Y := by
    ext e v
    simp [P,Y]
  have hdim := motion_bound l r A hB hp a b hb hba (hP p)
  obtain ⟨z,hz,hrank⟩ := lift_stress P B
    (x := fun j => p j.1 j.2) hp y w
    (by rw [hY]; exact hdim.trans hcert.1) (by rw [hY]; exact hcert.2.1)
  have hz' := inherit_stress l r A hB hp he P hP hz
  exact propagate_congruence S hs (Aᵀ * diagonal z * A) (hcert.2.2.trans hrank) p q hp
    (stress_constants l r A hB z)
    (stress_coordinates l r A hB (p := p) (hP p) hz)
    (stress_coordinates l r A hB (p := q) (hP q) hz') hd


/-- Restriction to an embedded set of vertices preserves genericity. -/
lemma restrict_generic {m : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsGeneric p)
    (e : Fin m ↪ Fin n) : IsGeneric (p ∘ e) := by
  apply (show AlgebraicIndependent ℚ (fun u : Fin n × Fin 3 => p u.1 u.2)
    from hp).comp (fun u : Fin m × Fin 3 => (e u.1,u.2))
  intro i j he
  have hs := congrArg Prod.snd he
  exact Prod.ext (e.injective (congrArg Prod.fst he)) hs

open scoped Classical in
/-- Fill a certified block of the distance graph. The rest of the
measurement graph plays no role in this calculation. -/
lemma complete_block {m : ℕ} (D : SimpleGraph (Fin n)) (p q : Fin n → EuclideanSpace ℝ (Fin 3))
    (hp : IsGeneric p)
    (hD : ∀ i j, D.Adj i j ↔ i ≠ j ∧ dist (q i) (q j) = dist (p i) (p j))
    (e : Fin m ↪ Fin n) (S : Finset (Fin m)) (hs : S.card = 4)
    (hclique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.Adj (e i) (e j))
    (hw :
      let E := {u : Fin m × Fin m // D.Adj (e u.1) (e u.2)}
      let B : Matrix E (Fin m) ℚ := Matrix.of fun u i =>
        (if u.val.1 = i then 1 else 0) - (if u.val.2 = i then 1 else 0)
      ∃ (y : Fin m × Fin 3 → ℚ) (w : E → ℚ),
        let R : Matrix E (Fin m × Fin 3) ℚ := Matrix.of fun u v =>
          B u v.1 * (y (u.val.1,v.2) - y (u.val.2,v.2))
        3*m - 6 ≤ R.rank ∧ Rᵀ *ᵥ w = 0 ∧ m - 4 ≤ (Bᵀ * diagonal w * B).rank) :
    ∀ i j, i ≠ j → D.Adj (e i) (e j) := by
  let E := {u : Fin m × Fin m // D.Adj (e u.1) (e u.2)}
  let l : E → Fin m := fun u => u.val.1
  let r : E → Fin m := fun u => u.val.2
  let B : Matrix E (Fin m) ℚ := Matrix.of fun u i =>
    (if l u = i then 1 else 0) - (if r u = i then 1 else 0)
  have hB (f : Fin m → ℝ) (u : E) :
      (B.map (algebraMap ℚ ℝ) *ᵥ f) u = f (l u) - f (r u) := by
    have he : B.map (algebraMap ℚ ℝ) = Matrix.of fun v i =>
        (if l v = i then 1 else 0) - (if r v = i then 1 else 0) := by
      ext v i
      by_cases h : l v = i <;> by_cases h' : r v = i <;> simp [B,h,h']
    rw [he]
    simp [Matrix.mulVec_apply_eq_sum,sub_mul,ite_mul,Finset.sum_sub_distrib]
  obtain ⟨a,t,hat,_,ht⟩ := Finset.card_eq_succ.mp hs
  let b := t.orderEmbOfFin ht
  have hba (i) : b i ≠ a := fun h => hat (h ▸ Finset.orderEmbOfFin_mem t ht i)
  obtain ⟨y,w,hcert⟩ := hw
  intro i j hij
  refine (hD _ _).mpr ⟨e.injective.ne hij,?_⟩
  refine certify_lengths l r B hB S hs a b b.injective hba y w hcert
    (p ∘ e) (q ∘ e) (restrict_generic hp e) (fun u => ((hD _ _).mp u.property).2) ?_ i j
  intro i hi j hj
  by_cases hij : i = j
  · simp [hij]
  exact ((hD _ _).mp (hclique _ hi _ hj hij)).2

open scoped Classical in
/-- A counterexample yields a finite graph of all matched distances.
Smaller qualifying squares fill by induction. The closure properties for
cliques and the rank witness now force at least one absent distance to be
present, a contradiction. -/
lemma sufficient (h2 : H2) (G : SimpleGraph (Fin n)) (hn : 5 ≤ n)
    (hδ : ∀ v, 2 ≤ G.degree v) (hc : IsFourConnected (square G))
    (ht : IsHighlyTreeConnected G) : IsGloballyRigid (square G) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 5
    · exact five_complete _ hc he
    obtain ⟨H,hHδ,hHc,hHt,hle,hmin⟩ := minimal_square G hδ hc ht
    intro p q hp h x y
    by_contra hxy
    let D : SimpleGraph (Fin n) := SimpleGraph.fromRel fun i j =>
      dist (q i) (q j) = dist (p i) (p j)
    have hD (i j) : D.Adj i j ↔ i ≠ j ∧ dist (q i) (q j) = dist (p i) (p j) := by
      constructor
      · rintro ⟨hne,hij | hji⟩
        · exact ⟨hne,hij⟩
        · exact ⟨hne,by rw [dist_comm,hji,dist_comm]⟩
      · exact fun h => ⟨h.1,.inl h.2⟩
    have hsub : square H ≤ D := fun i j hij =>
      (hD i j).mpr ⟨hij.ne,h i j (hle hij)⟩
    have hmiss : ∃ i j, i ≠ j ∧ ¬ D.Adj i j :=
      ⟨x,y,fun e => hxy (by simp [e]), fun h => hxy ((hD _ _).mp h).2⟩
    have hstop := stalled D p q hp hD
    have hge := obstruction_size H D (by omega) hHc hHt hsub hmiss hstop
    have hsmall (m : ℕ) (F : SimpleGraph (Fin m)) (e : Fin m ↪ Fin n) (hm : m < n)
        (hfδ : ∀ v, 2 ≤ F.degree v) (hfc : IsFourConnected (square F))
        (hft : IsHighlyTreeConnected F)
        (hemb : ∀ i j, (square F).Adj i j → D.Adj (e i) (e j)) :
        ∀ i j, i ≠ j → D.Adj (e i) (e j) := by
      intro i j hij
      refine (hD _ _).mpr ⟨e.injective.ne hij,?_⟩
      exact ih m hm F hfc.1 hfδ hfc hft (p ∘ e) (q ∘ e) (restrict_generic hp e)
        (fun u v huv => ((hD _ _).mp (hemb u v huv)).2) i j
    obtain ⟨m,e,S,hs,hcl,⟨i,j,hij,hne⟩,hw⟩ :=
      h2 n H D hge hHδ hHc hHt hsub hmiss hmin hsmall hstop
    exact hne (complete_block D p q hp hD e S hs hcl hw i j hij)

theorem main : H1 → H2 → type_of% @OMA.S_molecular_graph_global_rigidity_conjecture.main := by
  intro h1 h2 n G hn hδ
  constructor
  · intro hr
    have hc := four_connected _ hn hr
    exact ⟨hc,strict_count h1 G hn hδ hr hc⟩
  · rintro ⟨hc,ht⟩
    exact sufficient h2 G hn hδ hc ht

end OMA.R_molecular_graph_global_rigidity_conjecture_R1
