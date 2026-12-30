import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1

/-!
# Rational periods give integral transition data on a finite cover

Reduction wp-hodge-conjecture.R2.H1.R1.H1.R2.
Credit: @William7743. Parent reduction by @gdyan2022 in #172648,
crediting @Hennyrick, @Baseball6438, @AnilAlapati and @matthewalbert-tech.

This conditional reduction formalizes a classical argument toward
Lefschetz (1,1). It does not settle the rational Hodge conjecture.
See C. Voisin, Hodge structures and the topology of algebraic varieties,
Theorem 2.19, https://cmsa.fas.harvard.edu/media/HSTAVharvard.pdf#page=23 .

H1 is the smooth Hodge and Poincare comparison with no support statement.
H2 asks for local primitives of a closed (1,1)-form on a fine good cover.
Take (1,0) primitives, whose differences are closed and holomorphic.
H3 is the complement trivialization input from my parallel R1 approach.
H4 is homological localization at a specified projective subset.

The central implication built here is the passage from rational periods
to compatible integral transition data. No hypothesis asks for a
holomorphic splitting of a rational Cech cocycle. A rational-linear
projection is applied to singular cochain values. The discarded part
of the curvature has a primitive, and the primitive's local errors
are point coboundaries. This yields one CONSTANT per pair of patches.
Subtracting these constants preserves holomorphicity and all edge
increments. The new triple defects are rational. Clear their finitely
many denominators, exponentiate, and use the complement trivialization.
Logarithmic increments then give a single cochain on small edges that
proves vanishing on every subordinate smooth cycle of the complement.

The logarithm, denominator and elementary singular-chain calculations
reuse my R1 file. The two reductions are independent children of the
merged parent. No pending module is imported.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2

variable {n k m r j : ℕ}

/-- Degree-two comparison and ordinary rational Poincare duality.
A closed rational cochain dual to the input agrees on smooth cycles
with periods of a closed (1,1)-form. No divisor occurs in this input. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ η, OffDiagonalTest X (k+1) k η → period η c = 0) →
    ∃ (θ : AmbientForm (HSpace n) 2) (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
      (z : Chain (2*k+2) (HSpace n)),
      (∀ j : ℕ, ContDiff ℝ j θ) ∧
      (∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin 3 → HChartSpace (k+1), extDeriv θ (f u) (fun i => D (v i)) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          θ (f u) (fun i => D (z • v i)) = (z * star z) * θ (f u) (fun i => D (v i))) ∧
      (∀ p, ChainIn X p → L (boundary 2 p) = 0) ∧
      (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ)) ∧
      ChainIn X z ∧ IsCycle z ∧
      let front : C(BarySimplex 2, BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let cap := Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ)) z
      ∃ b, ChainIn X b ∧ boundary (2*k) b = c - cap

/-- Local Poincare data for any closed (1,1)-form. On a sufficiently
fine good cover take (1,0) primitives and integrate them on smooth edges.
The differences have holomorphic primitives on pairwise intersections.
No rationality, integral defects or Hodge cycle enter here. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ θ : AmbientForm (HSpace n) 2, ((∀ j : ℕ, ContDiff ℝ j θ) ∧
      (∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin 3 → HChartSpace (k+1), extDeriv θ (f u) (fun i => D (v i)) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          θ (f u) (fun i => D (z • v i)) = (z * star z) * θ (f u) (fun i => D (v i)))) →
    ∃ (r : ℕ) (U : Fin r → Set (HSpace n)) (A : Fin r → Chain 1 (HSpace n) →ₗ[ℚ] ℂ)
      (f : Fin r → Fin r → HSpace n → ℂ),
      (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧
      (∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
        ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v) ∧
      (∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y) ∧
      (∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
        A i (boundary 1 b) = period θ b) ∧
      (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
      (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => f i j (projPt (g t))) u) ∧
      ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))

-- Credit: @William7743
-- Source: https://github.com/William7743/open-math-agents/blob/2008c0304ec8e1f369ab0151ef0c6811169ed141/reductions/wp-hodge-conjecture.R2.H1.R1.H1.R1.lean
/-- Triviality on a complement. For a holomorphic bundle, GAGA and a
nonzero rational section give local nonvanishing functions off a small
algebraic subset. Only continuous functions are needed there. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x) →
    ∃ (A : Set (HSpace n)) (h : Fin r → HSpace n → ℂ), A ⊆ X ∧ SmallSupport n k A ∧
      (∀ i, ContinuousOn (h i) ((X \ A) ∩ U i)) ∧
      (∀ i, ∀ x ∈ (X \ A) ∩ U i, h i x ≠ 0) ∧
      ∀ i j, ∀ x ∈ (X \ A) ∩ U i ∩ U j, g i j x = h j x / h i x


/-- Relative topology. A closed degree-two cochain which vanishes
on every small smooth cycle in the complement has cap supported on
the specified projective subset. No period or type test appears. -/
def H4 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ T ⊆ X, ProjAlg n T →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)), (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    ∀ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ, (∀ p, ChainIn X p → L (boundary 2 p) = 0) →
    (∀ v, ChainIn (X \ T) v → IsSmoothChain v → IsCycle v →
      (∀ s, v s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) → L v = 0) →
    ∀ z : Chain (2*k+2) (HSpace n), ChainIn X z → IsCycle z →
      let front : C(BarySimplex 2, BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let cap := Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ)) z
      ∃ a : Chain (2*k) (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b = cap - a


/- Split a period functional over the rationals on the subspace of
smooth simplices with a specified support. -/
lemma primitive {X : Set (HSpace n)} (M : Chain (j+1) (HSpace n) →ₗ[ℚ] ℂ)
    (kill : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → M v = 0) :
    ∃ P : Chain j (HSpace n) →ₗ[ℚ] ℂ, ∀ v, ChainIn X v → IsSmoothChain v →
      P (boundary j v) = M v := by
  let D := {s : Simplex (j+1) (HSpace n) | (∀ t, s t ∈ X) ∧ IsSmoothSimplex s}
  let S := Finsupp.supported ℚ ℚ D
  have mem (v : Chain (j+1) (HSpace n)) : v ∈ S ↔ ChainIn X v ∧ IsSmoothChain v := by
    rw [Finsupp.mem_supported]
    exact ⟨fun h => ⟨fun s hs => (h (Finsupp.mem_support_iff.mpr hs)).1,
      fun s hs => (h (Finsupp.mem_support_iff.mpr hs)).2⟩,
      fun h s hs => ⟨h.1 s (Finsupp.mem_support_iff.mp hs),h.2 s (Finsupp.mem_support_iff.mp hs)⟩⟩
  let B := (boundary j).comp S.subtype
  obtain ⟨s,hs⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨P,hP⟩ := (M.comp (S.subtype.comp s)).exists_extend
  refine ⟨P,?_⟩
  intro v iv sv
  let x : S := ⟨v,(mem v).mpr ⟨iv,sv⟩⟩
  let y := s (B.rangeRestrict x)
  have ey : B y = B x := congrArg Subtype.val (LinearMap.congr_fun hs (B.rangeRestrict x))
  have h := (mem (y.val-v)).mp (S.sub_mem y.property x.property)
  have k := kill _ h.1 h.2 (show boundary j (y.val-v) = 0 by
    rw [map_sub,sub_eq_zero]; exact ey)
  rw [map_sub,sub_eq_zero] at k
  exact (LinearMap.congr_fun hP (B.rangeRestrict x)).trans k

lemma single_good {X : Set (HSpace n)} {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (is : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s (1 : ℚ)) ∧ IsSmoothChain (Finsupp.single s (1 : ℚ)) := by
  classical
  have eq (t) (h : (Finsupp.single s (1:ℚ)) t ≠ 0) : t = s :=
    by_contra fun ne => h (Finsupp.single_eq_of_ne ne)
  exact ⟨fun t h => eq t h ▸ is,fun t h => eq t h ▸ hs⟩

lemma edge_smooth {s : Simplex 2 (HSpace n)} (hs : IsSmoothSimplex s) (i : Fin 3) :
    IsSmoothSimplex (simplexFace s i) := by
  obtain ⟨g,sm,e⟩ := hs
  let b : Param 1 → Fin 2 → ℝ := fun t => ![1-t 0,t 0]
  let p : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (FunOnFinite.linearMap ℝ ℝ i.succAbove).toContinuousLinearMap
  have sb (a : ℕ) : ContDiff ℝ a b := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ a (fun t : Param 1 => 1 - t 0)
      fun_prop
    · change ContDiff ℝ a (fun t : Param 1 => t 0)
      fun_prop
  let F : Param 1 → Param 2 := fun t j => p (b t) j.succ
  have sf (a : ℕ) : ContDiff ℝ a F :=
    contDiff_pi.mpr (fun j => (contDiff_apply ℝ ℝ j.succ).comp (p.contDiff.comp (sb a)))
  refine ⟨g ∘ F,fun a => (sm a).comp (sf a),?_⟩
  intro t
  have eq : b (fun j => t.val j.succ) = t.val := by
    have ht := t.property.2
    rw [Fin.sum_univ_two] at ht
    funext j
    fin_cases j
    · change 1 - t.val 1 = t.val 0
      linarith
    · rfl
  change g (fun j => p (b (fun i => t.val i.succ)) j.succ) = _
  rw [eq]
  exact e (_root_.stdSimplex.map i.succAbove t)

lemma zero_simplex (s : Simplex 0 (HSpace n)) :
    s = ContinuousMap.const _ (s (_root_.stdSimplex.vertex 0)) := by
  ext x : 1
  apply congrArg s
  have eq (t : BarySimplex 0) : t.val 0 = 1 := by
    have e := t.property.2
    simpa using e
  apply Subtype.ext
  funext i
  have h : i = 0 := by omega
  rw [h,eq,eq]

lemma edge_end (s : Simplex 1 (HSpace n)) :
    boundary 0 (Finsupp.single s (1 : ℚ)) =
      Finsupp.single (ContinuousMap.const _ (s (_root_.stdSimplex.vertex 1))) 1 -
      Finsupp.single (ContinuousMap.const _ (s (_root_.stdSimplex.vertex 0))) 1 := by
  have face (i : Fin 2) : simplexFace s i = ContinuousMap.const _
      (s (_root_.stdSimplex.vertex (i.succAbove 0))) := by
    rw [zero_simplex (simplexFace s i)]
    simp [simplexFace]
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  change (∑ i : Fin 2, Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val)) = _
  rw [Fin.sum_univ_two,face,face,Fin.val_zero,pow_zero,Fin.val_one,pow_one,
    sub_eq_add_neg,Finsupp.single_neg]
  rfl

lemma triangle_end (s : Simplex 2 (HSpace n)) :
    boundary 1 (Finsupp.single s (1 : ℚ)) =
      Finsupp.single (simplexFace s 0) 1 - Finsupp.single (simplexFace s 1) 1 +
        Finsupp.single (simplexFace s 2) 1 := by
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  change (∑ i : Fin 3, Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val)) = _
  rw [Fin.sum_univ_three,Fin.val_zero,pow_zero,Fin.val_one,pow_one,
    show (2:Fin 3).val = 2 from rfl,neg_one_sq,sub_eq_add_neg,Finsupp.single_neg]

-- Credit: @William7743
-- Source: https://github.com/William7743/open-math-agents/blob/2008c0304ec8e1f369ab0151ef0c6811169ed141/reductions/wp-hodge-conjecture.R2.H1.R1.H1.R1.lean
/-- Continuous logarithms on a whole singular triangle or edge. -/
lemma log_simplex (g : BarySimplex j → ℂ) (c : Continuous g) (z : ∀ x, g x ≠ 0) :
    ∃ f : BarySimplex j → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x := by
  let x : BarySimplex j := _root_.stdSimplex.vertex 0
  let : ContractibleSpace (BarySimplex j) :=
    (convex_stdSimplex ℝ (Fin (j+1))).contractibleSpace ⟨x,x.property⟩
  let : LocallyPathConnectedSpace (BarySimplex j) :=
    Convex.locallyPathConnectedSpace _ (convex_stdSimplex ℝ (Fin (j+1)))
  obtain ⟨f,⟨_,hf⟩,_⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (a₀ := x) ⟨g,c⟩ (Complex.exp_log (z x)) (fun a => z a)
  exact ⟨f,f.continuous,fun y => congrFun hf y⟩

lemma log_on_triangle (g : BarySimplex 2 → ℂ) (c : Continuous g) (z : ∀ x, g x ≠ 0) :
    ∃ f : BarySimplex 2 → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x :=
  log_simplex g c z

/-- Endpoint differences do not depend on the chosen sheet. -/
lemma log_increment {B : Type} [TopologicalSpace B] [PreconnectedSpace B]
    {f g : B → ℂ} (cf : Continuous f) (cg : Continuous g)
    (he : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (x y : B) :
    f x - f y = g x - g y := by
  have key : (fun a => f a - f y) = (fun a => g a - g y) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq
      (cf.sub continuous_const) (cg.sub continuous_const) _ y
    · simp
    funext b
    apply Subtype.ext
    change Complex.exp (f b - f y) = Complex.exp (g b - g y)
    rw [Complex.exp_sub,Complex.exp_sub,he b,he y]
  exact congrFun key x

/-- One value for each oriented edge and each label. Edges on which
the specified function does not lift need no constraint. -/
lemma edge_table (h : Fin r → HSpace n → ℂ) :
    ∃ e : Fin r → Simplex 1 (HSpace n) → ℂ,
      ∀ i s (F : BarySimplex 1 → ℂ), Continuous F →
      (∀ x, Complex.exp (F x) = h i (s x)) →
      e i s = F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1) := by
  classical
  have key (i : Fin r) (s : Simplex 1 (HSpace n)) :
      ∃ b : ℂ, ∀ F : BarySimplex 1 → ℂ, Continuous F →
        (∀ x, Complex.exp (F x) = h i (s x)) →
        b = F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1) := by
    by_cases w : ∃ F : BarySimplex 1 → ℂ, Continuous F ∧
        ∀ x, Complex.exp (F x) = h i (s x)
    · obtain ⟨F,c,z⟩ := w
      refine ⟨F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1),?_⟩
      intro G a b
      exact log_increment c a (fun x => (z x).trans (b x).symm) _ _
    exact ⟨0,fun F a b => (w ⟨F,a,b⟩).elim⟩
  choose e he using key
  exact ⟨e,he⟩

lemma edge_face (s : Simplex 2 (HSpace n)) (i : Fin 3) (a : Fin 2) :
    simplexFace s i (_root_.stdSimplex.vertex a) =
      s (_root_.stdSimplex.vertex (i.succAbove a)) := by
  simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_vertex]

lemma edge_from_triangle {h : HSpace n → ℂ}
    {e : Simplex 1 (HSpace n) → ℂ}
    (he : ∀ s (F : BarySimplex 1 → ℂ), Continuous F →
      (∀ x, Complex.exp (F x) = h (s x)) →
      e s = F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1))
    (s : Simplex 2 (HSpace n)) (i : Fin 3)
    {F : BarySimplex 2 → ℂ} (cf : Continuous F)
    (hf : ∀ x, Complex.exp (F x) = h (s x)) :
    e (simplexFace s i) =
      F (_root_.stdSimplex.vertex (i.succAbove 0)) -
      F (_root_.stdSimplex.vertex (i.succAbove 1)) := by
  let A : BarySimplex 1 → BarySimplex 2 := _root_.stdSimplex.map i.succAbove
  rw [he _ (fun y => F (A y)) (cf.comp (_root_.stdSimplex.continuous_map _))
    (fun y => hf (A y))]
  simp only [A,_root_.stdSimplex.map_vertex]

lemma retract_period (a : ℂ) (ha : a ≠ 0) :
    ∃ p : ℂ →ₗ[ℚ] ℚ, ∀ q : ℚ, p ((q:ℂ)*a) = q := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show a ∉ (⊥ : Submodule ℚ ℂ) by simpa using ha)
  let p := (f a)⁻¹ • f
  have hp : p a = 1 := by
    change ((f a)⁻¹ • f) a = 1
    rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hf]
  refine ⟨p,fun q => ?_⟩
  simpa only [Rat.smul_def,smul_eq_mul,Rat.cast_id,hp,mul_one] using p.map_smul q a

lemma clear_finite {ι : Type} [Fintype ι] (d : ι → ℚ) :
    ∃ (N : ℕ) (a : ι → ℤ), N ≠ 0 ∧ ∀ i, (a i : ℚ) = N * d i := by
  let N := ∏ i, (d i).den
  have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero (d i)
  have h (i : ι) : ∃ a : ℤ, (a : ℚ) = N * d i := by
    obtain ⟨z,hz⟩ : (d i).den ∣ N :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(d i).num * z,?_⟩
    rw [hz,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]
    ring
  choose a ha using h
  exact ⟨N,a,hn,ha⟩

lemma clear_triples (d : Fin r → Fin r → Fin r → ℚ) :
    ∃ (N : ℕ) (a : Fin r → Fin r → Fin r → ℤ), N ≠ 0 ∧
      ∀ i j l, (a i j l : ℚ) = N * d i j l := by
  obtain ⟨N,b,hN,e⟩ :=
    clear_finite (fun t : Fin r × Fin r × Fin r => d t.1 t.2.1 t.2.2)
  exact ⟨N,fun i j l => b (i,j,l),hN,fun i j l => e (i,j,l)⟩

lemma glued (a b c : ℂ) (v : ℤ) (h : b-c+a = v) :
    Complex.exp (a * (2*Real.pi*Complex.I)) * Complex.exp (b * (2*Real.pi*Complex.I)) =
    Complex.exp (c * (2*Real.pi*Complex.I)) := by
  rw [← Complex.exp_add,← add_mul,show a+b=c+v by rw [← h]; ring,
    add_mul,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

variable {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {U : Fin r → Set (HSpace n)} {A : Fin r → Chain 1 (HSpace n) →ₗ[ℚ] ℂ}
  {f : Fin r → Fin r → HSpace n → ℂ} {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ}

/-- The nonrational part of the curvature has a single primitive
on the whole smooth subcomplex. It need not be continuous in edges. -/
lemma global_error (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (E : ℂ →ₗ[ℚ] ℂ) (kill : ∀ q : ℚ, E q = 0) :
    ∃ P : Chain 1 (HSpace n) →ₗ[ℚ] ℂ,
    ∀ v, ChainIn X v → IsSmoothChain v → P (boundary 1 v) = E (period θ v) := by
  let M := Finsupp.linearCombination ℚ (simplexPeriod θ)
  have e (v) : M v = period θ v := by
    simp only [M,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have z : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → (E.comp M) v = 0 := by
    intro v iv sv zv
    rw [LinearMap.comp_apply,e,read v iv sv zv,kill]
  obtain ⟨P,p⟩ := primitive (E.comp M) z
  exact ⟨P,fun v iv sv => by rw [p v iv sv,LinearMap.comp_apply,e]⟩

/-- Subtract that one primitive in each patch. The result is the
increment of a point function, without a regularity assertion. -/
lemma patch_error (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    {E : ℂ →ₗ[ℚ] ℂ} {P : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}
    (p : ∀ v, ChainIn X v → IsSmoothChain v → P (boundary 1 v) = E (period θ v)) :
    ∃ b : Fin r → HSpace n → ℂ,
      ∀ i, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s → (∀ t, s t ∈ X ∩ U i) →
        b i (s (_root_.stdSimplex.vertex 1)) - b i (s (_root_.stdSimplex.vertex 0)) =
          E (A i (Finsupp.single s 1)) - P (Finsupp.single s 1) := by
  have key (i) : ∀ v, ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      (E.comp (A i) - P) v = 0 := by
    intro v iv sv zv
    obtain ⟨B,hB,sB,e⟩ := fill i v iv sv zv
    have inside : ChainIn X B := fun s hs t => (hB s hs t).1
    rw [← e,LinearMap.sub_apply,LinearMap.comp_apply,st i B hB sB,p B inside sB,sub_self]
  choose B hB using fun i => primitive _ (key i)
  refine ⟨fun i x => B i (Finsupp.single (ContinuousMap.const _ x) 1),?_⟩
  intro i s hs is
  obtain ⟨iv,sv⟩ := single_good hs is
  have e := hB i _ iv sv
  rw [edge_end,map_sub,LinearMap.sub_apply,LinearMap.comp_apply] at e
  exact e

/-- A useful choice lemma for possibly empty intersections. -/
lemma constants_on {Y : Set (HSpace n)} (g : HSpace n → ℂ)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, g y - g x = 0) : ∃ c, ∀ x ∈ Y, g x = c := by
  by_cases hit : Y.Nonempty
  · obtain ⟨x,hx⟩ := hit
    exact ⟨g x,fun y hy => sub_eq_zero.mp (h x hx y hy)⟩
  · exact ⟨0,fun x hx => (hit ⟨x,hx⟩).elim⟩

lemma pair_constants (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0)))
    (E : ℂ →ₗ[ℚ] ℂ) (kill : ∀ q : ℚ, E q = 0) :
    ∃ (b : Fin r → HSpace n → ℂ) (c : Fin r → Fin r → ℂ),
      ∀ i j, ∀ x ∈ X ∩ U i ∩ U j,
      E (f i j x) - (b j x - b i x) = c i j := by
  obtain ⟨P,p⟩ := global_error read E kill
  obtain ⟨b,hb⟩ := patch_error fill st p
  have e (i j) : ∃ c : ℂ, ∀ x ∈ X ∩ U i ∩ U j, E (f i j x) - (b j x - b i x) = c := by
    apply constants_on (fun x => E (f i j x) - (b j x - b i x))
    intro x hx y hy
    obtain ⟨s,ss,si,rfl,rfl⟩ := arc i j j x ⟨hx,hx.2⟩ y ⟨hy,hy.2⟩
    have d := inc i j s ss (fun t => (si t).1)
    have a := hb i s ss (fun t => (si t).1.1)
    have z := hb j s ss (fun t => ⟨(si t).1.1.1,(si t).2⟩)
    calc
      _ = E (f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) -
          ((b j (s (_root_.stdSimplex.vertex 1)) - b j (s (_root_.stdSimplex.vertex 0))) -
            (b i (s (_root_.stdSimplex.vertex 1)) - b i (s (_root_.stdSimplex.vertex 0)))) := by
        rw [map_sub]
        abel
      _ = 0 := by rw [← d,map_sub,z,a]; abel
  choose c h using e
  exact ⟨b,c,h⟩

/-- The smooth edge increments cancel, so the original triple defect
is constant on the entire intersection, also when indices repeat. -/
lemma triple_constants (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ d : Fin r → Fin r → Fin r → ℂ,
      ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, f j l x - f i l x + f i j x = d i j l := by
  have e (i j l) : ∃ c : ℂ, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, f j l x - f i l x + f i j x = c := by
    apply constants_on (fun x => f j l x - f i l x + f i j x)
    intro x hx y hy
    obtain ⟨s,ss,si,rfl,rfl⟩ := arc i j l x hx y hy
    have d := inc i j s ss (fun t => (si t).1)
    have a := inc i l s ss (fun t => ⟨(si t).1.1,(si t).2⟩)
    have z := inc j l s ss (fun t => ⟨⟨(si t).1.1.1,(si t).1.2⟩,(si t).2⟩)
    linear_combination - z + a - d
  choose d h using e
  exact ⟨d,h⟩

/-- Only constants are subtracted. The rational-linear splitting and
the point functions are allowed to be discontinuous. They are never
composed with a holomorphic function to infer differentiability. -/
theorem rationalize (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ (c : Fin r → Fin r → ℂ) (d : Fin r → Fin r → Fin r → ℚ),
      ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l,
        (f j l x - c j l) - (f i l x - c i l) + (f i j x - c i j) = (d i j l : ℂ) := by
  obtain ⟨p,hp⟩ := retract_period 1 one_ne_zero
  let E := (LinearMap.id : ℂ →ₗ[ℚ] ℂ) - (Algebra.linearMap ℚ ℂ).comp p
  have e (x : ℂ) : E x = x - (p x : ℂ) := by simp [E]
  have kill (v : ℚ) : E v = 0 := by
    have h : p v = v := by simpa using hp v
    rw [e,h,sub_self]
  obtain ⟨b,c,h⟩ := pair_constants read fill arc st inc E kill
  obtain ⟨D,hd⟩ := triple_constants arc inc
  refine ⟨c,(fun i j l => p (D i j l)),?_⟩
  intro i j l x hx
  have a := h i j x hx.1
  have z := h i l x ⟨hx.1.1,hx.2⟩
  have w := h j l x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩
  have he : E (D i j l) = c j l - c i l + c i j := by
    rw [← hd i j l x hx,map_add,map_sub,← a,← z,← w]
    abel
  rw [e] at he
  linear_combination hd i j l x hx + he

/-- Use the finite set of rational defects to obtain an honest
holomorphic cocycle, then invoke the complement trivialization. -/
lemma exponentiate (alg : H3) (hx : SmoothProj n (k+1) X)
    (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (hol : ∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => f i j (projPt (g t))) u) {d : Fin r → Fin r → Fin r → ℚ}
    (defect : ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b,
        f j b x - f i b x + f i j x = (d i j b : ℂ)) :
    ∃ (T : Set (HSpace n)) (h : Fin r → HSpace n → ℂ) (a : ℂ), T ⊆ X ∧
      SmallSupport n k T ∧ a ≠ 0 ∧
      (∀ i, ContinuousOn (h i) ((X \ T) ∩ U i)) ∧
      (∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0) ∧
      ∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j, Complex.exp (f i j x * a) = h j x / h i x := by
  obtain ⟨N,b,hn,hb⟩ := clear_triples d
  let a : ℂ := N * (2*Real.pi*Complex.I)
  have ha : a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) Complex.two_pi_I_ne_zero
  let G := fun i j x => Complex.exp (f i j x * a)
  have cg (i j) : ContinuousOn (G i j) (X ∩ U i ∩ U j) :=
    ((cf i j).mul continuousOn_const).cexp
  have hg (i j) (V : Set (HChartSpace (k+1))) g (h : HolLiftInto X V g)
      (y) (hy : y ∈ V) (hy' : projPt (g y) ∈ U i ∩ U j) :
      DifferentiableAt ℂ (fun w => G i j (projPt (g w))) y :=
    ((hol i j V g h y hy hy').mul_const a).cexp
  have coc (i j z) (x) (hm : x ∈ X ∩ U i ∩ U j ∩ U z) :
      G i j x * G j z x = G i z x := by
    have mul : (b i j z : ℂ) = N * (d i j z : ℂ) := by exact_mod_cast hb i j z
    dsimp only [G,a]
    rw [← mul_assoc (f i j x),← mul_assoc (f j z x),← mul_assoc (f i z x)]
    apply glued _ _ _ (b i j z)
    rw [mul,← defect i j z x hm]
    ring
  obtain ⟨A,h,hA,sa,ch,hz,rel⟩ := alg n k X hx r U G op cov cg
    (fun _ _ _ _ => Complex.exp_ne_zero _) hg coc
  exact ⟨A,h,a,hA,sa,ha,ch,hz,rel⟩

/-- The selected logarithms may jump by integer sheets. Only their
increments on oriented edges will be used. -/
lemma log_edges {Z : Set (HSpace n)} {h : Fin r → HSpace n → ℂ} {a : ℂ}
    (cf : ∀ i j, ContinuousOn (f i j) (Z ∩ U i ∩ U j))
    (hc : ∀ i, ContinuousOn (h i) (Z ∩ U i))
    (hz : ∀ i, ∀ x ∈ Z ∩ U i, h i x ≠ 0)
    (rel : ∀ i j, ∀ x ∈ Z ∩ U i ∩ U j, Complex.exp (f i j x * a) = h j x / h i x) :
    ∃ e : Fin r → Simplex 1 (HSpace n) → ℂ,
      (∀ i j, ∀ s : Simplex 1 (HSpace n), (∀ t, s t ∈ Z ∩ U i ∩ U j) →
        e i s - e j s = (f i j (s (_root_.stdSimplex.vertex 1)) -
          f i j (s (_root_.stdSimplex.vertex 0))) * a) ∧
      ∀ i, ∀ s : Simplex 2 (HSpace n), (∀ t, s t ∈ Z ∩ U i) →
        e i (simplexFace s 0) - e i (simplexFace s 1) + e i (simplexFace s 2) = 0 := by
  obtain ⟨e,he⟩ := edge_table h
  refine ⟨e,?_,?_⟩
  · intro i j s hs
    have hi : ∀ t, s t ∈ Z ∩ U i := fun t => (hs t).1
    have hj : ∀ t, s t ∈ Z ∩ U j := fun t => ⟨(hs t).1.1,(hs t).2⟩
    obtain ⟨I,cI,hI⟩ := log_simplex (h i ∘ s)
      ((hc i).comp_continuous s.continuous hi) (fun t => hz i _ (hi t))
    obtain ⟨J,cJ,hJ⟩ := log_simplex (h j ∘ s)
      ((hc j).comp_continuous s.continuous hj) (fun t => hz j _ (hj t))
    let x : BarySimplex 1 := _root_.stdSimplex.vertex 0
    let y : BarySimplex 1 := _root_.stdSimplex.vertex 1
    have p := log_increment (((cf i j).comp_continuous s.continuous hs).mul
      (continuous_const (y := a))) (cJ.sub cI)
      (fun b => by
        change Complex.exp (f i j (s b) * a) = Complex.exp (J b - I b)
        rw [rel i j _ (hs b),Complex.exp_sub,hJ,hI]
        rfl) y x
    change f i j (s y) * a - f i j (s x) * a = J y - I y - (J x - I x) at p
    rw [he i s I cI hI,he j s J cJ hJ,sub_mul]
    change I x - I y - (J x - J y) = f i j (s y) * a - f i j (s x) * a
    rw [p]
    abel
  · intro i s hs
    obtain ⟨F,cF,hF⟩ := log_on_triangle (h i ∘ s)
      ((hc i).comp_continuous s.continuous hs) (fun t => hz i _ (hs t))
    rw [edge_from_triangle (he i) s 0 cF hF,edge_from_triangle (he i) s 1 cF hF,
      edge_from_triangle (he i) s 2 cF hF]
    let x : BarySimplex 2 := _root_.stdSimplex.vertex 0
    let y : BarySimplex 2 := _root_.stdSimplex.vertex 1
    let z : BarySimplex 2 := _root_.stdSimplex.vertex 2
    change F y - F z - (F x - F z) + (F x - F y) = 0
    abel

/-- A simultaneous realisation on all small edges. The triangle
need not use the same sheet or the same patch as any of its faces. -/
lemma corrected_edges {T : Set (HSpace n)} {h : Fin r → HSpace n → ℂ} {a : ℂ}
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (hc : ∀ i, ContinuousOn (h i) ((X \ T) ∩ U i))
    (hz : ∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0)
    (rel : ∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j, Complex.exp (f i j x * a) = h j x / h i x)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ B : Chain 1 (HSpace n) →ₗ[ℚ] ℂ, ∀ i, ∀ s : Simplex 2 (HSpace n), IsSmoothSimplex s →
      (∀ t, s t ∈ (X \ T) ∩ U i) →
      B (boundary 1 (Finsupp.single s 1)) = A i (boundary 1 (Finsupp.single s 1)) * a := by
  have sub (i j) : (X \ T) ∩ U i ∩ U j ⊆ X ∩ U i ∩ U j :=
    fun _ m => ⟨⟨m.1.1.1,m.1.2⟩,m.2⟩
  obtain ⟨e,p,z⟩ := log_edges (fun i j => (cf i j).mono (sub i j)) hc hz rel
  have edge (s : Simplex 1 (HSpace n)) : ∃ b, ∀ i, IsSmoothSimplex s →
      (∀ t, s t ∈ (X \ T) ∩ U i) → b = A i (Finsupp.single s 1) * a + e i s := by
    by_cases hit : ∃ i, ∀ t, s t ∈ (X \ T) ∩ U i
    · obtain ⟨j,hj⟩ := hit
      refine ⟨A j (Finsupp.single s 1) * a + e j s,?_⟩
      intro i ss hi
      have both : ∀ t, s t ∈ (X \ T) ∩ U i ∩ U j := fun t => ⟨hi t,(hj t).2⟩
      have d := p i j s both
      rw [← inc i j s ss (fun t => sub _ _ (both t)),sub_mul] at d
      linear_combination -d
    · exact ⟨0,fun i _ si => (hit ⟨i,si⟩).elim⟩
  choose b hb using edge
  refine ⟨Finsupp.linearCombination ℚ b,?_⟩
  intro i s ss si
  have q (j : Fin 3) := hb (simplexFace s j) i (edge_smooth ss j)
    (fun t => si (_root_.stdSimplex.map j.succAbove t))
  rw [triangle_end,map_add,map_sub,map_add (A i),map_sub (A i)]
  simp only [Finsupp.linearCombination_single,one_smul,q]
  linear_combination z i s si

variable {E : Type} [TopologicalSpace E]
-- Credit: @William7743
-- Source: https://github.com/William7743/open-math-agents/blob/2008c0304ec8e1f369ab0151ef0c6811169ed141/reductions/wp-hodge-conjecture.R2.H1.R1.H1.R1.lean
theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

lemma on_small_cycles {T : Set (HSpace n)} {a : ℂ} (ha : a ≠ 0)
    (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (B : Chain 1 (HSpace n) →ₗ[ℚ] ℂ)
    (small : ∀ i, ∀ s : Simplex 2 (HSpace n), IsSmoothSimplex s →
      (∀ t, s t ∈ (X \ T) ∩ U i) →
      B (boundary 1 (Finsupp.single s 1)) = A i (boundary 1 (Finsupp.single s 1)) * a) :
    ∀ v, ChainIn (X \ T) v → IsSmoothChain v → IsCycle v →
      (∀ s, v s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) → L v = 0 := by
  intro v iv sv zv thin
  let M := Finsupp.linearCombination ℚ (simplexPeriod θ)
  have m (b) : M b = period θ b := by
    simp only [M,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have eq : (B.comp (boundary 1)) v = (a • M) v := by
    apply on_eq
    intro s hs
    obtain ⟨i,si⟩ := thin s hs
    have sub : ∀ t, s t ∈ X ∩ U i := fun t => ⟨(iv s hs t).1,si t⟩
    obtain ⟨ib,sb⟩ := single_good (sv s hs) sub
    rw [LinearMap.comp_apply,small i s (sv s hs) (fun t => ⟨iv s hs t,si t⟩),
      st i _ ib sb,LinearMap.smul_apply,smul_eq_mul,m,mul_comm]
  have inside : ChainIn X v := fun s hs t => (iv s hs t).1
  rw [LinearMap.comp_apply,show boundary 1 v = 0 from zv,map_zero,LinearMap.smul_apply,
    smul_eq_mul,m,read v inside sv zv] at eq
  exact_mod_cast (mul_eq_zero.mp eq.symm).resolve_left ha

theorem kill_complement (alg : H3) (hx : SmoothProj n (k+1) X)
    (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (hol : ∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => f i j (projPt (g t))) u)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ T ⊆ X, SmallSupport n k T ∧
      ∀ v, ChainIn (X \ T) v → IsSmoothChain v → IsCycle v →
        (∀ s, v s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) → L v = 0 := by
  obtain ⟨c,d,e⟩ := rationalize read fill arc st inc
  let F := fun i j x => f i j x - c i j
  have co (i j) : ContinuousOn (F i j) (X ∩ U i ∩ U j) :=
    (cf i j).sub continuousOn_const
  have ho : ∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => F i j (projPt (g t))) u :=
    fun i j V g hl u hu hm => (hol i j V g hl u hu hm).sub_const _
  obtain ⟨T,h,a,sub,sm,ha,ch,hz,rel⟩ := exponentiate alg hx op cov co ho (d := d) e
  have diff : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          F i j (s (_root_.stdSimplex.vertex 1)) - F i j (s (_root_.stdSimplex.vertex 0)) := by
    intro i j s ss si
    rw [inc i j s ss si]
    dsimp only [F]
    abel
  obtain ⟨B,b⟩ := corrected_edges co ch hz rel diff
  exact ⟨T,sub,sm,on_small_cycles ha read st B b⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H1_R1.H1 := by
  intro dual charts alg top n d X hx k _ e c ic sc zc pc _ _ _ _
  subst d
  obtain ⟨θ,L,z,sm,ty,cl,read,iz,zz,cap⟩ := dual n k X hx c ic sc zc pc
  obtain ⟨r,U,A,f,op,cov,fill,arc,st,cf,hol,inc⟩ := charts n k X hx θ ⟨sm,ty⟩
  obtain ⟨T,sub,stT,kill⟩ := kill_complement alg hx op cov read fill arc st cf hol inc
  obtain ⟨a,ia,za,b,ib,eb⟩ := top n k X hx T sub stT.1 r U op cov L cl kill z iz zz
  obtain ⟨w,iw,ew⟩ := cap
  refine ⟨T,sub,stT,a,ia,za,w+b,OMA.R_wp_hodge_conjecture_R2.chainIn_add iw ib,?_⟩
  rw [map_add,ew,eb]
  abel

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
