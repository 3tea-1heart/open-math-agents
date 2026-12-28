import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1

/-!
# A relative singular-chain proof of the support of a Chern cap

Reduction wp-hodge-conjecture.R2.H1.R1.H1.R1.
Credit: @William7743. Parent reduction #172648 credits @Hennyrick,
@Baseball6438, @AnilAlapati and @matthewalbert-tech.

This is a formalization of a classical step, not a new proof of the
Hodge conjecture. See Voisin, Hodge structures and the topology of
algebraic varieties, Theorem 2.19,
https://cmsa.fas.harvard.edu/media/HSTAVharvard.pdf#page=23 .

The previous approach in my #326217 took support of the cap of the
Chern cocycle as input. Here the algebraic input only trivializes a
bundle on a complement. The chain localization and its sign are proved.
The trivialization need not give compatible logarithms. On a singular
triangle the exponential covering supplies lifts, and differences on
an edge are independent of them. We apply a rational linear map only
to their values, never as an operation preserving holomorphy.

Two choices of a labelled top cycle are used. The first obtains a
holomorphic coboundary. For the second, the exceptional set is already
fixed and the cycle has also been made small for the neighborhood cover.
All comparisons and all fillings take place in X. There is no assumed
smoothness, irreducibility or transversality of the exceptional set.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R1

variable {n k m r j : ℕ}

/-- Rational Cech and Poincare comparison. Any rational cycle, with no
period hypothesis, is represented by a Cech two-cocycle and a nonzero
top class. The representation works on any subordinate cycle in the
same top class. The opens on X are convex coordinate domains. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsCycle u →
    ∃ (r : ℕ) (U : Fin r → Set (HSpace n)) (d : Fin r → Fin r → Fin r → ℚ)
      (z : Chain (2*k+2) (HSpace n)), 0 < r ∧
    (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧
    (∀ i, ∃ (V : Set (HChartSpace (k+1))), ∃ g, HolLiftInto X V g ∧ Convex ℝ V ∧
      InjOn (fun y => projPt (g y)) V ∧ (fun y => projPt (g y)) '' V = X ∩ U i) ∧
    (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
      d j a b - d i a b + d i j b - d i j a = 0) ∧
    ChainIn X z ∧ IsCycle z ∧ (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = z) ∧
    ∀ (t : Chain (2*k+2) (HSpace n)) (l : HSpace n → Fin r),
      ChainIn X t → IsCycle t → (∃ b, ChainIn X b ∧ boundary (2*k+2) b = z-t) →
      (∀ s, t s ≠ 0 → ∀ y i, s y ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
    let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
      l (s (_root_.stdSimplex.vertex i))
    ∃ b, ChainIn X b ∧ boundary (2*k) b = u -
      Finsupp.linearCombination ℚ (fun s => d (v s 0) (v s 1) (v s 2) •
        Finsupp.single (s.comp face) (1 : ℚ)) t

/-- The holomorphic obstruction vanishes. On a cover by Stein charts,
if the cap on a nonzero top cycle represents a smooth Hodge input, the
image of the rational two-cocycle in O is a coboundary. This is the
analytic comparison with the (0,2) component, not a support statement. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsCycle u →
    IsSmoothChain u → (∀ ω, OffDiagonalTest X (k+1) k ω → period ω u = 0) →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (d : Fin r → Fin r → Fin r → ℚ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i, ∃ (V : Set (HChartSpace (k+1))), ∃ g, HolLiftInto X V g ∧ Convex ℝ V ∧
      InjOn (fun y => projPt (g y)) V ∧ (fun y => projPt (g y)) '' V = X ∩ U i) →
    (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
      d j a b - d i a b + d i j b - d i j a = 0) →
    ∀ (t : Chain (2*k+2) (HSpace n)) (l : HSpace n → Fin r),
      ChainIn X t → IsCycle t → (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t) →
      (∀ s, t s ≠ 0 → ∀ y i, s y ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
    (let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
      l (s (_root_.stdSimplex.vertex i))
    ∃ b, ChainIn X b ∧ boundary (2*k) b = u -
      Finsupp.linearCombination ℚ (fun s => d (v s 0) (v s 1) (v s 2) •
        Finsupp.single (s.comp face) (1 : ℚ)) t) →
    ∃ f : Fin r → Fin r → HSpace n → ℂ,
    (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
    (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
      ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) ∧
    ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, f j b x - f i b x + f i j x = (d i j b : ℂ)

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

/-- Topology of a projective pair, even singular. A neighborhood allows
moving cycles into the closed subset up to ambient homology. Subdivide
for the two opens and a given finite cover with common vertex labels. -/
def H4 : Prop :=
  ∀ (n : ℕ) (X A : Set (HSpace n)), ProjAlg n X → A ⊆ X → ProjAlg n A →
    ∃ V : Set (HSpace n), IsOpen V ∧ A ⊆ V ∧
    (∀ (m : ℕ) (u : Chain m (HSpace n)), ChainIn (X ∩ V) u → IsCycle u →
      ∃ a, ChainIn A a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary m b = u-a) ∧
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)), 0 < r →
      (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
      ∀ (m : ℕ) (z : Chain m (HSpace n)), ChainIn X z → IsCycle z →
      ∃ (t : Chain m (HSpace n)) (l : HSpace n → Fin r), ChainIn X t ∧ IsCycle t ∧
        (∃ b, ChainIn X b ∧ boundary m b = z-t) ∧
        (∀ s, t s ≠ 0 → ∀ y i, s y ∈ U (l (s (_root_.stdSimplex.vertex i)))) ∧
        ∀ s, t s ≠ 0 → (∀ x, s x ∈ V) ∨ (∀ x, s x ∉ A)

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

/-- Work on one front triangle. No regularity of the singular simplex
beyond continuity and no choice of compatible logarithms is needed. -/
lemma triangle_value {Z : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
    {f : Fin r → Fin r → HSpace n → ℂ} {h : Fin r → HSpace n → ℂ}
    {e : Fin r → Simplex 1 (HSpace n) → ℂ}
    (he : ∀ i s (F : BarySimplex 1 → ℂ), Continuous F →
      (∀ x, Complex.exp (F x) = h i (s x)) →
      e i s = F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1))
    (hc : ∀ i, ContinuousOn (h i) (Z ∩ U i))
    (hz : ∀ i, ∀ x ∈ Z ∩ U i, h i x ≠ 0)
    (cf : ∀ i j, ContinuousOn (f i j) (Z ∩ U i ∩ U j))
    (a : ℂ) (hg : ∀ i j, ∀ x ∈ Z ∩ U i ∩ U j,
      Complex.exp (f i j x * a) = h j x / h i x)
    (s : Simplex 2 (HSpace n)) (i j k : Fin r)
    (hs : ∀ x, s x ∈ Z ∩ U j ∩ U k) :
    let x := s (_root_.stdSimplex.vertex 0)
    let y := s (_root_.stdSimplex.vertex 1)
    (f j k y * a - e k (simplexFace s 0)) -
      (f i k x * a - e k (simplexFace s 1)) +
      (f i j x * a - e j (simplexFace s 2)) =
      (f j k x - f i k x + f i j x) * a := by
  have hj : ∀ x, s x ∈ Z ∩ U j := fun x => (hs x).1
  have hk : ∀ x, s x ∈ Z ∩ U k := fun x => ⟨(hs x).1.1,(hs x).2⟩
  obtain ⟨J,cJ,hJ⟩ := log_on_triangle (h j ∘ s)
    ((hc j).comp_continuous s.continuous hj) (fun x => hz j _ (hj x))
  obtain ⟨K,cK,hK⟩ := log_on_triangle (h k ∘ s)
    ((hc k).comp_continuous s.continuous hk) (fun x => hz k _ (hk x))
  have inc := log_increment (((cf j k).comp_continuous s.continuous hs).mul
    (continuous_const (y := a))) (cK.sub cJ)
    (fun b => by
      change Complex.exp (f j k (s b) * a) = Complex.exp (K b - J b)
      rw [hg j k _ (hs b),Complex.exp_sub,hK,hJ]
      rfl)
    (_root_.stdSimplex.vertex 0) (_root_.stdSimplex.vertex 1)
  let x : BarySimplex 2 := _root_.stdSimplex.vertex 0
  let y : BarySimplex 2 := _root_.stdSimplex.vertex 1
  let z : BarySimplex 2 := _root_.stdSimplex.vertex 2
  change f j k (s x) * a - f j k (s y) * a = K x - J x - (K y - J y) at inc
  dsimp only
  rw [edge_from_triangle (he k) s 0 cK hK,edge_from_triangle (he k) s 1 cK hK,
    edge_from_triangle (he j) s 2 cJ hJ]
  change (f j k (s y) * a - (K y - K z)) - (f i k (s x) * a - (K x - K z)) +
    (f i j (s x) * a - (J x - J y)) = (f j k (s x) - f i k (s x) + f i j (s x)) * a
  linear_combination -inc

/-- The Cech cochain on labelled triangles becomes a rational singular
coboundary on the trivializing set. In particular the one primitive
works simultaneously on all triangles of any subordinate chain. -/
lemma relative_primitive {Z : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
    {f : Fin r → Fin r → HSpace n → ℂ} {h : Fin r → HSpace n → ℂ}
    {d : Fin r → Fin r → Fin r → ℚ}
    (cf : ∀ i j, ContinuousOn (f i j) (Z ∩ U i ∩ U j))
    (defect : ∀ i j k, ∀ x ∈ Z ∩ U i ∩ U j ∩ U k,
      f j k x - f i k x + f i j x = (d i j k : ℂ))
    (a : ℂ) (ha : a ≠ 0)
    (hc : ∀ i, ContinuousOn (h i) (Z ∩ U i))
    (hz : ∀ i, ∀ x ∈ Z ∩ U i, h i x ≠ 0)
    (hg : ∀ i j, ∀ x ∈ Z ∩ U i ∩ U j,
      Complex.exp (f i j x * a) = h j x / h i x)
    (l : HSpace n → Fin r) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ, ∀ s : Simplex 2 (HSpace n),
      (∀ y, s y ∈ Z) →
      (∀ y i, s y ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
      β (boundary 1 (Finsupp.single s 1)) =
        d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
          (l (s (_root_.stdSimplex.vertex 2))) := by
  obtain ⟨e,he⟩ := edge_table h
  obtain ⟨p,hp⟩ := retract_period a ha
  let b := fun s : Simplex 1 (HSpace n) =>
    let x := s (_root_.stdSimplex.vertex 0)
    let y := s (_root_.stdSimplex.vertex 1)
    p (f (l x) (l y) x * a - e (l y) s)
  refine ⟨Finsupp.linearCombination ℚ b,?_⟩
  intro s hs hl
  let x := s (_root_.stdSimplex.vertex 0)
  let y := s (_root_.stdSimplex.vertex 1)
  let z := s (_root_.stdSimplex.vertex 2)
  have key := triangle_value he hc hz cf a hg s (l x) (l y) (l z)
    (fun u => ⟨⟨hs u,hl u 1⟩,hl u 2⟩)
  have hx : x ∈ Z ∩ U (l x) ∩ U (l y) ∩ U (l z) :=
    ⟨⟨⟨hs _,hl _ 0⟩,hl _ 1⟩,hl _ 2⟩
  have eq : p ((f (l y) (l z) y * a - e (l z) (simplexFace s 0)) -
      (f (l x) (l z) x * a - e (l z) (simplexFace s 1)) +
      (f (l x) (l y) x * a - e (l y) (simplexFace s 2))) =
      d (l x) (l y) (l z) := by
    rw [key,defect _ _ _ x hx,hp]
  rw [map_add,map_sub] at eq
  rw [boundary,Finsupp.linearCombination_single,one_smul,Fin.sum_univ_three,
    map_add,map_add]
  simp only [Finsupp.linearCombination_single,Fin.val_zero,Fin.val_one,Fin.val_two,
    pow_zero,pow_one,neg_sq,one_pow,one_smul,neg_one_smul,← sub_eq_add_neg]
  simp only [b,edge_face]
  exact eq

-- Finite denominator and exponential calculation from my PR #326217.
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


/-- Exponentiation takes place after clearing all denominators.
A single exceptional set is chosen before the final labelling. -/
lemma trivialize (alg : H3) {X : Set (HSpace n)} (hx : SmoothProj n (k+1) X)
    {U : Fin r → Set (HSpace n)} (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    {d : Fin r → Fin r → Fin r → ℚ} {f : Fin r → Fin r → HSpace n → ℂ}
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (hol : ∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
      ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y)
    (defect : ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b,
        f j b x - f i b x + f i j x = (d i j b : ℂ)) :
    ∃ A, A ⊆ X ∧ SmallSupport n k A ∧
    ∀ l : HSpace n → Fin r, ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ,
      ∀ s : Simplex 2 (HSpace n),
      (∀ y, s y ∈ X \ A) →
      (∀ y i, s y ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
      β (boundary 1 (Finsupp.single s 1)) =
        d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
          (l (s (_root_.stdSimplex.vertex 2))) := by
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
  refine ⟨A,hA,sa,fun l => ?_⟩
  have sub (i j) : (X \ A) ∩ U i ∩ U j ⊆ X ∩ U i ∩ U j :=
    fun _ hm => ⟨⟨hm.1.1.1,hm.1.2⟩,hm.2⟩
  exact relative_primitive (fun i j => (cf i j).mono (sub i j))
    (fun i j z x hm => defect _ _ _ x ⟨sub i j hm.1,hm.2⟩) a ha ch hz rel l

-- Adapted from my cap and chain calculation in
-- https://github.com/William7743/open-math-agents/commit/5e3c849a3332de28e5b47de5c4888389e2d29e2a
variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t : ℕ}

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

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem sign_pair (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc,Fin.val_pred]; omega
    rw [← he,pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ,Fin.coe_castPred]; omega
    rw [he,pow_succ]; ring

theorem boundary_boundary (c : Chain (j+2) E) :
    boundary j (boundary (j+1) c) = 0 := by
  suffices h : (boundary (E:=E) j).comp (boundary (j+1)) = 0 from
    DFunLike.congr_fun h c
  apply map_ext
  intro σ
  simp only [LinearMap.comp_apply, boundary_atom, map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  let f := fun p : Fin (j+3) × Fin (j+2) =>
    ((-1:ℚ)^p.1.val * (-1:ℚ)^p.2.val) • (Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ))
  suffices h : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at h; exact h
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,k⟩ _
    simp only [f,face_pair,sign_pair,neg_smul, add_neg_cancel]
  · rintro ⟨i,k⟩ _ _ he
    exact Fin.succAbove_ne i k (congrArg Prod.fst he)
  · rintro ⟨i,k⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; exact Finset.mem_univ _


lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _


lemma cap_coboundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (β : Chain 1 E →ₗ[ℚ] ℚ) {c : Chain (t+2) E} (z : IsCycle c) :
    boundary t (C₀ 1 (t+1) rfl β c) =
      C₀ 2 t rfl (β.comp (boundary 1)) c := by
  have e := cap_boundary hf hb hc (show t+1=t+1 from rfl) β c
  change boundary (t+1) c = 0 at z
  rw [z,map_zero,pow_one,neg_one_smul,← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm


end Cap

-- Elementary chain facts from @matthewalbert-tech's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R2.lean#L67-L97 (via LTS Wiki)
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

lemma sub_cycles {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at ha
    change boundary j b = 0 at hb
    change boundary j _ = 0
    rw [map_sub,ha,hb,sub_zero]

lemma boundary_cycle (c : Chain (j+1) E) : IsCycle (boundary j c) := by
  cases j with
  | zero => trivial
  | succ j => exact boundary_boundary c



/-- Replace a Cech cap by a homologous cycle in a prescribed neighborhood.
Only the labels on the chosen chain are constrained. -/
lemma cap_near {X V A : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
    {d : Fin r → Fin r → Fin r → ℚ} {l : HSpace n → Fin r}
    {u : Chain m (HSpace n)} (zu : IsCycle u)
    {t : Chain (m+2) (HSpace n)} (it : ChainIn X t) (zt : IsCycle t)
    (lab : ∀ s, t s ≠ 0 → ∀ y i, s y ∈ U (l (s (_root_.stdSimplex.vertex i))))
    (split : ∀ s, t s ≠ 0 → (∀ x, s x ∈ V) ∨ (∀ x, s x ∉ A))
    (represented :
    let face : C(BarySimplex (m), BarySimplex (m+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (m+1) => (⟨2+i.val,by omega⟩ : Fin (m+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (m+2) (HSpace n)) (i : Fin (m+3)) =>
      l (s (_root_.stdSimplex.vertex i))
    ∃ b, ChainIn X b ∧ boundary (m) b = u -
      Finsupp.linearCombination ℚ (fun s => d (v s 0) (v s 1) (v s 2) •
        Finsupp.single (s.comp face) (1 : ℚ)) t)
    (β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ)
    (away : ∀ s : Simplex 2 (HSpace n),
      (∀ y, s y ∈ X \ A) →
      (∀ y i, s y ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
      β (boundary 1 (Finsupp.single s 1)) =
        d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
          (l (s (_root_.stdSimplex.vertex 2)))) :
    ∃ w, ChainIn (X ∩ V) w ∧ IsCycle w ∧
      ∃ b, ChainIn X b ∧ boundary m b = u-w := by
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  let face : C(BarySimplex m, BarySimplex (m+2)) :=
    ⟨_root_.stdSimplex.map (fun i : Fin (m+1) => (⟨2+i.val,by omega⟩ : Fin (m+3))),
      _root_.stdSimplex.continuous_map _⟩
  let v := fun (s : Simplex (m+2) (HSpace n)) (i : Fin (m+3)) =>
    l (s (_root_.stdSimplex.vertex i))
  let L : Chain (m+2) (HSpace n) →ₗ[ℚ] Chain m (HSpace n) :=
    Finsupp.linearCombination ℚ (fun s => d (v s 0) (v s 1) (v s 2) •
      Finsupp.single (s.comp face) (1 : ℚ))
  let K := C₀ 2 m rfl (β.comp (boundary 1))
  have near : ChainIn (X ∩ V) ((L-K) t) := by
    apply linear_in
    intro s hs
    have eq : L (Finsupp.single s 1) =
        d (v s 0) (v s 1) (v s 2) • Finsupp.single (s.comp face) (1 : ℚ) := by
      simp only [L,Finsupp.linearCombination_single,one_smul]
    rw [LinearMap.sub_apply,eq,show K (Finsupp.single s 1) =
      β (boundary 1 (Finsupp.single (fr 2 m rfl s) 1)) •
      Finsupp.single (s.comp face) (1 : ℚ) from hc 2 m rfl (β.comp (boundary 1)) s,← sub_smul]
    rcases split s hs with h|h
    · intro q hq
      rw [Finsupp.smul_apply] at hq
      apply single_in (s.comp face) _ q (right_ne_zero_of_smul hq)
      exact fun x => ⟨it _ hs _,h _⟩
    · have rel := away (fr 2 m rfl s)
        (fun y => ⟨it _ hs _,h _⟩)
        (fun y i => by
          simp only [fr,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
            _root_.stdSimplex.map_vertex]
          exact lab _ hs _ _)
      have val : β (boundary 1 (Finsupp.single (fr 2 m rfl s) 1)) =
          d (v s 0) (v s 1) (v s 2) := by
        rw [rel]
        simp only [fr,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
          _root_.stdSimplex.map_vertex,v]
        congr 4
      rw [val,sub_self,zero_smul]
      exact fun _ hz => (hz rfl).elim
  obtain ⟨b,ib,eb⟩ := represented
  change boundary m b = u - L t at eb
  let w := C₀ 1 (m+1) rfl β t
  have iw : ChainIn X w := cap_in (p := 1) (t := m+1) hb hc rfl β it
  have ew : boundary m w = K t := cap_coboundary hf hb hc β zt
  have fill : boundary m (b+w) = u - (L-K) t := by
    rw [map_add,eb,ew,LinearMap.sub_apply]
    abel
  refine ⟨_,near,?_,b+w,chainIn_add ib iw,fill⟩
  have z := sub_cycles zu (boundary_cycle (b+w))
  rwa [fill,sub_sub_cancel] at z


lemma top_of_fill {X : Set (HSpace n)} {z t : Chain m (HSpace n)}
    (nz : ¬ ∃ b, ChainIn X b ∧ boundary m b = z)
    (h : ∃ b, ChainIn X b ∧ boundary m b = z-t) :
    ¬ ∃ b, ChainIn X b ∧ boundary m b = t := by
  obtain ⟨b,ib,eb⟩ := h
  rintro ⟨a,ia,ea⟩
  apply nz
  exact ⟨b+a,chainIn_add ib ia,by rw [map_add,eb,ea,sub_add_cancel]⟩

/-- The first subdivision identifies the holomorphic obstruction.
The second one takes place after the exceptional set has been found.
Both top cycles are compared to the same original class. -/
theorem source_support (dual : H1) (analytic : H2) (alg : H3) (top : H4)
    {X : Set (HSpace n)} (hx : SmoothProj n (k+1) X)
    (u : Chain (2*k) (HSpace n)) (iu : ChainIn X u)
    (su : IsSmoothChain u) (zu : IsCycle u)
    (pu : ∀ ω, OffDiagonalTest X (k+1) k ω → period ω u = 0) :
    ∃ A, A ⊆ X ∧ SmallSupport n k A ∧ ∃ a : Chain (2*k) (HSpace n),
      ChainIn A a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = u-a := by
  obtain ⟨r,U,d,z,pos,op,cov,charts,coc,iz,zz,nz,pair⟩ := dual n k X hx u iu zu
  obtain ⟨_,_,_,_,subdiv⟩ := top n X X hx.1 (Subset.rfl) hx.1
  obtain ⟨t,l,it,zt,hom,label,_⟩ := subdiv r U pos op cov _ z iz zz
  obtain ⟨f,cf,hf,defect⟩ := analytic n k X hx u iu zu su pu r U d op cov charts coc
    t l it zt (top_of_fill nz hom) label (pair t l it zt hom label)
  obtain ⟨A,ax,sa,pr⟩ := trivialize alg hx op cov cf hf defect
  obtain ⟨V,_,_,move,small⟩ := top n X A hx.1 ax sa.1
  obtain ⟨t',l',it',zt',hom',label',adapt⟩ := small r U pos op cov _ z iz zz
  obtain ⟨β,away⟩ := pr l'
  obtain ⟨w,iw,zw,b,ib,eb⟩ := cap_near (d := d) zu it' zt' label' adapt
    (pair t' l' it' zt' hom' label') β away
  obtain ⟨a,ia,za,e,ie,ee⟩ := move _ w iw zw
  exact ⟨A,ax,sa,a,ia,za,b+e,chainIn_add ib ie,by
    rw [map_add,eb,ee]
    abel⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H1_R1.H1 := by
  intro dual analytic alg top n d X hx k _ hkd c ic sc zc pc _ _ _ _
  subst d
  exact source_support dual analytic alg top hx c ic sc zc pc

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R1
