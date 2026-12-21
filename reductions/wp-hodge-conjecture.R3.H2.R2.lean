import OMAReductions.R_wp_hodge_conjecture_R3

/-!
# A determinant criterion and a rank bound for rational period readings

Reduction wp-hodge-conjecture.R3.H2.R2. Credit @William7743.
Conditional reduction of the dual step of @zxcipo753 in PR 285144.

H1 is OPEN. For each smooth cycle with zero off-diagonal periods,
fix a degree e, then ask for a homologous representative of arbitrarily
small mesh and arbitrarily small Gram determinant at this degree.
The two smallness requirements are simultaneous. The samples use the
integer compositions of e in the entries of a matrix with k+1 rows.
The homogeneous interpolation polynomials B are diagonal on this grid.
The displacement T uses one column of the projective point matrix.
Gram weights use the image diameter, with no total mass hypothesis.

H2 is a relative estimate for the values of rational cocycles on fine
cycles. H3 is Stokes for a smooth boundary of a continuous chain in X.
H4 is ordinary subdivision. All four are separate premises of this file.

For a detecting cocycle a compactness argument gives a uniform gap for
every unit vector of interpolation coefficients. The determinant lower
bound uses a compact set of inverse matrices. These arguments need no
limits of chains. Without the mesh condition even the product of two
real circles on an abelian surface has representatives of vanishing
weight by multiplication by N and division by N squared.

The finite rank conclusion is proved here from H2 and H4. Otherwise
choose increasingly fine representatives along countably many basis
directions, then a rational linear functional beating their weights
by unbounded factors. With H3, the rank bound lets us reconstruct
readings even if there are no tests. Compare the proposed reduction
of @ogawa-tdu in PR 312536, which assumes a finite period span. The
finite test selection here uses the image of cycles modulo boundaries.
The final coordinate splitting uses the same direct sum identity.

Projector lemmas are credited below. Parts of the compactness and
kernel descent arguments adapt my reductions in PR 327251.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R2
open OMA.S_wp_hodge_conjecture
open Set Module
open scoped BigOperators Topology
open OMA.R_wp_hodge_conjecture_R3 hiding H1 H2 main

open scoped Classical in
/-- The open approximation step. Fix the degree before requesting accuracy.
There is no bound on mass, no unknown coefficient vector and no cocycle. -/
def H1 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 0 < k → k ≤ d → SmoothProj n d X →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω c = 0) →
  ∃ e : ℕ,
  let σ : Type := Fin (k+1) × Fin (n+1)
  let S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_eq e).toFinset
  let B (t : ↥S) : MvPolynomial σ ℂ :=
    ∏ r : σ, ∏ a ∈ Finset.range (t.val r),
      ((MvPolynomial.C (e : ℂ) : MvPolynomial σ ℂ) * (MvPolynomial.X r : MvPolynomial σ ℂ) -
         (MvPolynomial.C (a : ℂ) : MvPolynomial σ ℂ) * ∑ l : σ, (MvPolynomial.X l : MvPolynomial σ ℂ))
  let A (u : ↥S) (r : σ) : ℂ := u.val r
  let T (x : HSpace n) (h : ↥S × Fin (n+1)) (r : σ) : ℂ :=
    x (h.2,h.2) * A h.1 r -
      if r.2 = h.2 then ∑ i, A h.1 (r.1,i) * x (i,h.2) else 0
  let row (x : HSpace n) (h : ↥S × Fin (n+1)) (t : ↥S) := MvPolynomial.eval (T x h) (B t)
  ∀ ε : ℝ, 0 < ε →
    ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧
      (∀ s ∈ a.support, Metric.diam (range s) < ε) ∧
      (∃ b, ChainIn X b ∧ boundary (2*k) b = c - a) ∧
      let w (s : Simplex (2*k) (HSpace n)) := |(a s : ℝ)| * Metric.diam (range s)^(2*k)
      let U (s : Simplex (2*k) (HSpace n)) := row (s (_root_.stdSimplex.vertex 0))
      ‖Matrix.det (∑ s ∈ a.support, (w s : ℂ) •
        ∑ h, Matrix.vecMulVec (star (U s h)) (U s h))‖ < ε

open scoped Classical in
/-- A relative mass estimate. It is required for every rational cocycle
vanishing on the cycles of one prescribed small support, including ∅. -/
def H2 : Prop :=
  ∀ (n d k : ℕ) (X Y : Set (HSpace n)), 0 < k → k ≤ d → SmoothProj n d X →
  Y ⊆ X → SmallSupport n k Y →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) →
    (∀ a, ChainIn Y a → IsCycle a → φ a = 0) →
    ∃ (Z : Set (HSpace n)) (ε C : ℝ), IsOpen Z ∧ Y ⊆ Z ∧ 0 < ε ∧ 0 < C ∧
      ∀ a, ChainIn X a → IsCycle a → (∀ s ∈ a.support, Metric.diam (range s) < ε) →
        |(φ a : ℝ)| ≤ C * (∑ s ∈ a.support,
          if s (_root_.stdSimplex.vertex 0) ∈ Zᶜ then
            |(a s : ℝ)| * Metric.diam (range s)^(2*k) else 0)

/-- Stokes with a continuous bounding chain and a smooth boundary. -/
def H3 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 0 < k → k ≤ d → SmoothProj n d X →
  ∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  ∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → boundary (2*k) b = c → period ω c = 0

/-- Subdivision with no control on the number or mass of the pieces. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (X : Set (HSpace n)), 0 < m →
  ∀ c : Chain m (HSpace n), ChainIn X c → IsCycle c → ∀ ε : ℝ, 0 < ε →
    ∃ a : Chain m (HSpace n), ChainIn X a ∧ IsCycle a ∧
      (∀ s ∈ a.support, Metric.diam (range s) < ε) ∧
      ∃ b, ChainIn X b ∧ boundary m b = c - a

section Rank
variable {V W T : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup T] [Module ℚ T]

/-- A sequence-wise diagonal bound on the algebraic dual forces finite rank.
The bound needs to work at just one index, depending on the functional. -/
lemma diagonal_rank (S : Submodule ℚ V)
    (bound : ∀ a : ℕ → S, ∃ M : ℕ → ℝ, ∀ f : V →ₗ[ℚ] ℚ, ∃ i, |(f (a i) : ℝ)| ≤ M i) :
    FiniteDimensional ℚ S := by
  classical
  let B := Free.chooseBasis ℚ S
  by_contra bad
  have : Infinite (Free.ChooseBasisIndex ℚ S) := ⟨fun _ => bad (Module.Finite.of_basis B)⟩
  let e := Infinite.natEmbedding (Free.ChooseBasisIndex ℚ S)
  obtain ⟨M,hM⟩ := bound (fun i => B (e i))
  choose m hm using fun i => exists_nat_gt (M i)
  let g := Function.extend e (fun i => (m i : ℚ)) (fun _ => 0)
  let A : S →ₗ[ℚ] ℚ := B.constr ℚ g
  obtain ⟨f,ef⟩ := A.exists_extend
  obtain ⟨i,hi⟩ := hM f
  have key : f (B (e i)) = (m i : ℚ) := by
    change (f.comp S.subtype) _ = _
    rw [ef]
    exact (B.constr_basis ℚ g (e i)).trans
      (e.injective.extend_apply (fun j => (m j : ℚ)) (fun _ => 0) i)
  rw [key,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at hi
  exact (hm i).not_ge hi

/-- A section of the range splits a linear map over the rationals. -/
lemma factor_on_image (A : V →ₗ[ℚ] W) (B : V →ₗ[ℚ] T)
    (kill : ∀ x, A x = 0 → B x = 0) :
    ∃ f : W →ₗ[ℚ] T, ∀ x, f (A x) = B x := by
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨f,hf⟩ := (B.comp s).exists_extend
  refine ⟨f,fun x => ?_⟩
  have e : A (s (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict x))
  change (f.comp A.range.subtype) (A.rangeRestrict x) = _
  rw [hf,LinearMap.comp_apply]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact kill _ (by rw [map_sub,e,sub_self]))

lemma samples {I M : Type} [AddCommGroup M] [Module ℚ M]
    (S : Set I) (f : I → M →ₗ[ℚ] ℂ)
    (V : Submodule ℚ M) [FiniteDimensional ℚ V] :
    ∃ A : Finset I, (∀ i ∈ A, i ∈ S) ∧ A.card ≤ finrank ℚ V ∧
      ∀ x ∈ V, (∀ i ∈ A, f i x = 0) → ∀ i ∈ S, f i x = 0 := by
  classical
  suffices h : ∀ t : ℕ, ∀ W : Submodule ℚ M, W ≤ V → finrank ℚ W ≤ t →
      ∃ A : Finset I, (∀ i ∈ A, i ∈ S) ∧ A.card ≤ t ∧
        ∀ x ∈ W, (∀ i ∈ A, f i x = 0) → ∀ i ∈ S, f i x = 0 from
    h _ _ le_rfl le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro W wv le
    by_cases zero : ∀ x ∈ W, ∀ i ∈ S, f i x = 0
    · exact ⟨∅,by simp,by simp,fun x hx _ => zero x hx⟩
    push Not at zero
    obtain ⟨x,hx,i,hi,nz⟩ := zero
    let Z := W ⊓ LinearMap.ker (f i)
    have lt : Z < W := lt_of_le_not_ge inf_le_left (fun h => nz ((h hx).2))
    let : FiniteDimensional ℚ W := Submodule.finiteDimensional_of_le wv
    have less := (Submodule.finrank_lt_finrank_of_lt lt).trans_le le
    obtain ⟨A,ins,card,kill⟩ := ih _ less Z (lt.le.trans wv) le_rfl
    refine ⟨insert i A,?_,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact hi
      exact ins u hu
    · exact (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ card).trans (Nat.succ_le_iff.mpr less))
    intro y hy vanish
    exact kill y ⟨hy,vanish i (Finset.mem_insert_self _ _)⟩
      (fun u hu => vanish u (Finset.mem_insert_of_mem hu))
/-- The rank is needed on the quotient side alone. The test index may
be empty and the tests may take values in the infinite rational space ℂ. -/
theorem finite_reading {I : Type} (Q : V →ₗ[ℚ] W) [FiniteDimensional ℚ Q.range]
    (P : I → V →ₗ[ℚ] ℂ) (F : V →ₗ[ℚ] ℚ)
    (descend : ∀ i x, Q x = 0 → P i x = 0)
    (kill : ∀ x, (∀ i, P i x = 0) → F x = 0) :
    ∃ (r : ℕ) (u : Fin r → I) (f : Fin r → (ℂ →ₗ[ℚ] ℚ)),
      ∀ x, F x = ∑ j, f j (P (u j) x) := by
  classical
  choose G hG using fun i => factor_on_image Q (P i) (descend i)
  obtain ⟨D,_,_,enough⟩ := samples Set.univ G Q.range
  let r := Fintype.card ↥D
  let e : ↥D ≃ Fin r := Fintype.equivFin _
  let u (i : Fin r) : I := (e.symm i).val
  let A : V →ₗ[ℚ] (Fin r → ℂ) := LinearMap.pi (fun i => P (u i))
  have k : ∀ x, A x = 0 → F x = 0 := by
    intro x hx
    apply kill x
    intro i
    rw [← hG]
    apply enough _ (LinearMap.mem_range_self _ _) _ i (Set.mem_univ i)
    intro j hj
    rw [hG]
    have step := congrFun hx (e ⟨j,hj⟩)
    change P (u (e ⟨j,hj⟩)) x = 0 at step
    simpa only [u,Equiv.symm_apply_apply] using step
  obtain ⟨L,hL⟩ := factor_on_image A F k
  refine ⟨r,u,fun j => L.comp (LinearMap.single ℚ (fun _ : Fin r => ℂ) j),fun x => ?_⟩
  change F x = ∑ j, L (Pi.single j (A x j))
  rw [← map_sum, Finset.univ_sum_single,hL]

end Rank

section Chains
open scoped Classical

/-- Any linear observation that kills the boundaries in X has finite rank
on any subspace of the cycles in X. The approximants can be nonsmooth. -/
theorem observed_rank {n k d : ℕ} {X : Set (HSpace n)}
    (loc : H2) (subd : H4) (hk : 0 < k) (kd : k ≤ d) (hX : SmoothProj n d X)
    {W : Type} [AddCommGroup W] [Module ℚ W]
    (Q : Chain (2*k) (HSpace n) →ₗ[ℚ] W)
    (kill : ∀ b, ChainIn X b → Q (boundary (2*k) b) = 0)
    (V : Submodule ℚ (Chain (2*k) (HSpace n)))
    (inside : ∀ c ∈ V, ChainIn X c ∧ IsCycle c) :
    FiniteDimensional ℚ (Q.comp V.subtype).range := by
  apply diagonal_rank
  intro u
  have rep (i : ℕ) :
      ∃ a : Chain (2*k) (HSpace n), Q a = u i ∧ ChainIn X a ∧ IsCycle a ∧
        ∀ s ∈ a.support, Metric.diam (range s) < 1 / ((i : ℝ) + 1) := by
    obtain ⟨⟨c,ic⟩,ec⟩ := (u i).property
    obtain ⟨ix,zc⟩ := inside c ic
    obtain ⟨a,ia,za,ma,b,ib,eb⟩ :=
      subd n _ X (by omega) c ix zc (1 / ((i : ℝ) + 1)) (by positivity)
    have z := kill b ib
    rw [eb,map_sub,sub_eq_zero] at z
    exact ⟨a,z.symm.trans ec,ia,za,ma⟩
  choose a eq ia za ma using rep
  let weight (i : ℕ) (s : Simplex (2*k) (HSpace n)) :=
    |(a i s : ℝ)| * Metric.diam (range s)^(2*k)
  refine ⟨fun i => ((i : ℝ)+1) * ∑ s ∈ (a i).support, weight i s,?_⟩
  intro f
  let φ := f.comp Q
  have cl : ∀ b, ChainIn X b → φ (boundary (2*k) b) = 0 :=
    fun b ib => by rw [show φ = f.comp Q from rfl,LinearMap.comp_apply,kill b ib,map_zero]
  have van : ∀ c, ChainIn ∅ c → IsCycle c → φ c = 0 := by
    intro c ic _
    have cz : c = 0 := by
      ext s
      exact not_ne_iff.mp (fun h => ic s h (_root_.stdSimplex.vertex 0))
    rw [cz,map_zero]
  obtain ⟨Z,ε,C,_,_,ep,cp,bd⟩ :=
    loc n d k X ∅ hk kd hX (empty_subset X) (empty_small n k) φ cl van
  obtain ⟨i,hi⟩ := exists_nat_gt (max C (1 / ε))
  have hc := (le_max_left _ _).trans_lt hi
  have he : 1 / ε < (i : ℝ) + 1 :=
    ((le_max_right _ _).trans_lt hi).trans (lt_add_one _)
  have fine : 1 / ((i:ℝ)+1) < ε :=
    (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ ep).mp he)
  refine ⟨i,?_⟩
  rw [← eq i]
  apply (bd _ (ia i) (za i) (fun s hs => (ma i s hs).trans fine)).trans
  have wp (s) : 0 ≤ weight i s :=
    mul_nonneg (abs_nonneg _) (pow_nonneg Metric.diam_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ cp.le)
    (mul_le_mul_of_nonneg_right (hc.trans (lt_add_one _)).le (Finset.sum_nonneg (fun s _ => wp s)))
  apply Finset.sum_le_sum
  intro s _
  split
  · exact le_rfl
  · exact wp s

lemma period_linear {n m : ℕ} (ω : AmbientForm (HSpace n) m) (a : Chain m (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod ω) a = period ω a := by
  rw [Finsupp.linearCombination_apply]
  simp only [period,Rat.smul_def]

/-- Descend the periods to the image of smooth cycles in the quotient by
continuous boundaries. No smoothness of the subdivided representatives is used. -/
theorem read_periods {n k d : ℕ} {X : Set (HSpace n)}
    (loc : H2) (stokes : H3) (subd : H4) (hk : 0 < k) (kd : k ≤ d) (hX : SmoothProj n d X)
    (φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ)
    (kill : ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
      (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) → φ c = 0) :
    ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace n) (2*k)) (f : Fin r → (ℂ →ₗ[ℚ] ℚ)),
      (∀ j, OffDiagonalTest X d k (ω j)) ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
        φ c = ∑ j, f j (period (ω j) c) := by
  let A : Submodule ℚ (Chain (2*k+1) (HSpace n)) :=
    { carrier := {b | ChainIn X b}
      zero_mem' := zero_in _ _
      add_mem' := fun {_ _} ha hb => sum_in ha hb (Subset.refl _) (Subset.refl _)
      smul_mem' := fun q _ ha => scale_in ha q }
  let B := A.map (boundary (2*k))
  let Q := B.mkQ
  have closed : ∀ b, ChainIn X b → Q (boundary (2*k) b) = 0 :=
    fun b ib => (Submodule.Quotient.mk_eq_zero B).mpr ⟨b,ib,rfl⟩
  let V : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    { carrier := {c | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
      zero_mem' := ⟨zero_in _ _,fun _ h => (h rfl).elim,zero_cycle _⟩
      add_mem' := by
        rintro a b ⟨ia,sa,za⟩ ⟨ib,sb,zb⟩
        refine ⟨sum_in ia ib (Subset.refl _) (Subset.refl _),?_,by simpa using cycles_linear za zb 1⟩
        intro s hs
        by_cases h : a s = 0
        · exact sb s (by simpa [h] using hs)
        exact sa s h
      smul_mem' := by
        rintro q a ⟨ia,sa,za⟩
        refine ⟨scale_in ia q,?_,by simpa using cycles_linear za (zero_cycle _) q⟩
        intro s hs
        exact sa s (fun h => hs (by simp [h])) }
  have rank : FiniteDimensional ℚ (Q.comp V.subtype).range :=
    observed_rank loc subd hk kd hX Q closed V (fun _ h => ⟨h.1,h.2.2⟩)
  let I := {ω : AmbientForm (HSpace n) (2*k) // OffDiagonalTest X d k ω}
  let P (i : I) := (Finsupp.linearCombination ℚ (simplexPeriod i.val)).comp V.subtype
  have ev (i : I) (x : V) : P i x = period i.val x.val := period_linear _ _
  have descend (i : I) (x : V) (hx : (Q.comp V.subtype) x = 0) : P i x = 0 := by
    obtain ⟨b,ib,eb⟩ := (Submodule.Quotient.mk_eq_zero B).mp hx
    rw [ev]
    exact stokes n d k X hk kd hX _ i.property x.val x.property.1 x.property.2.1
      x.property.2.2 b ib eb
  have van (x : V) (h : ∀ i, P i x = 0) : (φ.comp V.subtype) x = 0 := by
    apply kill _ x.property.1 x.property.2.1 x.property.2.2
    exact fun ω hω => (ev ⟨ω,hω⟩ x).symm.trans (h _)
  obtain ⟨r,u,f,read⟩ := finite_reading _ _ _ descend van
  refine ⟨r,fun i => (u i).val,f,fun i => (u i).property,?_⟩
  intro c ic sc zc
  let x : V := ⟨c,ic,sc,zc⟩
  exact (read x).trans (Finset.sum_congr rfl fun j _ => congrArg (f j) (ev (u j) x))

end Chains

section MatrixBounds

open Matrix

/-- Dimension and the lower bound alone control the determinant away
from zero. Each column of a right inverse has sup norm at most 1/r. -/
theorem det_gap (I : Type) [Fintype I] [DecidableEq I] {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ G : Matrix I I ℂ,
      (∀ v : I → ℂ, ‖v‖ = 1 → r ≤ ‖star v ⬝ᵥ (G *ᵥ v)‖) → η ≤ ‖G.det‖ := by
  let cols (b : I → I → ℂ) : Matrix I I ℂ := Matrix.of (fun i j => b j i)
  have cd : Continuous (fun b => (cols b).det) :=
    (continuous_matrix (f:=cols) fun i j => (continuous_apply i).comp (continuous_apply j)).matrix_det
  obtain ⟨C,hC⟩ :=
    (isCompact_closedBall (0 : I → I → ℂ) (1/r)).exists_bound_of_continuousOn cd.continuousOn
  have p : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / max C 1,one_div_pos.mpr p,?_⟩
  intro G hG
  have bound (v : I → ℂ) (hv : v ≠ 0) :
      ∃ u : I → ℂ, ‖u‖ = 1 ∧ r * ‖v‖ ≤ ‖star u ⬝ᵥ (G *ᵥ v)‖ := by
    let a := (‖v‖ : ℂ)⁻¹
    have vp := norm_pos_iff.mpr hv
    have ea : ‖a‖ = ‖v‖⁻¹ := by
      unfold a
      rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg vp.le]
    have e : ‖a • v‖ = 1 := by rw [norm_smul,ea,inv_mul_cancel₀ vp.ne']
    refine ⟨a • v,e,?_⟩
    have h := hG (a • v) e
    rw [mulVec_smul,dotProduct_smul,norm_smul,ea,inv_mul_eq_div] at h
    exact (le_div_iff₀ vp).mp h
  have inj : Function.Injective G.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra nz
    obtain ⟨u,_,hu⟩ := bound v nz
    rw [mulVecLin_apply] at hv
    rw [hv,dotProduct_zero,norm_zero] at hu
    exact (mul_pos hr (norm_pos_iff.mpr nz)).not_ge hu
  have sur := LinearMap.injective_iff_surjective.mp inj
  choose b bval using fun i : I => sur (Pi.single i (1 : ℂ))
  have eq (j : I) : G *ᵥ b j = Pi.single j 1 := bval j
  have small : b ∈ Metric.closedBall (0 : I → I → ℂ) (1/r) := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    by_cases z : b j = 0
    · rw [z,norm_zero]
      exact (one_div_pos.mpr hr).le
    obtain ⟨u,hu,h⟩ := bound (b j) z
    rw [eq,dotProduct_single_one,Pi.star_apply,norm_star,mul_comm] at h
    exact (le_div_iff₀ hr).mpr (h.trans ((norm_le_pi_norm u j).trans_eq hu))
  have inv : G * cols b = 1 := by
    ext i j
    change (G *ᵥ b j) i = _
    rw [eq,Pi.single_apply,Matrix.one_apply]
  have h := congrArg (fun A : Matrix I I ℂ => ‖A.det‖) inv
  change ‖(G * cols b).det‖ = ‖(1 : Matrix I I ℂ).det‖ at h
  rw [Matrix.det_mul,Matrix.det_one,norm_mul,norm_one] at h
  exact (div_le_iff₀ p).mpr (h.symm.le.trans
    (mul_le_mul_of_nonneg_left ((hC b small).trans (le_max_left _ _)) (norm_nonneg _)))

lemma one_row {I : Type} [Fintype I] (v u : I → ℂ) :
    star v ⬝ᵥ (vecMulVec (star u) u *ᵥ v) = ((‖u ⬝ᵥ v‖^2 : ℝ) : ℂ) := by
  rw [dotProduct_mulVec,vecMul_vecMulVec,smul_dotProduct,star_dotProduct_star,
    smul_eq_mul,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

lemma gram_form {I J S : Type} [Fintype I] [Fintype J]
    (R : Finset S) (w : S → ℝ) (u : S → J → I → ℂ) (v : I → ℂ)
    (hw : ∀ s, 0 ≤ w s) :
    ‖star v ⬝ᵥ ((∑ s ∈ R, (w s : ℂ) • ∑ j, vecMulVec (star (u s j)) (u s j)) *ᵥ v)‖ =
      ∑ s ∈ R, w s * ∑ j, ‖u s j ⬝ᵥ v‖^2 := by
  have e : star v ⬝ᵥ ((∑ s ∈ R, (w s : ℂ) • ∑ j, vecMulVec (star (u s j)) (u s j)) *ᵥ v) =
      ((∑ s ∈ R, w s * ∑ j, ‖u s j ⬝ᵥ v‖^2 : ℝ) : ℂ) := by
    simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,one_row,smul_eq_mul,
      Complex.ofReal_sum,Complex.ofReal_mul]
  rw [e,Complex.norm_real,Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end MatrixBounds

open MvPolynomial
open scoped Classical

/-- Interpolation on integer compositions of e, including e = 0. At
the node u every term but its own vanishes in this homogeneous basis. -/
lemma integer_frame (σ : Type) [Fintype σ] (e : ℕ) :
  let S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_eq e).toFinset
  let B (t : ↥S) : MvPolynomial σ ℂ :=
    ∏ r : σ, ∏ a ∈ Finset.range (t.val r),
      (MvPolynomial.C (e : ℂ) * MvPolynomial.X r -
         MvPolynomial.C (a : ℂ) * ∑ l : σ, MvPolynomial.X l)
  (∀ t, (B t).IsHomogeneous e) ∧
  ∀ v : ↥S → ℂ, ‖v‖ = 1 → ∃ u : ↥S,
    eval (fun i => (u.val i : ℂ)) (∑ t, C (v t) * B t) ≠ 0 := by
  intro S B
  have deg (t : ↥S) : t.val.degree = e :=
    show t.val ∈ {f : σ →₀ ℕ | f.degree = e} from
      (Set.Finite.mem_toFinset (Finsupp.finite_of_degree_eq e)).mp t.property
  have sum (t : ↥S) : ∑ r, t.val r = e := by rw [← Finsupp.degree_eq_sum,deg]
  constructor
  · intro t
    have h : (B t).IsHomogeneous (∑ r, t.val r) := by
      unfold B
      apply IsHomogeneous.prod
      intro r _
      have h : (∑ _a ∈ Finset.range (t.val r), (1 : ℕ)) = t.val r := by simp
      conv_rhs => rw [← h]
      apply IsHomogeneous.prod
      intro a _
      exact ((isHomogeneous_X ℂ _).C_mul _).sub
        ((IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X ℂ i)).C_mul _)
    rwa [sum] at h
  intro v hv
  obtain ⟨u,hu⟩ : ∃ u, v u ≠ 0 := by
    by_contra! hz
    have h : v = 0 := funext hz
    simp [h] at hv
  refine ⟨u,?_⟩
  let z (r : σ) : ℂ := u.val r
  have at_node (t : ↥S) : eval z (B t) =
      ∏ r, ∏ a ∈ Finset.range (t.val r), ((e : ℂ) * (u.val r : ℂ) - (a : ℂ)*e) := by
    have s : (∑ r, (u.val r : ℂ)) = (e : ℂ) := by exact_mod_cast sum u
    simp only [B,map_prod,map_sub,map_mul,eval_C,eval_X,map_sum,z,s]
  change eval z _ ≠ 0
  rw [map_sum,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [map_mul,eval_C]
    apply mul_ne_zero hu
    rw [at_node,Finset.prod_ne_zero_iff]
    intro r _
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    have lt := Finset.mem_range.mp ha
    have ub : u.val r ≤ e := (Finsupp.le_degree r u.val).trans (deg u).le
    have ne : (e : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ((Nat.zero_le _).trans_lt (lt.trans_le ub))
    rw [mul_comm (a : ℂ),← mul_sub]
    exact mul_ne_zero ne (sub_ne_zero.mpr (by exact_mod_cast lt.ne'))
  · intro t _ ne
    obtain ⟨r,rh⟩ : ∃ r, u.val r < t.val r := by
      by_contra! h
      apply ne
      apply Subtype.ext
      apply Finsupp.ext
      have same := (sum t).trans (sum u).symm
      exact fun i => (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp same i (Finset.mem_univ _)
    rw [map_mul,at_node]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    apply Finset.prod_eq_zero (Finset.mem_range.mpr rh)
    ring

-- Projector identities and the singleton proof from @matthewalbert-tech,
-- reductions/wp-hodge-conjecture.R2.lean. See also @AnilAlapati in PR 110080.
section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  have : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

end Projective

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

-- Incidence geometry and compactness adapted from @William7743 in PR 327251.
variable {n j : ℕ}
section Shadow
variable {d : ℕ} {X : Set (HSpace n)}
/-- An incident panel vanishes along a prescribed direction.
Use a coordinate factor to allow a zero column of the projector. -/
theorem row_shadow (hX : ProjAlg n X) {p : MvPolynomial ((Fin (j+1) × Fin (n+1))) ℂ}
    (hp : p.IsHomogeneous d) {L : (Fin (j+1) × Fin (n+1) → ℂ)} (good : eval L p ≠ 0) :
    ∃ Y ⊆ X, SmallSupport n j Y ∧
      ∀ x ∈ X, (∀ b : Fin (n+1), eval (fun r : (Fin (j+1) × Fin (n+1)) =>
        x (b,b) * L r - if r.2 = b then ∑ i, L (r.1,i) * x (i,b) else 0) p = 0) → x ∈ Y := by
  let slide (b : Fin (n+1)) (z : Fin (n+1) → ℂ) (r : (Fin (j+1) × Fin (n+1))) :=
    z b * L r - if r.2 = b then ∑ i, L (r.1,i) * z i else 0
  have eqs (b : Fin (n+1)) :
      ∃ q : MvPolynomial (Fin (n+1)) ℂ, q.IsHomogeneous (1+d) ∧
      ∀ z : Fin (n+1) → ℂ, eval z q = z b * eval (slide b z) p := by
    let g (r : (Fin (j+1) × Fin (n+1))) : MvPolynomial (Fin (n+1)) ℂ :=
      MvPolynomial.X b * C (L r) - if r.2 = b then
        ∑ i, C (L (r.1,i)) * MvPolynomial.X i else 0
    have hg (r) : (g r).IsHomogeneous 1 := by
      unfold g
      apply IsHomogeneous.sub
      · simpa using (isHomogeneous_X ℂ b).mul (isHomogeneous_C (Fin (n+1)) (L r))
      split
      · apply IsHomogeneous.sum
        intro i _
        simpa using (isHomogeneous_C (Fin (n+1)) (L (r.1,i))).mul (isHomogeneous_X ℂ i)
      · exact isHomogeneous_zero _ _ _
    have v : (aeval g p).IsHomogeneous d := by simpa using hp.aeval g hg
    refine ⟨MvPolynomial.X b * aeval g p,(isHomogeneous_X ℂ b).mul v,?_⟩
    intro z
    rw [map_mul,eval_X,← aeval_eq_eval,← AlgHom.comp_apply,comp_aeval,aeval_eq_eval]
    congr 1
    apply congrArg (fun y => eval y p)
    funext r
    by_cases h : r.2 = b <;> simp [g,slide,aeval_eq_eval,h]
  have eval_probe (b : Fin (n+1)) (z : Fin (n+1) → ℂ) :
      eval (fun r : (Fin (j+1) × Fin (n+1)) => projPt z (b,b) * L r -
        if r.2 = b then ∑ i, L (r.1,i) * projPt z (i,b) else 0) p =
      (star (z b) / ∑ a, z a * star (z a)) ^ d * eval (slide b z) p := by
    rw [← eval_smul hp]
    apply congrArg (fun v => eval v p)
    funext r
    simp only [slide,projPt,Pi.smul_apply,smul_eq_mul]
    split
    · rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        ring
    · ring
  choose q hq eq using eqs
  obtain ⟨A,hom,pts⟩ := hX
  let D := A ∪ range q
  let Y := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ D, eval z f = 0}
  have py : ProjAlg n Y := by
    refine ⟨D,?_,fun _ => Iff.rfl⟩
    rintro f (h|⟨b,rfl⟩)
    · exact hom f h
    · exact ⟨_, hq _⟩
  have yx : Y ⊆ X := by
    rintro x ⟨z,nz,ez,van⟩
    exact (pts x).mpr ⟨z,nz,ez,fun f hf => van f (Or.inl hf)⟩
  refine ⟨Y,yx,⟨py,(fun i l => L (i,l)),?_⟩,?_⟩
  · rintro z nz ⟨w,nw,ew,van⟩
    by_contra! null
    have kill (i : Fin (j+1)) : ∑ a, L (i,a) * w a = 0 :=
      dot_eq_zero_of_projPt_eq nw ew.symm (fun a => L (i,a)) (null i)
    obtain ⟨b,hb⟩ : ∃ i, w i ≠ 0 := by
      by_contra! bad
      exact nw (funext bad)
    have e : slide b w = w b • L := by
      funext r
      simp [slide,kill]
    have zq := van (q b) (Or.inr ⟨b,rfl⟩)
    rw [eq,e,eval_smul hp] at zq
    exact mul_ne_zero hb (mul_ne_zero (pow_ne_zero d hb) good) zq
  · intro x hx zero
    obtain ⟨z,nz,ex,van⟩ := (pts x).mp hx
    refine ⟨z,nz,ex,?_⟩
    rintro f (h|⟨b,rfl⟩)
    · exact van f h
    · rw [eq]
      by_cases e : z b = 0
      · rw [e,zero_mul]
      have h := zero b
      rw [← ex,eval_probe] at h
      have nzs := div_ne_zero (star_ne_zero.mpr e) (normSum_ne_zero' nz)
      rw [(mul_eq_zero.mp h).resolve_left (pow_ne_zero d nzs),mul_zero]

end Shadow

section Uniform
variable {P E : Type} [MetricSpace P] [TopologicalSpace E]

lemma lower_near (p : P) {D : Set E} (dc : IsCompact D)
    (g : P → E → ℝ) (cg : Continuous (fun y : P × E => g y.1 y.2))
    (nz : ∀ x ∈ D, 0 < g p x) :
    ∃ V ∈ 𝓝 p, ∃ t : ℝ, 0 < t ∧ ∀ q ∈ V, ∀ x ∈ D, t ≤ g q x := by
  let W := {z : (P × ℝ) × E | z.1.2 < g z.1.1 z.2}
  have wo : IsOpen W := isOpen_lt (continuous_snd.comp continuous_fst)
    (cg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have sub : {(p,(0:ℝ))} ×ˢ D ⊆ W := by
    rintro ⟨y,x⟩ ⟨e,hx⟩
    change y = (p,0) at e
    subst y
    exact nz x hx
  obtain ⟨U,V,ou,_,base,r,good⟩ := generalized_tube_lemma isCompact_singleton dc wo sub
  obtain ⟨s,ps,bs⟩ := Metric.isOpen_iff.mp ou (p,0) (base rfl)
  refine ⟨Metric.ball p s,Metric.ball_mem_nhds _ ps,s/2,half_pos ps,?_⟩
  intro q hq x hx
  have hu : (q,s/2) ∈ U := by
    apply bs
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hq (by simpa [Real.dist_eq,abs_of_pos ps] using half_lt_self ps)
  exact le_of_lt (show s/2 < g q x from @good ((q,s/2),x) ⟨hu,r hx⟩)

variable {d : ℕ} {X : Set (HSpace n)}
open scoped Classical

/-- Obtain a uniform gap without a uniform upper bound on total weight. -/
theorem gap (loc : H2) (hj : 0 < j) (jd : j ≤ d) (hX : SmoothProj n d X)
    {φ : Chain (2*j) (HSpace n) →ₗ[ℚ] ℚ}
    (cl : ∀ b, ChainIn X b → φ (boundary (2*j) b) = 0)
    (van : ∀ Y ⊆ X, SmallSupport n j Y → ∀ a, ChainIn Y a → IsCycle a → φ a = 0)
    {S : Set P} (cs : IsCompact S) (g : P → HSpace n → ℝ)
    (cg : Continuous (fun t : P × HSpace n => g t.1 t.2))
    (ng : ∀ p x, 0 ≤ g p x)
    (shadow : ∀ p ∈ S, ∃ Y ⊆ X, SmallSupport n j Y ∧ ∀ x ∈ X, g p x = 0 → x ∈ Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, ∀ a, ChainIn X a → IsCycle a →
      (∀ s ∈ a.support, Metric.diam (range s) < δ) →
      δ * |(φ a : ℝ)| ≤ ∑ s ∈ a.support, |(a s : ℝ)| * Metric.diam (range s)^(2*j) *
        g p (s (_root_.stdSimplex.vertex 0)) := by
  let w (a : Chain (2*j) (HSpace n)) (s : Simplex (2*j) (HSpace n)) :=
    |(a s : ℝ)| * Metric.diam (range s)^(2*j)
  let f (s : Simplex (2*j) (HSpace n)) := s (_root_.stdSimplex.vertex 0)
  let ok (δ : ℝ) (p : P) := ∀ a, ChainIn X a → IsCycle a →
    (∀ s ∈ a.support, Metric.diam (range s) < δ) →
    δ * |(φ a : ℝ)| ≤ ∑ s ∈ a.support, w a s * g p (f s)
  have mono {x y : ℝ} {p : P} (h : x ≤ y) (u : ok y p) : ok x p :=
    fun a ha za sa => (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (u a ha za (fun s hs => (sa s hs).trans_le h))
  apply cs.induction_on (p := fun T => ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ T, ok δ p)
  · exact ⟨1,one_pos,fun _ h => h.elim⟩
  · rintro _ _ sub ⟨δ,dp,all⟩
    exact ⟨δ,dp,fun w h => all w (sub h)⟩
  · rintro _ _ ⟨x,xp,a⟩ ⟨y,yp,b⟩
    refine ⟨min x y,lt_min xp yp,?_⟩
    rintro w (h|h)
    · exact mono (min_le_left _ _) (a w h)
    · exact mono (min_le_right _ _) (b w h)
  · intro p hp
    obtain ⟨Y,sub,sm,contain⟩ := shadow p hp
    obtain ⟨Z,ε,C,op,yz,ep,cp,bd⟩ := loc n d j X Y hj jd hX sub sm φ cl (van Y sub sm)
    obtain ⟨V,hn,t,tp,lo⟩ := lower_near p ((projective_compact hX.1).diff op) g cg
      (fun x hx => lt_of_le_of_ne (ng p x) (fun h => hx.2 (yz (contain x hx.1 h.symm))))
    refine ⟨V,nhdsWithin_le_nhds hn,min ε (t/C),lt_min ep (div_pos tp cp),?_⟩
    intro q hq a ia za sa
    let Vw := ∑ s ∈ a.support, if f s ∈ Zᶜ then w a s else 0
    have bd' : |(φ a : ℝ)| ≤ C * Vw := bd a ia za
      (fun s hs => (sa s hs).trans_le (min_le_left _ _))
    calc
      _ ≤ t/C * |(φ a : ℝ)| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ ≤ t/C * (C * Vw) := mul_le_mul_of_nonneg_left bd' (div_pos tp cp).le
      _ = t * Vw := by rw [← mul_assoc,div_mul_cancel₀ _ cp.ne']
      _ ≤ _ := by
        unfold Vw
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro s hs
        have wn : 0 ≤ w a s := mul_nonneg (abs_nonneg _) (pow_nonneg Metric.diam_nonneg _)
        split
        · next h =>
          rw [mul_comm t]
          exact mul_le_mul_of_nonneg_left
            (lo q hq (f s) ⟨ia s (Finsupp.mem_support_iff.mp hs) _,h⟩) wn
        · rw [mul_zero]
          exact mul_nonneg wn (ng _ _)

end Uniform

lemma cocycle {m : ℕ} {X : Set (HSpace n)} (φ : Simplex m (HSpace n) → ℚ)
    (h : ∀ s : Simplex (m+1) (HSpace n), (∀ t, s t ∈ X) →
        (∑ i : Fin (m+2), (-1 : ℚ)^i.val * φ (simplexFace s i)) = 0) :
    ∀ b, ChainIn X b → Finsupp.linearCombination ℚ φ (boundary m b) = 0 := by
  intro b ib
  rw [boundary,Finsupp.linearCombination_apply ℚ b,Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,map_sum]
  have eq := h s (ib s (Finsupp.mem_support_iff.mp hs))
  simp only [Finsupp.linearCombination_single,smul_eq_mul,eq,mul_zero]

lemma zero_reading {X : Set (HSpace n)} (hX : ProjAlg n X)
    (φ : Simplex 0 (HSpace n) → ℚ)
    (van : ∀ Y ⊆ X, SmallSupport n 0 Y →
        ∀ a : Chain 0 (HSpace n), ChainIn Y a → IsCycle a →
          Finsupp.linearCombination ℚ φ a = 0)
    (c : Chain 0 (HSpace n)) (ic : ChainIn X c) :
    Finsupp.linearCombination ℚ φ c = 0 := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
  have ix := ic s (Finsupp.mem_support_iff.mp hs) t
  obtain ⟨_,_,des⟩ := hX
  obtain ⟨w,nw,ew,_⟩ := (des _).mp ix
  let Y : Set (HSpace n) := {projPt w}
  have sub : Y ⊆ X := Set.singleton_subset_iff.mpr (ew.symm ▸ ix)
  have small : SmallSupport n 0 Y := by
    obtain ⟨b,hb⟩ : ∃ b, w b ≠ 0 := by
      by_contra! h
      exact nw (funext h)
    let A : Fin (n+1) → ℂ := Pi.single b 1
    refine ⟨projAlg_singleton nw,fun _ => A,?_⟩
    intro z _ hz
    refine ⟨0,fun e => hb ?_⟩
    have eq := dot_eq_zero_of_projPt_eq nw (Set.mem_singleton_iff.mp hz) A e
    simpa [A,Pi.single_apply] using eq
  have inc : ChainIn Y (Finsupp.single s (c s)) := by
    intro r hr u
    have e : r = s := by
      by_contra ne
      exact hr (Finsupp.single_eq_of_ne ne)
    rw [e,baryZero_eq u t,← ew]
    exact Set.mem_singleton _
  have h := van Y sub small _ inc trivial
  rw [Finsupp.linearCombination_single] at h
  exact h

set_option maxHeartbeats 1800000 in
/-- The determinant criterion annihilates every small-support obstruction.
Take the minimum of two bounds only after fixing the degree. -/
theorem annihilate {k d : ℕ} {X : Set (HSpace n)}
    (near : H1) (loc : H2) (hk : 0 < k) (kd : k ≤ d) (hX : SmoothProj n d X)
    {φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ}
    (cl : ∀ b, ChainIn X b → φ (boundary (2*k) b) = 0)
    (van : ∀ Y ⊆ X, SmallSupport n k Y → ∀ a, ChainIn Y a → IsCycle a → φ a = 0)
    (c : Chain (2*k) (HSpace n)) (ic : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (off : ∀ ω, OffDiagonalTest X d k ω → period ω c = 0) : φ c = 0 := by
  by_contra nz
  obtain ⟨e,approx⟩ := near n d k X hk kd hX c ic sc zc off
  let σ : Type := Fin (k+1) × Fin (n+1)
  let S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_eq e).toFinset
  let B (t : ↥S) : MvPolynomial σ ℂ :=
    ∏ r : σ, ∏ a ∈ Finset.range (t.val r),
      ((MvPolynomial.C (e : ℂ) : MvPolynomial σ ℂ) * (MvPolynomial.X r : MvPolynomial σ ℂ) -
         (MvPolynomial.C (a : ℂ) : MvPolynomial σ ℂ) * ∑ l : σ, (MvPolynomial.X l : MvPolynomial σ ℂ))
  let A (u : ↥S) (r : σ) : ℂ := u.val r
  let T (x : HSpace n) (h : ↥S × Fin (n+1)) (r : σ) : ℂ :=
    x (h.2,h.2) * A h.1 r -
      if r.2 = h.2 then ∑ i, A h.1 (r.1,i) * x (i,h.2) else 0
  let row (x : HSpace n) (h : ↥S × Fin (n+1)) (t : ↥S) := MvPolynomial.eval (T x h) (B t)
  let P (v : ↥S → ℂ) := ∑ t, C (v t) * B t
  have ev (x : HSpace n) (h : ↥S × Fin (n+1)) (v : ↥S → ℂ) :
      eval (T x h) (P v) = row x h ⬝ᵥ v := by
    simp only [P,map_sum,map_mul,eval_C,dotProduct]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  let g (v : ↥S → ℂ) (x : HSpace n) := ∑ h, ‖row x h ⬝ᵥ v‖^2
  have cp : IsCompact {v : ↥S → ℂ | ‖v‖ = 1} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0 : ↥S → ℂ) 1
  have cg : Continuous (fun y : (↥S → ℂ) × HSpace n => g y.1 y.2) := by
    unfold g
    apply continuous_finsetSum
    intro h _
    have ct : Continuous (fun x => T x h) := by
      apply continuous_pi
      intro r
      unfold T
      by_cases he : r.2 = h.2 <;> simp only [he,↓reduceIte] <;> fun_prop
    apply Continuous.pow
    apply Continuous.norm
    unfold dotProduct
    apply continuous_finsetSum
    intro t _
    exact ((B t).continuous_eval.comp (ct.comp continuous_snd)).mul
      ((continuous_apply t).comp continuous_fst)
  have ng (v x) : 0 ≤ g v x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have frame : (∀ t, (B t).IsHomogeneous e) ∧
      ∀ v : ↥S → ℂ, ‖v‖ = 1 → ∃ u : ↥S, eval (A u) (P v) ≠ 0 :=
    integer_frame σ e
  have shadow (v : ↥S → ℂ) (hv : ‖v‖ = 1) :
      ∃ Y ⊆ X, SmallSupport n k Y ∧ ∀ x ∈ X, g v x = 0 → x ∈ Y := by
    obtain ⟨u,hu⟩ := frame.2 v hv
    have hp : (P v).IsHomogeneous e := by
      apply IsHomogeneous.sum
      exact fun t _ => (frame.1 t).C_mul _
    obtain ⟨Y,yx,sy,inside⟩ := row_shadow hX.1 hp hu
    refine ⟨Y,yx,sy,?_⟩
    intro x hx z
    apply inside x hx
    intro b
    change eval (T x (u,b)) (P v) = 0
    rw [ev]
    have le : ‖row x (u,b) ⬝ᵥ v‖^2 ≤ g v x :=
      Finset.single_le_sum (f:=fun h => ‖row x h ⬝ᵥ v‖^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (u,b))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (le.trans_eq z) (sq_nonneg _)))
  obtain ⟨δ,dp,bd⟩ := gap loc hk kd hX cl van cp g cg ng shadow
  have pos : 0 < δ * |(φ c : ℝ)| :=
    mul_pos dp (abs_pos.mpr (by exact_mod_cast nz))
  obtain ⟨η,ep,lower⟩ := det_gap ↥S pos
  obtain ⟨a,ia,za,ma,⟨b,ib,eb⟩,small⟩ := approx (min δ η) (lt_min dp ep)
  have same := cl b ib
  rw [eb,map_sub,sub_eq_zero] at same
  let w (s : Simplex (2*k) (HSpace n)) := |(a s : ℝ)| * Metric.diam (range s)^(2*k)
  let U (s : Simplex (2*k) (HSpace n)) := row (s (_root_.stdSimplex.vertex 0))
  let G := ∑ s ∈ a.support, (w s : ℂ) •
    ∑ h, Matrix.vecMulVec (star (U s h)) (U s h)
  have sm : ‖G.det‖ < min δ η := small
  apply (sm.trans_le (min_le_right _ _)).not_ge
  apply lower G
  intro v hv
  unfold G
  rw [gram_form _ w U v (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg Metric.diam_nonneg _)),same]
  exact bd v hv a ia za (fun s hs => (ma s hs).trans_le (min_le_left _ _))

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3.H2 := by
  intro near loc stokes subd n d X hX k kd φ closed van
  by_cases hz : k = 0
  · subst k
    refine ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,?_⟩
    intro c ic _ _
    rw [Finset.sum_of_isEmpty]
    exact zero_reading hX.1 φ van c ic
  have hk := Nat.pos_of_ne_zero hz
  exact read_periods loc stokes subd hk kd hX (Finsupp.linearCombination ℚ φ)
    (annihilate near loc hk kd hX (cocycle φ closed) van)

end OMA.R_wp_hodge_conjecture_R3_H2_R2
