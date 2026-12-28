import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H1_R1

-- Reduction Mandelbrot.volume_frontier_multibrotSet_eq_zero.R2.H1.R1.H1.R1 of step Mandelbrot.volume_frontier_multibrotSet_eq_zero.R2.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H1_R1_H1_R1

/-!
A summable area bound for critical returns

Put n = k+1 and consider the parameter polynomial Q(c) = f_c^[k](0).
At order j use the threshold R_j = j! n^(2j) / n². The order-zero
test is exactly the upper return condition. At the first exit the
derivative of order j maps the parameter into a disk of radius R_j,
while the next derivative has norm at least R_(j+1).

On each spatial cell and dyadic Jacobian band of this polynomial, the
real change of variables formula bounds area in terms of the number of
sheets. Counting only comparable derivatives in the same cell suffices.
The last band uses the total degree, so at most dk+1 bands are needed.
Packing uses at most 144n cells. The resulting bound at order j is

  288π(d+1) / (n^(3/2) (j+1)^(3/2)).

This pays for every first exit except the locally crowded fibers in H2.
In the absence of any exit, Taylor's formula controls an entire parameter
disk. Cauchy's estimate there controls all earlier parameter derivatives.
The boundary condition also forces rapid expansion nearby in the dynamical
variable. H1 concerns only the parameters with these simultaneous properties.

To separate returns at times m < n, apply the disk argument to the
gap. Following the orbit from a disk of twice the target radius gives
(m+1)^(2(d−1)) < (4^d+1)^(n−m). In each of the windows below the
events are disjoint, so the two hypotheses only need to estimate
unions over windows.
-/

open MeasureTheory Mandelbrot Filter Bornology Metric Function Set
open scoped ENNReal NNReal Classical

noncomputable section

lemma complex_jacobian (z : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ z).restrictScalars ℝ).det| = ‖z‖^2 := by
  let u := ContinuousLinearMap.toSpanSingleton ℂ z
  have e : LinearMap.det u.toLinearMap = z := by
    change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z).det = z
    rw [ContinuousLinearMap.det_smulRight]
    simp
  change |LinearMap.det (u.toLinearMap.restrictScalars ℝ)| = _
  rw [LinearMap.det_restrictScalars,e,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)]

/-- A measurable set on which the derivative is nonzero is a
countable disjoint union of measurable injectivity sets. -/
lemma split_charts {f q : ℂ → ℂ} {S : Set ℂ} (hs : MeasurableSet S)
    (hd : ∀ z, HasStrictDerivAt f (q z) z) (reg : ∀ z ∈ S, q z ≠ 0) :
    ∃ U : ℕ → Set ℂ, (⋃ i, U i) = S ∧ (∀ i, MeasurableSet (U i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∀ i, InjOn f (U i) := by
  have loc (x : S) : ∃ V : Set ℂ, IsOpen V ∧ x.val ∈ V ∧ InjOn f V := by
    have h := (hd x.val).hasStrictFDerivAt_equiv (reg _ x.property)
    let e := h.toOpenPartialHomeomorph f
    refine ⟨e.source,e.open_source,h.mem_toOpenPartialHomeomorph_source,?_⟩
    exact e.injOn
  choose V op mem inj using loc
  obtain ⟨T,ct,eq⟩ := TopologicalSpace.isOpen_iUnion_countable V op
  rcases T.eq_empty_or_nonempty with empty|non
  · have none : S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have h : x ∈ ⋃ i, V i := mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
      rw [← eq,empty] at h
      simp at h
    exact ⟨fun _ => ∅,by simp [none],fun _ => MeasurableSet.empty,
      fun _ _ _ => disjoint_empty _,fun _ => Set.injOn_empty f⟩
  obtain ⟨g,tg⟩ := ct.exists_eq_range non
  let A (i : ℕ) := V (g i) ∩ S
  have M (i : ℕ) : MeasurableSet (A i) := (op _).measurableSet.inter hs
  refine ⟨disjointed A,?_,MeasurableSet.disjointed M,disjoint_disjointed _,
    fun i => (inj _).mono ((disjointed_subset A i).trans Set.inter_subset_left)⟩
  rw [iUnion_disjointed]
  apply Set.Subset.antisymm (iUnion_subset (fun _ => Set.inter_subset_right))
  intro x hx
  have h : x ∈ ⋃ i, V i := mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  rw [← eq,tg] at h
  obtain ⟨_,⟨i,rfl⟩,h⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion.mpr ⟨i,h,hx⟩

/-- Count the injective pieces whose images cover w. No choice of
measurable inverse for the polynomial is necessary. -/
lemma image_count {f : ℂ → ℂ} {U : ℕ → Set ℂ}
    (dis : Pairwise (fun i j => Disjoint (U i) (U j))) (w : ℂ)
    {F : Set ℂ} (fin : F.Finite)
    (contains : ∀ i, ∀ x ∈ U i, f x = w → x ∈ F) :
    (∑' i, (f '' U i).indicator (fun _ => (1 : ℝ≥0∞)) w) ≤ F.ncard := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le ?_
  intro s
  let I := s.filter (fun i => w ∈ f '' U i)
  have pick (i : I) : ∃ x : F, x.val ∈ U i.val := by
    obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp i.property).2
    exact ⟨⟨x,contains i x hx e⟩,hx⟩
  choose g h using pick
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have diff : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    exact Set.disjoint_left.mp (dis diff) (h i) (eq.symm ▸ h j)
  let _ := fin.fintype
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at le
  simp only [Set.indicator,Finset.sum_boole]
  exact_mod_cast le

lemma restricted_images {I : ℕ → Set ℂ} {V : Set ℂ} (hm : ∀ i, MeasurableSet (I i))
    (hv : MeasurableSet V) (M : ℝ≥0∞)
    (limit : ∀ w ∈ V, (∑' i, (I i).indicator (fun _ => (1 : ℝ≥0∞)) w) ≤ M) :
    (∑' i, volume (I i ∩ V)) ≤ M * volume V := by
  let g (i : ℕ) := (I i ∩ V).indicator (fun _ => (1 : ℝ≥0∞))
  have meas (i : ℕ) : Measurable (g i) :=
    measurable_const.indicator ((hm i).inter hv)
  calc
    _ = ∑' i, ∫⁻ w, g i w := by
      apply tsum_congr
      intro i
      simp only [g,lintegral_indicator_const ((hm i).inter hv),one_mul]
    _ = ∫⁻ w, ∑' i, g i w := (lintegral_tsum (fun i => (meas i).aemeasurable)).symm
    _ ≤ ∫⁻ w, V.indicator (fun _ => M) w := by
      refine lintegral_mono ?_
      intro w
      by_cases h : w ∈ V
      · simpa [g,Set.indicator,h] using (limit w h)
      · simp [g,Set.indicator,h]
    _ = _ := lintegral_indicator_const hv _

/-- Area on an injective chart, with a lower Jacobian bound scaled
by K. Writing it with products avoids dividing by a measure. -/
lemma chart_area {f q : ℂ → ℂ} (hd : ∀ z, HasStrictDerivAt f (q z) z)
    {A : Set ℂ} (ma : MeasurableSet A) (inj : InjOn f A)
    {r : ℕ} {K : ℝ} (kp : 0 < K) (floorJ : ∀ z ∈ A, (r:ℝ) ≤ (K:ℝ)*‖q z‖^2) :
    (r : ℝ≥0∞) * volume A ≤ ENNReal.ofReal K * volume (f '' A) := by
  let T (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (q z)).restrictScalars ℝ
  have diff : ∀ z ∈ A, HasFDerivWithinAt f (T z) A z := fun z _ =>
    ((hd z).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  let J (z : ℂ) := ENNReal.ofReal |(T z).det|
  have le (z : ℂ) (h : z ∈ A) : (r:ℝ≥0∞) ≤ ENNReal.ofReal K * J z := by
    have b := ENNReal.ofReal_le_ofReal (floorJ z h)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at b
    unfold J T
    rwa [complex_jacobian]
  calc
    _ = ∫⁻ _ in A, (r : ℝ≥0∞) := (setLIntegral_const A _).symm
    _ ≤ ∫⁻ z in A, (ENNReal.ofReal K) * J z := setLIntegral_mono' ma le
    _ = (ENNReal.ofReal K) * ∫⁻ z in A, J z := lintegral_const_mul' _ _ (by simp)
    _ ≤ _ := mul_le_mul_right (lintegral_abs_det_fderiv_le_addHaar_image
      volume ma diff inj) _

/-- Area of any subfamily A of a regular band S. Only at values
coming from A do we need the bound on the number of sheets of S.
A itself does not have to be measurable. -/
lemma controlled_area {f q : ℂ → ℂ} (hd : ∀ z, HasStrictDerivAt f (q z) z)
    {S A W : Set ℂ} (ms : MeasurableSet S) (mw : MeasurableSet W)
    (inc : A ⊆ S) (maps : MapsTo f A W) {r : ℕ} {K : ℝ} (kp : 0 < K) (pos : 0 < r)
    (floorJ : ∀ z ∈ S, (r:ℝ) ≤ (K:ℝ)*‖q z‖^2)
    (fibers : ∀ z ∈ A, {u ∈ S | f u = f z}.Finite ∧ {u ∈ S | f u = f z}.ncard ≤ 2*r) :
    volume A ≤ (2*ENNReal.ofReal K : ℝ≥0∞) * volume W := by
  have reg (z : ℂ) (hz : z ∈ S) : q z ≠ 0 := by
    intro e
    have h := floorJ z hz
    rw [e,norm_zero] at h
    have h' : (0:ℝ) < r := by exact_mod_cast pos
    nlinarith
  obtain ⟨U,eq,meas,dis,inj⟩ := split_charts ms hd reg
  have sub (i) : U i ⊆ S := by rw [← eq]; exact subset_iUnion _ _
  have cont : Continuous f := continuous_iff_continuousAt.mpr
    fun z => (hd z).hasDerivAt.continuousAt
  let I (i : ℕ) := f '' U i
  have mi (i) : MeasurableSet (I i) :=
    (meas i).image_of_continuousOn_injOn cont.continuousOn (inj i)
  let N (w : ℂ) := ∑' i, (I i).indicator (fun _ => (1:ℝ≥0∞)) w
  have mn : Measurable N := Measurable.tsum
    (fun i => measurable_const.indicator (mi i))
  let V := W ∩ {w | N w ≤ (2*r:ℝ≥0∞)}
  have mv : MeasurableSet V := mw.inter (measurableSet_le mn measurable_const)
  have cover : MapsTo f A V := by
    intro z hz
    obtain ⟨fin,cnt⟩ := fibers z hz
    refine ⟨maps hz,le_trans ?_ (show (({u ∈ S | f u = f z}.ncard : ℕ) : ℝ≥0∞)
      ≤ 2*r from by exact_mod_cast cnt)⟩
    exact image_count dis _ fin (fun i x hx e => ⟨sub i hx,e⟩)
  let D (i : ℕ) := U i ∩ f ⁻¹' V
  have cov : A ⊆ ⋃ i, D i := by
    intro x hx
    have h := inc hx
    rw [← eq] at h
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,h,cover hx⟩
  have single (i : ℕ) : (r:ℝ≥0∞) * volume (D i) ≤ ENNReal.ofReal K * volume (I i ∩ V) := by
    have md : MeasurableSet (D i) := (meas i).inter (mv.preimage cont.measurable)
    refine le_trans (chart_area hd md ((inj i).mono Set.inter_subset_left) kp
      (fun z hz => floorJ z (sub _ hz.1))) ?_
    apply mul_le_mul_right
    apply measure_mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz.1,rfl⟩,hz.2⟩
  have lim := restricted_images mi mv (2*r) (fun _ h => h.2)
  apply (ENNReal.mul_le_mul_iff_right (a := (r:ℝ≥0∞)) (by positivity) (by simp)).mp
  calc
    _ ≤ (r:ℝ≥0∞) * ∑' i, volume (D i) :=
      mul_le_mul_right ((measure_mono cov).trans (measure_iUnion_le _)) _
    _ = ∑' i, (r:ℝ≥0∞) * volume (D i) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i, (ENNReal.ofReal K) * volume (I i ∩ V) := ENNReal.tsum_le_tsum single
    _ = (ENNReal.ofReal K) * ∑' i, volume (I i ∩ V) := ENNReal.tsum_mul_left
    _ ≤ (ENNReal.ofReal K) * ((2*r:ℝ≥0∞) * volume W) :=
      mul_le_mul_right (lim.trans (mul_le_mul_right (measure_mono Set.inter_subset_left) _)) _
    _ = _ := by ring

lemma finite_fibers {p : Polynomial ℂ} (pos : 0 < p.natDegree) (w : ℂ) :
    {z : ℂ | p.eval z = w}.Finite ∧ {z : ℂ | p.eval z = w}.ncard ≤ p.natDegree := by
  let q := p - Polynomial.C w
  have deg : q.natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have ne : q ≠ 0 := fun eq => by simp [eq] at deg; omega
  have eq : {z : ℂ | p.eval z = w} = (q.roots.toFinset : Set ℂ) := by
    ext z
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots ne]
    simp [Polynomial.IsRoot,q,sub_eq_zero]
  rw [eq,Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _,q.roots.toFinset_card_le.trans
    ((Polynomial.card_roots' q).trans_eq deg)⟩

lemma power_band {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    ∃ m ∈ Finset.range (N+1), (2:ℝ)^m ≤ x ∧ (x < 2^(m+1) ∨ m = N) := by
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  by_cases h : m < N
  · exact ⟨m,Finset.mem_range.mpr (by omega),lo,Or.inl hi⟩
  exact ⟨N,Finset.mem_range.mpr (by omega),
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_gt h)).trans lo,Or.inr rfl⟩

lemma band_comparison {a b u : ℝ} {K : ℝ} (kp : 0 < K)
    (ha : u ≤ K*a) (ha' : K*a < 2*u)
    (hb : u ≤ K*b) (hb' : K*b < 2*u) :
    a < 2*b ∧ b ≤ 2*a := by
  have pos : (0:ℝ) < K := kp
  exact ⟨lt_of_mul_lt_mul_left (a := (K:ℝ)) (by nlinarith) pos.le,
    le_of_mul_le_mul_left (a := (K:ℝ)) (by nlinarith) pos⟩

/-- A logarithmic number of derivative ranges suffices. The last
range is unbounded and uses the full polynomial degree. In every
other range only preimages with comparable Jacobians matter. -/
lemma light_area {f q : ℂ → ℂ} (hd : ∀ z, HasStrictDerivAt f (q z) z)
    (cont : Continuous q) {N : ℕ} {K : ℝ} (kp : 0 < K)
    (fib : (∀ w : ℂ, {z | f z = w}.Finite ∧ {z | f z = w}.ncard ≤ 2^N))
    {A B W : Set ℂ} (mb : MeasurableSet B) (mw : MeasurableSet W)
    (sub : A ⊆ B) (maps : MapsTo f A W)
    (reg : ∀ z ∈ A, 1 ≤ K * ‖q z‖^2)
    (light : ∀ z ∈ A, ((({u ∈ B | f u = f z ∧
      ‖q z‖^2 < 2 * ‖q u‖^2 ∧ ‖q u‖^2 ≤ 2 * ‖q z‖^2}).ncard : ℕ) : ℝ) ≤ K * ‖q z‖^2) :
    volume A ≤ ((N+1:ℕ):ℝ≥0∞) * ((2*ENNReal.ofReal K:ℝ≥0∞) * volume W) := by
  let J (z : ℂ) := (K:ℝ) * ‖q z‖^2
  have jc : Continuous J := continuous_const.mul (cont.norm.pow 2)
  let S (m : ℕ) := {z ∈ B | (2:ℝ)^m ≤ J z ∧ (J z < 2^(m+1) ∨ m = N)}
  have sm (m : ℕ) : MeasurableSet (S m) := by
    have t : MeasurableSet {z : ℂ | m = N} := by
      by_cases h : m = N <;> simp [h]
    exact mb.inter ((isClosed_le continuous_const jc).measurableSet.inter
      ((isOpen_lt jc continuous_const).measurableSet.union t))
  have cov : A ⊆ ⋃ m ∈ Finset.range (N+1), A ∩ S m := by
    intro z hz
    obtain ⟨m,hm,l,u⟩ := power_band (reg z hz) N
    exact Set.mem_iUnion₂.mpr ⟨m,hm,hz,sub hz,l,u⟩
  have many (m : ℕ) (z : ℂ) (hz : z ∈ A ∩ S m) :
      {u ∈ S m | f u = f z}.Finite ∧ {u ∈ S m | f u = f z}.ncard ≤ 2 * 2^m := by
    obtain ⟨fin,le⟩ := fib (f z)
    have inc : {u ∈ S m | f u = f z} ⊆ {u | f u = f z} := fun _ h => h.2
    refine ⟨fin.subset inc,?_⟩
    by_cases h : m = N
    · refine (Set.ncard_le_ncard inc fin).trans (le.trans ?_)
      rw [h]
      omega
    have hu : J z < 2^(m+1) := hz.2.2.2.resolve_right h
    let P := {u ∈ B | f u = f z ∧
      ‖q z‖^2 < 2 * ‖q u‖^2 ∧ ‖q u‖^2 ≤ 2 * ‖q z‖^2}
    have subset : {u ∈ S m | f u = f z} ⊆ P := by
      rintro u ⟨⟨ub,lo,hi⟩,e⟩
      have hi' := hi.resolve_right h
      have hu' := hu
      rw [pow_succ'] at hi' hu'
      exact ⟨ub,e,band_comparison kp hz.2.2.1 hu' lo hi'⟩
    have pf : P.Finite := fin.subset (fun _ h => h.2.1)
    have bound : (P.ncard:ℝ) ≤ J z := light z hz.1
    have b : (P.ncard:ℝ) ≤ 2*2^m := by rw [← pow_succ']; exact bound.trans hu.le
    exact (Set.ncard_le_ncard subset pf).trans (by exact_mod_cast b)
  have sheet (m : ℕ) : volume (A ∩ S m) ≤ (2*ENNReal.ofReal K:ℝ≥0∞) * volume W := by
    refine controlled_area hd (sm m) mw Set.inter_subset_right (fun _ h => maps h.1)
      (r := 2^m) kp (by positivity) ?_ (many m)
    intro z hz
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz.2.1
  refine (measure_mono cov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  exact (Finset.sum_le_sum (fun i _ => sheet i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])

/-- A disjoint family inside the radius-three disk has bounded total area. -/
lemma pack_card (k : ℕ) {r : ℝ} (hr : r = (1 / Real.sqrt ((k:ℝ)+1)))
    (T : Finset ℂ) (small : ∀ z ∈ T, ‖z‖ ≤ 2)
    (dis : (T : Set ℂ).PairwiseDisjoint (fun z => ball z (r/4))) :
    T.card ≤ 144 * (k+1) := by
  have rp : 0 < r := by rw [hr]; positivity
  have one : r ≤ 1 := by
    rw [hr,one_div]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by simp))
  have inc : (⋃ z ∈ T, ball z (r/4)) ⊆ ball (0:ℂ) 3 := by
    intro z hz
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp hz
    rw [mem_ball,dist_eq_norm] at h
    rw [mem_ball,dist_zero_right]
    linarith [norm_le_norm_sub_add z y,small y hy]
  have a := measureReal_mono (μ := volume) inc
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)] at a
  simp only [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ r/4 by positivity),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.coe_toReal,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at a
  have pos : 0 < (NNReal.pi:ℝ) := Real.pi_pos
  have b := (mul_le_mul_iff_left₀ pos).mp a
  rw [hr,div_pow,div_pow,Real.sq_sqrt (by positivity)] at b
  field_simp at b
  have : (T.card:ℝ) ≤ 144*((k:ℝ)+1) := by linarith
  exact_mod_cast this

/-- A maximal packing by quarter-radius disks covers with
half-radius disks. These cells have diameter less than r. -/
lemma disk_cells (k : ℕ) {r : ℝ} (hr : r = (1 / Real.sqrt ((k:ℝ)+1))) :
    ∃ T : Finset ℂ, T.card ≤ 144 * (k+1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 2 → ∃ y ∈ T, z ∈ ball y (r/2) := by
  have rp : 0 < r := by rw [hr]; positivity
  let packs (m : ℕ) := ∃ T : Finset ℂ, T.card = m ∧
    (∀ z ∈ T, ‖z‖ ≤ 2) ∧ (T : Set ℂ).PairwiseDisjoint (fun z => ball z (r/4))
  have start : packs 0 := ⟨∅,by simp⟩
  obtain ⟨T,eq,small,dis⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (144*(k+1))) start
  refine ⟨T,pack_card k hr T small dis,?_⟩
  intro z hz
  by_contra! hf
  have notin : z ∉ T := by
    intro h
    exact hf _ h (mem_ball_self (by positivity))
  have add : (↑(insert z T : Finset ℂ) : Set ℂ).PairwiseDisjoint
      (fun y => ball y (r/4)) := by
    rw [Finset.coe_insert]
    refine dis.insert ?_
    intro y hy ne
    refine disjoint_left.mpr ?_
    intro u hu hv
    apply hf y hy
    rw [mem_ball] at hu hv ⊢
    linarith [dist_triangle_left z y u]
  have ok : ∀ y ∈ insert z T, ‖y‖ ≤ 2 := by
    simpa only [Finset.forall_mem_insert] using And.intro hz small
  have bound := pack_card k hr (insert z T) ok add
  have le := Nat.le_findGreatest (P := packs) bound ⟨insert z T,rfl,ok,add⟩
  rw [Finset.card_insert_of_notMem notin,eq] at le
  omega

lemma jet_scales (k : ℕ) (R : ℕ → ℝ)
    (hr : R = (fun j : ℕ => (j.factorial : ℝ) * (((k:ℝ)+1)^2)^j / ((k:ℝ)+1)^2)) :
    (∀ j, 0 < R j) ∧ R 0 = 1 / ((k:ℝ)+1)^2 ∧
    ∀ j, R (j+1)^2 = R j^2 * ((j:ℝ)+1)^2 * ((k:ℝ)+1)^4 := by
  subst R
  dsimp
  refine ⟨fun j => by positivity,by simp,?_⟩
  intro j
  rw [Nat.factorial_succ,pow_succ (((k:ℝ)+1)^2)]
  push_cast
  ring

/-- The area cost after summing the cells and the derivative bands. -/
lemma jet_cost (d k j : ℕ) (R : ℕ → ℝ)
    (pos : ∀ j, 0 < R j)
    (step : R (j+1)^2 = R j^2 * ((j:ℝ)+1)^2 * ((k:ℝ)+1)^4) :
    ((144*(k+1)*(d*k+1):ℕ):ℝ≥0∞) * ((2*ENNReal.ofReal ((Real.sqrt ((k:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) * (R (j+1)^2)⁻¹):ℝ≥0∞) *
      volume (ball (0:ℂ) (R j))) ≤
    ENNReal.ofReal (288*((d:ℝ)+1)) * ENNReal.ofReal (Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2) *
      ENNReal.ofReal (Real.sqrt ((j:ℝ)+1) / ((j:ℝ)+1)^2) * (NNReal.pi:ℝ≥0∞) := by
  have bound : ((144*(k+1)*(d*k+1):ℕ):ℝ) * (2 * ((Real.sqrt ((k:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) * (R (j+1)^2)⁻¹)) * (R j)^2 ≤
      288*((d:ℝ)+1) * (Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2) *
        (Real.sqrt ((j:ℝ)+1) / ((j:ℝ)+1)^2) := by
    rw [step]
    push_cast
    have hj := pos j
    have sk : 0 < Real.sqrt ((k:ℝ)+1) := by positivity
    have sj : 0 < Real.sqrt ((j:ℝ)+1) := by positivity
    field_simp
    nlinarith
  rw [Complex.volume_ball,← mul_assoc,← mul_assoc]
  have e := ENNReal.ofReal_le_ofReal bound
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (pos j).le] at e
  conv_rhs at e =>
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  norm_num only [ENNReal.ofReal_ofNat] at e
  exact mul_le_mul_left e _

lemma finite_weight : (∑' k : ℕ, ENNReal.ofReal
    (Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2)) ≠ ⊤ := by
  have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).comp_injective
    Nat.succ_injective
  have ok : Summable (fun k : ℕ => Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2) := by
    apply h.congr
    intro k
    simp only [Function.comp_apply,Nat.cast_succ]
    rw [show (3:ℝ)/2 = (↑(2:ℕ):ℝ) - 1/2 by norm_num,
      Real.rpow_sub (by positivity),Real.rpow_natCast,← Real.sqrt_eq_rpow,one_div,inv_div]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ok]
  exact ENNReal.ofReal_ne_top

lemma double_cost (d : ℕ) :
    (∑' k : ℕ, ∑' j : ℕ, ENNReal.ofReal (288*((d:ℝ)+1)) * ENNReal.ofReal (Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2) *
      ENNReal.ofReal (Real.sqrt ((j:ℝ)+1) / ((j:ℝ)+1)^2) * (NNReal.pi:ℝ≥0∞)) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite_weight) finite_weight) ENNReal.coe_ne_top

/-- One derivative order, allowing a local multiplicity proportional to
the squared normalized derivative. -/
lemma jet_area {p : Polynomial ℂ} {P : ℕ → ℂ → ℂ} (jet : ∀ j : ℕ, P j = fun z => (Polynomial.derivative^[j] p).eval z)
    {d k j : ℕ} (deg : p.natDegree ≤ 2^(d*k)) {R : ℕ → ℝ}
    (pos : ∀ i, 0 < R i) (step : R (j+1)^2 = R j^2 * ((j:ℝ)+1)^2 * ((k:ℝ)+1)^4)
    {A B : Set ℂ} (mb : MeasurableSet B) (sub : A ⊆ B)
    (small : ∀ z ∈ A, ‖z‖ ≤ 2)
    (last : ∀ z ∈ A, ‖P j z‖ < R j) (exitJ : ∀ z ∈ A, R (j+1) ≤ ‖P (j+1) z‖)
    (light : ∀ z ∈ A, (({u ∈ B | dist u z < (1 / Real.sqrt ((k:ℝ)+1)) ∧ P j u = P j z ∧
      ‖P (j+1) z‖^2 < 2 * ‖P (j+1) u‖^2 ∧ ‖P (j+1) u‖^2 ≤ 2 * ‖P (j+1) z‖^2}).ncard : ℝ) ≤ (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) * (R (j+1)^2)⁻¹ * ‖P (j+1) z‖^2) :
    volume A ≤ ENNReal.ofReal (288*((d:ℝ)+1)) * ENNReal.ofReal (Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2) *
      ENNReal.ofReal (Real.sqrt ((j:ℝ)+1) / ((j:ℝ)+1)^2) * (NNReal.pi:ℝ≥0∞) := by
  rcases A.eq_empty_or_nonempty with e|⟨z,hz⟩
  · rw [e,measure_empty]
    exact bot_le
  let q := Polynomial.derivative^[j] p
  have eq : P (j+1) = fun u => q.derivative.eval u := by
    rw [jet,iterate_succ_apply' Polynomial.derivative]
  have der (u : ℂ) : HasStrictDerivAt (P j) (P (j+1) u) u := by
    rw [jet j,eq]
    exact q.hasStrictDerivAt u
  have cont : Continuous (P (j+1)) := by rw [eq]; exact q.derivative.continuous
  have qp : 0 < q.natDegree := by
    by_contra! h
    have e := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have lt := lt_of_lt_of_le (pos (j+1)) (exitJ z hz)
    rw [eq,e] at lt
    simp at lt
  have qd : q.natDegree ≤ 2^(d*k) :=
    (p.natDegree_iterate_derivative j).trans ((Nat.sub_le _ _).trans deg)
  have fib (w : ℂ) :
      {u : ℂ | P j u = w}.Finite ∧ {u : ℂ | P j u = w}.ncard ≤ 2^(d*k) := by
    obtain ⟨fin,b⟩ := finite_fibers qp w
    rw [jet j]
    exact ⟨fin,b.trans qd⟩
  have rp := pos (j+1)
  let r := (1 / Real.sqrt ((k:ℝ)+1))
  let W := ball (0:ℂ) (R j)
  let D := ((d*k+1:ℕ):ℝ≥0∞) * ((2*ENNReal.ofReal ((Real.sqrt ((k:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) * (R (j+1)^2)⁻¹):ℝ≥0∞) * volume W)
  have cell (y : ℂ) : volume (A ∩ ball y (r/2)) ≤ D := by
    let B' := B ∩ ball y (r/2)
    have mb' : MeasurableSet B' := mb.inter measurableSet_ball
    have sub' : A ∩ ball y (r/2) ⊆ B' := fun _ h => ⟨sub h.1,h.2⟩
    apply light_area der cont (by positivity) fib mb' measurableSet_ball sub'
    · intro u hu
      simpa only [mem_ball,dist_zero_right] using last u hu.1
    · intro u hu
      rw [mul_assoc]
      apply one_le_mul_of_one_le_of_one_le
      · exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by simp))
          (Real.one_le_sqrt.mpr (by simp))
      · rw [le_inv_mul_iff₀ (by positivity),mul_one]
        exact pow_le_pow_left₀ rp.le (exitJ u hu.1) _
    intro z hz
    apply le_trans _ (light z hz.1)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard
    · intro u hu
      refine ⟨hu.1.1,?_,hu.2⟩
      have h := mem_ball.mp hu.1.2
      have h' := mem_ball.mp hz.2
      change dist u z < r
      linarith [dist_triangle_right u z y]
    · exact (fib (P j z)).1.subset (fun u hu => hu.2.2.1)
  obtain ⟨T,tc,cov⟩ := disk_cells k (r := r) rfl
  have covers : A ⊆ ⋃ y ∈ T, A ∩ ball y (r/2) := by
    intro z hz
    obtain ⟨y,hy,h⟩ := cov z (small z hz)
    exact mem_iUnion₂.mpr ⟨y,hy,hz,h⟩
  apply le_trans (measure_mono covers)
  apply le_trans (measure_biUnion_finset_le _ _)
  apply le_trans (Finset.sum_le_sum (fun y _ => cell y))
  rw [Finset.sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_left (Nat.cast_le.mpr tc) D)
  unfold D W
  rw [← mul_assoc,← Nat.cast_mul]
  exact jet_cost d k j R pos step

/-- All the successive complex derivatives of an orbit polynomial
are represented by the corresponding formal derivatives. -/
lemma jet_poly {p : Polynomial ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, f z = p.eval z) (j : ℕ) :
    (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] f =
      fun z => (Polynomial.derivative^[j] p).eval z := by
  induction j with
  | zero => exact funext hf
  | succ j ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply' Polynomial.derivative]
    exact funext (fun _ => Polynomial.deriv _)

lemma scaled_coefficient (p : Polynomial ℂ) (c : ℂ) (j : ℕ) :
    (j.factorial : ℝ) * ‖(Polynomial.taylor c p).coeff j‖ =
      ‖(Polynomial.derivative^[j] p).eval c‖ := by
  rw [Polynomial.taylor_coeff,← Polynomial.factorial_smul_hasseDeriv]
  change _ = ‖Polynomial.eval c (j.factorial • Polynomial.hasseDeriv j p)‖
  rw [Polynomial.eval_smul,nsmul_eq_mul,norm_mul,Complex.norm_natCast]

lemma taylor_disk {p : Polynomial ℂ} {c z : ℂ} {S D : ℝ} (sp : 0 < S) (dp : 0 < D)
    (flat : ∀ j : ℕ, ‖(Polynomial.derivative^[j] p).eval c‖ <
      (j.factorial : ℝ)*S^j / D)
    (near : ‖z-c‖ ≤ 1 / (2*S)) :
    ‖p.eval z‖ ≤ 2 / D := by
  have coeff (j : ℕ) : ‖(Polynomial.taylor c p).coeff j‖ ≤ S^j / D := by
    have h := flat j
    rw [← scaled_coefficient,mul_div_assoc] at h
    exact (lt_of_mul_lt_mul_left h (by positivity : 0 ≤ (j.factorial:ℝ))).le
  rw [← Polynomial.taylor_eval_sub c p z,Polynomial.eval_eq_sum_range]
  let m := (Polynomial.taylor c p).natDegree + 1
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range m, (1/2:ℝ)^j / D := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow]
      apply le_trans (mul_le_mul (coeff j)
        (pow_le_pow_left₀ (norm_nonneg _) near j) (by positivity) (by positivity))
      rw [div_mul_eq_mul_div,← mul_pow,show S*(1/(2*S)) = 1/2 by field_simp]
    _ ≤ _ := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ dp.le
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      rw [← Finset.range_eq_Ico] at h
      norm_num at h
      exact h

/-- First threshold crossing after a return. -/
lemma first_exit {P : ℕ → ℂ → ℂ} {R : ℕ → ℝ} {z : ℂ} (h : ‖P 0 z‖ < R 0)
    (stop : ¬ ∀ i, ‖P i z‖ < R i) :
    ∃ j, (∀ i ≤ j, ‖P i z‖ < R i) ∧ R (j+1) ≤ ‖P (j+1) z‖ := by
  push Not at stop
  have hmin := Nat.find_spec stop
  have pos : Nat.find stop ≠ 0 := by
    intro e
    rw [e] at hmin
    exact h.not_ge hmin
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
  rw [eq] at hmin
  exact ⟨j,fun i hi => lt_of_not_ge (Nat.find_min stop (by omega : i < Nat.find stop)),hmin⟩

lemma meas_exits {P : ℕ → ℂ → ℂ} {R : ℕ → ℝ} {X : Set ℂ} {B : ℕ → Set ℂ}
    (cont : ∀ i, Continuous (P i)) (mx : MeasurableSet X)
    (hB : ∀ j, B j = {z ∈ X | (∀ i ≤ j, ‖P i z‖ < R i) ∧ R (j+1) ≤ ‖P (j+1) z‖}) (j : ℕ) :
    MeasurableSet (B j) := by
  have e : B j = X ∩ ((⋂ i ≤ j, {z | ‖P i z‖ < R i}) ∩
      {z | R (j+1) ≤ ‖P (j+1) z‖}) := by
    ext u
    simp only [hB,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [e]
  exact mx.inter ((MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    (isOpen_lt (cont i).norm continuous_const).measurableSet))).inter
    (isClosed_le continuous_const (cont _).norm).measurableSet)

/-- The contribution left after discarding parameters with a small
image disk or an excessive number of nearby sheets. -/
lemma remaining_area {p : Polynomial ℂ} {P : ℕ → ℂ → ℂ}
    (jet : ∀ j : ℕ, P j = fun z => (Polynomial.derivative^[j] p).eval z)
    {d k : ℕ} (deg : p.natDegree ≤ 2^(d*k)) {X A : Set ℂ}
    (mx : MeasurableSet X) (ax : A ⊆ X) (small : ∀ z ∈ A, ‖z‖ ≤ 2)
    (ret : ∀ z ∈ A, ‖P 0 z‖ < 1 / ((k:ℝ)+1)^2)
    {R : ℕ → ℝ} (hr : R = (fun j : ℕ => (j.factorial : ℝ) * (((k:ℝ)+1)^2)^j / ((k:ℝ)+1)^2))
    (notflat : ∀ z ∈ A, (∀ j, ‖P j z‖ < R j) →
      ¬ (∀ u : ℂ, ‖u-z‖ ≤ 1 / (2*((k:ℝ)+1)^2) → ‖P 0 u‖ ≤ 2 / ((k:ℝ)+1)^2))
    {B : ℕ → Set ℂ} (hB : ∀ j, B j = {z ∈ X | (∀ i ≤ j, ‖P i z‖ < R i) ∧ R (j+1) ≤ ‖P (j+1) z‖})
    (sparse : ∀ j z, z ∈ A → z ∈ B j →
      (({u ∈ B j | dist u z < (1 / Real.sqrt ((k:ℝ)+1)) ∧ P j u = P j z ∧
      ‖P (j+1) z‖^2 < 2 * ‖P (j+1) u‖^2 ∧ ‖P (j+1) u‖^2 ≤ 2 * ‖P (j+1) z‖^2}).ncard : ℝ) ≤ (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) * (R (j+1)^2)⁻¹ * ‖P (j+1) z‖^2) :
    volume A ≤ ∑' j : ℕ, ENNReal.ofReal (288*((d:ℝ)+1)) * ENNReal.ofReal (Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2) *
      ENNReal.ofReal (Real.sqrt ((j:ℝ)+1) / ((j:ℝ)+1)^2) * (NNReal.pi:ℝ≥0∞) := by
  obtain ⟨pos,zero,step⟩ := jet_scales k R hr
  have cont (i) : Continuous (P i) := by rw [jet]; exact Polynomial.continuous _
  have cov : A ⊆ ⋃ j, A ∩ B j := by
    intro z hz
    have must : ¬ ∀ i, ‖P i z‖ < R i := by
      intro flat
      apply notflat z hz flat
      intro u hu
      rw [jet 0,iterate_zero_apply]
      refine taylor_disk (p := p) (by positivity) (by positivity) ?_ hu
      intro i
      have this := flat i
      rw [jet i,hr] at this
      exact this
    have low : ‖P 0 z‖ < R 0 := by rw [zero]; exact ret z hz
    obtain ⟨j,lj,hj⟩ := first_exit low must
    refine mem_iUnion.mpr ⟨j,hz,?_⟩
    rw [hB]
    exact ⟨ax hz,lj,hj⟩
  apply le_trans ((measure_mono cov).trans (measure_iUnion_le _))
  refine ENNReal.tsum_le_tsum fun j => ?_
  refine jet_area jet deg pos (step j) (meas_exits cont mx hB j)
    inter_subset_right (fun z hz => small z hz.1) ?_ ?_ (fun z h => sparse j z h.1 h.2)
  · intro z hz
    rw [hB] at hz
    exact hz.2.2.1 j le_rfl
  · intro z hz
    rw [hB] at hz
    exact hz.2.2.2

variable {d k m n j : ℕ} {c : ℂ}

/-- Write the critical orbit as a recurrence of polynomials in c. -/
lemma polynomial_orbit (hd : 2 ≤ d) (k : ℕ) :
    ∃ p : Polynomial ℂ, p.natDegree = d^k ∧
      (∀ c : ℂ, (fun z : ℂ => z^d+c)^[k+1] 0 = p.eval c) := by
  induction k with
  | zero =>
    refine ⟨Polynomial.X,by simp,?_⟩
    intro c
    simp [zero_pow (by omega : d ≠ 0)]
  | succ k ih =>
    obtain ⟨p,deg,ev⟩ := ih
    refine ⟨p^d + Polynomial.X,?_,?_⟩
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,Polynomial.natDegree_pow,deg,
        pow_succ']
      rw [Polynomial.natDegree_X,Polynomial.natDegree_pow,deg]
      have h := one_le_pow₀ (n := k) (show 1 ≤ d by omega)
      exact lt_of_lt_of_le hd (Nat.le_mul_of_pos_right _ h)
    · intro c
      rw [Function.iterate_succ_apply',ev c,Polynomial.eval_add,Polynomial.eval_pow,
        Polynomial.eval_X]

lemma boundary_bound (hd : 2 ≤ d) (hc : c ∈ frontier (multibrotSet d)) (n : ℕ) :
    ‖(fun z : ℂ => z^d+c)^[n] 0‖ ≤ 2 := by
  have ev : Continuous (fun a : ℂ => (fun z : ℂ => z^d+a)^[n] 0) := by
    cases n with
    | zero => exact continuous_const
    | succ k =>
      obtain ⟨p,_,h⟩ := polynomial_orbit hd k
      simp_rw [h]
      exact p.continuous
  have stay : multibrotSet d ⊆ {a | ‖(fun z : ℂ => z^d+a)^[n] 0‖ ≤ 2} := by
    intro a ha
    rw [multibrotSet_eq hd] at ha
    have h : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    refine (ha n).trans ?_
    have le : ((d:ℝ)-1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le)
  exact closure_minimal stay (isClosed_le ev.norm continuous_const) hc.1

/-- Every centered closed disk has a point whose k-th iterate
has norm at least the radius, at any boundary parameter. -/
lemma dynamical_disk (hk : 0 < k) (hc : c ∈ frontier (multibrotSet d)) {r : ℝ} (hr : 0 < r) :
    ∃ x : ℂ, ‖x‖ ≤ r ∧ r ≤ ‖(fun z : ℂ => z^d+c)^[k] x‖ := by
  let D := closedBall (0:ℂ) r
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (n : ℕ) (y : ℂ × D) := (fun z : ℂ => z^d+y.1)^[n] y.2.val
  have cont (n) : Continuous (f n) := by
    induction n with
    | zero => exact continuous_subtype_val.comp continuous_snd
    | succ n ih =>
      have eq : f (n+1) = fun y => f n y ^ d + y.1 :=
        funext (fun _ => iterate_succ_apply' ..)
      rw [eq]
      exact (ih.pow d).add continuous_fst
  let U := {y : ℂ × D | r ≤ ‖f k y‖}
  have cp : IsClosed (Prod.fst '' U) :=
    isClosedMap_fst_of_compactSpace U (isClosed_le continuous_const (cont k).norm)
  have every : (multibrotSet d)ᶜ ⊆ Prod.fst '' U := by
    intro a ha
    by_contra none
    let g (z : ℂ) := z^d+a
    have trap (z : ℂ) (hz : ‖z‖ ≤ r) : ‖g^[k] z‖ ≤ r := by
      have h : z ∈ D := by simpa only [D,mem_closedBall,dist_zero_right] using hz
      exact le_of_not_ge (fun e => none ⟨(a,⟨z,h⟩),e,rfl⟩)
    have stay (m : ℕ) : ‖g^[m*k] 0‖ ≤ r := by
      induction m with
      | zero => simpa using hr.le
      | succ m ih =>
        rw [Nat.succ_mul,Nat.add_comm,iterate_add_apply]
        exact trap _ ih
    have esc : Tendsto (fun n : ℕ => g^[n] 0) atTop (cobounded ℂ) := by
      by_contra h
      exact ha h
    have e := tendsto_norm_atTop_iff_cobounded.mpr esc
    obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_atTop.mp e (r+1))
    have v : r+1 ≤ ‖g^[n*k] 0‖ := hn (n*k) (Nat.le_mul_of_pos_right _ hk)
    linarith [stay n]
  have hcl : c ∈ closure (multibrotSet d)ᶜ := by rw [closure_compl]; exact hc.2
  obtain ⟨⟨a,x⟩,hx,eq⟩ := closure_minimal every cp hcl
  change a = c at eq
  subst a
  exact ⟨x.val,by simpa only [D,mem_closedBall,dist_zero_right] using x.property,hx⟩

/-- As in the power estimate of the parent reduction by @Topgrace,
here applied to one actual orbit and one perturbed orbit. -/
lemma power_dist {a b : ℂ} (ha : ‖a‖ ≤ 3) (hb : ‖b‖ ≤ 3) (d : ℕ) :
    ‖a^d-b^d‖ ≤ (4:ℝ)^d * ‖a-b‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have est : ‖b^d‖ ≤ (4:ℝ)^d := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    rw [show a^(d+1) - b^(d+1) = a * (a^d-b^d) + b^d * (a-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,pow_succ]
    apply le_trans (add_le_add (mul_le_mul ha ih (norm_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right est (norm_nonneg _)))
    linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 4^d) (norm_nonneg (a-b))]

lemma shadow_disk (hd : 2 ≤ d) (hc : c ∈ frontier (multibrotSet d))
    {t : ℝ} (ht : 0 < t) (small : t ≤ 1) (m : ℕ)
    (ret : ‖(fun z : ℂ => z^d+c)^[m] 0‖ ≤ t) {x : ℂ} (hx : ‖x‖ ≤ 2*t)
    (j : ℕ) (room : ((4:ℝ)^d+1)^(j+1)*t^d ≤ t) :
    ‖(fun z : ℂ => z^d+c)^[j+1] x - (fun z : ℂ => z^d+c)^[m+(j+1)] 0‖ ≤
      ((4:ℝ)^d+1)^(j+1)*t^d := by
  let L := (4:ℝ)^d+1
  let f := fun z : ℂ => z^d+c
  induction j with
  | zero =>
    rw [show m+(0+1) = m+1 by omega,iterate_succ_apply',iterate_succ_apply',
      iterate_zero_apply,add_sub_add_right_eq_sub,pow_one]
    apply le_trans (norm_sub_le _ _)
    rw [norm_pow,norm_pow,add_mul,one_mul]
    apply add_le_add _ (pow_le_pow_left₀ (norm_nonneg _) ret d)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  | succ j ih =>
    have h : L^(j+1)*t^d ≤ t :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by unfold L; simp : 1 ≤ L) (Nat.le_succ (j+1)))
        (by positivity : 0 ≤ t^d)) room
    have prev := ih h
    have bound : ‖f^[m+(j+1)] 0‖ ≤ 2 := boundary_bound hd hc _
    have err : ‖f^[j+1] x - f^[m+(j+1)] 0‖ ≤ t := prev.trans h
    have a : ‖f^[j+1] x‖ ≤ 3 := by
      linarith [norm_le_norm_sub_add (f^[j+1] x) (f^[m+(j+1)] 0)]
    rw [show m+(j+1+1) = m+(j+1)+1 by omega,
      iterate_succ_apply' _ (m+(j+1)),iterate_succ_apply' _ (j+1),
      add_sub_add_right_eq_sub,pow_succ' ((4:ℝ)^d+1) (j+1),mul_assoc]
    exact (power_dist a (show ‖f^[m+(j+1)] 0‖ ≤ 3 by linarith) d).trans
      (mul_le_mul (by linarith) prev (norm_nonneg _) (by positivity))

lemma event_zero (d : ℕ) :
    {c : ℂ | c ∈ frontier (multibrotSet d) ∧
      (8 * ((4:ℝ)^d + 1)^0)⁻¹ < ‖(fun z : ℂ => z^d+c)^[0] 0‖ ∧
      ‖(fun z : ℂ => z^d+c)^[0] 0‖ < 1 / ((0:ℝ)+1)^2} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro c h
  have lb := h.2.1
  simp at lb
  norm_num at lb

lemma radius_mono (h : m ≤ n) : 1 / ((n:ℝ)+1)^2 ≤ 1 / ((m:ℝ)+1)^2 := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1) _

lemma spaced (hd : 2 ≤ d) (hc : c ∈ frontier (multibrotSet d))
    (first : ‖(fun z : ℂ => z^d+c)^[m] 0‖ < 1 / ((m:ℝ)+1)^2)
    (later : ‖(fun z : ℂ => z^d+c)^[m+(j+1)] 0‖ < 1 / ((m:ℝ)+1)^2) :
    (((m:ℝ)+1)^2)^(d-1) < ((4:ℝ)^d+1)^(j+1) := by
  let t := 1 / ((m:ℝ)+1)^2
  have pos : 0 < t := by unfold t; positivity
  have small : t ≤ 1 := by
    unfold t
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by simp)
  by_contra! low
  have room : ((4:ℝ)^d+1)^(j+1)*t^d ≤ t := by
    apply le_trans (mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ t^d))
    have eq : t^d = t^(d-1) * t := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [eq,← mul_assoc,← mul_pow,show ((m:ℝ)+1)^2*t = 1 by unfold t; field_simp,
      one_pow,one_mul]
  obtain ⟨x,hx,ex⟩ := dynamical_disk (Nat.succ_pos j) hc (show 0 < 2*t by positivity)
  have err := (shadow_disk hd hc pos small m first.le hx j room).trans room
  change ‖(fun z : ℂ => z^d+c)^[m+(j+1)] 0‖ < t at later
  have tri := norm_le_norm_sub_add ((fun z : ℂ => z^d+c)^[j+1] x)
    ((fun z : ℂ => z^d+c)^[m+(j+1)] 0)
  linarith

lemma window_bound {b : ℕ → ℕ} (hb : ∀ i, b (i+1) = b i + 1 + Nat.log (4^d+1) (((b i+1)^2)^(d-1)))
    {i : ℕ} (hm : b i ≤ m) (hn : n < b (i+1)) (mn : m < n) :
    ((4 : ℝ)^d+1)^(n-m) ≤ (((m:ℝ)+1)^2)^(d-1) := by
  rw [hb] at hn
  have len : n-m ≤ Nat.log (4^d+1) (((b i+1)^2)^(d-1)) := by omega
  have pos : ((b i+1)^2)^(d-1) ≠ 0 := by positivity
  have u := (Nat.pow_le_pow_right (by positivity : 4^d+1 > 0) len).trans
    (Nat.pow_log_le_self _ pos)
  exact_mod_cast u.trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2) (d-1))

lemma disjoint_times (hd : 2 ≤ d) {b : ℕ → ℕ} (hb : ∀ i, b (i+1) = b i + 1 + Nat.log (4^d+1) (((b i+1)^2)^(d-1)))
    (i : ℕ) (E : ℕ → Set ℂ) (eq : E = fun k : ℕ => {c : ℂ | c ∈ frontier (multibrotSet d) ∧
      (8 * ((4:ℝ)^d + 1)^k)⁻¹ < ‖(fun z : ℂ => z^d+c)^[k] 0‖ ∧
      ‖(fun z : ℂ => z^d+c)^[k] 0‖ < 1 / ((k:ℝ)+1)^2}) :
    (↑(Finset.Ico (b i) (b (i+1))) : Set ℕ).PairwiseDisjoint E := by
  have no_pair {m n : ℕ} (hm : m ∈ Finset.Ico (b i) (b (i+1)))
      (hn : n ∈ Finset.Ico (b i) (b (i+1))) (mn : m < n) : Disjoint (E m) (E n) := by
    have upper := window_bound hb (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hn).2 mn
    rw [eq]
    refine disjoint_left.mpr ?_
    intro c hc hc'
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n-m ≠ 0 by omega)
    have later := lt_of_lt_of_le hc'.2.2 (radius_mono mn.le)
    rw [show n = m+(j+1) by omega] at later
    rw [hj] at upper
    exact (spaced hd hc.1 hc.2.2 later).not_ge upper
  intro m hm n hn ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact no_pair hm hn h
  · exact (no_pair hn hm h).symm

lemma orbit_as_polynomial (hd : 2 ≤ d) (k : ℕ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2^(d*k) ∧
      ∀ c : ℂ, (fun z : ℂ => z^d+c)^[k] 0 = p.eval c := by
  cases k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n =>
    obtain ⟨p,deg,ev⟩ := polynomial_orbit hd n
    refine ⟨p,?_,ev⟩
    rw [deg,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le n).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))

lemma event_measurable (hd : 2 ≤ d) (k : ℕ) :
    MeasurableSet {c : ℂ | c ∈ frontier (multibrotSet d) ∧
      (8 * ((4:ℝ)^d + 1)^k)⁻¹ < ‖(fun z : ℂ => z^d+c)^[k] 0‖ ∧
      ‖(fun z : ℂ => z^d+c)^[k] 0‖ < 1 / ((k:ℝ)+1)^2} := by
  obtain ⟨p,_,ev⟩ := orbit_as_polynomial hd k
  simp_rw [ev]
  exact isClosed_frontier.measurableSet.inter
    ((isOpen_lt continuous_const p.continuous.norm).measurableSet.inter
      (isOpen_lt p.continuous.norm continuous_const).measurableSet)

lemma parameter_bound (hd : 2 ≤ d) (hc : c ∈ frontier (multibrotSet d)) :
    ‖c‖ ≤ 2 := by
  simpa [zero_pow (by omega : d ≠ 0)] using
    boundary_bound hd hc 1

lemma window_sequence (d : ℕ) :
    ∃ b : ℕ → ℕ, b 0 = 0 ∧ StrictMono b ∧
      (∀ i, b (i+1) = b i + 1 + Nat.log (4^d+1) (((b i+1)^2)^(d-1))) := by
  let b : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
      (fun _ n => n + 1 + Nat.log (4^d+1) (((n+1)^2)^(d-1)))
  have h : ∀ i, b (i+1) = b i + 1 + Nat.log (4^d+1) (((b i+1)^2)^(d-1)) := fun _ => rfl
  refine ⟨b,rfl,strictMono_nat_of_lt_succ ?_,h⟩
  intro i
  rw [h]
  omega

/-- Regroup a nonnegative series along any increasing sequence of cuts. -/
lemma window_sum {b : ℕ → ℕ} (init : b 0 = 0) (grows : StrictMono b)
    (f : ℕ → ℝ≥0∞) :
    (∑' i : ℕ, ∑ k ∈ Finset.Ico (b i) (b (i+1)), f k) = ∑' k : ℕ, f k := by
  have telescopes (n : ℕ) :
      (∑ i ∈ Finset.range n, ∑ k ∈ Finset.Ico (b i) (b (i+1)), f k) =
        ∑ k ∈ Finset.range (b n), f k := by
    induction n with
    | zero => simp [init]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Finset.sum_range_add_sum_Ico f
        (grows (Nat.lt_succ_self n)).le]
  rw [ENNReal.tsum_eq_iSup_nat,ENNReal.tsum_eq_iSup_nat]
  simp_rw [telescopes]
  apply le_antisymm
  · exact iSup_le (fun n => le_iSup_of_le (b n) le_rfl)
  · refine iSup_le fun n => le_iSup_of_le n ?_
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (grows.id_le n))

/-- Only the original events need to be measurable. The two exceptional
sets can be estimated using outer measure. -/
lemma sum_by_windows {b : ℕ → ℕ} (init : b 0 = 0) (grows : StrictMono b)
    {E F C : ℕ → Set ℂ} {cost : ℕ → ℝ≥0∞}
    (meas : ∀ k, MeasurableSet (E k))
    (dis : ∀ i, (↑(Finset.Ico (b i) (b (i+1))) : Set ℕ).PairwiseDisjoint E)
    (paid : ∀ k, volume (E k \ (F k ∪ C k)) ≤ cost k)
    (cfin : (∑' k, cost k) ≠ ⊤)
    (f : (∑' i, volume (⋃ k ∈ Finset.Ico (b i) (b (i+1)), F k)) ≠ ⊤)
    (g : (∑' i, volume (⋃ k ∈ Finset.Ico (b i) (b (i+1)), C k)) ≠ ⊤) :
    (∑' k, volume (E k)) ≠ ⊤ := by
  have block (i : ℕ) :
      (∑ k ∈ Finset.Ico (b i) (b (i+1)), volume (E k)) ≤
        (∑ k ∈ Finset.Ico (b i) (b (i+1)), cost k) +
          (volume (⋃ k ∈ Finset.Ico (b i) (b (i+1)), F k) +
            volume (⋃ k ∈ Finset.Ico (b i) (b (i+1)), C k)) := by
    let W := Finset.Ico (b i) (b (i+1))
    let A := fun k => E k \ (F k ∪ C k)
    have cover : (⋃ k ∈ W, E k) ⊆
        (⋃ k ∈ W, A k) ∪ ((⋃ k ∈ W, F k) ∪ (⋃ k ∈ W, C k)) := by
      intro z hz
      obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
      by_cases h : z ∈ F k ∪ C k
      · rcases h with h|h
        · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨k,hk,h⟩))
        · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨k,hk,h⟩))
      · exact Or.inl (mem_iUnion₂.mpr ⟨k,hk,hz,h⟩)
    rw [← measure_biUnion_finset (dis i) (fun k _ => meas k)]
    apply le_trans (measure_mono cover)
    apply le_trans (measure_union_le _ _)
    exact add_le_add ((measure_biUnion_finset_le W A).trans
      (Finset.sum_le_sum (fun k _ => paid k))) (measure_union_le _ _)
  rw [← window_sum init grows (fun k => volume (E k))]
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum block)
  rw [ENNReal.tsum_add,ENNReal.tsum_add,window_sum init grows cost]
  exact ENNReal.add_ne_top.mpr ⟨cfin,ENNReal.add_ne_top.mpr ⟨f,g⟩⟩

lemma dynamical_speed (hd : 2 ≤ d) (hk : 0 < k) (hc : c ∈ frontier (multibrotSet d))
    {t : ℝ} (ht : 0 < t) (ret : ‖(fun w : ℂ => w^d+c)^[k] 0‖ < t) :
    ∃ y : ℂ, ‖y-c‖ ≤ (2*t)^d ∧
      t / (2*t)^d < ‖deriv ((fun w : ℂ => w^d+c)^[k-1]) y‖ := by
  let f : ℂ → ℂ := fun w => w^d+c
  have diff : Differentiable ℂ f := (differentiable_id.pow _).add_const _
  obtain ⟨x,hx,hh⟩ := dynamical_disk hk hc
    (show 0 < 2*t by positivity)
  have a : ‖f x-c‖ ≤ (2*t)^d := by
    simp only [f,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  by_contra! low
  have ub : ‖f^[k-1] (f x) - f^[k-1] c‖ ≤ t := by
    have B (y : ℂ) (hy : y ∈ closedBall c ((2*t)^d)) :
        ‖deriv (f^[k-1]) y‖ ≤ t/(2*t)^d :=
      low y (by rwa [mem_closedBall,dist_eq_norm] at hy)
    have v := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (diff.iterate (k-1)) y) B (convex_closedBall c _)
      (mem_closedBall_self (by positivity))
      (show f x ∈ closedBall c ((2*t)^d) by rwa [mem_closedBall,dist_eq_norm])
    exact v.trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity)))
  have it (u : ℂ) : f^[k-1] (f u) = f^[k] u := by
    rw [← iterate_succ_apply,show (k-1).succ = k by omega]
  have zero : f^[k-1] c = f^[k] 0 := by
    simpa only [show f 0 = c by simp [f,zero_pow (by omega : d ≠ 0)]] using it 0
  rw [it x,zero] at ub
  have h := norm_le_norm_sub_add (f^[k] x) (f^[k] 0)
  change 2*t ≤ ‖f^[k] x‖ at hh
  change ‖f^[k] 0‖ < t at ret
  linarith

lemma earlier_small {a : ℂ} (hd : 2 ≤ d) (ha : ‖a‖ ≤ 3)
    (hs : ‖(fun w : ℂ => w^d+a)^[k] 0‖ ≤ 3) (hm : m ≤ k) :
    ‖(fun w : ℂ => w^d+a)^[m] 0‖ ≤ 3 := by
  induction k with
  | zero => simp [show m = 0 by omega]
  | succ k ih =>
    rcases hm.eq_or_lt with rfl|h
    · exact hs
    apply ih _ (by omega)
    let u := (fun w : ℂ => w^d+a)^[k] 0
    rw [iterate_succ_apply'] at hs
    change ‖u^d + a‖ ≤ 3 at hs
    change ‖u‖ ≤ 3
    by_contra! hi
    have b := norm_sub_le (u^d+a) a
    rw [add_sub_cancel_right,norm_pow] at b
    have p := pow_le_pow_right₀ (by linarith : 1 ≤ ‖u‖) hd
    nlinarith

/-- A disk of small returns bounds every earlier parameter derivative. -/
lemma prefix_speeds (hd : 2 ≤ d) (hc : ‖c‖ ≤ 2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (disk : ∀ u : ℂ, ‖u-c‖ ≤ t/2 → ‖(fun w : ℂ => w^d+u)^[k] 0‖ ≤ 2*t)
    (m : ℕ) (hm : m ≤ k) :
    ‖deriv (fun u : ℂ => (fun w : ℂ => w^d+u)^[m] 0) c‖ ≤ 6/t := by
  let p (i : ℕ) (u : ℂ) := (fun w : ℂ => w^d+u)^[i] 0
  have diff (i : ℕ) : Differentiable ℂ (p i) := by
    induction i with
    | zero => exact differentiable_const _
    | succ i ih =>
      have h : p (i+1) = fun a => (p i a)^d + a :=
        funext (fun _ => iterate_succ_apply' ..)
      rw [h]
      exact (ih.pow d).add differentiable_id
  have b (u : ℂ) (hu : u ∈ sphere c (t/2)) : ‖p m u‖ ≤ 3 := by
    rw [mem_sphere,dist_eq_norm] at hu
    have hl : ‖u‖ ≤ 3 := by linarith [norm_le_norm_sub_add u c]
    exact earlier_small hd hl ((disk _ hu.le).trans (by linarith)) hm
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (diff m).diffContOnCl b).trans_eq (by field_simp; ring)

/-- No threshold crossing. The parameter polynomial is small on a disk,
with controlled parameter speeds, despite a large dynamical derivative
near the critical value. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ b : ℕ → ℕ, b 0 = 0 →
    (∀ i, b (i+1) = b i + 1 + Nat.log (4^d+1) (((b i+1)^2)^(d-1))) →
    let Q (m : ℕ) := (fun c : ℂ => (fun z : ℂ => z^d+c)^[m] 0)
    let t (k : ℕ) := 1 / ((k:ℝ)+1)^2
    (∑' i, volume (⋃ k ∈ Finset.Ico (b i) (b (i+1)),
      {z ∈ frontier (multibrotSet d) | 0 < k ∧
        (∀ j : ℕ, ‖(deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] (Q k) z‖ <
          (j.factorial : ℝ) * (((k:ℝ)+1)^2)^j / ((k:ℝ)+1)^2) ∧
        (∀ u : ℂ, ‖u-z‖ ≤ t k / 2 → ‖Q k u‖ ≤ 2 * t k) ∧
        (∀ m ≤ k, ‖deriv (Q m) z‖ ≤ 6 / t k) ∧
        ∃ y : ℂ, ‖y-z‖ ≤ (2 * t k)^d ∧
          t k / (2 * t k)^d < ‖deriv ((fun w : ℂ => w^d+z)^[k-1]) y‖})) ≠ ⊤

/-- A first crossing with high local multiplicity. Only sheets at the
same order and value and with comparable Jacobian are counted. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ b : ℕ → ℕ, b 0 = 0 →
    (∀ i, b (i+1) = b i + 1 + Nat.log (4^d+1) (((b i+1)^2)^(d-1))) →
    let P (k j : ℕ) := (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j]
        (fun c : ℂ => (fun z : ℂ => z^d+c)^[k] 0)
    let R (k j : ℕ) := (j.factorial : ℝ) * (((k:ℝ)+1)^2)^j / ((k:ℝ)+1)^2
    let B (k j : ℕ) := {z ∈ frontier (multibrotSet d) |
        (∀ i ≤ j, ‖P k i z‖ < R k i) ∧ R k (j+1) ≤ ‖P k (j+1) z‖}
    (∑' i, volume (⋃ k ∈ Finset.Ico (b i) (b (i+1)),
      {z : ℂ | 0 < k ∧ ∃ j : ℕ, z ∈ B k j ∧
        (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) * (R k (j+1)^2)⁻¹ * ‖P k (j+1) z‖^2 <
          (({u ∈ B k j | dist u z < (1 / Real.sqrt ((k:ℝ)+1)) ∧ P k j u = P k j z ∧
            ‖P k (j+1) z‖^2 < 2 * ‖P k (j+1) u‖^2 ∧ ‖P k (j+1) u‖^2 ≤ 2 * ‖P k (j+1) z‖^2}).ncard : ℝ)})) ≠ ⊤

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H1_R1.H1 := by
  intro h₁ h₂ d hd
  obtain ⟨b,init,up,hb⟩ := window_sequence d
  have f := h₁ d hd b init hb
  have g := h₂ d hd b init hb
  let E := fun k : ℕ => {c : ℂ | c ∈ frontier (multibrotSet d) ∧
      (8 * ((4:ℝ)^d + 1)^k)⁻¹ < ‖(fun z : ℂ => z^d+c)^[k] 0‖ ∧
      ‖(fun z : ℂ => z^d+c)^[k] 0‖ < 1 / ((k:ℝ)+1)^2}
  let Q (m : ℕ) := (fun c : ℂ => (fun z : ℂ => z^d+c)^[m] 0)
  let t (k : ℕ) := 1 / ((k:ℝ)+1)^2
  let F (k : ℕ) := {z ∈ frontier (multibrotSet d) | 0 < k ∧
        (∀ j : ℕ, ‖(deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] (Q k) z‖ <
          (j.factorial : ℝ) * (((k:ℝ)+1)^2)^j / ((k:ℝ)+1)^2) ∧
        (∀ u : ℂ, ‖u-z‖ ≤ t k / 2 → ‖Q k u‖ ≤ 2 * t k) ∧
        (∀ m ≤ k, ‖deriv (Q m) z‖ ≤ 6 / t k) ∧
        ∃ y : ℂ, ‖y-z‖ ≤ (2 * t k)^d ∧
          t k / (2 * t k)^d < ‖deriv ((fun w : ℂ => w^d+z)^[k-1]) y‖}
  let P (k j : ℕ) := (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j]
        (fun c : ℂ => (fun z : ℂ => z^d+c)^[k] 0)
  let R (k j : ℕ) := (j.factorial : ℝ) * (((k:ℝ)+1)^2)^j / ((k:ℝ)+1)^2
  let B (k j : ℕ) := {z ∈ frontier (multibrotSet d) |
        (∀ i ≤ j, ‖P k i z‖ < R k i) ∧ R k (j+1) ≤ ‖P k (j+1) z‖}
  let C (k : ℕ) := {z : ℂ | 0 < k ∧ ∃ j : ℕ, z ∈ B k j ∧
        (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) * (R k (j+1)^2)⁻¹ * ‖P k (j+1) z‖^2 <
          (({u ∈ B k j | dist u z < (1 / Real.sqrt ((k:ℝ)+1)) ∧ P k j u = P k j z ∧
            ‖P k (j+1) z‖^2 < 2 * ‖P k (j+1) u‖^2 ∧ ‖P k (j+1) u‖^2 ≤ 2 * ‖P k (j+1) z‖^2}).ncard : ℝ)}
  let cost (k : ℕ) := ∑' j : ℕ, ENNReal.ofReal (288*((d:ℝ)+1)) * ENNReal.ofReal (Real.sqrt ((k:ℝ)+1) / ((k:ℝ)+1)^2) *
      ENNReal.ofReal (Real.sqrt ((j:ℝ)+1) / ((j:ℝ)+1)^2) * (NNReal.pi:ℝ≥0∞)
  refine sum_by_windows (E := E) (F := F) (C := C) (cost := cost)
    init up (event_measurable hd)
    (fun i => disjoint_times hd hb i E rfl)
    ?_ (double_cost d) f g
  intro k
  by_cases h : k = 0
  · subst k
    unfold E
    rw [Nat.cast_zero,event_zero]
    simp
  obtain ⟨p,pd,ev⟩ := orbit_as_polynomial hd k
  have hp : ∀ j : ℕ, P k j = fun z => (Polynomial.derivative^[j] p).eval z := jet_poly ev
  refine remaining_area (X := frontier (multibrotSet d)) hp pd
    isClosed_frontier.measurableSet (fun z h => h.1.1)
    (fun z h => parameter_bound hd h.1.1)
    (fun z h => h.1.2.2) (R := R k) rfl ?_ (B := B k) (fun _ => rfl) ?_
  · intro z hz slow flat
    have tp : 0 < t k := by unfold t; positivity
    have tl : t k ≤ 1 := by
      unfold t
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by simp)
    have disk (u : ℂ) (hu : ‖u-z‖ ≤ t k / 2) : ‖Q k u‖ ≤ 2 * t k := by
      have h' : t k / 2 = 1 / (2*((k:ℝ)+1)^2) := by
        unfold t
        field_simp
      rw [h'] at hu
      unfold t
      rw [← mul_div_assoc,mul_one]
      exact flat u hu
    have sm := parameter_bound hd hz.1.1
    refine hz.2 (Or.inl ⟨hz.1.1,Nat.pos_of_ne_zero h,slow,disk,?_,?_⟩)
    · exact prefix_speeds hd sm tp tl disk
    · exact dynamical_speed hd (Nat.pos_of_ne_zero h) hz.1.1 tp hz.1.2.2
  · intro j z hz exitJ
    exact le_of_not_gt (fun v => hz.2 (Or.inr ⟨Nat.pos_of_ne_zero h,j,exitJ,v⟩))

end

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H1_R1_H1_R1
