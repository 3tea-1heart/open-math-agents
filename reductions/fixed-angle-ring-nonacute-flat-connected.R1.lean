import OMAStatements.S_fixed_angle_ring_nonacute_flat_connected

-- Reduction fixed-angle-ring-nonacute-flat-connected.R1 of Can every ring with non-acute bond angles move between its flat shapes?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_fixed_angle_ring_nonacute_flat_connected_R1

open OMA.S_fixed_angle_ring_nonacute_flat_connected Filter Topology Metric

/- A local question about polynomial equalities. Keep only the edge
   lengths and the short diagonals of a cyclic framework, with crossings
   allowed. Local path connectivity is expected from semialgebraic
   triangulation, including at singular realizations. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ x : Fin m → E3, (∀ i, 0 < dist (x i) (x (finRotate m i))) →
    let r := finRotate m
    let F := {y : Fin m → E3 | ∀ i,
      dist (y i) (y (r i)) = dist (x i) (x (r i)) ∧
      dist (y (r.symm i)) (y (r i)) = dist (x (r.symm i)) (x (r i))}
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ F, dist y x < δ → JoinedIn (F ∩ ball x ε) x y


/- For each precision a *finite graph* problem. Interior states are on
   the integer lattice divided by n+k+1 inside a fixed ball. The offset k
   permits an arbitrarily fine starting grid. Transitions, distance errors
   and the segment tests below use only finitely many comparisons per
   walk. The endpoints themselves need not have rational coordinates.
   The positive clearance c must work at every precision, whereas neither
   the number of transitions nor their parametrization has to stabilize. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ l a : Fin m → ℝ, (∀ i, 0 < l i) →
    (∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
    ∃ R c : ℝ, 0 < c ∧ ∃ k : ℕ,
    let r := finRotate m
    let T := fun (n : ℕ) (y : Fin m → E3) =>
      (∀ i, |dist (y i) (y (r i)) - dist (v i) (v (r i))| ≤ 6 * (1 / ((n : ℝ) + 1)) ∧
        |dist (y (r.symm i)) (y (r i)) - dist (v (r.symm i)) (v (r i))| ≤ 6 * (1 / ((n : ℝ) + 1))) ∧
      ∀ i j, i ≠ j → r i ≠ j → r j ≠ i → ∀ p q : ℕ, p ≤ n+k+1 → q ≤ n+k+1 →
        let point := fun (a : Fin m) (s : ℕ) =>
          let t := (s : ℝ) / (((n+k : ℕ) : ℝ) + 1)
          (1-t) • y a + t • y (r a)
        c ≤ dist (point i p) (point j q)
    ∀ n : ℕ, ∃ (N : ℕ) (z : Fin (N+1) → Fin m → Fin 3 → ℤ),
      let x : ℕ → Fin m → E3 := fun j =>
        if j = 0 then v else if h : j ≤ N then
          fun i => WithLp.toLp 2 (fun b => (z ⟨j, Nat.lt_succ_of_le h⟩ i b : ℝ) / (((n+k : ℕ) : ℝ) + 1))
        else w
      (∀ j < N+1, dist (x j) (x (j+1)) ≤ 6 * (1 / ((n : ℝ) + 1))) ∧
      ∀ j ≤ N+1, dist (x j) 0 ≤ R ∧ T n (x j)


/- The collision-free realization space need not be open in the ambient
   space of all vertex tuples. Use distances to its two relative pieces. -/
lemma separate_components {X : Type} [MetricSpace X] (F : Set X) {v w : X}
    (hv : v ∈ F) (hw : w ∈ F)
    (hloc : ∀ x ∈ F, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ F, dist y x < r → JoinedIn F x y)
    (hne : ¬ JoinedIn F v w) :
    ∃ f : X → ℝ, Continuous f ∧ f v < 0 ∧ 0 < f w ∧ ∀ x ∈ F, f x ≠ 0 := by
  let A := {x : X | x ∈ F ∧ JoinedIn F v x}
  let B := {x : X | x ∈ F ∧ ¬ JoinedIn F v x}
  have ha : A.Nonempty := ⟨v, hv, JoinedIn.refl hv⟩
  have hb : B.Nonempty := ⟨w, hw, hne⟩
  let f (x : X) := infDist x A - infDist x B
  have neg : ∀ x ∈ A, f x < 0 := by
    intro x hx
    obtain ⟨r, hr, h⟩ := hloc x hx.1
    have hd : r ≤ infDist x B := by
      apply (le_infDist hb).mpr
      intro y hy
      rw [dist_comm]
      exact le_of_not_gt fun he => hy.2 (hx.2.trans (h y hy.1 he))
    dsimp only [f]
    rw [infDist_zero_of_mem hx]
    exact sub_neg.mpr (hr.trans_le hd)
  have pos : ∀ x ∈ B, 0 < f x := by
    intro x hx
    obtain ⟨r, hr, h⟩ := hloc x hx.1
    have hd : r ≤ infDist x A := by
      apply (le_infDist ha).mpr
      intro y hy
      rw [dist_comm]
      exact le_of_not_gt fun he => hx.2 (hy.2.trans (h y hy.1 he).symm)
    dsimp only [f]
    rw [infDist_zero_of_mem hx]
    exact sub_pos.mpr (hr.trans_le hd)
  refine ⟨f, (continuous_infDist_pt A).sub (continuous_infDist_pt B),
    neg v ⟨hv, JoinedIn.refl hv⟩, pos w ⟨hw, hne⟩, ?_⟩
  intro x hx
  by_cases h : JoinedIn F v x
  · exact (neg x ⟨hx, h⟩).ne
  · exact (pos x ⟨hx, h⟩).ne'

lemma discrete_crossing (g : ℕ → ℝ) (N : ℕ) (h0 : g 0 < 0) (hN : 0 ≤ g N) :
    ∃ j < N, g j < 0 ∧ 0 ≤ g (j+1) := by
  induction N with
  | zero => exact (h0.not_ge hN).elim
  | succ n ih =>
    rcases lt_or_ge (g n) 0 with hn | hn
    · exact ⟨n, Nat.lt_succ_self n, hn, hN⟩
    · obtain ⟨j, hj, hg⟩ := ih hn
      exact ⟨j, Nat.lt_succ_of_lt hj, hg⟩


/- Extract a true zero of f from pairs that straddle zero. Only a single
   vertex from each discrete walk is tested by the limiting predicate.
   In particular no bound on the number of steps is needed. -/
lemma compact_crossing {X : Type} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (T : ℕ → X → Prop)
    (h : ∀ n : ℕ, ∃ p : X × X, p ∈ K ×ˢ K ∧ T n p.1 ∧ f p.1 < 0 ∧ 0 ≤ f p.2 ∧
      dist p.1 p.2 ≤ 6 * (1 / ((n : ℝ) + 1))) :
    ∃ (x : X) (φ : ℕ → ℕ) (u : ℕ → X), StrictMono φ ∧ Tendsto u atTop (𝓝 x) ∧
      (∀ n, T (φ n) (u n)) ∧ f x = 0 := by
  choose p hp using h
  obtain ⟨q, _, φ, hφ, hq⟩ := (hK.prod hK).tendsto_subseq (fun n => (hp n).1)
  have h1 : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
  have h2 : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
  have hsmall : Tendsto (fun n => 6 * (1 / ((φ n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (6 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have he : dist q.1 q.2 ≤ 0 :=
    le_of_tendsto_of_tendsto' (h1.dist h2) hsmall (fun n => (hp (φ n)).2.2.2.2)
  have heq : q.1 = q.2 := dist_eq_zero.mp (le_antisymm he dist_nonneg)
  have hn : f q.1 ≤ 0 :=
    le_of_tendsto' (hf.continuousAt.tendsto.comp h1) fun n => (hp (φ n)).2.2.1.le
  have hpos : 0 ≤ f q.2 :=
    ge_of_tendsto' (hf.continuousAt.tendsto.comp h2) fun n => (hp (φ n)).2.2.2.1
  rw [← heq] at hpos
  exact ⟨q.1, φ, _, hφ, h1, fun n => (hp (φ n)).2.1, le_antisymm hn hpos⟩

lemma mesh_point (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ → ℕ, (∀ n, k n ≤ n+1) ∧
      Tendsto (fun n => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 u) := by
  let k (n : ℕ) := ⌊u * ((n : ℝ)+1)⌋₊
  refine ⟨k, ?_, ?_⟩
  · intro n
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (by positivity) hu.2
  · have hl : Tendsto (fun n : ℕ => u - 1 / ((n : ℝ) + 1)) atTop (𝓝 u) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
    · intro n
      have hp : 0 < (n : ℝ) + 1 := by positivity
      apply (le_div_iff₀ hp).mpr
      rw [sub_mul, div_mul_cancel₀ _ hp.ne']
      exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one (u*((n : ℝ)+1))).le)
    · intro n
      have hp : 0 < (n : ℝ) + 1 := by positivity
      exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hu.1 hp.le))


/- The angle constraint is exactly a diagonal-length constraint once
   both incident edges have the required positive lengths. -/
lemma angle_of_chord {p q r u v w : E3}
    (ha : dist p q = dist u v) (hb : dist r q = dist w v)
    (hc : dist p r = dist u w) (hl : 0 < dist u v) (hr : 0 < dist w v) :
    EuclideanGeometry.angle p q r = EuclideanGeometry.angle u v w := by
  have left := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p q r
  have right := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle u v w
  rw [ha, hb, hc] at left
  have eq : Real.cos (EuclideanGeometry.angle p q r) = Real.cos (EuclideanGeometry.angle u v w) := by
    apply mul_left_cancel₀ (show 2 * dist u v * dist w v ≠ 0 by positivity)
    linarith only [left, right]
  have h := congrArg Real.arccos eq
  rwa [Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _),
    Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)] at h

lemma positive_segment_ray {p q z : E3} (h : z ∈ segment ℝ q p) (hne : z ≠ q) :
    ∃ t : ℝ, 0 < t ∧ z - q = t • (p-q) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ht, hz⟩ := h
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, ?_⟩
  · intro he
    apply hne
    simpa [← he] using hz.symm
  · rw [← hz, add_sub_cancel_left]

lemma adjacent_safe {p q r : E3} (h : 0 < EuclideanGeometry.angle p q r) :
    segment ℝ p q ∩ segment ℝ q r ⊆ {q} := by
  rintro z ⟨hx, hy⟩
  change z = q
  by_contra hz
  rw [segment_symm] at hx
  obtain ⟨t, ht, he⟩ := positive_segment_ray hx hz
  obtain ⟨u, hu, hf⟩ := positive_segment_ray hy hz
  change 0 < InnerProductGeometry.angle (p-q) (r-q) at h
  rw [← InnerProductGeometry.angle_smul_left_of_pos _ _ ht,
    ← InnerProductGeometry.angle_smul_right_of_pos _ _ hu, ← he, ← hf,
    InnerProductGeometry.angle_self (sub_ne_zero.mpr hz)] at h
  exact lt_irrefl _ h


lemma avoid_pair {m : ℕ} (i j : Fin m) :
    IsOpen {x : Fin m → E3 | Disjoint (edge x i) (edge x j)} := by
  let I := Set.Icc (0 : ℝ) 1
  let point (x : Fin m → E3) (i : Fin m) (t : ℝ) :=
    (1-t) • x i + t • x (finRotate m i)
  let bad : Set ((Fin m → E3) × (I × I)) :=
    {z | point z.1 i z.2.1 = point z.1 j z.2.2}
  have hbad : IsClosed bad := by
    dsimp only [bad, point]
    apply isClosed_eq <;> fun_prop
  have he : {x : Fin m → E3 | Disjoint (edge x i) (edge x j)} = (Prod.fst '' bad)ᶜ := by
    ext x
    change Disjoint (edge x i) (edge x j) ↔ x ∉ Prod.fst '' bad
    rw [Set.disjoint_left, edge, edge, segment_eq_image, segment_eq_image]
    constructor
    · rintro h ⟨⟨y,t,u⟩, htu, rfl⟩
      exact h ⟨t.val, t.property, rfl⟩ ⟨u.val, u.property, htu.symm⟩
    · rintro h z ⟨t, ht, he⟩ ⟨u, hu, hf⟩
      exact h ⟨(x, ⟨t, ht⟩, ⟨u, hu⟩), he.trans hf.symm, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hbad).isOpen_compl

lemma avoid_open {m : ℕ} :
    IsOpen {x : Fin m → E3 | ∀ i j, i ≠ j → finRotate m i ≠ j →
      finRotate m j ≠ i → Disjoint (edge x i) (edge x j)} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => avoid_pair i j


lemma short_diagonal {m : ℕ} {l a : Fin m → ℝ} {x y : Fin m → E3}
    (hx : x ∈ configurations l a) (hy : y ∈ configurations l a) (i : Fin m) :
    let r := finRotate m
    dist (y (r.symm i)) (y (r i)) = dist (x (r.symm i)) (x (r i)) := by
  intro r
  have hprev (z : Fin m → E3) (hz : z ∈ configurations l a) :
      dist (z (r.symm i)) (z i) = l (r.symm i) := by
    simpa only [r, Equiv.apply_symm_apply] using hz.1 (r.symm i)
  have hnext (z : Fin m → E3) (hz : z ∈ configurations l a) :
      dist (z (r i)) (z i) = l i := (dist_comm _ _).trans (hz.1 i)
  have same (z : Fin m → E3) (hz : z ∈ configurations l a) :
      dist (z (r.symm i)) (z (r i)) ^ 2 =
        l (r.symm i) * l (r.symm i) + l i * l i - 2 * l (r.symm i) * l i * Real.cos (a i) := by
    have hcorner : EuclideanGeometry.angle (z (r.symm i)) (z i) (z (r i)) = a i := hz.2.1 i
    rw [sq, EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      _ (z i) _, hprev z hz, hnext z hz, hcorner]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((same y hy).trans (same x hx).symm)

lemma restore_constraints {m : ℕ} {l a : Fin m → ℝ} {x y : Fin m → E3}
    (hl : ∀ i, 0 < l i) (ha : ∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi)
    (hx : x ∈ configurations l a)
    (hs : ∀ i, dist (y i) (y (finRotate m i)) = dist (x i) (x (finRotate m i)) ∧
      dist (y ((finRotate m).symm i)) (y (finRotate m i)) =
        dist (x ((finRotate m).symm i)) (x (finRotate m i)))
    (hd : ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i → Disjoint (edge y i) (edge y j)) :
    y ∈ configurations l a := by
  let r := finRotate m
  have hy (i : Fin m) : dist (y i) (y (r i)) = l i := (hs i).1.trans (hx.1 i)
  have hb (i : Fin m) : EuclideanGeometry.angle (y (r.symm i)) (y i) (y (r i)) = a i := by
    have he : dist (y (r.symm i)) (y i) = dist (x (r.symm i)) (x i) := by
      simpa only [r, Equiv.apply_symm_apply] using (hs (r.symm i)).1
    have hp : 0 < dist (x (r.symm i)) (x i) := by
      have h : 0 < dist (x (r.symm i)) (x (r (r.symm i))) :=
        (hl (r.symm i)).trans_eq (hx.1 (r.symm i)).symm
      simpa only [Equiv.apply_symm_apply] using h
    have hn : 0 < dist (x (r i)) (x i) := by
      rw [dist_comm]
      exact (hl i).trans_eq (hx.1 i).symm
    have ht : dist (y (r i)) (y i) = dist (x (r i)) (x i) :=
      (dist_comm _ _).trans ((hs i).1.trans (dist_comm _ _))
    exact (angle_of_chord he ht (hs i).2 hp hn).trans (hx.2.1 i)
  refine ⟨hy, hb, ?_, hd⟩
  rintro i j rfl
  apply adjacent_safe
  have h : 0 < EuclideanGeometry.angle (y (r.symm (r i))) (y (r i)) (y (r (r i))) :=
    ((half_pos Real.pi_pos).trans_le (ha (r i)).1).trans_eq (hb (r i)).symm
  simpa only [Equiv.symm_apply_apply] using h

lemma local_motion (h : H1) {m : ℕ} (hm : 3 ≤ m) {l a : Fin m → ℝ}
    (hl : ∀ i, 0 < l i) (ha : ∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi)
    (x : Fin m → E3) (hx : x ∈ configurations l a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ configurations l a, dist y x < δ → JoinedIn (configurations l a) x y := by
  obtain ⟨ε, he, hsafe⟩ := Metric.isOpen_iff.mp (avoid_open (m := m)) x hx.2.2.2
  obtain ⟨δ, hδ, hnear⟩ := h m hm x (fun i => (hl i).trans_eq (hx.1 i).symm) ε he
  refine ⟨δ, hδ, ?_⟩
  intro y hy hd
  have hxy := hnear y (fun i => ⟨(hy.1 i).trans (hx.1 i).symm, short_diagonal hx hy i⟩) hd
  exact hxy.mono (fun z hz => restore_constraints hl ha hx hz.1 (hsafe hz.2))


lemma exact_of_mesh {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℕ → ℝ} {b x : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (h : ∀ n, |a n - b| ≤ 6 * (1 / ((φ n : ℝ) + 1))) :
    x = b := by
  have hsmall : Tendsto (fun n => 6 * (1 / ((φ n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (6 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hl : |x - b| ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto' (ha.sub (tendsto_const_nhds (x := b))).abs hsmall h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hl (abs_nonneg _)))

/- Tests on a finite sampling of each pair of edges suffice in the
   limit. The lower bound must be uniform over the refinements. -/
lemma sample_limit {m : ℕ} {c : ℝ} (hc : 0 < c) {x : Fin m → E3}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u : ℕ → Fin m → E3} (hu : Tendsto u atTop (𝓝 x)) (i j : Fin m)
    (hsep : ∀ n p q : ℕ, p ≤ φ n + 1 → q ≤ φ n + 1 →
      let point := fun (a : Fin m) (s : ℕ) =>
        let t := (s : ℝ) / ((φ n : ℝ) + 1)
        (1-t) • u n a + t • u n (finRotate m a)
      c ≤ dist (point i p) (point j q)) : Disjoint (edge x i) (edge x j) := by
  rw [Set.disjoint_left, edge, edge, segment_eq_image, segment_eq_image]
  rintro z ⟨t, ht, he⟩ ⟨s, hs, hf⟩
  obtain ⟨p, hp, hpt⟩ := mesh_point t ht
  obtain ⟨q, hq, hqs⟩ := mesh_point s hs
  have ht' : Tendsto (fun n => (p (φ n) : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 t) := hpt.comp hφ
  have hs' : Tendsto (fun n => (q (φ n) : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 s) := hqs.comp hφ
  have coord (a : Fin m) : Tendsto (fun n => u n a) atTop (𝓝 (x a)) := tendsto_pi_nhds.mp hu a
  have tc := (((tendsto_const_nhds (x := (1:ℝ))).sub ht').smul (coord i)).add
    (ht'.smul (coord (finRotate m i)))
  have sc := (((tendsto_const_nhds (x := (1:ℝ))).sub hs').smul (coord j)).add
    (hs'.smul (coord (finRotate m j)))
  have hl := ge_of_tendsto' (tc.dist sc) (fun n => hsep n (p (φ n)) (q (φ n)) (hp _) (hq _))
  dsimp only at he hf
  rw [he, hf, dist_self] at hl
  exact hc.not_ge hl


/- A path obstruction would separate the endpoints by a continuous
   scalar. At every precision the finite walk straddles its zero set.
   Passing to a limit of *one* such step recovers exact, safe geometry
   at a zero, contradicting the separating property. -/
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_fixed_angle_ring_nonacute_flat_connected.main := by
  intro localGrid walks m l a hm hl ha v w hv hw fv fw
  by_contra hne
  obtain ⟨f, hf, hneg, hpos, hnz⟩ := separate_components (configurations l a) hv hw
    (local_motion localGrid hm hl ha) hne
  obtain ⟨R, c, hc, k, hwalk⟩ := walks m hm l a hl ha v w hv hw fv fw
  let r := finRotate m
  let T := fun (n : ℕ) (y : Fin m → E3) =>
    (∀ i, |dist (y i) (y (r i)) - dist (v i) (v (r i))| ≤ 6 * (1 / ((n : ℝ) + 1)) ∧
      |dist (y (r.symm i)) (y (r i)) - dist (v (r.symm i)) (v (r i))| ≤ 6 * (1 / ((n : ℝ) + 1))) ∧
    ∀ i j, i ≠ j → r i ≠ j → r j ≠ i → ∀ p q : ℕ, p ≤ n+k+1 → q ≤ n+k+1 →
      let point := fun (a : Fin m) (s : ℕ) =>
        let t := (s : ℝ) / (((n+k : ℕ) : ℝ) + 1)
        (1-t) • y a + t • y (r a)
      c ≤ dist (point i p) (point j q)
  let K := closedBall (0 : Fin m → E3) R
  have hpairs : ∀ n : ℕ, ∃ p : (Fin m → E3) × (Fin m → E3),
      p ∈ K ×ˢ K ∧ T n p.1 ∧ f p.1 < 0 ∧ 0 ≤ f p.2 ∧
      dist p.1 p.2 ≤ 6 * (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨N, z, walk⟩ := hwalk n
    let x : ℕ → Fin m → E3 := fun j =>
      if j = 0 then v else if h : j ≤ N then
        fun i => WithLp.toLp 2 (fun b => (z ⟨j, Nat.lt_succ_of_le h⟩ i b : ℝ) / (((n+k : ℕ) : ℝ) + 1))
      else w
    have h0 : x 0 = v := by simp [x]
    have hN : x (N+1) = w := by simp [x]
    have steps : ∀ j < N+1, dist (x j) (x (j+1)) ≤ 6 * (1 / ((n : ℝ) + 1)) := walk.1
    have points : ∀ j ≤ N+1, dist (x j) 0 ≤ R ∧ T n (x j) := walk.2
    obtain ⟨j, hj, hs, ht⟩ := discrete_crossing (fun t => f (x t)) (N+1)
      (by simpa only [h0] using hneg) (by simpa only [hN] using hpos.le)
    exact ⟨(x j, x (j+1)), ⟨(points j hj.le).1, (points _ (Nat.succ_le_of_lt hj)).1⟩,
      (points j hj.le).2, hs, ht, steps j hj⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨x, φ, u, hφ, hu, hg, hfx⟩ := compact_crossing hK hf T hpairs
  refine hnz x ?_ hfx
  have coord (i : Fin m) : Tendsto (fun n => u n i) atTop (𝓝 (x i)) := tendsto_pi_nhds.mp hu i
  apply restore_constraints hl ha hv
  · intro i
    exact ⟨exact_of_mesh hφ ((coord i).dist (coord (r i))) (fun n => ((hg n).1 i).1),
      exact_of_mesh hφ ((coord (r.symm i)).dist (coord (r i))) (fun n => ((hg n).1 i).2)⟩
  · intro i j h₁ h₂ h₃
    have shift : StrictMono (fun n => φ n + k) := fun _ _ hij => Nat.add_lt_add_right (hφ hij) k
    exact sample_limit hc shift.tendsto_atTop hu i j (fun n => (hg n).2 i j h₁ h₂ h₃)

end OMA.R_fixed_angle_ring_nonacute_flat_connected_R1
