import OMAStatements.S_fixed_angle_chain_flat_state_connected

-- Reduction fixed-angle-chain-flat-state-connected.R1 of Can every fixed-angle chain move between any two of its flat shapes?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_fixed_angle_chain_flat_state_connected_R1

open OMA.S_fixed_angle_chain_flat_state_connected Filter Topology Metric

/- The rigid part of the problem has just three marked points. They may
   be collinear or repeated. No constraints are imposed on the intervening
   positions of these points except that they move by rigid motions. -/
def H1 : Prop :=
  ∀ p q : Fin 3 → E3, (∀ i j, dist (p i) (p j) = dist (q i) (q j)) →
    ∃ F : ℝ → (E3 →ᵃⁱ[ℝ] E3), (∀ x, Continuous fun t => F t x) ∧
      (∀ x, F 0 x = x) ∧ ∀ i, F 1 (p i) = q i


/- After aligning the first three vertices (or all available vertices
   for a shorter chain), the remaining question is algebraic. For a fixed
   number N of moves this is a finite list of equalities and strict or
   weak inequalities in real variables, once the endpoint data are given.
   The witness lists the successive states and their controls. It does
   not need to verify any condition over a real time interval.

   A, B, C are homogeneous quadratic Bernstein controls. For example,
   rational parametrization of a small hinge rotation has denominator
   1+k*t^2. The separating functional may change with the move and with
   the pair of bars. All comparisons are between corresponding controls. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ e, 0 < l e) →
    (∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
    (∀ i : Fin (m+1), i.val < 3 → v i = w i) →
    ∃ (N : ℕ) (x : Fin (N+1) → Fin (m+1) → E3), x 0 = v ∧ x (Fin.last N) = w ∧
      ∀ b : Fin N, ∃ k : ℝ, 0 ≤ k ∧ ∃ B : Fin (m+1) → E3,
        let A := x b.castSucc
        let C := fun i => (1+k) • x b.succ i
        let P := fun (t : ℝ) i => (1-t)^2 • A i + (2*t*(1-t)) • B i + t^2 • C i
        (∀ r : Fin 5, let t := (r.val : ℝ)/4
          ∀ i j : Fin (m+1), i.val < j.val → j.val ≤ i.val+2 →
            ‖P t i - P t j‖ ^ 2 = (1+k*t^2)^2 * dist (v i) (v j) ^ 2) ∧
        ∀ e f : Fin m, e.val + 1 < f.val → ∃ L : E3 →ₗ[ℝ] ℝ,
          ∀ i j, (i = e.castSucc ∨ i = e.succ) → (j = f.castSucc ∨ j = f.succ) →
            L (A i) < L (A j) ∧ L (B i) < L (B j) ∧ L (C i) < L (C j)


-- Source: https://github.com/Katsurado/open-math-agents/blob/b8bf62d4bc5e13389daa436e97d3982cb6c3a068/reductions/fixed-angle-ring-nonacute-flat-connected.R1.lean
-- Credit: @Katsurado (the following three geometric lemmas)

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


/- A bar joins consecutive vertices. A short diagonal spans one joint.
   Either a distance-preserving map or a certified bend can use this test. -/
lemma configuration_of_bars {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v x : Fin (m+1) → E3}
    (hl : ∀ i, 0 < l i) (ha : ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi)
    (hv : v ∈ configurations l a)
    (hb : ∀ i j : Fin (m+1), i.val < j.val → j.val ≤ i.val + 2 →
      dist (x i) (x j) = dist (v i) (v j))
    (hd : ∀ e f : Fin m, e.val + 1 < f.val → Disjoint (edge x e) (edge x f)) :
    x ∈ configurations l a := by
  have he (e : Fin m) : dist (x e.castSucc) (x e.succ) = dist (v e.castSucc) (v e.succ) :=
    hb _ _ (by simp) (by simp)
  have hang (e f : Fin m) (h : f.val = e.val + 1) :
      EuclideanGeometry.angle (x e.castSucc) (x e.succ) (x f.succ) = a e.val := by
    have heq : f.castSucc = e.succ := Fin.ext h
    have hr : dist (x f.succ) (x e.succ) = dist (v f.succ) (v e.succ) := by
      rw [← heq, dist_comm, dist_comm (v f.succ)]
      exact he f
    have hchord := hb e.castSucc f.succ (by simp [h]) (by simp [h])
    have hpos : 0 < dist (v f.succ) (v e.succ) := by
      rw [← heq, dist_comm, hv.1 f]
      exact hl f
    exact (angle_of_chord (he e) hr hchord ((hl e).trans_eq (hv.1 e).symm) hpos).trans
      (hv.2.1 e f h)
  refine ⟨fun e => (he e).trans (hv.1 e), hang, ?_, hd⟩
  intro e f h
  have heq : f.castSucc = e.succ := Fin.ext h
  rw [edge, edge, heq]
  apply adjacent_safe
  rw [hang e f h]
  exact (ha _ (h ▸ f.isLt)).1

lemma first_distances {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v w : Fin (m+1) → E3}
    (hv : v ∈ configurations l a) (hw : w ∈ configurations l a)
    (i j : Fin (m+1)) (hij : i.val < j.val) (hn : j.val ≤ i.val + 2) :
    dist (v i) (v j) = dist (w i) (w j) := by
  let e : Fin m := ⟨i.val, by omega⟩
  have he : e.castSucc = i := rfl
  by_cases h : j.val = i.val+1
  · have hj : e.succ = j := Fin.ext h.symm
    rw [← he, ← hj, hv.1 e, hw.1 e]
  have hj : j.val = i.val+2 := by omega
  let f : Fin m := ⟨i.val+1, by omega⟩
  have hf : f.succ = j := Fin.ext hj.symm
  have heq : f.castSucc = e.succ := rfl
  have hs (x : Fin (m+1) → E3) (hx : x ∈ configurations l a) :
      dist (x i) (x j) ^ 2 = l e * l e + l f * l f - 2 * l e * l f * Real.cos (a e.val) := by
    have hr : dist (x f.succ) (x e.succ) = l f := by
      rw [← heq, dist_comm, hx.1 f]
    rw [← he, ← hf, sq,
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        _ (x e.succ) _, hx.1 e, hr, hx.2.1 e f rfl]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((hs v hv).trans (hs w hw).symm)


lemma isometric_flat {m : ℕ} (F : E3 →ᵃⁱ[ℝ] E3) {v : Fin m → E3} (hv : IsFlat v) :
    IsFlat (F ∘ v) := by
  let f := F.toAffineMap
  change Module.finrank ℝ (vectorSpan ℝ (Set.range (f ∘ v))) ≤ 2
  rw [Set.range_comp, ← f.map_vectorSpan]
  exact (Submodule.finrank_map_le f.linear _).trans hv

lemma isometric_config {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}
    (hl : ∀ i, 0 < l i) (ha : ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi)
    (hv : v ∈ configurations l a) (F : E3 →ᵃⁱ[ℝ] E3) :
    (F ∘ v) ∈ configurations l a := by
  apply configuration_of_bars hl ha hv
  · exact fun i j _ _ => F.dist_map _ _
  · intro e f h
    have he (i : Fin m) : edge (F ∘ v) i = F '' edge v i :=
      (image_segment ℝ F.toAffineMap (v i.castSucc) (v i.succ)).symm
    rw [he, he]
    exact Set.disjoint_image_of_injective F.isometry.injective (hv.2.2.2 e f h)

lemma align_frame (h : H1) {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ}
    (hl : ∀ i, 0 < l i) (ha : ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi)
    {v w : Fin (m+1) → E3} (hv : v ∈ configurations l a) (hw : w ∈ configurations l a)
    (fv : IsFlat v) : ∃ u ∈ configurations l a, IsFlat u ∧ (∀ i : Fin (m+1), i.val < 3 → u i = w i) ∧
      JoinedIn (configurations l a) v u := by
  let cut := fun i : Fin 3 => Fin.clamp i.val m
  have hc (i : Fin 3) : (cut i).val ≤ 2 := by
    change min i.val m ≤ 2
    omega
  have hd (i j : Fin 3) : dist (v (cut i)) (v (cut j)) = dist (w (cut i)) (w (cut j)) := by
    rcases lt_trichotomy (cut i).val (cut j).val with hij | hij | hij
    · exact first_distances hv hw _ _ hij (le_trans (hc j) (by omega))
    · rw [Fin.ext hij, dist_self, dist_self]
    · rw [dist_comm, dist_comm (w (cut i))]
      exact first_distances hv hw _ _ hij (le_trans (hc i) (by omega))
  obtain ⟨F, hF, h0, h1⟩ := h (v ∘ cut) (w ∘ cut) hd
  refine ⟨F 1 ∘ v, isometric_config hl ha hv _, isometric_flat _ fv, ?_, ?_⟩
  · intro i hi
    let j : Fin 3 := ⟨i.val, hi⟩
    have hcj : cut j = i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    change F 1 (v i) = w i
    rw [← hcj]
    exact h1 j
  · exact JoinedIn.ofLine (f := fun t => F t ∘ v)
      (continuous_pi fun i => hF (v i)).continuousOn (funext fun i => h0 (v i)) rfl
      (by rintro _ ⟨t, _, rfl⟩; exact isometric_config hl ha hv _)


open scoped RealInnerProductSpace

/- Checking five samples is exact here. After clearing the common
   denominator, a squared-distance error has degree at most four. -/
lemma quartic_test (a b c d e : ℝ)
    (h : ∀ i : Fin 5, let t := (i.val : ℝ)/4
      a + b*t + c*t^2 + d*t^3 + e*t^4 = 0) :
    ∀ t : ℝ, a + b*t + c*t^2 + d*t^3 + e*t^4 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num at h0 h1 h2 h3 h4
  have hb : b = 0 := by linarith only [h0, h1, h2, h3, h4]
  have hc : c = 0 := by linarith only [h0, h1, h2, h3, h4]
  have hd : d = 0 := by linarith only [h0, h1, h2, h3, h4]
  have he : e = 0 := by linarith only [h0, h1, h2, h3, h4]
  intro t
  simp [h0, hb, hc, hd, he]

lemma five_norm (x y z : E3) (k D : ℝ)
    (h : ∀ i : Fin 5, let t := (i.val : ℝ)/4
       ‖x + t • y + t^2 • z‖ ^ 2 = (1+k*t^2)^2 * D^2) (t : ℝ) :
    ‖x + t • y + t^2 • z‖ ^ 2 = (1+k*t^2)^2 * D^2 := by
  let a := ⟪x, x⟫ - D^2
  let b := ⟪x, y⟫ + ⟪y, x⟫
  let c := ⟪x, z⟫ + ⟪y, y⟫ + ⟪z, x⟫ - 2*k*D^2
  let d := ⟪y, z⟫ + ⟪z, y⟫
  let e := ⟪z, z⟫ - k^2*D^2
  have hpoly (s : ℝ) : ‖x + s • y + s^2 • z‖ ^ 2 - (1+k*s^2)^2 * D^2 =
      a + b*s + c*s^2 + d*s^3 + e*s^4 := by
    simp only [a, b, c, d, e, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [← sub_eq_zero, hpoly]
  refine quartic_test a b c d e ?_ t
  intro i
  dsimp only
  rw [← hpoly]
  exact sub_eq_zero.mpr (h i)

lemma five_bernstein (x y z : E3) (k D : ℝ)
    (h : ∀ i : Fin 5, let t := (i.val : ℝ)/4
       ‖(1-t)^2 • x + (2*t*(1-t)) • y + t^2 • z‖ ^ 2 = (1+k*t^2)^2 * D^2) (t : ℝ) :
    ‖(1-t)^2 • x + (2*t*(1-t)) • y + t^2 • z‖ ^ 2 = (1+k*t^2)^2 * D^2 := by
  have he (u : ℝ) : (1-u)^2 • x + (2*u*(1-u)) • y + u^2 • z =
      x + u • ((2:ℝ) • (y-x)) + u^2 • (x - (2:ℝ) • y + z) := by module
  rw [he]
  apply five_norm
  intro i
  dsimp only
  rw [← he]
  exact h i


lemma certified_length {m : ℕ} (A B C : Fin (m+1) → E3) {k : ℝ} (hk : 0 ≤ k)
    (i j : Fin (m+1)) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ r : Fin 5, let t := (r.val : ℝ)/4
      let P := fun u => (1-t)^2 • A u + (2*t*(1-t)) • B u + t^2 • C u
      ‖P i - P j‖ ^ 2 = (1+k*t^2)^2 * D^2) (t : ℝ) :
    let X := fun u => (1+k*t^2)⁻¹ • ((1-t)^2 • A u + (2*t*(1-t)) • B u + t^2 • C u)
    dist (X i) (X j) = D := by
  let P := fun (s : ℝ) u => (1-s)^2 • A u + (2*s*(1-s)) • B u + s^2 • C u
  have he (s : ℝ) : P s i - P s j =
      (1-s)^2 • (A i - A j) + (2*s*(1-s)) • (B i-B j) + s^2 • (C i-C j) := by
    simp only [P, smul_sub, sub_add_sub_comm]
  have hall : ‖P t i - P t j‖ ^ 2 = (1+k*t^2)^2 * D^2 := by
    rw [he]
    apply five_bernstein
    intro r
    dsimp only
    rw [← he]
    exact h r
  have hp : 0 < 1+k*t^2 := by positivity
  have hn : ‖P t i - P t j‖ = (1+k*t^2) * D :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hp.le hD)).mp (by rw [hall, mul_pow])
  change dist ((1+k*t^2)⁻¹ • P t i) ((1+k*t^2)⁻¹ • P t j) = D
  rw [dist_eq_norm, ← smul_sub, norm_smul, hn, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_cancel_left₀ hp.ne']


/- A linear functional separates two segments if it strictly orders
   their four endpoint pairs. The comparison level may vary with time. -/
lemma segment_cut (L : E3 →ₗ[ℝ] ℝ) {a b c d : E3}
    (hac : L a < L c) (had : L a < L d) (hbc : L b < L c) (hbd : L b < L d) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro z hz hw
  have hc : L z < L c := (convex_halfSpace_lt L.isLinear (L c)).segment_subset hac hbc hz
  have hd : L z < L d := (convex_halfSpace_lt L.isLinear (L d)).segment_subset had hbd hz
  have h : L z < L z := (convex_halfSpace_gt L.isLinear (L z)).segment_subset hc hd hw
  exact (lt_irrefl _ h)

lemma control_order {k t : ℝ} (hk : 0 ≤ k) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (L : E3 →ₗ[ℝ] ℝ) {a b c d e f : E3} (had : L a < L d) (hbe : L b < L e) (hcf : L c < L f) :
    L ((1+k*t^2)⁻¹ • ((1-t)^2 • a + (2*t*(1-t)) • b + t^2 • c)) <
    L ((1+k*t^2)⁻¹ • ((1-t)^2 • d + (2*t*(1-t)) • e + t^2 • f)) := by
  simp only [map_smul, map_add, smul_eq_mul]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rcases ht.2.eq_or_lt with h | h
  · subst t
    simpa using hcf
  have ht0 := ht.1
  have h1 := sub_pos.mpr h
  exact add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left had (by positivity))
      (mul_le_mul_of_nonneg_left hbe.le (by positivity)))
    (mul_le_mul_of_nonneg_left hcf.le (sq_nonneg _))

lemma separate_bars {m : ℕ} {x : Fin (m+1) → E3} (e f : Fin m) (L : E3 →ₗ[ℝ] ℝ)
    (h : ∀ i j, (i = e.castSucc ∨ i = e.succ) → (j = f.castSucc ∨ j = f.succ) →
      L (x i) < L (x j)) : Disjoint (edge x e) (edge x f) :=
  segment_cut L (h _ _ (Or.inl rfl) (Or.inl rfl)) (h _ _ (Or.inl rfl) (Or.inr rfl))
    (h _ _ (Or.inr rfl) (Or.inl rfl)) (h _ _ (Or.inr rfl) (Or.inr rfl))


lemma concatenate {X : Type} [TopologicalSpace X] {F : Set X} {N : ℕ} (x : Fin (N+1) → X)
    (h0 : x 0 ∈ F) (h : ∀ b : Fin N, JoinedIn F (x b.castSucc) (x b.succ)) :
    JoinedIn F (x 0) (x (Fin.last N)) := by
  have haux (b : Fin (N+1)) : JoinedIn F (x 0) (x b) := by
    induction b using Fin.induction with
    | zero => exact JoinedIn.refl h0
    | succ i ih => exact ih.trans (h i)
  exact haux _

/- The five metric tests and three control comparisons are the only
   geometric data required along each individual move. -/
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_fixed_angle_chain_flat_state_connected.main := by
  intro rigid cert m l a hl ha v w hv hw fv fw
  obtain ⟨u, hu, fu, aligned, hvu⟩ := align_frame rigid hl ha hv hw fv
  obtain ⟨N, x, hx, hwx, steps⟩ := cert m l a hl ha u w hu hw fu fw aligned
  apply hvu.trans
  rw [← hx, ← hwx]
  apply concatenate x (hx.symm ▸ hu)
  intro b
  obtain ⟨k, hk, B, tests⟩ := steps b
  let A := x b.castSucc
  let C := fun i => (1+k) • x b.succ i
  let P := fun (t : ℝ) i => (1-t)^2 • A i + (2*t*(1-t)) • B i + t^2 • C i
  let X := fun (t : ℝ) i => (1+k*t^2)⁻¹ • P t i
  have hpos (t : ℝ) : 0 < 1+k*t^2 := by positivity
  have hc : Continuous X := by
    apply continuous_pi
    intro i
    exact (Continuous.inv₀ (by fun_prop : Continuous fun t : ℝ => 1+k*t^2)
      (fun t => (hpos t).ne')).smul (by dsimp only [P]; fun_prop : Continuous fun t => P t i)
  have h0 : X 0 = x b.castSucc := by
    funext i
    simp [X, P, A]
  have h1 : X 1 = x b.succ := by
    funext i
    have hn : (1:ℝ)+k ≠ 0 := by positivity
    simp [X, P, C, inv_smul_smul₀ hn]
  refine JoinedIn.ofLine hc.continuousOn h0 h1 ?_
  rintro _ ⟨t, ht, rfl⟩
  apply configuration_of_bars hl ha hu
  · intro i j hij hgap
    exact certified_length A B C hk i j dist_nonneg (fun r => tests.1 r i j hij hgap) t
  · intro e f hef
    obtain ⟨L, hL⟩ := tests.2 e f hef
    apply separate_bars e f L
    intro i j hi hj
    obtain ⟨hA, hB, hC⟩ := hL i j hi hj
    exact control_order hk ht L hA hB hC

end OMA.R_fixed_angle_chain_flat_state_connected_R1
