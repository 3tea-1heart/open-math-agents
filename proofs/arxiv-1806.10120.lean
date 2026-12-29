import OMAStatements.S_arxiv_1806_10120

open OMA.S_arxiv_1806_10120 MeasureTheory Filter Topology

/-- The hypotheses of the loop: `h` concave and supermodular on a convex sublattice `K` that
contains the points of the loop, the two loop inequalities being tight (the reverse inequalities
hold for every such `h`, so `T1` and `T2` say equality). -/
structure H6Loop (K : Set (Space 3)) (h : Space 3 → ℝ) : Prop where
  conc : ConcaveOn ℝ K h
  inf_mem : ∀ x ∈ K, ∀ y ∈ K, x ⊓ y ∈ K
  sup_mem : ∀ x ∈ K, ∀ y ∈ K, x ⊔ y ∈ K
  super : ∀ x ∈ K, ∀ y ∈ K, h x + h y ≤ h (x ⊓ y) + h (x ⊔ y)
  E : (![0, 0, 0] : Space 3) ∈ K
  D : (![1, 4, 4] : Space 3) ∈ K
  r2 : (![0, 1, 2] : Space 3) ∈ K
  r1 : (![1, 2, 3] : Space 3) ∈ K
  A : (![0, 1, 1] : Space 3) ∈ K
  B : (![1, 3, 3] : Space 3) ∈ K
  T1 : h ![0, 1, 1] + h ![1/3, 1, 2] ≤ 2/3 * h ![0, 0, 0] + 1/3 * h ![1, 3, 3] + h ![0, 1, 2]
  T2 : h ![1, 3, 3] + h ![2/3, 2, 3] ≤ 1/3 * h ![0, 1, 1] + 2/3 * h ![1, 4, 4] + h ![1, 2, 3]

lemma H6_conc {K : Set (Space 3)} {h : Space 3 → ℝ} (H : ConcaveOn ℝ K h) {x y p : Space 3}
    (hx : x ∈ K) (hy : y ∈ K) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hp : ∀ i, (1 - t) * x i + t * y i = p i) :
    p ∈ K ∧ (1 - t) * h x + t * h y ≤ h p := by
  have e : (1 - t) • x + t • y = p := by
    funext i
    simpa using hp i
  have a1 := H.1 hx hy (sub_nonneg.2 h1) h0 (by ring)
  have a2 := H.2 hx hy (sub_nonneg.2 h1) h0 (by ring)
  rw [e] at a1 a2
  exact ⟨a1, by simpa using a2⟩

/-- First half of the loop: a bound for `b (y) = h (1, y, 3)` gives one for `a (z) = h (0, 1, z)`
at `z = 3 / y = 3 t`. -/
lemma H6_half1 {K : Set (Space 3)} {h : Space 3 → ℝ} (H : H6Loop K h) (t y : ℝ)
    (hty : t * y = 1) (h1 : 1/3 ≤ t) (h2 : t ≤ 1/2) :
    (3 * t - 1) * (h ![0, 1, 1] - h ![0, 0, 0]) + t * (h ![1, y, 3] - h ![1, 3, 3])
      ≤ h ![0, 1, 3 * t] - h ![0, 1, 1] := by
  have hy2 : 2 ≤ y := by nlinarith
  have hy3 : y ≤ 3 := by nlinarith
  have hY : (![1, y, 3] : Space 3) ∈ K :=
    (H6_conc H.conc H.B H.r1 (3 - y) (by linarith) (by linarith) (by
      intro i; fin_cases i <;> simp <;> ring)).1
  obtain ⟨p1, p2⟩ := H6_conc (p := ![t, 1, 3 * t]) H.conc H.E hY t (by linarith) (by linarith) (by
      intro i; fin_cases i <;> simp <;> linarith)
  have e1 : (![t, 1, 3 * t] : Space 3) ⊓ ![0, 1, 2] = ![0, 1, 3 * t] := by
    funext i; fin_cases i <;> simp <;> linarith
  have e2 : (![t, 1, 3 * t] : Space 3) ⊔ ![0, 1, 2] = ![t, 1, 2] := by
    funext i; fin_cases i <;> simp <;> linarith
  have s1 := H.super _ p1 _ H.r2
  have s2 := H.sup_mem _ p1 _ H.r2
  rw [e1, e2] at s1
  rw [e2] at s2
  have ht : 0 < 3 * t := by linarith
  obtain ⟨-, u⟩ := H6_conc (p := ![1/3, 1, 2]) H.conc H.r2 s2 (1 / (3 * t)) (by positivity)
    (by rw [div_le_one ht]; linarith) (by
      intro i; fin_cases i <;> simp <;> field_simp <;> ring)
  have u' := mul_le_mul_of_nonneg_left u ht.le
  have e3 : 3 * t * ((1 - 1 / (3 * t)) * h ![0, 1, 2] + 1 / (3 * t) * h ![t, 1, 2])
      = (3 * t - 1) * h ![0, 1, 2] + h ![t, 1, 2] := by
    field_simp
  rw [e3] at u'
  have T := mul_le_mul_of_nonneg_left H.T1 ht.le
  nlinarith

/-- Second half of the loop: a bound for `a (z)` gives one for `b (1 + 3 s)`,
`s = (3 - z) / (4 - z)`. -/
lemma H6_half2 {K : Set (Space 3)} {h : Space 3 → ℝ} (H : H6Loop K h) (s z : ℝ)
    (hsz : (1 - s) * (4 - z) = 1) (hz1 : 1 ≤ z) (hz2 : z ≤ 2) :
    (2 - 3 * s) * (h ![1, 3, 3] - h ![1, 4, 4]) + (1 - s) * (h ![0, 1, z] - h ![0, 1, 1])
      ≤ h ![1, 1 + 3 * s, 3] - h ![1, 3, 3] := by
  have hs1 : 1/2 ≤ s := by nlinarith
  have hs2 : s ≤ 2/3 := by nlinarith
  have hZ : (![0, 1, z] : Space 3) ∈ K :=
    (H6_conc H.conc H.A H.r2 (z - 1) (by linarith) (by linarith) (by
      intro i; fin_cases i <;> simp; ring)).1
  obtain ⟨p1, p2⟩ := H6_conc (p := ![s, 1 + 3 * s, 3]) H.conc hZ H.D s (by linarith) (by linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
  have e1 : (![s, 1 + 3 * s, 3] : Space 3) ⊓ ![1, 2, 3] = ![s, 2, 3] := by
    funext i; fin_cases i <;> simp <;> linarith
  have e2 : (![s, 1 + 3 * s, 3] : Space 3) ⊔ ![1, 2, 3] = ![1, 1 + 3 * s, 3] := by
    funext i; fin_cases i <;> simp <;> linarith
  have s1 := H.super _ p1 _ H.r1
  have s2 := H.inf_mem _ p1 _ H.r1
  rw [e1, e2] at s1
  rw [e1] at s2
  have ht : 0 < 3 * (1 - s) := by linarith
  have ht' : 1 - s ≠ 0 := by linarith
  obtain ⟨-, u⟩ := H6_conc (p := ![2/3, 2, 3]) H.conc H.r1 s2 (1 / (3 * (1 - s))) (by positivity)
    (by rw [div_le_one ht]; linarith) (by
      intro i; fin_cases i <;> simp <;> field_simp <;> ring)
  have u' := mul_le_mul_of_nonneg_left u ht.le
  have e3 : 3 * (1 - s) * ((1 - 1 / (3 * (1 - s))) * h ![1, 2, 3]
      + 1 / (3 * (1 - s)) * h ![s, 2, 3])
      = (3 * (1 - s) - 1) * h ![1, 2, 3] + h ![s, 2, 3] := by
    field_simp
  rw [e3] at u'
  have T := mul_le_mul_of_nonneg_left H.T2 ht.le
  nlinarith

/-- One loop raises the slope at `A` by `kappa = h A - h E + h B - h D`. -/
lemma H6_step {K : Set (Space 3)} {h : Space 3 → ℝ} (H : H6Loop K h) (c z : ℝ)
    (hz1 : 1 < z) (hz2 : z ≤ 2) (hcz : c * (z - 1) ≤ h ![0, 1, z] - h ![0, 1, 1]) :
    ∃ z', 1 < z' ∧ z' ≤ 2 ∧
      (c + (h ![0, 1, 1] - h ![0, 0, 0] + (h ![1, 3, 3] - h ![1, 4, 4]))) * (z' - 1)
        ≤ h ![0, 1, z'] - h ![0, 1, 1] := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (1 - s) * (4 - z) = 1 :=
    ⟨1 - 1 / (4 - z), by rw [sub_sub_cancel]; exact one_div_mul_cancel (by linarith)⟩
  have hs1 : 1/2 ≤ s := by nlinarith
  have hs2 : s < 2/3 := by nlinarith
  have hy : (0 : ℝ) < 1 + 3 * s := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (1 + 3 * s) = 1 := ⟨1 / (1 + 3 * s), one_div_mul_cancel hy.ne'⟩
  have ht0 : 0 < t := by
    by_contra hcon
    nlinarith
  have ht1 : 1/3 < t := by nlinarith
  have ht2 : t ≤ 1/2 := by nlinarith
  have k1 := H6_half1 H t (1 + 3 * s) ht ht1.le ht2
  have k2 := H6_half2 H s z hs hz1.le hz2
  have k3 := mul_le_mul_of_nonneg_left k2 ht0.le
  have k4 := mul_le_mul_of_nonneg_left hcz (mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 1 - s))
  have e1 : (1 - s) * (z - 1) = 2 - 3 * s := by linarith
  have e2 : t * (2 - 3 * s) = 3 * t - 1 := by linarith
  have e3 : t * (1 - s) * (c * (z - 1)) = c * (3 * t - 1) := by
    rw [← e2, ← e1]; ring
  have e4 : t * ((2 - 3 * s) * (h ![1, 3, 3] - h ![1, 4, 4]))
      = (3 * t - 1) * (h ![1, 3, 3] - h ![1, 4, 4]) := by
    rw [← e2]; ring
  refine ⟨3 * t, by linarith, by linarith, ?_⟩
  rw [e3] at k4
  rw [mul_add, e4] at k3
  linarith

/-- The loop lemma: if the growth constant is positive, the slope at `A` is infinite. -/
theorem H6_not_lipschitz {K : Set (Space 3)} {h : Space 3 → ℝ} (H : H6Loop K h)
    (hk : 0 < h ![0, 1, 1] - h ![0, 0, 0] + (h ![1, 3, 3] - h ![1, 4, 4])) (C : ℝ) :
    ∃ z, 1 < z ∧ z ≤ 2 ∧ C * (z - 1) < h ![0, 1, z] - h ![0, 1, 1] := by
  set k := h ![0, 1, 1] - h ![0, 0, 0] + (h ![1, 3, 3] - h ![1, 4, 4]) with hkdef
  have ind : ∀ n : ℕ, ∃ z, 1 < z ∧ z ≤ 2 ∧
      (h ![0, 1, 2] - h ![0, 1, 1] + n * k) * (z - 1) ≤ h ![0, 1, z] - h ![0, 1, 1] := by
    intro n
    induction n with
    | zero => exact ⟨2, by norm_num, le_rfl, by norm_num⟩
    | succ n ih =>
      obtain ⟨z, h1, h2, h3⟩ := ih
      obtain ⟨z', h1', h2', h3'⟩ := H6_step H _ z h1 h2 h3
      refine ⟨z', h1', h2', le_trans (le_of_eq ?_) h3'⟩
      push_cast
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - (h ![0, 1, 2] - h ![0, 1, 1])) / k)
  rw [div_lt_iff₀ hk] at hn
  obtain ⟨z, h1, h2, h3⟩ := ind n
  exact ⟨z, h1, h2, lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by linarith)) h3⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/reductions/arxiv-1806.10120.R1.lean (via LTS Wiki)
lemma tentDensity_bddAbove {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (x : Space d) :
    BddAbove ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = x ∧
        r = Real.exp (∑ i, coeff i * heights i)}) := by
  by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
  · refine ⟨Real.exp (Finset.univ.sup' hk heights), ?_⟩
    rintro r (rfl | ⟨coeff, h0, h1, _, rfl⟩)
    · exact (Real.exp_pos _).le
    · apply Real.exp_le_exp.mpr
      calc ∑ i : Fin k, coeff i * heights i
          ≤ ∑ i : Fin k, coeff i * Finset.univ.sup' hk heights := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' heights (Finset.mem_univ i)) (h0 i)
        _ = (∑ i : Fin k, coeff i) * Finset.univ.sup' hk heights := by
            rw [Finset.sum_mul]
        _ = Finset.univ.sup' hk heights := by rw [h1, one_mul]
  · refine ⟨0, ?_⟩
    rintro r (rfl | ⟨coeff, _, h1, _, _⟩)
    · exact le_rfl
    · have hempty : (Finset.univ : Finset (Fin k)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hk
      rw [hempty, Finset.sum_empty] at h1
      norm_num at h1

lemma tentDensity_nonneg {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (x : Space d) : 0 ≤ tentDensity poles heights x :=
  le_csSup (tentDensity_bddAbove poles heights x) (Set.mem_union_left _ (Set.mem_singleton 0))

lemma le_tentDensity_of_convex {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (coeff : Fin k → ℝ) (h0 : ∀ i, 0 ≤ coeff i) (h1 : (∑ i, coeff i) = 1) :
    Real.exp (∑ i, coeff i * heights i) ≤ tentDensity poles heights (∑ i, coeff i • poles i) :=
  le_csSup (tentDensity_bddAbove poles heights _)
    (Set.mem_union_right _ ⟨coeff, h0, h1, rfl, rfl⟩)

lemma tentDensity_logConcave {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ)
    (x y : Space d) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (tentDensity poles heights x) ^ t *
      (tentDensity poles heights y) ^ (1 - t) ≤
    tentDensity poles heights (t • x + (1 - t) • y) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  set C := tentDensity poles heights (t • x + (1 - t) • y) with hC_def
  have hC0 : 0 ≤ C := tentDensity_nonneg poles heights _
  have hpair : ∀ r₁ ∈ ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = x ∧
        r = Real.exp (∑ i, coeff i * heights i)}),
      ∀ r₂ ∈ ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = y ∧
        r = Real.exp (∑ i, coeff i * heights i)}),
      r₁ ^ t * r₂ ^ (1 - t) ≤ C := by
    intro r₁ hr₁ r₂ hr₂
    rcases hr₁ with rfl | ⟨c₁, hc₁0, hc₁1, hcx, rfl⟩
    · rw [Real.zero_rpow ht0.ne', zero_mul]; exact hC0
    rcases hr₂ with rfl | ⟨c₂, hc₂0, hc₂1, hcy, rfl⟩
    · rw [Real.zero_rpow h1mt.ne', mul_zero]; exact hC0
    let c : Fin k → ℝ := fun i => t * c₁ i + (1 - t) * c₂ i
    have hc0 : ∀ i, 0 ≤ c i := fun i =>
      add_nonneg (mul_nonneg ht0.le (hc₁0 i)) (mul_nonneg h1mt.le (hc₂0 i))
    have hc1 : (∑ i : Fin k, c i) = 1 := by
      dsimp [c]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc₁1, hc₂1]
      ring
    have hcp : (∑ i : Fin k, c i • poles i) = t • x + (1 - t) • y := by
      dsimp [c]
      simp_rw [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hcx, hcy]
    have hch : (∑ i : Fin k, c i * heights i) =
        (∑ i : Fin k, c₁ i * heights i) * t + (∑ i : Fin k, c₂ i * heights i) * (1 - t) := by
      dsimp [c]
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hle := le_tentDensity_of_convex poles heights c hc0 hc1
    rw [hcp, hch, Real.exp_add, Real.exp_mul, Real.exp_mul] at hle
    exact hle
  have hgx0 : 0 ≤ tentDensity poles heights x := tentDensity_nonneg poles heights x
  have hgy0 : 0 ≤ tentDensity poles heights y := tentDensity_nonneg poles heights y
  rcases hgx0.eq_or_lt with hgx_eq | hgx_pos
  · rw [← hgx_eq, Real.zero_rpow ht0.ne', zero_mul]; exact hC0
  rcases hgy0.eq_or_lt with hgy_eq | hgy_pos
  · rw [← hgy_eq, Real.zero_rpow h1mt.ne', mul_zero]; exact hC0
  have hstep1 : ∀ r₂ ∈ ({0} ∪ {r | ∃ coeff : Fin k → ℝ, (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧ (∑ i, coeff i • poles i) = y ∧
        r = Real.exp (∑ i, coeff i * heights i)}),
      (tentDensity poles heights x) ^ t * r₂ ^ (1 - t) ≤ C := by
    intro r₂ hr₂
    rcases hr₂ with rfl | hmem₂
    · rw [Real.zero_rpow h1mt.ne', mul_zero]; exact hC0
    have hr₂_pos : 0 < r₂ := by
      rcases hmem₂ with ⟨_, _, _, _, rfl⟩
      exact Real.exp_pos _
    have hpow₂_pos : 0 < r₂ ^ (1 - t) := Real.rpow_pos_of_pos hr₂_pos _
    have hle_gx : tentDensity poles heights x ≤
        (C / r₂ ^ (1 - t)) ^ (1 / t) := by
      apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
      intro r₁ hr₁
      have h1 := hpair r₁ hr₁ r₂ (Set.mem_union_right _ hmem₂)
      have hr₁0 : 0 ≤ r₁ := by
        rcases hr₁ with rfl | ⟨_, _, _, _, rfl⟩
        · exact le_rfl
        · exact (Real.exp_pos _).le
      have hdiv : r₁ ^ t ≤ C / r₂ ^ (1 - t) :=
        (le_div_iff₀ hpow₂_pos).mpr h1
      calc r₁ = (r₁ ^ t) ^ (1 / t) := by
              rw [← Real.rpow_mul hr₁0, mul_one_div_cancel ht0.ne', Real.rpow_one]
        _ ≤ (C / r₂ ^ (1 - t)) ^ (1 / t) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hr₁0 _) hdiv (by positivity)
    have hpow_le : (tentDensity poles heights x) ^ t ≤ C / r₂ ^ (1 - t) := by
      calc (tentDensity poles heights x) ^ t
          ≤ ((C / r₂ ^ (1 - t)) ^ (1 / t)) ^ t :=
            Real.rpow_le_rpow hgx_pos.le hle_gx ht0.le
        _ = C / r₂ ^ (1 - t) := by
            rw [← Real.rpow_mul (div_nonneg hC0 hpow₂_pos.le),
              one_div_mul_cancel ht0.ne', Real.rpow_one]
    exact (le_div_iff₀ hpow₂_pos).mp hpow_le
  have hpow₁_pos : 0 < (tentDensity poles heights x) ^ t :=
    Real.rpow_pos_of_pos hgx_pos _
  have hle_gy : tentDensity poles heights y ≤
      (C / (tentDensity poles heights x) ^ t) ^ (1 / (1 - t)) := by
    apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
    intro r₂ hr₂
    have h2 := hstep1 r₂ hr₂
    have hr₂0 : 0 ≤ r₂ := by
      rcases hr₂ with rfl | ⟨_, _, _, _, rfl⟩
      · exact le_rfl
      · exact (Real.exp_pos _).le
    have hdiv : r₂ ^ (1 - t) ≤ C / (tentDensity poles heights x) ^ t := by
      rw [le_div_iff₀ hpow₁_pos, mul_comm]
      exact h2
    calc r₂ = (r₂ ^ (1 - t)) ^ (1 / (1 - t)) := by
            rw [← Real.rpow_mul hr₂0, mul_one_div_cancel h1mt.ne', Real.rpow_one]
      _ ≤ (C / (tentDensity poles heights x) ^ t) ^ (1 / (1 - t)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hr₂0 _) hdiv (by positivity)
  have hpow₂_le : (tentDensity poles heights y) ^ (1 - t) ≤
      C / (tentDensity poles heights x) ^ t := by
    calc (tentDensity poles heights y) ^ (1 - t)
        ≤ ((C / (tentDensity poles heights x) ^ t) ^ (1 / (1 - t))) ^ (1 - t) :=
          Real.rpow_le_rpow hgy_pos.le hle_gy h1mt.le
      _ = C / (tentDensity poles heights x) ^ t := by
          rw [← Real.rpow_mul (div_nonneg hC0 hpow₁_pos.le),
            one_div_mul_cancel h1mt.ne', Real.rpow_one]
  have hfinal := (le_div_iff₀ hpow₁_pos).mp hpow₂_le
  rwa [mul_comm] at hfinal

/-- Removing linear dependencies from a nonnegative combination without lowering the objective. -/
lemma H6_reduce {d k : ℕ} (u : Fin k → Space d) (g : Fin k → ℝ) (v : Space d)
    (hstar : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i • u i = 0 → ∑ i, c i * g i ≤ 0) :
    ∀ (n : ℕ) (c : Fin k → ℝ), (Finset.univ.filter fun i => c i ≠ 0).card = n →
      (∀ i, 0 ≤ c i) → ∑ i, c i • u i = v →
      ∃ c' : Fin k → ℝ, (∀ i, 0 ≤ c' i) ∧ ∑ i, c' i • u i = v ∧
        ∑ i, c i * g i ≤ ∑ i, c' i * g i ∧
        ∀ m : Fin k → ℝ, (∀ i, c' i = 0 → m i = 0) → ∑ i, m i • u i = 0 → m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hcard hc0 hcv
  by_cases hind : ∀ m : Fin k → ℝ, (∀ i, c i = 0 → m i = 0) → ∑ i, m i • u i = 0 → m = 0
  · exact ⟨c, hc0, hcv, le_rfl, hind⟩
  push Not at hind
  obtain ⟨m, hm1, hm2, hm3⟩ := hind
  have hneg : ∑ i, (-m) i • u i = 0 := by simp [hm2]
  have hnegg : ∑ i, (-m) i * g i = -∑ i, m i * g i := by simp
  obtain ⟨m, hm1, hm2, hmg, j, hj⟩ : ∃ m : Fin k → ℝ, (∀ i, c i = 0 → m i = 0) ∧
      ∑ i, m i • u i = 0 ∧ 0 ≤ ∑ i, m i * g i ∧ ∃ i, m i < 0 := by
    rcases le_or_gt 0 (∑ i, m i * g i) with hs | hs
    · by_cases hex : ∃ i, m i < 0
      · exact ⟨m, hm1, hm2, hs, hex⟩
      · push Not at hex
        have h0 := hstar m hex hm2
        refine ⟨-m, fun i hi => by simp [hm1 i hi], hneg, by rw [hnegg]; linarith, ?_⟩
        by_contra hcon
        push Not at hcon
        apply hm3
        funext i
        have := hcon i
        simp only [Pi.neg_apply] at this
        exact le_antisymm (by simpa using this) (hex i)
    · refine ⟨-m, fun i hi => by simp [hm1 i hi], hneg, by rw [hnegg]; linarith, ?_⟩
      by_contra hcon
      push Not at hcon
      have h0 := hstar (-m) hcon hneg
      rw [hnegg] at h0
      linarith
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => m i < 0)
    (fun i => c i / (-m i)) ⟨j, by simp [hj]⟩
  have hp' : m p < 0 := by simpa using hp
  set t := c p / (-m p) with ht
  have ht0 : 0 ≤ t := div_nonneg (hc0 p) (by linarith)
  have hcp : c p ≠ 0 := fun h0 => hp'.ne (hm1 p h0)
  have hzero : c p + t * m p = 0 := by
    have : t * (-m p) = c p := div_mul_cancel₀ _ (by linarith)
    linarith
  have hlt : (Finset.univ.filter fun i => c i + t * m i ≠ 0).card < n := by
    rw [← hcard]
    apply Finset.card_lt_card
    refine ⟨fun i hi => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro h0
      exact hi (by rw [h0, hm1 i h0]; ring)
    · have : p ∈ Finset.univ.filter fun i => c i + t * m i ≠ 0 := hsub (by simp [hcp])
      simp [hzero] at this
  obtain ⟨c', h1, h2, h3, h4⟩ := ih _ hlt (fun i => c i + t * m i) rfl (fun i => by
      rcases le_or_gt 0 (m i) with hi | hi
      · exact add_nonneg (hc0 i) (mul_nonneg ht0 hi)
      · have h5 := hpmin i (by simp [hi])
        rw [le_div_iff₀ (by linarith)] at h5
        linarith) (by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hm2, hcv]
      simp)
  refine ⟨c', h1, h2, le_trans ?_ h3, h4⟩
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_nonneg ht0 hmg]

/-- A linear programme whose homogeneous version is bounded is bounded. -/
lemma H6_bounded {d k : ℕ} (u : Fin k → Space d) (g : Fin k → ℝ) (v : Space d)
    (hstar : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i • u i = 0 → ∑ i, c i * g i ≤ 0) :
    ∃ C : ℝ, ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i • u i = v → ∑ i, c i * g i ≤ C := by
  have key : ∀ S : Finset (Fin k), ∃ C : ℝ, ∀ c : Fin k → ℝ, (∀ i, i ∈ S ↔ c i ≠ 0) →
      ∑ i, c i • u i = v →
      (∀ m : Fin k → ℝ, (∀ i, c i = 0 → m i = 0) → ∑ i, m i • u i = 0 → m = 0) →
      ∑ i, c i * g i ≤ C := by
    intro S
    by_cases hex : ∃ c : Fin k → ℝ, (∀ i, i ∈ S ↔ c i ≠ 0) ∧ ∑ i, c i • u i = v
    · obtain ⟨c0, h1, h2⟩ := hex
      refine ⟨∑ i, c0 i * g i, fun c hc hcv hind => le_of_eq ?_⟩
      have h3 : c - c0 = 0 := by
        apply hind
        · intro i hi
          have h4 : i ∉ S := fun h5 => (hc i).1 h5 hi
          have h5 : c0 i = 0 := by
            by_contra h6
            exact h4 ((h1 i).2 h6)
          simp [hi, h5]
        · simp [sub_smul, Finset.sum_sub_distrib, h2, hcv]
      rw [sub_eq_zero.1 h3]
    · exact ⟨0, fun c hc hcv _ => absurd ⟨c, hc, hcv⟩ hex⟩
  choose C hC using key
  refine ⟨∑ S, |C S|, fun c hc0 hcv => ?_⟩
  obtain ⟨c', -, h2, h3, h4⟩ := H6_reduce u g v hstar _ c rfl hc0 hcv
  have h5 := hC (Finset.univ.filter fun i => c' i ≠ 0) c' (fun i => by simp) h2 h4
  exact h3.trans (h5.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun S => |C S|) (fun S _ => abs_nonneg _) (Finset.mem_univ _))))

/-- A tent grows at most exponentially linearly from a point where it is positive. -/
theorem H6_tent_growth {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ) (a v : Space d)
    (ha : 0 < tentDensity poles heights a) :
    ∃ C : ℝ, ∀ e : ℝ, 0 < e →
      tentDensity poles heights (a + e • v) ≤ tentDensity poles heights a * Real.exp (C * e) := by
  set L := Real.log (tentDensity poles heights a) with hL
  have hstar : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i • (poles i - a) = 0 →
      ∑ i, c i * (heights i - L) ≤ 0 := by
    intro c hc0 hc
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hc0 i).eq_or_lt with hs | hs
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc0 i).1 hs.symm
      exact le_of_eq (Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_mul])
    · set s := ∑ i, c i with hsdef
      have h1 := le_tentDensity_of_convex poles heights (fun i => s⁻¹ * c i)
        (fun i => mul_nonneg (inv_nonneg.2 hs.le) (hc0 i))
        (by rw [← Finset.mul_sum, ← hsdef, inv_mul_cancel₀ hs.ne'])
      have h2 : ∑ i, (s⁻¹ * c i) • poles i = a := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← hsdef] at hc
        simp only [mul_smul, ← Finset.smul_sum]
        rw [sub_eq_zero.1 hc, inv_smul_smul₀ hs.ne']
      rw [h2] at h1
      have h3 := (Real.le_log_iff_exp_le ha).2 h1
      rw [← hL] at h3
      simp only [mul_assoc, ← Finset.mul_sum] at h3
      rw [inv_mul_le_iff₀ hs] at h3
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hsdef]
      linarith
  obtain ⟨C, hC⟩ := H6_bounded (fun i => poles i - a) (fun i => heights i - L) v hstar
  refine ⟨C, fun e he => ?_⟩
  apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
  rintro r (rfl | ⟨c, h0, h1, hx, rfl⟩)
  · positivity
  have h2 := hC (fun i => e⁻¹ * c i) (fun i => mul_nonneg (inv_nonneg.2 he.le) (h0 i)) (by
    simp only [mul_smul, ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h1, hx, one_smul]
    simp [he.ne'])
  simp only [mul_assoc, ← Finset.mul_sum] at h2
  rw [inv_mul_le_iff₀ he] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1] at h2
  calc Real.exp (∑ i, c i * heights i) ≤ Real.exp (L + C * e) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, hL, Real.exp_log ha]

lemma H6_log_concaveOn {d : ℕ} {f : Density d}
    (hlc : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (f x) t * Real.rpow (f y) (1 - t) ≤ f (t • x + (1 - t) • y)) :
    ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)) := by
  have key : ∀ x ∈ {x | 0 < f x}, ∀ y ∈ {x | 0 < f x}, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      0 < f (a • x + b • y) ∧
        a * Real.log (f x) + b * Real.log (f y) ≤ Real.log (f (a • x + b • y)) := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < f x := hx
    have hy' : 0 < f y := hy
    obtain rfl : b = 1 - a := by linarith
    have h1 := hlc x y a ha (by linarith)
    have h2 : 0 < Real.rpow (f x) a := Real.rpow_pos_of_pos hx' a
    have h3 : 0 < Real.rpow (f y) (1 - a) := Real.rpow_pos_of_pos hy' (1 - a)
    refine ⟨lt_of_lt_of_le (mul_pos h2 h3) h1, ?_⟩
    have h4 := Real.log_le_log (mul_pos h2 h3) h1
    rw [Real.log_mul h2.ne' h3.ne'] at h4
    have h5 : Real.log (Real.rpow (f x) a) = a * Real.log (f x) := Real.log_rpow hx' a
    have h6 : Real.log (Real.rpow (f y) (1 - a)) = (1 - a) * Real.log (f y) :=
      Real.log_rpow hy' (1 - a)
    rwa [h5, h6] at h4
  constructor
  · rw [convex_iff_forall_pos]
    exact fun x hx y hy a b ha hb hab => (key x hx y hy a b ha hb hab).1
  · intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simp
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simp
    exact (key x hx y hy a b ha' hb' hab).2

/-- The loop for a log-concave MTP2 function on its support. -/
lemma H6_loop_of_density {f : Density 3} (hf0 : ∀ x, 0 ≤ f x)
    (hlc : ∀ (x y : Space 3) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (f x) t * Real.rpow (f y) (1 - t) ≤ f (t • x + (1 - t) • y))
    (hm : IsMTP2 f) (hE : 0 < f ![0, 0, 0]) (hD : 0 < f ![1, 4, 4]) (hr2 : 0 < f ![0, 1, 2])
    (hr1 : 0 < f ![1, 2, 3]) (hA : 0 < f ![0, 1, 1]) (hB : 0 < f ![1, 3, 3])
    (T1 : Real.log (f ![0, 1, 1]) + Real.log (f ![1/3, 1, 2]) ≤
      2/3 * Real.log (f ![0, 0, 0]) + 1/3 * Real.log (f ![1, 3, 3]) + Real.log (f ![0, 1, 2]))
    (T2 : Real.log (f ![1, 3, 3]) + Real.log (f ![2/3, 2, 3]) ≤
      1/3 * Real.log (f ![0, 1, 1]) + 2/3 * Real.log (f ![1, 4, 4]) + Real.log (f ![1, 2, 3])) :
    H6Loop {x | 0 < f x} (fun x => Real.log (f x)) := by
  have hmem : ∀ x ∈ {x | 0 < f x}, ∀ y ∈ {x | 0 < f x}, 0 < f (x ⊓ y) ∧ 0 < f (x ⊔ y) := by
    intro x hx y hy
    have h1 : 0 < f (x ⊓ y) * f (x ⊔ y) := lt_of_lt_of_le (mul_pos hx hy) (hm x y)
    exact ⟨pos_of_mul_pos_left h1 (hf0 _), pos_of_mul_pos_right h1 (hf0 _)⟩
  refine ⟨H6_log_concaveOn hlc, fun x hx y hy => (hmem x hx y hy).1,
    fun x hx y hy => (hmem x hx y hy).2, fun x hx y hy => ?_, hE, hD, hr2, hr1, hA, hB, T1, T2⟩
  have hx' : 0 < f x := hx
  have hy' : 0 < f y := hy
  have h1 := Real.log_le_log (mul_pos hx' hy') (hm x y)
  rwa [Real.log_mul hx'.ne' hy'.ne',
    Real.log_mul (hmem x hx y hy).1.ne' (hmem x hx y hy).2.ne'] at h1

/-- No tent function satisfies the tight loop with positive growth constant. -/
theorem H6_tent_false {k : ℕ} (poles : Fin k → Space 3) (heights : Fin k → ℝ) (f : Density 3)
    (hf : f = tentDensity poles heights)
    (hm : IsMTP2 f) (hE : 0 < f ![0, 0, 0]) (hD : 0 < f ![1, 4, 4]) (hr2 : 0 < f ![0, 1, 2])
    (hr1 : 0 < f ![1, 2, 3]) (hA : 0 < f ![0, 1, 1]) (hB : 0 < f ![1, 3, 3])
    (T1 : Real.log (f ![0, 1, 1]) + Real.log (f ![1/3, 1, 2]) ≤
      2/3 * Real.log (f ![0, 0, 0]) + 1/3 * Real.log (f ![1, 3, 3]) + Real.log (f ![0, 1, 2]))
    (T2 : Real.log (f ![1, 3, 3]) + Real.log (f ![2/3, 2, 3]) ≤
      1/3 * Real.log (f ![0, 1, 1]) + 2/3 * Real.log (f ![1, 4, 4]) + Real.log (f ![1, 2, 3]))
    (hk : 0 < Real.log (f ![0, 1, 1]) - Real.log (f ![0, 0, 0]) +
      (Real.log (f ![1, 3, 3]) - Real.log (f ![1, 4, 4]))) : False := by
  have H := H6_loop_of_density (fun x => by rw [hf]; exact tentDensity_nonneg _ _ _)
    (fun x y t h0 h1 => by rw [hf]; exact tentDensity_logConcave _ _ _ _ _ h0 h1)
    hm hE hD hr2 hr1 hA hB T1 T2
  obtain ⟨C, hC⟩ := H6_tent_growth poles heights ![0, 1, 1] ![0, 0, 1] (by rw [← hf]; exact hA)
  obtain ⟨z, h1, h2, h3⟩ := H6_not_lipschitz H hk C
  have h4 := hC (z - 1) (by linarith)
  have e : (![0, 1, 1] : Space 3) + (z - 1) • ![0, 0, 1] = ![0, 1, z] := by
    funext i; fin_cases i <;> simp
  rw [e, ← hf] at h4
  have hz : 0 < f ![0, 1, z] :=
    (H6_conc H.conc H.A H.r2 (z - 1) (by linarith) (by linarith) (by
      intro i; fin_cases i <;> simp; ring)).1
  have h5 := Real.log_le_log hz h4
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  linarith

/-- Along a ray from any point the tent is at most its value there times `exp (C s)`. -/
lemma H6_tent_line {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ) (a v : Space d) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0,
      tentDensity poles heights (a + s • v) ≤ tentDensity poles heights a * Real.exp (C * s) := by
  rcases (tentDensity_nonneg poles heights a).eq_or_lt with ha | ha
  · have hcl : IsClosed ((fun c : Fin k → ℝ => ∑ i, c i • poles i) '' stdSimplex ℝ (Fin k)) :=
      ((isCompact_stdSimplex ℝ (Fin k)).image (by fun_prop)).isClosed
    have hna : a ∈ ((fun c : Fin k → ℝ => ∑ i, c i • poles i) '' stdSimplex ℝ (Fin k))ᶜ := by
      rintro ⟨c, ⟨h0, h1⟩, rfl⟩
      exact absurd (le_tentDensity_of_convex poles heights c h0 h1)
        (by simp only at ha; rw [← ha]; exact not_le.2 (Real.exp_pos _))
    have hc : Tendsto (fun s : ℝ => a + s • v) (𝓝[>] 0) (𝓝 a) := by
      have : Continuous fun s : ℝ => a + s • v := by fun_prop
      have h2 := this.tendsto 0
      simp only [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine ⟨0, ?_⟩
    filter_upwards [hc (hcl.isOpen_compl.mem_nhds hna)] with s hs
    rw [← ha, zero_mul]
    apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
    rintro r (rfl | ⟨c, h0, h1, hx, rfl⟩)
    · exact le_rfl
    · exact absurd ⟨c, ⟨h0, h1⟩, hx⟩ hs
  · obtain ⟨C, hC⟩ := H6_tent_growth poles heights a v ha
    exact ⟨C, by filter_upwards [self_mem_nhdsWithin] with s hs using hC s hs⟩

lemma H6_interior_sub {d : ℕ} {f g : Density d} (hf : Convex ℝ {x | 0 < f x})
    (hfg : f =ᵐ[volume] g) (hne : (interior {x | 0 < f x}).Nonempty) :
    interior {x | 0 < g x} ⊆ interior {x | 0 < f x} := by
  rw [← hf.interior_closure_eq_interior_of_nonempty_interior hne]
  refine interior_maximal ?_ isOpen_interior
  have ho : IsOpen (interior {x | 0 < g x} ∩ (closure {x | 0 < f x})ᶜ) :=
    isOpen_interior.inter isClosed_closure.isOpen_compl
  have hz : volume (interior {x | 0 < g x} ∩ (closure {x | 0 < f x})ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hfg)
    rintro x ⟨h1, h2⟩ h3
    have h4 : x ∈ {x | 0 < g x} := interior_subset h1
    rw [Set.mem_ofPred_eq] at h4
    exact h2 (subset_closure (by rw [← h3] at h4; exact h4))
  have he := (ho.measure_eq_zero_iff volume).1 hz
  intro x hx
  by_contra h
  have : x ∈ interior {x | 0 < g x} ∩ (closure {x | 0 < f x})ᶜ := ⟨hx, h⟩
  rw [he] at this
  exact this

lemma H6_interior_nonempty {d : ℕ} {f : Density d} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Convex ℝ {x | 0 < f x}) (hint : (∫ x, f x) = 1) :
    (interior {x | 0 < f x}).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 : volume {x | 0 < f x} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (hf.addHaar_frontier volume)
    exact ⟨subset_closure hx, by rw [h]; exact Set.notMem_empty x⟩
  have h2 : f =ᵐ[volume] 0 := by
    refine measure_mono_null (fun x hx => ?_) h1
    exact lt_of_le_of_ne (hf0 x) (Ne.symm hx)
  rw [integral_congr_ae h2] at hint
  simp at hint

/-- Two log-concave functions that agree almost everywhere agree at all points strictly between
a point of either support and a common interior point `p`. -/
lemma H6_eq_on_segments {d : ℕ} {f g : Density d} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hg : ConcaveOn ℝ {x | 0 < g x} (fun x => Real.log (g x)))
    (hfg : f =ᵐ[volume] g) (hint : (∫ x, f x) = 1) :
    ∃ p, 0 < f p ∧ 0 < g p ∧ ∀ x, (0 < f x ∨ 0 < g x) → ∀ s : ℝ, 0 < s → s ≤ 1 →
      f ((1 - s) • x + s • p) = g ((1 - s) • x + s • p) := by
  have n1 := H6_interior_nonempty hf0 hf.1 hint
  have n2 := H6_interior_nonempty hg0 hg.1 (by rw [← integral_congr_ae hfg]; exact hint)
  have s1 := H6_interior_sub hf.1 hfg n1
  have s2 := H6_interior_sub hg.1 hfg.symm n2
  have cont : ∀ {u : Density d}, ConcaveOn ℝ {x | 0 < u x} (fun x => Real.log (u x)) →
      ContinuousOn u (interior {x | 0 < u x}) := by
    intro u hu
    refine (hu.continuousOn_interior.rexp).congr fun x hx => ?_
    have hx' : x ∈ {x | 0 < u x} := interior_subset hx
    exact (Real.exp_log hx').symm
  have heq : Set.EqOn f g (interior {x | 0 < f x}) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hfg) isOpen_interior (cont hf)
      ((cont hg).mono s2)
  obtain ⟨p, hp⟩ := n1
  have hpf : p ∈ {x | 0 < f x} := interior_subset hp
  have hpg : p ∈ {x | 0 < g x} := interior_subset (s2 hp)
  refine ⟨p, hpf, hpg, ?_⟩
  rintro x (hx | hx) s h0 h1
  · exact heq (hf.1.combo_self_interior_mem_interior hx hp (by linarith) h0 (by ring))
  · exact heq (s1 (hg.1.combo_self_interior_mem_interior hx (s2 hp) (by linarith) h0 (by ring)))

lemma H6_tendsto_pow (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun s : ℝ => Real.rpow a (1 - s) * Real.rpow b s) (𝓝[>] 0) (𝓝 a) := by
  have h : Continuous fun s : ℝ => a ^ (1 - s) * b ^ s :=
    (Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl ha.ne').mul
      (Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl hb.ne')
  have h2 := h.tendsto 0
  simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h2
  exact h2.mono_left nhdsWithin_le_nhds

lemma H6_tendsto_exp (a C : ℝ) :
    Tendsto (fun s : ℝ => a * Real.exp (C * s)) (𝓝[>] 0) (𝓝 a) := by
  have h : Continuous fun s : ℝ => a * Real.exp (C * s) := by fun_prop
  have h2 := h.tendsto 0
  simp only [mul_zero, Real.exp_zero, mul_one] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- A log-concave MTP2 density that is almost everywhere a tent lies below the tent, and the tent
is itself a log-concave MTP2 density. -/
theorem H6_tent_regular {d k : ℕ} (poles : Fin k → Space d) (heights : Fin k → ℝ) {f : Density d}
    (hf : IsLogConcaveDensity f) (hm : IsMTP2 f) (hfT : f =ᵐ[volume] tentDensity poles heights) :
    IsLogConcaveDensity (tentDensity poles heights) ∧ IsMTP2 (tentDensity poles heights) ∧
      ∀ x, f x ≤ tentDensity poles heights x := by
  obtain ⟨hf0, hfi, hf1, hlc⟩ := hf
  set T := tentDensity poles heights with hT
  have hT0 : ∀ x, 0 ≤ T x := tentDensity_nonneg poles heights
  have hTlc : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (T x) t * Real.rpow (T y) (1 - t) ≤ T (t • x + (1 - t) • y) :=
    fun x y t h0 h1 => tentDensity_logConcave _ _ _ _ _ h0 h1
  obtain ⟨p, hp1, hp2, hp⟩ := H6_eq_on_segments hf0 hT0 (H6_log_concaveOn hlc)
    (H6_log_concaveOn hTlc) hfT hf1
  have hs01 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hline : ∀ x : Space d, ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0,
      T ((1 - s) • x + s • p) ≤ T x * Real.exp (C * s) := by
    intro x
    obtain ⟨C, hC⟩ := H6_tent_line poles heights x (p - x)
    refine ⟨C, ?_⟩
    filter_upwards [hC] with s hs
    have e : (1 - s) • x + s • p = x + s • (p - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [e]
    exact hs
  have hle : ∀ x, f x ≤ T x := by
    intro x
    rcases (hf0 x).eq_or_lt with hx | hx
    · rw [← hx]; exact hT0 x
    obtain ⟨C, hC⟩ := hline x
    refine le_of_tendsto_of_tendsto (H6_tendsto_pow (f x) (f p) hx hp1) (H6_tendsto_exp (T x) C) ?_
    filter_upwards [hC, hs01] with s h1 h2
    have h3 := hlc x p (1 - s) (by linarith [h2.2]) (by linarith [h2.1])
    rw [sub_sub_cancel, hp x (Or.inl hx) s h2.1 h2.2.le] at h3
    exact h3.trans h1
  refine ⟨⟨hT0, hfi.congr hfT, by rw [← integral_congr_ae hfT]; exact hf1, hTlc⟩, ?_, hle⟩
  intro x y
  rcases (hT0 x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul]; exact mul_nonneg (hT0 _) (hT0 _)
  rcases (hT0 y).eq_or_lt with hy | hy
  · rw [← hy, mul_zero]; exact mul_nonneg (hT0 _) (hT0 _)
  obtain ⟨C1, hC1⟩ := hline (x ⊓ y)
  obtain ⟨C2, hC2⟩ := hline (x ⊔ y)
  refine le_of_tendsto_of_tendsto
    ((H6_tendsto_pow (T x) (T p) hx hp2).mul (H6_tendsto_pow (T y) (T p) hy hp2))
    ((H6_tendsto_exp (T (x ⊓ y)) C1).mul (H6_tendsto_exp (T (x ⊔ y)) C2)) ?_
  filter_upwards [hC1, hC2, hs01] with s h1 h2 h3
  have k1 := hTlc x p (1 - s) (by linarith [h3.2]) (by linarith [h3.1])
  have k2 := hTlc y p (1 - s) (by linarith [h3.2]) (by linarith [h3.1])
  rw [sub_sub_cancel, ← hp x (Or.inr hx) s h3.1 h3.2.le] at k1
  rw [sub_sub_cancel, ← hp y (Or.inr hy) s h3.1 h3.2.le] at k2
  have hs' : (0 : ℝ) ≤ 1 - s := by linarith [h3.2]
  have e1 : ((1 - s) • x + s • p) ⊓ ((1 - s) • y + s • p) = (1 - s) • (x ⊓ y) + s • p := by
    funext i
    simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_min_of_nonneg _ _ hs', min_add_add_right]
  have e2 : ((1 - s) • x + s • p) ⊔ ((1 - s) • y + s • p) = (1 - s) • (x ⊔ y) + s • p := by
    funext i
    simp only [Pi.sup_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ hs', max_add_add_right]
  have k3 := hm ((1 - s) • x + s • p) ((1 - s) • y + s • p)
  rw [e1, e2] at k3
  have nn : ∀ q : Space d, 0 ≤ Real.rpow (T q) (1 - s) * Real.rpow (T p) s := fun q =>
    mul_nonneg (Real.rpow_nonneg (hT0 _) _) (Real.rpow_nonneg (hT0 _) _)
  exact (mul_le_mul k1 k2 (nn y) (hf0 _)).trans (k3.trans
    (mul_le_mul ((hle _).trans h1) ((hle _).trans h2) (hf0 _)
      (mul_nonneg (hT0 _) (Real.exp_pos _).le)))

lemma H3_convex_level {d : ℕ} {f : Density d} (hf0 : ∀ x, 0 ≤ f x)
    (hlc : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      f x ^ t * f y ^ (1 - t) ≤ f (t • x + (1 - t) • y)) (r : ℝ) :
    Convex ℝ {x | r < f x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    subst this; simpa using hx
  obtain rfl : b = 1 - a := by linarith
  refine lt_of_lt_of_le ?_ (hlc x y a ha' (by linarith))
  rcases lt_or_ge r 0 with hr | hr
  · exact lt_of_lt_of_le hr (mul_nonneg (Real.rpow_nonneg (hf0 _) _) (Real.rpow_nonneg (hf0 _) _))
  have hm : r < min (f x) (f y) := lt_min hx hy
  have hm0 : 0 < min (f x) (f y) := lt_of_le_of_lt hr hm
  calc r < min (f x) (f y) := hm
    _ = min (f x) (f y) ^ a * min (f x) (f y) ^ (1 - a) := by
      rw [← Real.rpow_add hm0]; simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm0.le (min_le_left _ _) ha'.le)
      (Real.rpow_le_rpow hm0.le (min_le_right _ _) hb'.le) (Real.rpow_nonneg hm0.le _)
      (Real.rpow_nonneg (hf0 _) _)

lemma H3_ae_continuousAt {d : ℕ} {f : Density d} (hf0 : ∀ x, 0 ≤ f x)
    (hlc : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      f x ^ t * f y ^ (1 - t) ≤ f (t • x + (1 - t) • y)) :
    ∀ᵐ x, ContinuousAt f x := by
  have h : ∀ q : ℚ, ∀ᵐ x, x ∉ frontier {x | (q : ℝ) < f x} := fun q =>
    measure_eq_zero_iff_ae_notMem.1 ((H3_convex_level hf0 hlc q).addHaar_frontier volume)
  filter_upwards [ae_all_iff.2 h] with x hx
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
    have h3 : x ∈ interior {x | (q : ℝ) < f x} := by
      by_contra h3
      exact hx q ⟨subset_closure h2, h3⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 h3] with y hy
    exact h1.trans hy
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
    have h3 : x ∉ closure {x | (q : ℝ) < f x} := fun h3 =>
      hx q ⟨h3, fun h4 => absurd (interior_subset h4) (not_lt.2 h1.le)⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h3] with y hy
    exact lt_of_le_of_lt (not_lt.1 fun h5 => hy (subset_closure h5)) h2

lemma H3_mass {d : ℕ} {g : Density d} (hg : IsLogConcaveDensity g) {p : Space d} {ρ m : ℝ}
    (hρ : 0 < ρ) (hm : 0 < m) (hlow : ∀ b ∈ Metric.ball p ρ, m ≤ g b) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (x : Space d) (hx : 0 < g x) :
    (1 - s) * Real.log (g x) + s * Real.log m + d * Real.log (2 * (s * ρ)) ≤ 0 := by
  set ε : ℝ := g x ^ (1 - s) * m ^ s with hε
  have hε0 : 0 < ε := mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hm _)
  have hsρ : 0 < s * ρ := mul_pos hs0 hρ
  set B := Metric.ball ((1 - s) • x + s • p) (s * ρ) with hB
  have hle : ∀ z ∈ B, ε ≤ g z := by
    intro z hz
    have hb : s⁻¹ • (z - (1 - s) • x) ∈ Metric.ball p ρ := by
      rw [mem_ball_iff_norm] at hz ⊢
      have e : s⁻¹ • (z - (1 - s) • x) - p = s⁻¹ • (z - ((1 - s) • x + s • p)) := by
        rw [← sub_sub, smul_sub s⁻¹ (z - (1 - s) • x), inv_smul_smul₀ hs0.ne']
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_lt_iff₀ hs0]
      exact hz
    have h4 := hg.2.2.2 x (s⁻¹ • (z - (1 - s) • x)) (1 - s) (by linarith) (by linarith)
    have h5 : (1 - s) • x + (1 - (1 - s)) • (s⁻¹ • (z - (1 - s) • x)) = z := by
      rw [sub_sub_cancel, smul_inv_smul₀ hs0.ne']; abel
    rw [h5, sub_sub_cancel] at h4
    refine le_trans ?_ h4
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le (hlow _ hb) hs0.le)
      (Real.rpow_nonneg hx.le _)
  have hvol : volume.real B = (2 * (s * ρ)) ^ d := by
    rw [measureReal_def, hB, Real.volume_pi_ball _ hsρ, ENNReal.toReal_ofReal (by positivity),
      Fintype.card_fin]
  have h1 : ε * (2 * (s * ρ)) ^ d ≤ 1 := by
    calc ε * (2 * (s * ρ)) ^ d = ∫ _ in B, ε := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in B, g z := setIntegral_mono_on
          (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne) hg.2.1.integrableOn
          Metric.isOpen_ball.measurableSet hle
      _ ≤ ∫ z, g z := setIntegral_le_integral hg.2.1 (Eventually.of_forall hg.1)
      _ = 1 := hg.2.2.1
  have h2 := Real.log_nonpos (by positivity) h1
  have h3 : 0 < 2 * (s * ρ) := by positivity
  rwa [Real.log_mul hε0.ne' (pow_pos h3 _).ne', Real.log_pow, hε,
    Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hm _).ne',
    Real.log_rpow hx, Real.log_rpow hm] at h2



lemma H7_scale {d : ℕ} {h : Density d} (c : ℝ) (hc : 0 < c) (h0 : ∀ x, 0 ≤ h x)
    (hi : Integrable h volume) (h1 : c * (∫ x, h x) = 1)
    (hl : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (h x) t * Real.rpow (h y) (1 - t) ≤ h (t • x + (1 - t) • y))
    (hm : IsMTP2 h) :
    IsLogConcaveDensity (fun x => c * h x) ∧ IsMTP2 (fun x => c * h x) := by
  refine ⟨⟨fun x => mul_nonneg hc.le (h0 x), hi.const_mul c, ?_, ?_⟩, ?_⟩
  · rw [integral_const_mul]; exact h1
  · intro x y t t0 t1
    have e : Real.rpow (c * h x) t * Real.rpow (c * h y) (1 - t)
        = c * (Real.rpow (h x) t * Real.rpow (h y) (1 - t)) := by
      simp only [Real.rpow_eq_pow]
      rw [Real.mul_rpow hc.le (h0 x), Real.mul_rpow hc.le (h0 y)]
      have : c ^ t * c ^ (1 - t) = c := by
        rw [← Real.rpow_add hc]; simp
      calc _ = (c ^ t * c ^ (1 - t)) * (h x ^ t * h y ^ (1 - t)) := by ring
        _ = _ := by rw [this]
    rw [e]
    exact mul_le_mul_of_nonneg_left (hl x y t t0 t1) hc.le
  · intro x y
    have := mul_le_mul_of_nonneg_left (hm x y) (mul_pos hc hc).le
    calc c * h x * (c * h y) = c * c * (h x * h y) := by ring
      _ ≤ _ := this
      _ = _ := by ring

lemma H7_pos_convex {d : ℕ} {h : Density d}
    (hl : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (h x) t * Real.rpow (h y) (1 - t) ≤ h (t • x + (1 - t) • y)) :
    Convex ℝ {x | 0 < h x} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  have hx' : 0 < h x := hx
  have hy' : 0 < h y := hy
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _))
    (hl x y a ha (by linarith))

lemma H7_int_pos {d n : ℕ} (X : Fin n → Space d)
    (hX : (interior (convexHull ℝ (Set.range X))).Nonempty) {h : Density d}
    (h0 : ∀ x, 0 ≤ h x) (hi : Integrable h volume)
    (hl : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (h x) t * Real.rpow (h y) (1 - t) ≤ h (t • x + (1 - t) • y))
    (hp : ∀ i, 0 < h (X i)) : 0 < ∫ x, h x := by
  rw [integral_pos_iff_support_of_nonneg h0 hi]
  have h1 : convexHull ℝ (Set.range X) ⊆ {x | 0 < h x} :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hp i) (H7_pos_convex hl)
  refine lt_of_lt_of_le (isOpen_interior.measure_pos volume hX) (measure_mono ?_)
  intro x hx
  have h2 : 0 < h x := h1 (interior_subset hx)
  exact h2.ne'

/-- The normalised geometric mean of two densities of the class is at least the geometric mean. -/
lemma H7_geom {d n : ℕ} (X : Fin n → Space d)
    (hX : (interior (convexHull ℝ (Set.range X))).Nonempty) {g1 g2 : Density d}
    (h1 : IsLogConcaveDensity g1) (m1 : IsMTP2 g1) (h2 : IsLogConcaveDensity g2) (m2 : IsMTP2 g2)
    (p1 : ∀ i, 0 < g1 (X i)) (p2 : ∀ i, 0 < g2 (X i)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    ∃ g, IsLogConcaveDensity g ∧ IsMTP2 g ∧ ∀ i, g1 (X i) ^ a * g2 (X i) ^ b ≤ g (X i) := by
  obtain ⟨z1, i1, e1, l1⟩ := h1
  obtain ⟨z2, i2, e2, l2⟩ := h2
  set h : Density d := fun x => g1 x ^ a * g2 x ^ b with hh
  have h0 : ∀ x, 0 ≤ h x := fun x => mul_nonneg (Real.rpow_nonneg (z1 x) _) (Real.rpow_nonneg (z2 x) _)
  have hle : ∀ x, h x ≤ a * g1 x + b * g2 x := fun x =>
    Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (z1 x) (z2 x) hab
  have hdom : Integrable (fun x => a * g1 x + b * g2 x) volume :=
    (i1.const_mul a).add (i2.const_mul b)
  have hi : Integrable h volume := by
    refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((i1.aestronglyMeasurable.aemeasurable.pow_const a).mul
        (i2.aestronglyMeasurable.aemeasurable.pow_const b)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (h0 x)]; exact hle x
  have hl : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (h x) t * Real.rpow (h y) (1 - t) ≤ h (t • x + (1 - t) • y) := by
    intro x y t t0 t1
    have k1 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (z1 x) _)
      (Real.rpow_nonneg (z1 y) _)) (l1 x y t t0 t1) ha.le
    have k2 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (z2 x) _)
      (Real.rpow_nonneg (z2 y) _)) (l2 x y t t0 t1) hb.le
    have k3 := mul_le_mul k1 k2 (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (z2 x) _)
      (Real.rpow_nonneg (z2 y) _)) _) (Real.rpow_nonneg (z1 _) _)
    refine le_trans (le_of_eq ?_) k3
    simp only [Real.rpow_eq_pow, hh]
    have r : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ∀ s : ℝ, (u ^ a * v ^ b) ^ s = (u ^ s) ^ a * (v ^ s) ^ b := by
      intro u v hu hv s
      rw [Real.mul_rpow (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _), ← Real.rpow_mul hu,
        ← Real.rpow_mul hv, ← Real.rpow_mul hu, ← Real.rpow_mul hv, mul_comm a s, mul_comm b s]
    rw [r _ _ (z1 x) (z2 x), r _ _ (z1 y) (z2 y),
      Real.mul_rpow (Real.rpow_nonneg (z1 x) _) (Real.rpow_nonneg (z1 y) _),
      Real.mul_rpow (Real.rpow_nonneg (z2 x) _) (Real.rpow_nonneg (z2 y) _)]
    ring
  have hm : IsMTP2 h := by
    intro x y
    have k1 := Real.rpow_le_rpow (mul_nonneg (z1 x) (z1 y)) (m1 x y) ha.le
    have k2 := Real.rpow_le_rpow (mul_nonneg (z2 x) (z2 y)) (m2 x y) hb.le
    have k3 := mul_le_mul k1 k2 (Real.rpow_nonneg (mul_nonneg (z2 x) (z2 y)) _)
      (Real.rpow_nonneg (mul_nonneg (z1 _) (z1 _)) _)
    rw [Real.mul_rpow (z1 _) (z1 _), Real.mul_rpow (z2 _) (z2 _), Real.mul_rpow (z1 _) (z1 _),
      Real.mul_rpow (z2 _) (z2 _)] at k3
    calc h x * h y = g1 x ^ a * g1 y ^ a * (g2 x ^ b * g2 y ^ b) := by simp only [hh]; ring
      _ ≤ _ := k3
      _ = _ := by simp only [hh]; ring
  have hp : ∀ i, 0 < h (X i) := fun i =>
    mul_pos (Real.rpow_pos_of_pos (p1 i) _) (Real.rpow_pos_of_pos (p2 i) _)
  have hI := H7_int_pos X hX h0 hi hl hp
  have hI1 : (∫ x, h x) ≤ 1 := by
    have := integral_mono hi hdom hle
    rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul,
      e1, e2] at this
    linarith
  obtain ⟨q1, q2⟩ := H7_scale (∫ x, h x)⁻¹ (inv_pos.2 hI) h0 hi (inv_mul_cancel₀ hI.ne') hl hm
  refine ⟨_, q1, q2, fun i => ?_⟩
  exact le_mul_of_one_le_left (hp i).le ((one_le_inv₀ hI).2 hI1)

/-- The weights from the minimality of `f`, against the competitors that are positive at all points. -/
theorem H7_weights {d n : ℕ} (hn : 0 < n) (X : Fin n → Space d)
    (hX : (interior (convexHull ℝ (Set.range X))).Nonempty) (f : Density d)
    (hf : IsLogConcaveDensity f) (hm : IsMTP2 f) (hpos : ∀ i, 0 < f (X i))
    (hmin : ∀ g : Density d, IsLogConcaveDensity g → IsMTP2 g → ∀ c : ℝ, 0 < c →
      (∀ i, f (X i) ≤ c * g (X i)) → 1 ≤ c) :
    ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
      ∀ g, IsLogConcaveDensity g → IsMTP2 g → (∀ i, 0 < g (X i)) →
        ∑ i, v i * Real.log (g (X i)) ≤ ∑ i, v i * Real.log (f (X i)) := by
  set L : Fin n → ℝ := fun i => Real.log (f (X i)) with hL
  set C : Set (Fin n → ℝ) := {y | ∃ g, IsLogConcaveDensity g ∧ IsMTP2 g ∧
    ∀ i, Real.exp (y i) ≤ g (X i)} with hC
  set O : Set (Fin n → ℝ) := {y | ∀ i, L i < y i} with hO
  have cO : Convex ℝ O := by
    intro x hx y hy a b ha hb hab i
    have h1 := hx i
    have h2 := hy i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this; linarith
    · have : b = 1 - a := by linarith
      subst this
      nlinarith
  have oO : IsOpen O := by
    have : O = ⋂ i, {y : Fin n → ℝ | L i < y i} := by ext y; simp [hO]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have cC : Convex ℝ C := by
    rw [convex_iff_forall_pos]
    rintro x ⟨g1, a1, b1, c1⟩ y ⟨g2, a2, b2, c2⟩ a b ha hb hab
    obtain ⟨g, r1, r2, r3⟩ := H7_geom X hX a1 b1 a2 b2 (fun i => (Real.exp_pos _).trans_le (c1 i))
      (fun i => (Real.exp_pos _).trans_le (c2 i)) a b ha hb hab
    refine ⟨g, r1, r2, fun i => le_trans ?_ (r3 i)⟩
    have e : Real.exp ((a • x + b • y) i) = Real.exp (x i) ^ a * Real.exp (y i) ^ b := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      simp [mul_comm]
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow (Real.exp_pos _).le (c1 i) ha.le)
      (Real.rpow_le_rpow (Real.exp_pos _).le (c2 i) hb.le) (Real.rpow_nonneg (Real.exp_pos _).le _)
      (Real.rpow_nonneg (a1.1 _) _)
  have hdis : Disjoint O C := by
    rw [Set.disjoint_left]
    rintro y hy ⟨g, a1, b1, c1⟩
    have hlt : ∀ i, f (X i) < g (X i) := fun i => by
      have h1 := Real.exp_lt_exp.2 (hy i)
      rw [hL] at h1
      simp only at h1
      rw [Real.exp_log (hpos i)] at h1
      exact h1.trans_le (c1 i)
    have hgp : ∀ i, 0 < g (X i) := fun i => (hpos i).trans (hlt i)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => f (X i) / g (X i))
      Finset.univ_nonempty
    have h1 := hmin g a1 b1 (f (X j) / g (X j)) (div_pos (hpos j) (hgp j)) fun i => by
      have := hj i (Finset.mem_univ i)
      rwa [div_le_iff₀ (hgp i)] at this
    rw [le_div_iff₀ (hgp j)] at h1
    linarith [hlt j]
  obtain ⟨φ, u, hφ1, hφ2⟩ := geometric_hahn_banach_open cO oO cC hdis
  have hLC : L ∈ C := ⟨f, hf, hm, fun i => by rw [hL]; simp only; rw [Real.exp_log (hpos i)]⟩
  have hdown : ∀ y ∈ C, ∀ z : Fin n → ℝ, (∀ i, z i ≤ y i) → z ∈ C := by
    rintro y ⟨g, a1, b1, c1⟩ z hz
    exact ⟨g, a1, b1, fun i => (Real.exp_le_exp.2 (hz i)).trans (c1 i)⟩
  have h1 : φ (fun _ => 1) < 0 := by
    have h2 := hφ1 (L + fun _ => 1) (fun i => by simp)
    rw [map_add] at h2
    linarith [hφ2 L hLC]
  have hLu : φ L ≤ u := by
    by_contra h
    push Not at h
    have hε : 0 < (φ L - u) / (-φ (fun _ => 1)) := div_pos (by linarith) (by linarith)
    have h2 := hφ1 (L + ((φ L - u) / (-φ (fun _ => 1))) • fun _ => 1) (fun i => by simpa using hε)
    rw [map_add, map_smul, smul_eq_mul, div_mul_eq_mul_div, div_neg, mul_div_assoc,
      div_self h1.ne] at h2
    linarith
  have hrep : ∀ y : Fin n → ℝ, φ y = ∑ i, y i * φ (Pi.single i 1) := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hsing : ∀ i, φ (Pi.single i 1) ≤ 0 := by
    intro i
    by_contra h
    push Not at h
    have h2 : ∀ s : ℝ, 0 ≤ s → u ≤ φ L - s * φ (Pi.single i 1) := by
      intro s hs
      have := hφ2 (L - s • Pi.single i 1) (hdown L hLC _ fun j => by
        have : 0 ≤ (s • (Pi.single i 1 : Fin n → ℝ)) j := by
          by_cases hj : j = i
          · subst hj; simpa using hs
          · simp [hj]
        simp only [Pi.sub_apply]
        linarith)
      rwa [map_sub, map_smul, smul_eq_mul] at this
    have h3 := h2 ((φ L - u + 1) / φ (Pi.single i 1)) (div_nonneg (by linarith [hφ2 L hLC]) h.le)
    rw [div_mul_cancel₀ _ h.ne'] at h3
    linarith
  set V : ℝ := -φ (fun _ => 1) with hV
  have hVp : 0 < V := by linarith
  have hVs : ∑ i, φ (Pi.single i 1) = -V := by
    have := hrep fun _ => 1
    simp only [one_mul] at this
    rw [← this, hV, neg_neg]
  refine ⟨fun i => -φ (Pi.single i 1) / V, fun i => div_nonneg (by linarith [hsing i]) hVp.le, ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_neg_distrib, hVs, neg_neg, div_self hVp.ne']
  · intro g hg hgm hgp
    have h2 := hφ2 (fun i => Real.log (g (X i))) ⟨g, hg, hgm, fun i => by
      simp only; rw [Real.exp_log (hgp i)]⟩
    have h3 := hLu.trans h2
    rw [hrep, hrep] at h3
    have e : ∀ y : Fin n → ℝ, ∑ i, -φ (Pi.single i 1) / V * y i
        = -(∑ i, y i * φ (Pi.single i 1)) / V := by
      intro y
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, e fun i => Real.log (f (X i))]
    exact div_le_div_of_nonneg_right (by linarith) hVp.le

lemma H7_bounded {d : ℕ} {g : Density d} (hg : IsLogConcaveDensity g) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, g x ≤ M := by
  have h1 := H3_ae_continuousAt hg.1 hg.2.2.2
  have h2 : ¬ g =ᵐ[volume] 0 := by
    intro h
    have := hg.2.2.1
    rw [integral_congr_ae h] at this
    simp at this
  have h3 : ∃ p, ContinuousAt g p ∧ g p ≠ 0 := by
    by_contra h
    push Not at h
    exact h2 (h1.mono fun x hx => h x hx)
  obtain ⟨p, hp, hp0⟩ := h3
  have hpp : 0 < g p := lt_of_le_of_ne (hg.1 p) (Ne.symm hp0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hp.eventually (lt_mem_nhds (half_lt_self hpp)))
  refine ⟨Real.exp (-(Real.log (g p / 2)) - 2 * (d * Real.log (2 * ((1 / 2) * ρ)))),
    Real.exp_pos _, fun x => ?_⟩
  rcases (hg.1 x).eq_or_lt with h0 | h0
  · rw [← h0]; exact (Real.exp_pos _).le
  have hm2 := H3_mass hg hρ (half_pos hpp) (fun b hb => (hball b hb).le)
    (s := 1 / 2) (by norm_num) (by norm_num) x h0
  rw [← Real.log_le_iff_le_exp h0]
  linarith

lemma H7_sup2 {ι : Type*} [Nonempty ι] (A B : ι → ℝ) (hA : BddAbove (Set.range A))
    (hB : BddAbove (Set.range B)) (F : ℝ × ℝ → ℝ) (hF : Continuous F) (Z : ℝ)
    (h : ∀ u v, F (A u, B v) ≤ Z) : F (⨆ u, A u, ⨆ v, B v) ≤ Z := by
  obtain ⟨a, -, ha, ha'⟩ := exists_seq_tendsto_sSup (Set.range_nonempty A) hA
  obtain ⟨b, -, hb, hb'⟩ := exists_seq_tendsto_sSup (Set.range_nonempty B) hB
  refine le_of_tendsto' ((hF.tendsto _).comp (ha.prodMk_nhds hb)) fun n => ?_
  obtain ⟨u, hu⟩ := ha' n
  obtain ⟨v, hv⟩ := hb' n
  simp only [Function.comp_apply]
  rw [← hu, ← hv]
  exact h u v

lemma H7_abs (a b c e : ℝ) :
    |a ⊓ b - c ⊓ e| + |a ⊔ b - c ⊔ e| ≤ |a - c| + |b - e| := by
  rcases le_total a b with h1 | h1 <;> rcases le_total c e with h2 | h2 <;>
    simp only [h1, h2, inf_of_le_left, inf_of_le_right, sup_of_le_left, sup_of_le_right] <;>
    rcases abs_cases (a - c) with h3 | h3 <;> rcases abs_cases (b - e) with h4 | h4 <;>
    rcases abs_cases (a - e) with h5 | h5 <;> rcases abs_cases (b - c) with h6 | h6 <;>
    linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- The supremal convolution of `g` with the kernel `exp (-k |x|)`. -/
noncomputable def H7conv {d : ℕ} (g : Density d) (k : ℝ) (x : Space d) : ℝ :=
  ⨆ y : Space d, g y * Real.exp (-(k * ∑ i, |x i - y i|))

lemma H7conv_facts {d : ℕ} {g : Density d} (hg : IsLogConcaveDensity g) (hm : IsMTP2 g) {M : ℝ}
    (hM0 : 0 < M) (hM : ∀ x, g x ≤ M) (k : ℝ) (hk : 0 ≤ k) :
    (∀ x : Space d, BddAbove (Set.range fun y : Space d => g y * Real.exp (-(k * ∑ i, |x i - y i|)))) ∧
    (∀ x, g x ≤ H7conv g k x) ∧ (∀ x, 0 < H7conv g k x) ∧ (∀ x, H7conv g k x ≤ M) ∧
    Measurable (H7conv g k) ∧ IsMTP2 (H7conv g k) ∧
    ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (H7conv g k x) t * Real.rpow (H7conv g k y) (1 - t)
        ≤ H7conv g k (t • x + (1 - t) • y) := by
  have hle1 : ∀ x y : Space d, Real.exp (-(k * ∑ i, |x i - y i|)) ≤ 1 := fun x y =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hleM : ∀ x y : Space d, g y * Real.exp (-(k * ∑ i, |x i - y i|)) ≤ M := fun x y =>
    (mul_le_of_le_one_right (hg.1 y) (hle1 x y)).trans (hM y)
  have hb : ∀ x : Space d,
      BddAbove (Set.range fun y : Space d => g y * Real.exp (-(k * ∑ i, |x i - y i|))) := by
    intro x
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hleM x y
  have hge : ∀ x y : Space d, g y * Real.exp (-(k * ∑ i, |x i - y i|)) ≤ H7conv g k x :=
    fun x y => le_ciSup (hb x) y
  have hp : ∃ p, 0 < g p := by
    by_contra h
    push Not at h
    have h2 : g = fun _ => 0 := funext fun x => le_antisymm (h x) (hg.1 x)
    have := hg.2.2.1
    rw [h2] at this
    simp at this
  obtain ⟨p, hp⟩ := hp
  have h0 : ∀ x, 0 < H7conv g k x := fun x =>
    (mul_pos hp (Real.exp_pos _)).trans_le (hge x p)
  refine ⟨hb, fun x => ?_, h0, fun x => ciSup_le (hleM x), ?_, ?_, ?_⟩
  · have := hge x x
    simpa using this
  · refine LowerSemicontinuous.measurable ?_
    refine lowerSemicontinuous_ciSup hb fun y => Continuous.lowerSemicontinuous ?_
    fun_prop
  · intro x y
    refine H7_sup2 _ _ (hb x) (hb y) (fun q => q.1 * q.2) (by fun_prop) _ fun u v => ?_
    refine le_trans ?_ (mul_le_mul (hge (x ⊓ y) (u ⊓ v)) (hge (x ⊔ y) (u ⊔ v))
      (mul_nonneg (hg.1 _) (Real.exp_pos _).le) (h0 _).le)
    have e1 : g u * Real.exp (-(k * ∑ i, |x i - u i|)) * (g v * Real.exp (-(k * ∑ i, |y i - v i|)))
        = g u * g v * Real.exp (-(k * ∑ i, |x i - u i|) + -(k * ∑ i, |y i - v i|)) := by
      rw [Real.exp_add]; ring
    have e2 : g (u ⊓ v) * Real.exp (-(k * ∑ i, |(x ⊓ y) i - (u ⊓ v) i|)) *
        (g (u ⊔ v) * Real.exp (-(k * ∑ i, |(x ⊔ y) i - (u ⊔ v) i|)))
        = g (u ⊓ v) * g (u ⊔ v) * Real.exp (-(k * ∑ i, |(x ⊓ y) i - (u ⊓ v) i|) +
          -(k * ∑ i, |(x ⊔ y) i - (u ⊔ v) i|)) := by
      rw [Real.exp_add]; ring
    simp only
    rw [e1, e2]
    refine mul_le_mul (hm u v) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (mul_nonneg (hg.1 _) (hg.1 _))
    have h3 : ∑ i, |(x ⊓ y) i - (u ⊓ v) i| + ∑ i, |(x ⊔ y) i - (u ⊔ v) i|
        ≤ ∑ i, |x i - u i| + ∑ i, |y i - v i| := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => H7_abs _ _ _ _
    have h4 := mul_le_mul_of_nonneg_left h3 hk
    rw [mul_add, mul_add] at h4
    linarith
  · intro x y t t0 t1
    have t1' : 0 < 1 - t := by linarith
    refine H7_sup2 _ _ (hb x) (hb y) (fun q => Real.rpow q.1 t * Real.rpow q.2 (1 - t))
      (((Real.continuous_rpow_const t0.le).comp continuous_fst).mul
        ((Real.continuous_rpow_const t1'.le).comp continuous_snd)) _ fun u v => ?_
    refine le_trans ?_ (hge (t • x + (1 - t) • y) (t • u + (1 - t) • v))
    simp only [Real.rpow_eq_pow]
    rw [Real.mul_rpow (hg.1 _) (Real.exp_pos _).le, Real.mul_rpow (hg.1 _) (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    have e1 : ∀ a b c e : ℝ, a * Real.exp b * (c * Real.exp e) = a * c * Real.exp (b + e) := by
      intro a b c e; rw [Real.exp_add]; ring
    rw [e1]
    refine mul_le_mul (hg.2.2.2 u v t t0 t1) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hg.1 _)
    have h3 : ∑ i, |(t • x + (1 - t) • y) i - (t • u + (1 - t) • v) i|
        ≤ t * ∑ i, |x i - u i| + (1 - t) * ∑ i, |y i - v i| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have e : (t • x + (1 - t) • y) i - (t • u + (1 - t) • v) i
          = t * (x i - u i) + (1 - t) * (y i - v i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos t0, abs_of_pos t1']
    have h4 := mul_le_mul_of_nonneg_left h3 hk
    nlinarith

lemma H7conv_tendsto {d : ℕ} {g : Density d} (hg : IsLogConcaveDensity g) (hm : IsMTP2 g) {M : ℝ}
    (hM0 : 0 < M) (hM : ∀ x, g x ≤ M) (x : Space d) (hx : ContinuousAt g x) :
    Tendsto (fun k : ℕ => H7conv g k x) atTop (𝓝 (g x)) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
    ha.trans_le ((H7conv_facts hg hm hM0 hM k (Nat.cast_nonneg k)).2.1 x), fun a ha => ?_⟩
  obtain ⟨a', h1, h2⟩ := exists_between ha
  have ha0 : 0 < a' := (hg.1 x).trans_lt h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hx.eventually (gt_mem_nhds h1))
  have h3 : Tendsto (fun k : ℕ => M * Real.exp (-((k : ℝ) * δ))) atTop (𝓝 (M * 0)) := by
    refine Tendsto.const_mul M ?_
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds ha0)] with k hk
  refine lt_of_le_of_lt (ciSup_le fun y => ?_) h2
  by_cases hy : y ∈ Metric.ball x δ
  · refine (mul_le_of_le_one_right (hg.1 y) ?_).trans (hball y hy).le
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg k)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  · refine le_trans ?_ hk.le
    refine mul_le_mul (hM y) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le hM0.le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    rw [Metric.mem_ball, not_lt] at hy
    refine hy.trans ?_
    rw [dist_comm]
    refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
    rw [Real.dist_eq]
    exact Finset.single_le_sum (f := fun i => |x i - y i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)

/-- Every density of the class is almost dominated, at finitely many points, by one that is
positive there. -/
lemma H7_approx {d n : ℕ} (X : Fin n → Space d) {g : Density d} (hg : IsLogConcaveDensity g)
    (hm : IsMTP2 g) (ε : ℝ) (hε : 0 < ε) :
    ∃ g', IsLogConcaveDensity g' ∧ IsMTP2 g' ∧ (∀ i, 0 < g' (X i)) ∧
      ∀ i, Real.exp (-ε) * g (X i) ≤ g' (X i) := by
  obtain ⟨M, hM0, hM⟩ := H7_bounded hg
  set R : ℝ := 1 + ∑ i, ‖X i‖ with hR
  have hR0 : 0 < R := by
    have : 0 ≤ ∑ i, ‖X i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set D : Set (Space d) := Metric.closedBall 0 R with hD
  have hXD : ∀ i, X i ∈ D := by
    intro i
    rw [hD, mem_closedBall_zero_iff]
    have := Finset.single_le_sum (f := fun i => ‖X i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDf : volume D < ⊤ := measure_closedBall_lt_top
  have hDl : ∀ x ∈ D, ∀ y ∈ D, x ⊓ y ∈ D ∧ x ⊔ y ∈ D := by
    intro x hx y hy
    rw [hD, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0.le] at hx hy
    constructor <;> rw [hD, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0.le] <;> intro i
    · rcases le_total (x i) (y i) with h | h
      · simpa [h] using hx i
      · simpa [h] using hy i
    · rcases le_total (x i) (y i) with h | h
      · simpa [h] using hy i
      · simpa [h] using hx i
  have hlim : Tendsto (fun k : ℕ => ∫ x in D, H7conv g k x) atTop (𝓝 (∫ x in D, g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact (H7conv_facts hg hm hM0 hM k (Nat.cast_nonneg k)).2.2.2.2.1.aestronglyMeasurable
    · exact integrableOn_const hDf.ne
    · refine Eventually.of_forall fun x => ?_
      have hh := H7conv_facts hg hm hM0 hM k (Nat.cast_nonneg k)
      rw [Real.norm_of_nonneg (hh.2.2.1 x).le]
      exact hh.2.2.2.1 x
    · exact ae_restrict_of_ae ((H3_ae_continuousAt hg.1 hg.2.2.2).mono fun x hx =>
        H7conv_tendsto hg hm hM0 hM x hx)
  have hle : ∫ x in D, g x ≤ 1 :=
    (setIntegral_le_integral hg.2.1 (Eventually.of_forall hg.1)).trans_eq hg.2.2.1
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (hle.trans_lt (Real.one_lt_exp_iff.2 hε)))).exists
  obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := H7conv_facts hg hm hM0 hM k (Nat.cast_nonneg k)
  set G := H7conv g k with hG
  set h : Density d := D.indicator G with hh
  have h0 : ∀ x, 0 ≤ h x := Set.indicator_nonneg fun x _ => (c2 x).le
  have hi : Integrable h volume := by
    rw [hh, integrable_indicator_iff hDm]
    refine Measure.integrableOn_of_bounded (M := M) hDf.ne c4.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (c2 x).le]
    exact c3 x
  have hin : ∀ x ∈ D, h x = G x := fun x hx => Set.indicator_of_mem hx _
  have hout : ∀ x, x ∉ D → h x = 0 := fun x hx => Set.indicator_of_notMem hx _
  have hI : (∫ x, h x) = ∫ x in D, G x := integral_indicator hDm
  have hIp : 0 < ∫ x, h x := by
    rw [integral_pos_iff_support_of_nonneg h0 hi]
    refine lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hR0⟩)
      (measure_mono ?_)
    intro x hx
    have := hin x (Metric.ball_subset_closedBall hx)
    rw [Function.mem_support, this]
    exact (c2 x).ne'
  have hl : ∀ (x y : Space d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (h x) t * Real.rpow (h y) (1 - t) ≤ h (t • x + (1 - t) • y) := by
    intro x y t t0 t1
    have t1' : 0 < 1 - t := by linarith
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · rw [hin x hx, hin y hy, hin _ (convex_closedBall 0 R hx hy t0.le t1'.le (by ring))]
        exact c6 x y t t0 t1
      · rw [hout y hy, Real.rpow_eq_pow 0, Real.zero_rpow t1'.ne', mul_zero]
        exact h0 _
    · rw [hout x hx, Real.rpow_eq_pow 0, Real.zero_rpow t0.ne', zero_mul]
      exact h0 _
  have hmt : IsMTP2 h := by
    intro x y
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · rw [hin x hx, hin y hy, hin _ (hDl x hx y hy).1, hin _ (hDl x hx y hy).2]
        exact c5 x y
      · rw [hout y hy, mul_zero]
        exact mul_nonneg (h0 _) (h0 _)
    · rw [hout x hx, zero_mul]
      exact mul_nonneg (h0 _) (h0 _)
  obtain ⟨q1, q2⟩ := H7_scale (∫ x, h x)⁻¹ (inv_pos.2 hIp) h0 hi (inv_mul_cancel₀ hIp.ne') hl hmt
  refine ⟨_, q1, q2, fun i => ?_, fun i => ?_⟩
  · simp only [hin _ (hXD i)]
    exact mul_pos (inv_pos.2 hIp) (c2 _)
  · simp only [hin _ (hXD i)]
    refine mul_le_mul ?_ (c1 _) (hg.1 _) (inv_pos.2 hIp).le
    rw [Real.exp_neg]
    refine inv_anti₀ hIp ?_
    rw [hI]
    exact hk.le

/-- Step S3: a density of the class such that no other one exceeds it by a constant factor above
one at all the points maximises a weighted likelihood of a sub-sample with positive weights. -/
theorem weights_of_min {d n : ℕ} (hn : 0 < n) (X : Fin n → Space d)
    (hX : (interior (convexHull ℝ (Set.range X))).Nonempty) (f : Density d)
    (hf : IsLogConcaveDensity f) (hm : IsMTP2 f) (hpos : ∀ i, 0 < f (X i))
    (hmin : ∀ g : Density d, IsLogConcaveDensity g → IsMTP2 g → ∀ c : ℝ, 0 < c →
      (∀ i, f (X i) ≤ c * g (X i)) → 1 ≤ c) :
    ∃ (m : ℕ) (Y : Fin m → Space d) (w : Fin m → ℝ), (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ g, IsLogConcaveDensity g → IsMTP2 g → likelihood Y w g ≤ likelihood Y w f := by
  obtain ⟨v, v0, v1, hv⟩ := H7_weights hn X hX f hf hm hpos hmin
  set S : Finset (Fin n) := Finset.univ.filter fun i => 0 < v i with hS
  have hsum : ∀ F : Fin n → ℝ, (∀ i, v i = 0 → F i = 0) →
      ∑ j, F (S.equivFin.symm j) = ∑ i, F i := by
    intro F hF
    rw [Equiv.sum_comp S.equivFin.symm (fun i : S => F i), Finset.sum_coe_sort S F]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hF i ?_
    have : ¬ 0 < v i := by simpa [hS] using hi
    exact le_antisymm (not_lt.1 this) (v0 i)
  have hSp : ∀ j, 0 < v (S.equivFin.symm j) := by
    intro j
    exact (Finset.mem_filter.1 (S.equivFin.symm j).2).2
  have hlik : ∀ g : Density d, (∀ j, 0 < g (X (S.equivFin.symm j))) →
      likelihood (fun j => X (S.equivFin.symm j)) (fun j => v (S.equivFin.symm j)) g
        = Real.exp (∑ i, v i * Real.log (g (X i))) := by
    intro g hg
    rw [← hsum (fun i => v i * Real.log (g (X i))) (fun i hi => by simp [hi]), Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (hg j), mul_comm]
  refine ⟨S.card, fun j => X (S.equivFin.symm j), fun j => v (S.equivFin.symm j), hSp, ?_, ?_⟩
  · rw [hsum v fun i hi => hi, v1]
  · intro g hg hgm
    by_cases hz : ∃ j, g (X (S.equivFin.symm j)) = 0
    · obtain ⟨j, hj⟩ := hz
      have : likelihood (fun j => X (S.equivFin.symm j)) (fun j => v (S.equivFin.symm j)) g = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by
          simp only [hj]; exact Real.zero_rpow (hSp j).ne')
      rw [this]
      exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hf.1 _) _
    · push Not at hz
      have hgp : ∀ j, 0 < g (X (S.equivFin.symm j)) := fun j =>
        lt_of_le_of_ne (hg.1 _) (Ne.symm (hz j))
      rw [hlik g hgp, hlik f fun j => hpos _]
      refine Real.exp_le_exp.2 (le_of_forall_pos_le_add fun ε hε => ?_)
      obtain ⟨g', a1, a2, a3, a4⟩ := H7_approx X hg hgm ε hε
      have h1 := hv g' a1 a2 a3
      have h2 : ∑ i, v i * (Real.log (g (X i)) - ε) ≤ ∑ i, v i * Real.log (g' (X i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases (v0 i).eq_or_lt with h | h
        · rw [← h]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (v0 i)
          have hi : i ∈ S := by simpa [hS] using h
          have h3 := hgp (S.equivFin ⟨i, hi⟩)
          rw [Equiv.symm_apply_apply] at h3
          have h4 := Real.log_le_log (mul_pos (Real.exp_pos _) h3) (a4 i)
          rw [Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp] at h4
          linarith
      simp only [mul_sub, Finset.sum_sub_distrib] at h2
      rw [← Finset.sum_mul, v1, one_mul] at h2
      linarith

/-- The eight sample points of the counterexample. -/
noncomputable def H7pts : Fin 8 → Space 3 :=
  ![![0, 0, 0], ![1, 4, 4], ![0, 1, 2], ![1, 2, 3], ![0, 1, 1], ![1, 3, 3], ![1/2, 1, 2],
    ![1/2, 2, 3]]

lemma H7pts_interior : (interior (convexHull ℝ (Set.range H7pts))).Nonempty := by
  have hmem : ∀ a b c e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e → a + b + c + e = 1 →
      (![e, b + c + 3 * e, b + 2 * c + 3 * e] : Space 3) ∈ convexHull ℝ (Set.range H7pts) := by
    intro a b c e ha hb hc he hs
    have h1 := (convex_convexHull ℝ (Set.range H7pts)).sum_mem (t := Finset.univ)
      (w := ![a, b, c, e]) (z := ![H7pts 0, H7pts 4, H7pts 2, H7pts 5])
      (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_four, hs])
      (by
        intro i _
        fin_cases i
        exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨4, rfl⟩,
          subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨5, rfl⟩])
    convert h1 using 1
    funext i
    fin_cases i <;> simp [Fin.sum_univ_four, H7pts] <;> ring
  have o1 : IsOpen {x : Space 3 | 0 < x 0} := isOpen_lt (by fun_prop) (by fun_prop)
  have o2 : IsOpen {x : Space 3 | 0 < 2 * x 1 - x 2 - 3 * x 0} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have o3 : IsOpen {x : Space 3 | 0 < x 2 - x 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have o4 : IsOpen {x : Space 3 | x 1 - 2 * x 0 < 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have ho : IsOpen {x : Space 3 | 0 < x 0 ∧ 0 < 2 * x 1 - x 2 - 3 * x 0 ∧ 0 < x 2 - x 1 ∧
      x 1 - 2 * x 0 < 1} := o1.inter (o2.inter (o3.inter o4))
  refine ⟨![1/4, 5/4, 3/2], interior_maximal ?_ ho ?_⟩
  · rintro x ⟨h1, h2, h3, h4⟩
    have := hmem (1 - (x 1 - 2 * x 0)) (2 * x 1 - x 2 - 3 * x 0) (x 2 - x 1) (x 0)
      (by linarith) h2.le h3.le h1.le (by ring)
    convert this using 1
    funext i
    fin_cases i <;> simp <;> ring
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

lemma H7_comb (i j k l : Fin 8) (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hs : a + b + c + e = 1) (p : Space 3)
    (h0 : a * H7pts i 0 + b * H7pts j 0 + c * H7pts k 0 + e * H7pts l 0 = p 0)
    (h1 : a * H7pts i 1 + b * H7pts j 1 + c * H7pts k 1 + e * H7pts l 1 = p 1)
    (h2 : a * H7pts i 2 + b * H7pts j 2 + c * H7pts k 2 + e * H7pts l 2 = p 2) :
    p ∈ convexHull ℝ (Set.range H7pts) := by
  have hq : ∀ i, H7pts i ∈ convexHull ℝ (Set.range H7pts) := fun i =>
    subset_convexHull ℝ _ ⟨i, rfl⟩
  have h3 := (convex_convexHull ℝ (Set.range H7pts)).sum_mem (t := Finset.univ)
    (w := ![a, b, c, e]) (z := ![H7pts i, H7pts j, H7pts k, H7pts l])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_four, hs])
    (by intro i _; fin_cases i <;> exact hq _)
  convert h3 using 1
  funext m
  fin_cases m
  · simpa [Fin.sum_univ_four] using h0.symm
  · simpa [Fin.sum_univ_four] using h1.symm
  · simpa [Fin.sum_univ_four] using h2.symm

lemma H7_tet0 (x y z : ℝ) (h0 : 0 ≤ 1 - x) (h1 : 0 ≤ -y + z) (h2 : 0 ≤ -3*x + z) (h3 : 0 ≤ 4*x + y - 2*z) :
    (![x, y, z] : Space 3) ∈ convexHull ℝ (Set.range H7pts) :=
  H7_comb 0 3 1 5 _ _ _ _ h0 h1 h2 h3 (by ring) _
    (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring)

lemma H7_tet1 (x y z : ℝ) (h0 : 0 ≤ 3*x - y + 1) (h1 : 0 ≤ -4*x + 2*y - z) (h2 : 0 ≤ -y + z) (h3 : 0 ≤ x) :
    (![x, y, z] : Space 3) ∈ convexHull ℝ (Set.range H7pts) :=
  H7_comb 0 4 2 1 _ _ _ _ h0 h1 h2 h3 (by ring) _
    (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring)

lemma H7_tet2 (x y z : ℝ) (h0 : 0 ≤ y - z + 1) (h1 : 0 ≤ -2*x - y + z) (h2 : 0 ≤ 2*x - 2*y + z) (h3 : 0 ≤ 2*y - z) :
    (![x, y, z] : Space 3) ∈ convexHull ℝ (Set.range H7pts) :=
  H7_comb 0 2 6 7 _ _ _ _ h0 h1 h2 h3 (by ring) _
    (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring)

lemma H7_tet3 (x y z : ℝ) (h0 : 0 ≤ y - z + 1) (h1 : 0 ≤ 2*x + y - z) (h2 : 0 ≤ -3*y + 2*z) (h3 : 0 ≤ -2*x + y) :
    (![x, y, z] : Space 3) ∈ convexHull ℝ (Set.range H7pts) :=
  H7_comb 0 3 6 7 _ _ _ _ h0 h1 h2 h3 (by ring) _
    (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring)

lemma H7_tet4 (x y z : ℝ) (h0 : 0 ≤ x - z/2 + 1) (h1 : 0 ≤ -4*x + y) (h2 : 0 ≤ -x + y - z/2) (h3 : 0 ≤ 4*x - 2*y + z) :
    (![x, y, z] : Space 3) ∈ convexHull ℝ (Set.range H7pts) :=
  H7_comb 0 2 1 7 _ _ _ _ h0 h1 h2 h3 (by ring) _
    (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring)

lemma H7_tet5 (x y z : ℝ) (h0 : 0 ≤ y/4 - z/2 + 1) (h1 : 0 ≤ 2*x - y/2) (h2 : 0 ≤ 3*y/4 - z/2) (h3 : 0 ≤ -2*x - y/2 + z) :
    (![x, y, z] : Space 3) ∈ convexHull ℝ (Set.range H7pts) :=
  H7_comb 0 3 1 7 _ _ _ _ h0 h1 h2 h3 (by ring) _
    (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring) (by simp [H7pts] <;> ring)

/-- The support of the counterexample. -/
def H7K : Set (Space 3) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 2 * x 0 ≤ x 1 ∧ x 1 ≤ 1 + 3 * x 0 ∧ x 1 ≤ x 2 ∧
  x 2 ≤ x 1 + 1 ∧ 3 * x 0 ≤ x 2 ∧ x 2 ≤ 2 + 2 * x 0 ∧ x 2 ≤ 2 * x 1 ∧ 2 * x 2 ≤ x 1 + 4}

lemma H7K_sub (x y z : ℝ) (h1 : 0 ≤ x) (h2 : x ≤ 1) (h3 : 2 * x ≤ y) (h4 : y ≤ 1 + 3 * x)
    (h5 : y ≤ z) (h6 : z ≤ y + 1) (h7 : 3 * x ≤ z) (h8 : z ≤ 2 + 2 * x) (h9 : z ≤ 2 * y)
    (h10 : 2 * z ≤ y + 4) : (![x, y, z] : Space 3) ∈ convexHull ℝ (Set.range H7pts) := by
  rcases le_total 0 (4*x + y - 2*z) with h | h
  · exact H7_tet0 x y z (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases le_total 0 (-4*x + 2*y - z) with h | h
    · exact H7_tet1 x y z (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases le_total 0 (-2*x - y + z) with h | h
      · rcases le_total 0 (2*x - 2*y + z) with h | h
        · exact H7_tet2 x y z (by linarith) (by linarith) (by linarith) (by linarith)
        · exact H7_tet4 x y z (by linarith) (by linarith) (by linarith) (by linarith)
      · rcases le_total 0 (-3*y + 2*z) with h | h
        · exact H7_tet3 x y z (by linarith) (by linarith) (by linarith) (by linarith)
        · rcases le_total 0 (-4*x + y) with h | h
          · exact H7_tet4 x y z (by linarith) (by linarith) (by linarith) (by linarith)
          · exact H7_tet5 x y z (by linarith) (by linarith) (by linarith) (by linarith)

lemma H7K_convex : Convex ℝ H7K := by
  rintro x ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ y ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
    a b ha hb hab
  have k : ∀ {p q r s : ℝ}, p ≤ q → r ≤ s → 0 ≤ a * (q - p) + b * (s - r) := fun h1 h2 =>
    add_nonneg (mul_nonneg ha (sub_nonneg.2 h1)) (mul_nonneg hb (sub_nonneg.2 h2))
  simp only [H7K, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [k a1 b1]
  · linarith [k a2 b2]
  · linarith [k a3 b3]
  · linarith [k a4 b4]
  · linarith [k a5 b5]
  · linarith [k a6 b6]
  · linarith [k a7 b7]
  · linarith [k a8 b8]
  · linarith [k a9 b9]
  · linarith [k a10 b10]

lemma H7pts_mem (i : Fin 8) : H7pts i ∈ H7K := by
  fin_cases i <;> simp [H7K, H7pts] <;> norm_num

lemma H7K_eq : H7K = convexHull ℝ (Set.range H7pts) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (by rintro _ ⟨i, rfl⟩; exact H7pts_mem i) H7K_convex)
  rintro x ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  have h := H7K_sub (x 0) (x 1) (x 2) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- The inequalities of the convex sublattice, in coordinates. -/
def K3 (x y z : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 2 * x ≤ y ∧ y ≤ 1 + 3 * x ∧ y ≤ z ∧ z ≤ y + 1 ∧ 3 * x ≤ z ∧ z ≤ 2 + 2 * x ∧
    z ≤ 2 * y ∧ 2 * z ≤ y + 4

/-- The convex sublattice generated by the eight points. -/
def K8 : Set (Space 3) := {v | K3 (v 0) (v 1) (v 2)}

/-- The scales, shifted by one: `t8 (n + 1) = 3 ^ (-n)`. -/
noncomputable def t8 (n : ℕ) : ℝ := 3 * (1 / 3) ^ n

noncomputable def Q1 (a t x y z : ℝ) : ℝ := (a - 5 / 2 - t / 2) * (z - y) + (1 + t) * y - 2 * x
noncomputable def Q2 (a t y z : ℝ) : ℝ := (a - 5 / 2 - t / 2) * (z - y) + 1 + t
noncomputable def Q3 (a t x y z : ℝ) : ℝ :=
  (a - 5 / 2 - t / 2) * (z - y) + 2 * x - (1 + t) * z + 2 + 4 * t

noncomputable def R3 (a t x y z : ℝ) : ℝ := min (min (Q1 a t x y z) (Q2 a t y z)) (Q3 a t x y z)

noncomputable def psi3 (x y z : ℝ) : ℝ := ⨅ n : ℕ, R3 n (t8 n) x y z

/-- The exponent of the counterexample. -/
noncomputable def psi8 (v : Space 3) : ℝ := psi3 (v 0) (v 1) (v 2)

/-- The admissible pairs of index and scale. -/
def Adm (a t : ℝ) : Prop := ∃ n : ℕ, a = n ∧ t = t8 n

lemma t8_pos (n : ℕ) : 0 < t8 n := by unfold t8; positivity

lemma t8_succ (n : ℕ) : t8 (n + 1) = t8 n / 3 := by unfold t8; ring

lemma t8_add (n k : ℕ) : t8 (n + k) ≤ t8 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := t8_pos (n + k)
    rw [← add_assoc, t8_succ]
    linarith

lemma Adm.pos {a t : ℝ} (h : Adm a t) : 0 < t := by
  obtain ⟨n, -, rfl⟩ := h
  exact t8_pos n

lemma Adm.nonneg {a t : ℝ} (h : Adm a t) : 0 ≤ a := by
  obtain ⟨n, rfl, -⟩ := h
  positivity

lemma Adm.le {a t : ℝ} (h : Adm a t) : t ≤ 3 := by
  obtain ⟨n, -, rfl⟩ := h
  have := t8_add 0 n
  have e : t8 0 = 3 := by norm_num [t8]
  rw [zero_add, e] at this
  exact this

lemma Adm.up {a t : ℝ} (h : Adm a t) : Adm (a + 1) (t / 3) := by
  obtain ⟨n, rfl, rfl⟩ := h
  exact ⟨n + 1, by push_cast; ring, (t8_succ n).symm⟩

lemma Adm.down {a t : ℝ} (h : Adm a t) (h1 : 1 ≤ a) : Adm (a - 1) (3 * t) := by
  obtain ⟨n, rfl, rfl⟩ := h
  cases n with
  | zero => norm_num at h1
  | succ n => exact ⟨n, by push_cast; ring, by rw [t8_succ]; ring⟩

lemma Adm.lt_aux {m n : ℕ} (h : m < n) : (m : ℝ) + 1 ≤ n ∧ t8 n ≤ t8 m / 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], ?_⟩
  have := t8_add (m + 1) k
  rw [t8_succ] at this
  have e : m + k + 1 = m + 1 + k := by ring
  rw [e]
  exact this

lemma Adm.tri {a t b s : ℝ} (h : Adm a t) (h' : Adm b s) :
    (a + 1 ≤ b ∧ s ≤ t / 3) ∨ (a = b ∧ t = s) ∨ (b + 1 ≤ a ∧ t ≤ s / 3) := by
  obtain ⟨m, rfl, rfl⟩ := h
  obtain ⟨n, rfl, rfl⟩ := h'
  rcases lt_trichotomy m n with h | h | h
  · exact Or.inl (Adm.lt_aux h)
  · exact Or.inr (Or.inl ⟨by rw [h], by rw [h]⟩)
  · exact Or.inr (Or.inr (Adm.lt_aux h))

lemma R3_lower {a t x y z : ℝ} (h : Adm a t) (hK : K3 x y z) : -4 ≤ R3 a t x y z := by
  have h1 := h.pos
  have h2 := h.nonneg
  have h3 := h.le
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hK
  have e : -4 ≤ (a - 5 / 2 - t / 2) * (z - y) := by
    have := mul_nonneg h2 (sub_nonneg.2 k5)
    have := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 k5)
    linarith
  refine le_min (le_min ?_ ?_) ?_
  · unfold Q1
    have := mul_nonneg h1.le (by linarith : 0 ≤ y)
    linarith
  · unfold Q2
    linarith
  · unfold Q3
    have := mul_nonneg h1.le (by linarith : 0 ≤ 4 - z)
    linarith

lemma R3_bdd {x y z : ℝ} (hK : K3 x y z) : BddBelow (Set.range fun n : ℕ => R3 n (t8 n) x y z) :=
  ⟨-4, by rintro _ ⟨n, rfl⟩; exact R3_lower ⟨n, rfl, rfl⟩ hK⟩

lemma psi3_le {a t x y z : ℝ} (h : Adm a t) (hK : K3 x y z) : psi3 x y z ≤ R3 a t x y z := by
  obtain ⟨n, rfl, rfl⟩ := h
  exact ciInf_le (R3_bdd hK) n

lemma psi3_le1 {a t x y z : ℝ} (h : Adm a t) (hK : K3 x y z) : psi3 x y z ≤ Q1 a t x y z :=
  (psi3_le h hK).trans ((min_le_left _ _).trans (min_le_left _ _))

lemma psi3_le2 {a t x y z : ℝ} (h : Adm a t) (hK : K3 x y z) : psi3 x y z ≤ Q2 a t y z :=
  (psi3_le h hK).trans ((min_le_left _ _).trans (min_le_right _ _))

lemma psi3_le3 {a t x y z : ℝ} (h : Adm a t) (hK : K3 x y z) : psi3 x y z ≤ Q3 a t x y z :=
  (psi3_le h hK).trans (min_le_right _ _)

/-- The piece of index zero is redundant on `K`, by the three inequalities of `K` with slope. -/
lemma R3_zero {x y z : ℝ} (hK : K3 x y z) : R3 1 1 x y z ≤ R3 0 3 x y z := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hK
  unfold R3
  refine min_le_min (min_le_min ?_ ?_) ?_
  · unfold Q1; linarith
  · unfold Q2; linarith
  · unfold Q3; linarith

lemma le_psi3 {c x y z : ℝ} (hK : K3 x y z)
    (h : ∀ a t, Adm a t → 1 ≤ a → c ≤ R3 a t x y z) : c ≤ psi3 x y z := by
  refine le_ciInf fun n => ?_
  cases n with
  | zero =>
    have e : t8 0 = 3 := by norm_num [t8]
    rw [e, Nat.cast_zero]
    exact (h 1 1 ⟨1, by norm_num, by norm_num [t8]⟩ le_rfl).trans (R3_zero hK)
  | succ n =>
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    exact h _ _ ⟨n + 1, rfl, rfl⟩ (by push_cast; linarith)

lemma psi3_lower {x y z : ℝ} (hK : K3 x y z) : -4 ≤ psi3 x y z :=
  le_psi3 hK fun _ _ h _ => R3_lower h hK

lemma psi3_upper {x y z : ℝ} (hK : K3 x y z) : psi3 x y z ≤ 2 := by
  have h := psi3_le2 (a := 1) (t := 1) ⟨1, by norm_num, by norm_num [t8]⟩ hK
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hK
  unfold Q2 at h
  linarith

theorem psi8_abs_le {v : Space 3} (hv : v ∈ K8) : |psi8 v| ≤ 4 :=
  abs_le.2 ⟨psi3_lower hv, (psi3_upper hv).trans (by norm_num)⟩

theorem K8_convex : Convex ℝ K8 := by
  rintro v ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ w ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩
    a b ha hb hab
  simp only [K8, Set.mem_ofPred_eq, K3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg ha (sub_nonneg.2 k1), mul_nonneg hb (sub_nonneg.2 l1)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k2), mul_nonneg hb (sub_nonneg.2 l2)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k3), mul_nonneg hb (sub_nonneg.2 l3)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k4), mul_nonneg hb (sub_nonneg.2 l4)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k5), mul_nonneg hb (sub_nonneg.2 l5)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k6), mul_nonneg hb (sub_nonneg.2 l6)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k7), mul_nonneg hb (sub_nonneg.2 l7)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k8), mul_nonneg hb (sub_nonneg.2 l8)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k9), mul_nonneg hb (sub_nonneg.2 l9)]
  · linarith [mul_nonneg ha (sub_nonneg.2 k10), mul_nonneg hb (sub_nonneg.2 l10)]

theorem K8_isClosed : IsClosed K8 := by
  unfold K8 K3
  simp only [Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem K8_isCompact : IsCompact K8 := by
  refine (isCompact_Icc (a := (0 : Space 3)) (b := fun _ => 4)).of_isClosed_subset K8_isClosed ?_
  rintro v ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

theorem K8_measurableSet : MeasurableSet K8 := K8_isClosed.measurableSet

theorem K8_interior_nonempty : (interior K8).Nonempty := by
  refine ⟨![1/2, 2, 5/2], mem_interior.2 ⟨{v | 0 < v 0 ∧ v 0 < 1 ∧ 2 * v 0 < v 1 ∧
    v 1 < 1 + 3 * v 0 ∧ v 1 < v 2 ∧ v 2 < v 1 + 1 ∧ 3 * v 0 < v 2 ∧ v 2 < 2 + 2 * v 0 ∧
    v 2 < 2 * v 1 ∧ 2 * v 2 < v 1 + 4}, ?_, ?_, ?_⟩⟩
  · rintro v ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩
    exact ⟨k1.le, k2.le, k3.le, k4.le, k5.le, k6.le, k7.le, k8.le, k9.le, k10.le⟩
  · simp only [Set.ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  · change (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1 ∧ 2 * (1/2 : ℝ) < 2 ∧ (2 : ℝ) < 1 + 3 * (1/2) ∧
      (2 : ℝ) < 5/2 ∧ (5/2 : ℝ) < 2 + 1 ∧ 3 * (1/2 : ℝ) < 5/2 ∧ (5/2 : ℝ) < 2 + 2 * (1/2) ∧
      (5/2 : ℝ) < 2 * 2 ∧ 2 * (5/2 : ℝ) < 2 + 4
    norm_num

theorem K8_inf {v w : Space 3} (hv : v ∈ K8) (hw : w ∈ K8) : v ⊓ w ∈ K8 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hv
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hw
  rcases le_total (v 0) (w 0) with h0 | h0 <;> rcases le_total (v 1) (w 1) with h1 | h1 <;>
    rcases le_total (v 2) (w 2) with h2 | h2 <;>
    simp only [K8, Set.mem_ofPred_eq, K3, Pi.inf_apply, inf_of_le_left, inf_of_le_right, h0, h1, h2] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem K8_sup {v w : Space 3} (hv : v ∈ K8) (hw : w ∈ K8) : v ⊔ w ∈ K8 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hv
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hw
  rcases le_total (v 0) (w 0) with h0 | h0 <;> rcases le_total (v 1) (w 1) with h1 | h1 <;>
    rcases le_total (v 2) (w 2) with h2 | h2 <;>
    simp only [K8, Set.mem_ofPred_eq, K3, Pi.sup_apply, sup_of_le_left, sup_of_le_right, h0, h1, h2] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem psi8_concaveOn : ConcaveOn ℝ K8 psi8 := by
  refine ⟨K8_convex, fun v hv w hw a b ha hb hab => ?_⟩
  refine le_psi3 (K8_convex hv hw ha hb hab) fun c t hc _ => ?_
  have hb' : b = 1 - a := by linarith
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, psi8]
  refine le_min (le_min ?_ ?_) ?_
  · have h1 := mul_le_mul_of_nonneg_left (psi3_le1 hc hv) ha
    have h2 := mul_le_mul_of_nonneg_left (psi3_le1 hc hw) hb
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    subst hb'; unfold Q1; ring
  · have h1 := mul_le_mul_of_nonneg_left (psi3_le2 hc hv) ha
    have h2 := mul_le_mul_of_nonneg_left (psi3_le2 hc hw) hb
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    subst hb'; unfold Q2; ring
  · have h1 := mul_le_mul_of_nonneg_left (psi3_le3 hc hv) ha
    have h2 := mul_le_mul_of_nonneg_left (psi3_le3 hc hw) hb
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    subst hb'; unfold Q3; ring

lemma Adm.cases {a t : ℝ} (h : Adm a t) (h1 : 1 ≤ a) :
    (a = 1 ∧ t = 1) ∨ (a = 2 ∧ t = 1 / 3) ∨ (3 ≤ a ∧ 0 < t) := by
  obtain ⟨n, rfl, rfl⟩ := h
  match n with
  | 0 => norm_num at h1
  | 1 => left; norm_num [t8]
  | 2 => right; left; norm_num [t8]
  | n + 3 =>
    right; right
    exact ⟨by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], t8_pos _⟩

lemma adm_one : Adm 1 1 := ⟨1, by norm_num, by norm_num [t8]⟩

lemma psi3_val {c x y z : ℝ} (hK : K3 x y z)
    (h : ∀ a t, (a = 1 ∧ t = 1) ∨ (a = 2 ∧ t = 1 / 3) ∨ (3 ≤ a ∧ 0 < t) → c ≤ R3 a t x y z)
    (h' : R3 1 1 x y z ≤ c) : psi3 x y z = c :=
  le_antisymm ((psi3_le adm_one hK).trans h') (le_psi3 hK fun _ _ ha h1 => h _ _ (ha.cases h1))

lemma psi3_val_one {x y z : ℝ} (hK : K3 x y z) (hy : y = z)
    (h : ∀ a t, 0 < t → 1 ≤ R3 a t x y z) : psi3 x y z = 1 := by
  refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (le_psi3 hK fun _ _ ha _ => h _ _ ha.pos)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < e / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have h2 := psi3_le2 (a := n) (t := t8 n) ⟨n, rfl, rfl⟩ hK
  subst hy
  unfold Q2 t8 at h2
  rw [sub_self, mul_zero] at h2
  linarith

theorem psi8_E : psi8 ![0, 0, 0] = 0 := by
  change psi3 0 0 0 = 0
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_D : psi8 ![1, 4, 4] = 0 := by
  change psi3 1 4 4 = 0
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_r1 : psi8 ![1, 2, 3] = 0 := by
  change psi3 1 2 3 = 0
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_r2 : psi8 ![0, 1, 2] = 0 := by
  change psi3 0 1 2 = 0
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_V1 : psi8 ![1/2, 1, 2] = -1 := by
  change psi3 (1/2) 1 2 = -1
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_V2 : psi8 ![1/2, 2, 3] = -1 := by
  change psi3 (1/2) 2 3 = -1
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_o1 : psi8 ![1/3, 1, 2] = -2/3 := by
  change psi3 (1/3) 1 2 = -2/3
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_q : psi8 ![2/3, 2, 3] = -2/3 := by
  change psi3 (2/3) 2 3 = -2/3
  refine psi3_val (by norm_num [K3]) ?_ ?_
  · rintro a t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith
  · norm_num [R3, Q1, Q2, Q3]

theorem psi8_A : psi8 ![0, 1, 1] = 1 := by
  change psi3 0 1 1 = 1
  refine psi3_val_one (by norm_num [K3]) rfl fun a t h => ?_
  refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith

theorem psi8_B : psi8 ![1, 3, 3] = 1 := by
  change psi3 1 3 3 = 1
  refine psi3_val_one (by norm_num [K3]) rfl fun a t h => ?_
  refine le_min (le_min ?_ ?_) ?_ <;> simp only [Q1, Q2, Q3] <;> linarith

/-- To bound a sum of two values it is enough to bound the nine sums of pieces. -/
lemma le_R3_add {P a t b s x y z x' y' z' : ℝ}
    (h11 : P ≤ Q1 a t x y z + Q1 b s x' y' z') (h12 : P ≤ Q1 a t x y z + Q2 b s y' z')
    (h13 : P ≤ Q1 a t x y z + Q3 b s x' y' z') (h21 : P ≤ Q2 a t y z + Q1 b s x' y' z')
    (h22 : P ≤ Q2 a t y z + Q2 b s y' z') (h23 : P ≤ Q2 a t y z + Q3 b s x' y' z')
    (h31 : P ≤ Q3 a t x y z + Q1 b s x' y' z') (h32 : P ≤ Q3 a t x y z + Q2 b s y' z')
    (h33 : P ≤ Q3 a t x y z + Q3 b s x' y' z') :
    P ≤ R3 a t x y z + R3 b s x' y' z' := by
  unfold R3
  simp only [min_def]
  split_ifs <;> assumption

/-- To bound a sum of two values it is enough to bound the sums of pieces. -/
lemma psi3_add {P x y z x' y' z' : ℝ} (hm : K3 x y z) (hM : K3 x' y' z')
    (h : ∀ a t b s, Adm a t → 1 ≤ a → Adm b s → 1 ≤ b → P ≤ R3 a t x y z + R3 b s x' y' z') :
    P ≤ psi3 x y z + psi3 x' y' z' := by
  have h1 : ∀ a t, Adm a t → 1 ≤ a → P - R3 a t x y z ≤ psi3 x' y' z' := fun a t ha h1a =>
    le_psi3 hM fun b s hb h1b => by linarith only [h a t b s ha h1a hb h1b]
  have h2 : P - psi3 x' y' z' ≤ psi3 x y z :=
    le_psi3 hm fun a t ha h1a => by linarith only [h1 a t ha h1a]
  linarith only [h2]

lemma psi3_x11 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x' y z + psi3 x y' z' ≤ Q1 a t x y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2]
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2]
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2]

lemma psi3_x22 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x' y z + psi3 x y' z' ≤ Q2 a t y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2]
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2]
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2]

lemma psi3_x33 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x' y z + psi3 x y' z' ≤ Q3 a t x y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2]
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2]
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2]

lemma psi3_x12 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x' y z + psi3 x y' z' ≤ Q1 a t x y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hx']

lemma psi3_x23 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x' y z + psi3 x y' z' ≤ Q2 a t y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']

lemma psi3_x13 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x' y z + psi3 x y' z' ≤ Q1 a t x y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']

lemma psi3_x21 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) (h1b : 1 ≤ b) :
    psi3 x' y z + psi3 x y' z' ≤ Q2 a t y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total y 1 with c | c
  · have r : Q1 a t x y z ≤ Q2 a t y z := by
      unfold Q1 Q2
      linarith only [mul_nonneg ht.le (sub_nonneg.2 c), c, hm.1]
    linarith only [r, psi3_x11 hx hy hz hm hM hp hq ha hb]
  rcases le_total 3 z' with c' | c'
  · have r : Q2 (b - 1) (3 * s) y' z' ≤ Q1 b s x' y' z' := by
      unfold Q1 Q2
      linarith only [mul_nonneg hs.le (sub_nonneg.2 c'), c', hM.2.1]
    linarith only [r, psi3_x22 hx hy hz hm hM hp hq ha (hb.down h1b)]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le1 ha.up hp
    have e2 := psi3_le2 (hb.down h1b) hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h3 (sub_nonneg.2 c'), mul_nonneg h2 hz',
      mul_nonneg hs.le hz']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg ht.le hy']
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h2 hy', mul_nonneg h2 (sub_nonneg.2 c),
      mul_nonneg ht.le hy']

lemma psi3_x32 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) (h1a : 1 ≤ a) :
    psi3 x' y z + psi3 x y' z' ≤ Q3 a t x y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total y 1 with c | c
  · have r : Q2 (a - 1) (3 * t) y z ≤ Q3 a t x y z := by
      unfold Q2 Q3
      linarith only [mul_nonneg ht.le (sub_nonneg.2 c), c, hm.1]
    linarith only [r, psi3_x22 hx hy hz hm hM hp hq (ha.down h1a) hb]
  rcases le_total 3 z' with c' | c'
  · have r : Q3 b s x' y' z' ≤ Q2 b s y' z' := by
      unfold Q2 Q3
      linarith only [mul_nonneg hs.le (sub_nonneg.2 c'), c', hM.2.1]
    linarith only [r, psi3_x33 hx hy hz hm hM hp hq ha hb]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h2 hz', mul_nonneg h2 (sub_nonneg.2 c'),
      mul_nonneg hs.le hz']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg ht.le hz']
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le2 (ha.down h1a) hp
    have e2 := psi3_le3 hb.up hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h3 (sub_nonneg.2 c), mul_nonneg h2 hy',
      mul_nonneg ht.le hy']

lemma psi3_x31 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z')
    (ha : Adm a t) (hb : Adm b s) (h1a : 1 ≤ a) (h1b : 1 ≤ b) :
    psi3 x' y z + psi3 x y' z' ≤ Q3 a t x y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total y 1 with c | c
  · have r : Q2 (a - 1) (3 * t) y z ≤ Q3 a t x y z := by
      unfold Q2 Q3
      linarith only [mul_nonneg ht.le (sub_nonneg.2 c), c, hm.1]
    linarith only [r, psi3_x21 hx hy hz hm hM hp hq (ha.down h1a) hb h1b]
  rcases le_total 3 z' with c' | c'
  · have r : Q2 (b - 1) (3 * s) y' z' ≤ Q1 b s x' y' z' := by
      unfold Q1 Q2
      linarith only [mul_nonneg hs.le (sub_nonneg.2 c'), c', hM.2.1]
    linarith only [r, psi3_x32 hx hy hz hm hM hp hq ha (hb.down h1b) h1a]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le1 ha.up hp
    have e2 := psi3_le3 (hb.down h1b) hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h3 (sub_nonneg.2 c'), mul_nonneg h2 hz',
      mul_nonneg hs.le hz']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', hz', mul_nonneg ht.le hy', mul_nonneg ht.le hz']
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le1 (ha.down h1a) hp
    have e2 := psi3_le3 hb.up hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h3 (sub_nonneg.2 c), mul_nonneg h2 hy',
      mul_nonneg ht.le hy']

/-- Supermodularity for a pair whose first point has the larger coordinate `x` only. -/
lemma psi3_super_x {x y z x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x' y z) (hq : K3 x y' z') :
    psi3 x' y z + psi3 x y' z' ≤ psi3 x y z + psi3 x' y' z' :=
  psi3_add hm hM fun _ _ _ _ ha h1a hb h1b => le_R3_add
    (psi3_x11 hx hy hz hm hM hp hq ha hb)
    (psi3_x12 hx hy hz hm hM hp hq ha hb)
    (psi3_x13 hx hy hz hm hM hp hq ha hb)
    (psi3_x21 hx hy hz hm hM hp hq ha hb h1b)
    (psi3_x22 hx hy hz hm hM hp hq ha hb)
    (psi3_x23 hx hy hz hm hM hp hq ha hb)
    (psi3_x31 hx hy hz hm hM hp hq ha hb h1a h1b)
    (psi3_x32 hx hy hz hm hM hp hq ha hb h1a)
    (psi3_x33 hx hy hz hm hM hp hq ha hb)

lemma psi3_y11 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y' z + psi3 x' y z' ≤ Q1 a t x y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le1 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le1 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_y22 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y' z + psi3 x' y z' ≤ Q2 a t y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le2 hb hp
    have e2 := psi3_le2 ha hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_y33 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y' z + psi3 x' y z' ≤ Q3 a t x y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le3 hb hp
    have e2 := psi3_le3 ha hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le3 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_y12 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y' z + psi3 x' y z' ≤ Q1 a t x y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le2 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hx', hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le2 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hy', mul_nonneg h3 hy']

lemma psi3_y23 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y' z + psi3 x' y z' ≤ Q2 a t y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le3 hb hp
    have e2 := psi3_le2 ha hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx', mul_nonneg h1 hz', mul_nonneg h3 hz']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_y13 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) (h1b : 1 ≤ b) :
    psi3 x y' z + psi3 x' y z' ≤ Q1 a t x y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le3 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx', mul_nonneg h1 hz', mul_nonneg h3 hz']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 (hb.down h1b) hq
    simp only [Q1, Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le1 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hy', mul_nonneg h3 hy']

lemma psi3_y21 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) (h1b : 1 ≤ b) :
    psi3 x y' z + psi3 x' y z' ≤ Q2 a t y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total 3 z with c' | c'
  · replace c' := c'.trans hz
    have r : Q2 (b - 1) (3 * s) y' z' ≤ Q1 b s x' y' z' := by
      unfold Q1 Q2
      linarith only [mul_nonneg hs.le (sub_nonneg.2 c'), c', hM.2.1]
    linarith only [r, psi3_y22 hx hy hz hm hM hp hq ha (hb.down h1b)]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le2 (hb.down h1b) hp
    have e2 := psi3_le1 ha.up hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hz', mul_nonneg h3 hz',
      mul_nonneg h3 (sub_nonneg.2 c')]
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg ht.le hy']
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le2 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy', mul_nonneg ht.le hy']

lemma psi3_y32 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) (h1a : 1 ≤ a) :
    psi3 x y' z + psi3 x' y z' ≤ Q3 a t x y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total 3 z with c' | c'
  · replace c' := c'.trans hz
    have r : Q3 b s x' y' z' ≤ Q2 b s y' z' := by
      unfold Q2 Q3
      linarith only [mul_nonneg hs.le (sub_nonneg.2 c'), c', hM.2.1]
    linarith only [r, psi3_y33 hx hy hz hm hM hp hq ha hb]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le3 hb hp
    have e2 := psi3_le2 ha hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz',
      mul_nonneg h2 (sub_nonneg.2 c')]
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le3 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_y31 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z')
    (ha : Adm a t) (hb : Adm b s) (h1a : 1 ≤ a) (h1b : 1 ≤ b) :
    psi3 x y' z + psi3 x' y z' ≤ Q3 a t x y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total 3 z with c' | c'
  · replace c' := c'.trans hz
    have r : Q2 (b - 1) (3 * s) y' z' ≤ Q1 b s x' y' z' := by
      unfold Q1 Q2
      linarith only [mul_nonneg hs.le (sub_nonneg.2 c'), c', hM.2.1]
    linarith only [r, psi3_y32 hx hy hz hm hM hp hq ha (hb.down h1b) h1a]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le3 (hb.down h1b) hp
    have e2 := psi3_le1 ha.up hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hz', mul_nonneg h3 hz',
      mul_nonneg h3 (sub_nonneg.2 c')]
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg ht.le hy']
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le3 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy', mul_nonneg ht.le hy']

/-- Supermodularity for a pair whose first point has the larger coordinate `y` only. -/
lemma psi3_super_y {x y z x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y' z) (hq : K3 x' y z') :
    psi3 x y' z + psi3 x' y z' ≤ psi3 x y z + psi3 x' y' z' :=
  psi3_add hm hM fun _ _ _ _ ha h1a hb h1b => le_R3_add
    (psi3_y11 hx hy hz hm hM hp hq ha hb)
    (psi3_y12 hx hy hz hm hM hp hq ha hb)
    (psi3_y13 hx hy hz hm hM hp hq ha hb h1b)
    (psi3_y21 hx hy hz hm hM hp hq ha hb h1b)
    (psi3_y22 hx hy hz hm hM hp hq ha hb)
    (psi3_y23 hx hy hz hm hM hp hq ha hb)
    (psi3_y31 hx hy hz hm hM hp hq ha hb h1a h1b)
    (psi3_y32 hx hy hz hm hM hp hq ha hb h1a)
    (psi3_y33 hx hy hz hm hM hp hq ha hb)

lemma psi3_z11 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y z' + psi3 x' y' z ≤ Q1 a t x y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le1 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le1 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_z22 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y z' + psi3 x' y' z ≤ Q2 a t y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le2 hb hp
    have e2 := psi3_le2 ha hq
    simp only [Q2] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_z33 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y z' + psi3 x' y' z ≤ Q3 a t x y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le3 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le3 hb hp
    have e2 := psi3_le3 ha hq
    simp only [Q3] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_z12 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y z' + psi3 x' y' z ≤ Q1 a t x y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le1 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le2 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hx', mul_nonneg h1 hy', mul_nonneg h3 hy']

lemma psi3_z23 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) :
    psi3 x y z' + psi3 x' y' z ≤ Q2 a t y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le2 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hz', mul_nonneg h3 hz']
  · have e1 := psi3_le3 hb hp
    have e2 := psi3_le2 ha hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le3 hb hp
    have e2 := psi3_le2 ha hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx', hy', mul_nonneg h1 hy', mul_nonneg h2 hy']

lemma psi3_z13 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (_hm : K3 x y z) (_hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) (h1b : 1 ≤ b) :
    psi3 x y z' + psi3 x' y' z ≤ Q1 a t x y z + Q3 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have h3 : 0 ≤ t - 3 * s := by linarith only [g2]
    have e1 := psi3_le1 ha hp
    have e2 := psi3_le3 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hz', mul_nonneg h3 hz']
  · have e1 := psi3_le2 (ha.down h1b) hp
    have e2 := psi3_le2 hb hq
    simp only [Q1, Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx']
  · have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le3 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hx', mul_nonneg h1 hy', mul_nonneg h3 hy']

lemma psi3_z21 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) (h1b : 1 ≤ b) :
    psi3 x y z' + psi3 x' y' z ≤ Q2 a t y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total y' 1 with c | c
  · replace c := hy.trans c
    have r : Q1 a t x y z ≤ Q2 a t y z := by
      unfold Q1 Q2
      linarith only [mul_nonneg ht.le (sub_nonneg.2 c), c, hm.1]
    linarith only [r, psi3_z11 hx hy hz hm hM hp hq ha hb]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le2 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz']
  · have e1 := psi3_le2 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2]
  · have h2 : 0 ≤ s - t := by linarith only [g2, ht]
    have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have e1 := psi3_le2 hb hp
    have e2 := psi3_le1 ha hq
    simp only [Q1, Q2] at e1 e2 ⊢
    linarith only [e1, e2, hy', mul_nonneg h1 hy', mul_nonneg h2 hy',
      mul_nonneg h2 (sub_nonneg.2 c)]

lemma psi3_z32 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) (h1a : 1 ≤ a) :
    psi3 x y z' + psi3 x' y' z ≤ Q3 a t x y z + Q2 b s y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total y' 1 with c | c
  · replace c := hy.trans c
    have r : Q2 (a - 1) (3 * t) y z ≤ Q3 a t x y z := by
      unfold Q2 Q3
      linarith only [mul_nonneg ht.le (sub_nonneg.2 c), c, hm.1]
    linarith only [r, psi3_z22 hx hy hz hm hM hp hq (ha.down h1a) hb]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le3 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz', mul_nonneg hs.le hz']
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le2 hb hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg ht.le hz']
  · have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le3 hb.up hp
    have e2 := psi3_le2 (ha.down h1a) hq
    simp only [Q2, Q3] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hy', mul_nonneg h3 hy', mul_nonneg h3 (sub_nonneg.2 c)]

lemma psi3_z31 {x y z x' y' z' a t b s : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z)
    (ha : Adm a t) (hb : Adm b s) (h1a : 1 ≤ a) (h1b : 1 ≤ b) :
    psi3 x y z' + psi3 x' y' z ≤ Q3 a t x y z + Q1 b s x' y' z' := by
  have hx' := sub_nonneg.2 hx
  have hy' := sub_nonneg.2 hy
  have hz' := sub_nonneg.2 hz
  have ht := ha.pos
  have hs := hb.pos
  rcases le_total y' 1 with c | c
  · replace c := hy.trans c
    have r : Q2 (a - 1) (3 * t) y z ≤ Q3 a t x y z := by
      unfold Q2 Q3
      linarith only [mul_nonneg ht.le (sub_nonneg.2 c), c, hm.1]
    linarith only [r, psi3_z21 hx hy hz hm hM hp hq (ha.down h1a) hb h1b]
  rcases ha.tri hb with ⟨g1, g2⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2⟩
  · have h2 : 0 ≤ t - s := by linarith only [g2, hs]
    have h1 : 0 ≤ b - a - 1 := by linarith only [g1]
    have e1 := psi3_le3 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg h1 hz', mul_nonneg h2 hz', mul_nonneg hs.le hz']
  · have e1 := psi3_le3 ha hp
    have e2 := psi3_le1 hb hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, hz', mul_nonneg ht.le hz']
  · have h1 : 0 ≤ a - b - 1 := by linarith only [g1]
    have h3 : 0 ≤ s - 3 * t := by linarith only [g2]
    have e1 := psi3_le3 hb.up hp
    have e2 := psi3_le1 (ha.down h1a) hq
    simp only [Q1, Q3] at e1 e2 ⊢
    linarith only [e1, e2, mul_nonneg h1 hy', mul_nonneg h3 hy', mul_nonneg h3 (sub_nonneg.2 c)]

/-- Supermodularity for a pair whose first point has the larger coordinate `z` only. -/
lemma psi3_super_z {x y z x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hm : K3 x y z) (hM : K3 x' y' z') (hp : K3 x y z') (hq : K3 x' y' z) :
    psi3 x y z' + psi3 x' y' z ≤ psi3 x y z + psi3 x' y' z' :=
  psi3_add hm hM fun _ _ _ _ ha h1a hb h1b => le_R3_add
    (psi3_z11 hx hy hz hm hM hp hq ha hb)
    (psi3_z12 hx hy hz hm hM hp hq ha hb)
    (psi3_z13 hx hy hz hm hM hp hq ha hb h1b)
    (psi3_z21 hx hy hz hm hM hp hq ha hb h1b)
    (psi3_z22 hx hy hz hm hM hp hq ha hb)
    (psi3_z23 hx hy hz hm hM hp hq ha hb)
    (psi3_z31 hx hy hz hm hM hp hq ha hb h1a h1b)
    (psi3_z32 hx hy hz hm hM hp hq ha hb h1a)
    (psi3_z33 hx hy hz hm hM hp hq ha hb)

theorem psi8_super {v w : Space 3} (hv : v ∈ K8) (hw : w ∈ K8) :
    psi8 v + psi8 w ≤ psi8 (v ⊓ w) + psi8 (v ⊔ w) := by
  have hi := K8_inf hv hw
  have hs := K8_sup hv hw
  simp only [K8, Set.mem_ofPred_eq] at hv hw
  rcases le_total (v 0) (w 0) with h0 | h0 <;> rcases le_total (v 1) (w 1) with h1 | h1 <;>
    rcases le_total (v 2) (w 2) with h2 | h2 <;>
    simp only [K8, psi8, Set.mem_ofPred_eq, Pi.inf_apply, Pi.sup_apply, inf_of_le_left,
      inf_of_le_right, sup_of_le_left, sup_of_le_right, h0, h1, h2] at hi hs ⊢
  · exact le_rfl
  · exact psi3_super_z h0 h1 h2 hi hs hv hw
  · exact psi3_super_y h0 h1 h2 hi hs hv hw
  · rw [add_comm]; exact psi3_super_x h0 h1 h2 hi hs hw hv
  · exact psi3_super_x h0 h1 h2 hi hs hv hw
  · rw [add_comm]; exact psi3_super_y h0 h1 h2 hi hs hw hv
  · rw [add_comm]; exact psi3_super_z h0 h1 h2 hi hs hw hv
  · exact (add_comm _ _).le

/-- The unnormalised candidate, with `k` the normalising constant. -/
noncomputable def f8 (c t k : ℝ) : Density 3 :=
  K8.indicator fun v => Real.exp (c * (v 2 - v 1) + t * psi8 v + k)

lemma f8_mem {c t k : ℝ} {v : Space 3} (hv : v ∈ K8) :
    f8 c t k v = Real.exp (c * (v 2 - v 1) + t * psi8 v + k) := Set.indicator_of_mem hv _

lemma f8_not_mem {c t k : ℝ} {v : Space 3} (hv : v ∉ K8) : f8 c t k v = 0 :=
  Set.indicator_of_notMem hv _

lemma f8_nonneg (c t k : ℝ) (v : Space 3) : 0 ≤ f8 c t k v :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) v

theorem f8_isMTP2 {c t k : ℝ} (ht : 0 ≤ t) : IsMTP2 (f8 c t k) := by
  intro v w
  by_cases hv : v ∈ K8
  · by_cases hw : w ∈ K8
    · rw [f8_mem hv, f8_mem hw, f8_mem (K8_inf hv hw), f8_mem (K8_sup hv hw), ← Real.exp_add,
        ← Real.exp_add, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (psi8_super hv hw) ht
      have h1 : (v ⊓ w) 1 + (v ⊔ w) 1 = v 1 + w 1 := min_add_max (v 1) (w 1)
      have h2 : (v ⊓ w) 2 + (v ⊔ w) 2 = v 2 + w 2 := min_add_max (v 2) (w 2)
      have h3 : c * ((v ⊓ w) 2 - (v ⊓ w) 1) + c * ((v ⊔ w) 2 - (v ⊔ w) 1)
          = c * (v 2 - v 1) + c * (w 2 - w 1) := by
        rw [← mul_add, ← mul_add]
        congr 1
        linarith
      linarith
    · rw [f8_not_mem hw, mul_zero]
      exact mul_nonneg (f8_nonneg _ _ _ _) (f8_nonneg _ _ _ _)
  · rw [f8_not_mem hv, zero_mul]
    exact mul_nonneg (f8_nonneg _ _ _ _) (f8_nonneg _ _ _ _)

theorem f8_logConcave {c t k : ℝ} (ht : 0 ≤ t) (v w : Space 3) (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    Real.rpow (f8 c t k v) r * Real.rpow (f8 c t k w) (1 - r) ≤ f8 c t k (r • v + (1 - r) • w) := by
  have h1' : 0 < 1 - r := sub_pos.2 h1
  change f8 c t k v ^ r * f8 c t k w ^ (1 - r) ≤ _
  by_cases hv : v ∈ K8
  · by_cases hw : w ∈ K8
    · have hc := psi8_concaveOn.2 hv hw h0.le h1'.le (by ring)
      rw [f8_mem hv, f8_mem hw, f8_mem (K8_convex hv hw h0.le h1'.le (by ring)), ← Real.exp_mul,
        ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hc ht
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h ⊢
      linarith
    · rw [f8_not_mem hw, Real.zero_rpow h1'.ne', mul_zero]
      exact f8_nonneg _ _ _ _
  · rw [f8_not_mem hv, Real.zero_rpow h0.ne', zero_mul]
    exact f8_nonneg _ _ _ _

lemma psi8_measurable : Measurable psi8 := by
  unfold psi8 psi3 R3 Q1 Q2 Q3
  exact Measurable.iInf fun n => by fun_prop

theorem f8_integrableOn (c t k : ℝ) :
    IntegrableOn (fun v : Space 3 => Real.exp (c * (v 2 - v 1) + t * psi8 v + k)) K8 := by
  have hm := psi8_measurable
  refine Measure.integrableOn_of_bounded (M := Real.exp (|c| + |t| * 4 + |k|))
    K8_isCompact.measure_lt_top.ne (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' K8_measurableSet).2 (Eventually.of_forall fun v hv => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  have h1 : c * (v 2 - v 1) ≤ |c| := by
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hv
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h2 : t * psi8 v ≤ |t| * 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (psi8_abs_le hv) (abs_nonneg _)
  linarith [le_abs_self k]

theorem f8_integrable (c t k : ℝ) : Integrable (f8 c t k) :=
  (integrable_indicator_iff K8_measurableSet).2 (f8_integrableOn c t k)

theorem f8_integral_pos (c t k : ℝ) : 0 < ∫ v, f8 c t k v := by
  have e : ∫ v, f8 c t k v = ∫ v in K8, Real.exp (c * (v 2 - v 1) + t * psi8 v + k) :=
    integral_indicator K8_measurableSet
  rw [e]
  have : NeZero (volume.restrict K8) := by
    refine ⟨fun h => ?_⟩
    rw [Measure.restrict_eq_zero] at h
    exact (Measure.measure_pos_of_nonempty_interior volume K8_interior_nonempty).ne' h
  exact integral_exp_pos (f8_integrableOn c t k)

lemma f8_scale (c t k : ℝ) (v : Space 3) : f8 c t k v = Real.exp k * f8 c t 0 v := by
  by_cases hv : v ∈ K8
  · rw [f8_mem hv, f8_mem hv, ← Real.exp_add]
    congr 1
    ring
  · rw [f8_not_mem hv, f8_not_mem hv, mul_zero]

/-- The normalised candidate lies in the class, for every slope `c` and every `t ≥ 0`. -/
theorem f8_density (c t : ℝ) (ht : 0 ≤ t) :
    IsLogConcaveDensity (f8 c t (-Real.log (∫ v, f8 c t 0 v))) ∧
      IsMTP2 (f8 c t (-Real.log (∫ v, f8 c t 0 v))) := by
  refine ⟨⟨f8_nonneg _ _ _, f8_integrable _ _ _, ?_, f8_logConcave ht⟩, f8_isMTP2 ht⟩
  have h := f8_integral_pos c t 0
  rw [integral_congr_ae (Eventually.of_forall fun v => f8_scale c t _ v), integral_const_mul,
    Real.exp_neg, Real.exp_log h, inv_mul_cancel₀ h.ne']

theorem K8_E : (![0, 0, 0] : Space 3) ∈ K8 := by
  change K3 0 0 0
  norm_num [K3]

theorem K8_D : (![1, 4, 4] : Space 3) ∈ K8 := by
  change K3 1 4 4
  norm_num [K3]

theorem K8_r1 : (![1, 2, 3] : Space 3) ∈ K8 := by
  change K3 1 2 3
  norm_num [K3]

theorem K8_r2 : (![0, 1, 2] : Space 3) ∈ K8 := by
  change K3 0 1 2
  norm_num [K3]

theorem K8_A : (![0, 1, 1] : Space 3) ∈ K8 := by
  change K3 0 1 1
  norm_num [K3]

theorem K8_B : (![1, 3, 3] : Space 3) ∈ K8 := by
  change K3 1 3 3
  norm_num [K3]

theorem K8_V1 : (![1/2, 1, 2] : Space 3) ∈ K8 := by
  change K3 (1/2) 1 2
  norm_num [K3]

theorem K8_V2 : (![1/2, 2, 3] : Space 3) ∈ K8 := by
  change K3 (1/2) 2 3
  norm_num [K3]

theorem K8_o1 : (![1/3, 1, 2] : Space 3) ∈ K8 := by
  change K3 (1/3) 1 2
  norm_num [K3]

theorem K8_q : (![2/3, 2, 3] : Space 3) ∈ K8 := by
  change K3 (2/3) 2 3
  norm_num [K3]

/-- The candidate is upper semicontinuous. -/
theorem f8_lt_eventually {c t k a : ℝ} (ht : 0 ≤ t) {x : Space 3} (ha : f8 c t k x < a) :
    ∀ᶠ v in 𝓝 x, f8 c t k v < a := by
  have ha0 : 0 < a := (f8_nonneg c t k x).trans_lt ha
  by_cases hx : x ∈ K8
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, Real.exp (c * (x 2 - x 1) +
        t * R3 n (t8 n) (x 0) (x 1) (x 2) + k) < a := by
      rw [f8_mem hx] at ha
      rcases ht.eq_or_lt with rfl | ht'
      · exact ⟨0, by simpa using ha⟩
      have h1 := (Real.lt_log_iff_exp_lt ha0).2 ha
      have h2 : psi8 x < (Real.log a - k - c * (x 2 - x 1)) / t := by
        rw [lt_div_iff₀ ht']
        linarith
      obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt h2
      rw [lt_div_iff₀ ht'] at hn
      exact ⟨n, (Real.lt_log_iff_exp_lt ha0).1 (by linarith)⟩
    have hc : Continuous fun v : Space 3 => Real.exp (c * (v 2 - v 1) +
        t * R3 n (t8 n) (v 0) (v 1) (v 2) + k) := by
      unfold R3 Q1 Q2 Q3
      fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hn] with v hv
    by_cases hvK : v ∈ K8
    · refine lt_of_le_of_lt ?_ hv
      rw [f8_mem hvK, Real.exp_le_exp]
      have h3 : psi8 v ≤ R3 n (t8 n) (v 0) (v 1) (v 2) := psi3_le ⟨n, rfl, rfl⟩ hvK
      linarith [mul_le_mul_of_nonneg_left h3 ht]
    · rw [f8_not_mem hvK]
      exact ha0
  · filter_upwards [K8_isClosed.isOpen_compl.mem_nhds hx] with v hv
    rw [f8_not_mem hv]
    exact ha0

/-- A log-concave function that agrees with the candidate on a segment ending at `x` is not
larger than the candidate at `x`. -/
theorem f8_ge_of_segment {c t k : ℝ} (ht : 0 ≤ t) {g : Density 3} {x p : Space 3}
    (hx : 0 < g x) (hp : 0 < g p)
    (hlc : ∀ s : ℝ, 0 < s → s < 1 →
      Real.rpow (g x) (1 - s) * Real.rpow (g p) s ≤ g ((1 - s) • x + s • p))
    (hseg : ∀ s : ℝ, 0 < s → s ≤ 1 →
      g ((1 - s) • x + s • p) = f8 c t k ((1 - s) • x + s • p)) : g x ≤ f8 c t k x := by
  by_contra h
  obtain ⟨a, h1, h2⟩ := exists_between (not_le.1 h)
  have e1 : Tendsto (fun s : ℝ => (1 - s) • x + s • p) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun s : ℝ => (1 - s) • x + s • p := by fun_prop
    have h3 := hc.tendsto 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have e2 : Tendsto (fun s : ℝ => Real.rpow (g x) (1 - s) * Real.rpow (g p) s) (𝓝[>] 0)
      (𝓝 (g x)) := by
    have hc : Continuous fun s : ℝ => g x ^ (1 - s) * g p ^ s :=
      (Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl hx.ne').mul
        (Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl hp.ne')
    have h3 := hc.tendsto 0
    simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have hs01 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s, h3, h4, h5⟩ :=
    ((e1.eventually (f8_lt_eventually ht h1)).and ((e2.eventually_const_lt h2).and hs01)).exists
  have h6 := hlc s h5.1 h5.2
  rw [hseg s h5.1 h5.2.le] at h6
  linarith

lemma H9_conc {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g) {x y p : Space 3}
    (hx : x ∈ K) (hy : y ∈ K) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hp : ∀ i, (1 - t) * x i + t * y i = p i) :
    p ∈ K ∧ (1 - t) * g x + t * g y ≤ g p := by
  have e : (1 - t) • x + t • y = p := by
    funext i
    simpa using hp i
  have a1 := H.1 hx hy (sub_nonneg.2 h1) h0 (by ring)
  have a2 := H.2 hx hy (sub_nonneg.2 h1) h0 (by ring)
  rw [e] at a1 a2
  exact ⟨a1, by simpa using a2⟩

/-- Concavity with four points, in coordinates. -/
lemma H9_conc4 {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g)
    {x1 x2 x3 x4 p : Space 3} (h1 : x1 ∈ K) (h2 : x2 ∈ K) (h3 : x3 ∈ K) (h4 : x4 ∈ K)
    (a1 a2 a3 a4 : ℝ) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ a3) (p4 : 0 ≤ a4)
    (hs : a1 + a2 + a3 + a4 = 1)
    (hp : ∀ i, a1 * x1 i + a2 * x2 i + a3 * x3 i + a4 * x4 i = p i) :
    a1 * g x1 + a2 * g x2 + a3 * g x3 + a4 * g x4 ≤ g p := by
  have h := H.le_map_sum (t := Finset.univ) (w := ![a1, a2, a3, a4]) (p := ![x1, x2, x3, x4])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_four, hs])
    (by intro i _; fin_cases i <;> simpa)
  have e : ∑ i, (![a1, a2, a3, a4] : Fin 4 → ℝ) i • (![x1, x2, x3, x4] : Fin 4 → Space 3) i = p := by
    funext j
    rw [← hp j]
    simp [Fin.sum_univ_four]
  rw [e] at h
  simpa [Fin.sum_univ_four] using h

/-- `g = log f` on its support: concave and supermodular on a convex sublattice with the points
`E, D, r2, r1`. -/
structure H9Class (K : Set (Space 3)) (g : Space 3 → ℝ) : Prop where
  conc : ConcaveOn ℝ K g
  inf_mem : ∀ x ∈ K, ∀ y ∈ K, x ⊓ y ∈ K
  sup_mem : ∀ x ∈ K, ∀ y ∈ K, x ⊔ y ∈ K
  super : ∀ x ∈ K, ∀ y ∈ K, g x + g y ≤ g (x ⊓ y) + g (x ⊔ y)
  E : (![0, 0, 0] : Space 3) ∈ K
  D : (![1, 4, 4] : Space 3) ∈ K
  r2 : (![0, 1, 2] : Space 3) ∈ K
  r1 : (![1, 2, 3] : Space 3) ∈ K

lemma H9_half1 {K : Set (Space 3)} {g : Space 3 → ℝ} (H : H9Class K g) (l s : ℝ)
    (hl : l * (3 - s) = 1) (h1 : 1/3 ≤ l) (h2 : l ≤ 1/2) (hB : (![1, 3 - s, 3] : Space 3) ∈ K) :
    (![0, 1, 1 + l * s] : Space 3) ∈ K ∧
    (1 - l) * g ![0, 0, 0] + l * g ![1, 3 - s, 3] + g ![0, 1, 2]
      ≤ g ![0, 1, 1 + l * s] + g ![l, 1, 2] := by
  obtain ⟨p1, p2⟩ := H9_conc (p := ![l, 1, 1 + l * s]) H.conc H.E hB l (by linarith) (by linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
  have e1 : (![l, 1, 1 + l * s] : Space 3) ⊓ ![0, 1, 2] = ![0, 1, 1 + l * s] := by
    funext i; fin_cases i <;> simp <;> linarith
  have e2 : (![l, 1, 1 + l * s] : Space 3) ⊔ ![0, 1, 2] = ![l, 1, 2] := by
    funext i; fin_cases i <;> simp <;> linarith
  have s1 := H.super _ p1 _ H.r2
  have s2 := H.inf_mem _ p1 _ H.r2
  rw [e1, e2] at s1
  rw [e1] at s2
  exact ⟨s2, by linarith⟩

lemma H9_half2 {K : Set (Space 3)} {g : Space 3 → ℝ} (H : H9Class K g) (l s : ℝ)
    (hl : l * (3 - s) = 1) (h1 : 1/3 ≤ l) (h2 : l ≤ 1/2) (hA : (![0, 1, 1 + s] : Space 3) ∈ K) :
    (![1, 3 - l * s, 3] : Space 3) ∈ K ∧
    (1 - l) * g ![1, 4, 4] + l * g ![0, 1, 1 + s] + g ![1, 2, 3]
      ≤ g ![1, 3 - l * s, 3] + g ![1 - l, 2, 3] := by
  obtain ⟨p1, p2⟩ := H9_conc (p := ![1 - l, 3 - l * s, 3]) H.conc H.D hA l (by linarith)
    (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
  have e1 : (![1 - l, 3 - l * s, 3] : Space 3) ⊓ ![1, 2, 3] = ![1 - l, 2, 3] := by
    funext i; fin_cases i <;> simp <;> linarith
  have e2 : (![1 - l, 3 - l * s, 3] : Space 3) ⊔ ![1, 2, 3] = ![1, 3 - l * s, 3] := by
    funext i; fin_cases i <;> simp <;> linarith
  have s1 := H.super _ p1 _ H.r1
  have s2 := H.sup_mem _ p1 _ H.r1
  rw [e1, e2] at s1
  rw [e2] at s2
  exact ⟨s2, by linarith⟩

noncomputable def H9s (k : ℕ) : ℝ := 2 / (3 ^ k + 1)
noncomputable def H9v (k : ℕ) : ℝ := (3 ^ k + 2 * k - 1) / (3 ^ k + 1)

/-- The chain bound: `e` bounds `g - h*` on the edges `[r2,V1]` and `[V2,r1]`. -/
theorem H9_chain {K : Set (Space 3)} {g : Space 3 → ℝ} (H : H9Class K g) (c e : ℝ) (he : 0 ≤ e)
    (hE : 0 ≤ g ![0, 0, 0]) (hD : 0 ≤ g ![1, 4, 4]) (h2 : c ≤ g ![0, 1, 2]) (h1 : c ≤ g ![1, 2, 3])
    (e1 : ∀ l : ℝ, 1/3 ≤ l → l ≤ 1/2 → g ![l, 1, 2] ≤ c - 2 * l + e)
    (e2 : ∀ l : ℝ, 1/3 ≤ l → l ≤ 1/2 → g ![1 - l, 2, 3] ≤ c - 2 * l + e) (k : ℕ) :
    ((![0, 1, 1 + H9s k] : Space 3) ∈ K ∧ c * H9s k + H9v k - 2 * e ≤ g ![0, 1, 1 + H9s k]) ∧
    ((![1, 3 - H9s k, 3] : Space 3) ∈ K ∧ c * H9s k + H9v k - 2 * e ≤ g ![1, 3 - H9s k, 3]) := by
  induction k with
  | zero =>
    have a : H9s 0 = 1 := by norm_num [H9s]
    have b : H9v 0 = 0 := by norm_num [H9v]
    have a1 : (1 : ℝ) + 1 = 2 := by norm_num
    have a2 : (3 : ℝ) - 1 = 2 := by norm_num
    rw [a, b, a1, a2]
    exact ⟨⟨H.r2, by linarith⟩, ⟨H.r1, by linarith⟩⟩
  | succ k ih =>
    obtain ⟨⟨mA, bA⟩, ⟨mB, bB⟩⟩ := ih
    have q : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (3 ^ k + 1) / (3 * 3 ^ k + 1) := ⟨_, rfl⟩
    have l1 : 1/3 ≤ l := by rw [hl, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have l2 : l ≤ 1/2 := by rw [hl, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have r0 : l * (3 - H9s k) = 1 := by
      rw [hl, H9s]; field_simp; ring
    have r1 : H9s (k + 1) = l * H9s k := by
      rw [hl, H9s, H9s, pow_succ]; field_simp
    have r2 : H9v (k + 1) = l * (H9v k + 2) := by
      rw [hl, H9v, H9v, pow_succ]; push_cast; field_simp; ring
    obtain ⟨n1, u1⟩ := H9_half1 H l _ r0 l1 l2 mB
    obtain ⟨n2, u2⟩ := H9_half2 H l _ r0 l1 l2 mA
    have f1 := e1 l l1 l2
    have f2 := e2 l l1 l2
    have g1 := mul_le_mul_of_nonneg_left bB (by linarith : 0 ≤ l)
    have g2 := mul_le_mul_of_nonneg_left bA (by linarith : 0 ≤ l)
    have g3 := mul_nonneg (by linarith : 0 ≤ 1 - l) hE
    have g4 := mul_nonneg (by linarith : 0 ≤ 1 - l) hD
    have g5 : l * e ≤ 1/2 * e := mul_le_mul_of_nonneg_right l2 he
    rw [r1, r2]
    exact ⟨⟨n1, by nlinarith⟩, ⟨n2, by nlinarith⟩⟩

/-- An affine lower bound at four points passes to every convex combination. -/
lemma H9_aff4 {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g)
    (α β γ κ : ℝ) (a1 a2 a3 a4 : ℝ) {x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 x y z : ℝ}
    (m1 : (![x1, y1, z1] : Space 3) ∈ K ∧ α * x1 + β * y1 + γ * z1 + κ ≤ g ![x1, y1, z1])
    (m2 : (![x2, y2, z2] : Space 3) ∈ K ∧ α * x2 + β * y2 + γ * z2 + κ ≤ g ![x2, y2, z2])
    (m3 : (![x3, y3, z3] : Space 3) ∈ K ∧ α * x3 + β * y3 + γ * z3 + κ ≤ g ![x3, y3, z3])
    (m4 : (![x4, y4, z4] : Space 3) ∈ K ∧ α * x4 + β * y4 + γ * z4 + κ ≤ g ![x4, y4, z4])
    (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ a3) (p4 : 0 ≤ a4) (hs : a1 + a2 + a3 + a4 = 1)
    (hx : a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = x)
    (hy : a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4 = y)
    (hz : a1 * z1 + a2 * z2 + a3 * z3 + a4 * z4 = z) :
    α * x + β * y + γ * z + κ ≤ g ![x, y, z] := by
  have h := H9_conc4 (p := ![x, y, z]) H m1.1 m2.1 m3.1 m4.1 a1 a2 a3 a4 p1 p2 p3 p4 hs
    (by intro i; fin_cases i <;> simpa)
  have q1 := mul_le_mul_of_nonneg_left m1.2 p1
  have q2 := mul_le_mul_of_nonneg_left m2.2 p2
  have q3 := mul_le_mul_of_nonneg_left m3.2 p3
  have q4 := mul_le_mul_of_nonneg_left m4.2 p4
  have e : α * x + β * y + γ * z + κ = a1 * (α * x1 + β * y1 + γ * z1 + κ)
      + a2 * (α * x2 + β * y2 + γ * z2 + κ) + a3 * (α * x3 + β * y3 + γ * z3 + κ)
      + a4 * (α * x4 + β * y4 + γ * z4 + κ) := by
    rw [← hx, ← hy, ← hz]; linear_combination (-κ) * hs
  linarith

noncomputable def H9b (n : ℕ) : ℝ := n - 3 / 2 - 1 / 3 ^ n / 2

/-- The three pieces of `psi` with index `n`. -/
noncomputable def H9P1 (n : ℕ) (x y z : ℝ) : ℝ := H9b n * (z - y) + ((1 + 1 / 3 ^ n) * y - 2 * x)
noncomputable def H9P2 (n : ℕ) (y z : ℝ) : ℝ := H9b n * (z - y) + (1 + 1 / 3 ^ n)
noncomputable def H9P3 (n : ℕ) (x y z : ℝ) : ℝ :=
  H9b n * (z - y) + (2 * x - (1 + 1 / 3 ^ n) * z + 2 + 4 * (1 / 3 ^ n))

/-- The data at the vertices of the cells: `g - h* ≥ - 4 e (1 - u)` there. -/
structure H9Vert (K : Set (Space 3)) (g : Space 3 → ℝ) (c e : ℝ) : Prop where
  he : 0 ≤ e
  E : (![0, 0, 0] : Space 3) ∈ K ∧ 0 ≤ g ![0, 0, 0]
  D : (![1, 4, 4] : Space 3) ∈ K ∧ 0 ≤ g ![1, 4, 4]
  V1 : (![1/2, 1, 2] : Space 3) ∈ K ∧ c - 1 ≤ g ![1/2, 1, 2]
  V2 : (![1/2, 2, 3] : Space 3) ∈ K ∧ c - 1 ≤ g ![1/2, 2, 3]
  A : ∀ k, (![0, 1, 1 + H9s k] : Space 3) ∈ K ∧
    c * H9s k + H9v k - 4 * e * (1 - H9s k) ≤ g ![0, 1, 1 + H9s k]
  B : ∀ k, (![1, 3 - H9s k, 3] : Space 3) ∈ K ∧
    c * H9s k + H9v k - 4 * e * (1 - H9s k) ≤ g ![1, 3 - H9s k, 3]

/-- The tetrahedron of the middle piece. -/
lemma H9_cell2 {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g) {c e : ℝ}
    (V : H9Vert K g c e) (n : ℕ) {x y z : ℝ}
    (i1 : 2 * 3 ^ n * x ≤ (3 ^ n + 1) * (y - 1))
    (i2 : 2 * 3 ^ n * (1 - x) ≤ (3 ^ n + 1) * (3 - z))
    (i3 : 2 * (3 * 3 ^ n) * (1 - x) + 3 * (3 ^ n + 1) ≤ (3 * 3 ^ n + 1) * (4 - y))
    (i4 : 2 * (3 * 3 ^ n) * x + 3 * (3 ^ n + 1) ≤ (3 * 3 ^ n + 1) * z) :
    c * (z - y) + H9P2 n y z - 4 * e * (1 - (z - y)) ≤ g ![x, y, z] := by
  have q1 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  obtain ⟨A1, A2⟩ := V.A n
  obtain ⟨B1, B2⟩ := V.B n
  obtain ⟨A3, A4⟩ := V.A (n + 1)
  obtain ⟨B3, B4⟩ := V.B (n + 1)
  have v1 : H9v n = H9b n * H9s n + (1 + 1 / 3 ^ n) := by
    rw [H9v, H9b, H9s]; field_simp; ring
  have v2 : H9v (n + 1) = H9b n * H9s (n + 1) + (1 + 1 / 3 ^ n) := by
    rw [H9v, H9b, H9s, pow_succ]; push_cast; field_simp; ring
  have s1 : H9s n = 2 / (3 ^ n + 1) := rfl
  have s2 : H9s (n + 1) = 2 / (3 * 3 ^ n + 1) := by rw [H9s, pow_succ, mul_comm]
  have key := H9_aff4 H 0 (-(c + H9b n + 4 * e)) (c + H9b n + 4 * e) (1 + 1 / 3 ^ n - 4 * e)
    (((3 ^ n + 1) * (y - 1) - 2 * 3 ^ n * x) * (3 * 3 ^ n + 1) / (4 * 3 ^ n))
    (((3 ^ n + 1) * (3 - z) - 2 * 3 ^ n * (1 - x)) * (3 * 3 ^ n + 1) / (4 * 3 ^ n))
    (((3 * 3 ^ n + 1) * (4 - y) - 2 * (3 * 3 ^ n) * (1 - x) - 3 * (3 ^ n + 1)) * (3 ^ n + 1)
      / (4 * 3 ^ n))
    (((3 * 3 ^ n + 1) * z - 2 * (3 * 3 ^ n) * x - 3 * (3 ^ n + 1)) * (3 ^ n + 1) / (4 * 3 ^ n))
    (x := x) (y := y) (z := z)
    ⟨B3, by rw [v2] at B4; linarith⟩ ⟨A3, by rw [v2] at A4; linarith⟩
    ⟨B1, by rw [v1] at B2; linarith⟩ ⟨A1, by rw [v1] at A2; linarith⟩
    (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    (by field_simp; ring) (by field_simp; ring)
    (by rw [s1, s2]; field_simp; ring) (by rw [s1, s2]; field_simp; ring)
  rw [H9P2]
  linarith

/-- The first piece: the bipyramid over `E, A_(n-1), B_(n-1)`, cut in two tetrahedra. -/
lemma H9_cell1 {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g) {c e : ℝ}
    (V : H9Vert K g c e) (n : ℕ) {x y z : ℝ} (x0 : 0 ≤ x) (x1 : 3 * x ≤ z) (x2 : 2 * x ≤ y)
    (x3 : z ≤ 2 * y) (x4 : z ≤ y + 1)
    (i1 : (3 ^ n + 1) * (y - 1) ≤ 2 * 3 ^ n * x)
    (i2 : 2 * y ≤ (3 * 3 ^ n + 1) * (z - y))
    (i3 : ∀ m, n = m + 1 → (3 * 3 ^ m + 1) * (z - y) ≤ 2 * y ∧
      (3 * 3 ^ m + 1) * z ≤ 3 * (3 ^ m + 1) + 2 * (3 * 3 ^ m) * x) :
    c * (z - y) + H9P1 n x y z - 4 * e * (1 - (z - y)) ≤ g ![x, y, z] := by
  have q1 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  obtain ⟨A1, A2⟩ := V.A n
  obtain ⟨B1, B2⟩ := V.B n
  obtain ⟨A3, A4⟩ := V.A (n + 1)
  obtain ⟨E1, E2⟩ := V.E
  have he := V.he
  have v1 : H9v n = H9b n * H9s n + (1 + 1 / 3 ^ n) := by
    rw [H9v, H9b, H9s]; field_simp; ring
  have v3 : H9v n = H9b n * H9s n + (1 + 1 / 3 ^ n) * (3 - H9s n) - 2 := by
    rw [H9v, H9b, H9s]; field_simp; ring
  have v2 : H9v (n + 1) = H9b n * H9s (n + 1) + (1 + 1 / 3 ^ n) := by
    rw [H9v, H9b, H9s, pow_succ]; push_cast; field_simp; ring
  have s1 : H9s n = 2 / (3 ^ n + 1) := rfl
  have s2 : H9s (n + 1) = 2 / (3 * 3 ^ n + 1) := by rw [H9s, pow_succ, mul_comm]
  rw [H9P1]
  rcases le_total ((3 ^ n + 1) ^ 2 * z + 4 * 3 ^ n * x) ((3 ^ n + 3) * (3 ^ n + 1) * y) with hM | hM
  · have key := H9_aff4 H (-2) (1 + 1 / 3 ^ n - (c + H9b n + 4 * e)) (c + H9b n + 4 * e) (- 4 * e)
      (((3 ^ n + 1) * (1 - y) + 2 * 3 ^ n * x) / (3 ^ n + 1))
      (((3 * 3 ^ n + 1) * (z - y) - 2 * y) * (3 ^ n + 1) / (4 * 3 ^ n)) x
      (((3 ^ n + 3) * (3 ^ n + 1) * y - (3 ^ n + 1) ^ 2 * z - 4 * 3 ^ n * x) * (3 * 3 ^ n + 1)
        / (4 * 3 ^ n * (3 ^ n + 1)))
      (x := x) (y := y) (z := z)
      ⟨E1, by linarith⟩ ⟨A1, by rw [v1] at A2; linarith⟩
      ⟨B1, by rw [v3] at B2; linarith⟩ ⟨A3, by rw [v2] at A4; linarith⟩
      (div_nonneg (by linarith) (by positivity))
      (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) x0
      (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
      (by field_simp; ring) (by ring)
      (by rw [s1]; field_simp; ring) (by rw [s1, s2]; field_simp; ring)
    linarith
  · rcases n with _ | m
    · obtain ⟨V1, V2⟩ := V.V1
      have b0 : H9b 0 = -2 := by norm_num [H9b]
      have s0 : H9s 0 = 1 := by norm_num [H9s]
      have w0 : H9v 0 = 0 := by norm_num [H9v]
      rw [b0]
      norm_num at hM i1 i2 ⊢
      rw [s0] at A1 B1
      rw [s0, w0] at A2 B2
      have key := H9_aff4 H (-2) (2 - (c - 2 + 4 * e)) (c - 2 + 4 * e) (- 4 * e)
        (1 - (z - y)) (y - 2 * x) (2 * y - z) (2 * (x + z - 2 * y))
        (x := x) (y := y) (z := z)
        ⟨E1, by linarith⟩ ⟨A1, by linarith⟩
        ⟨B1, by linarith⟩ ⟨V1, by linarith⟩
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by ring) (by ring) (by ring) (by ring)
      linarith
    · obtain ⟨j1, j2⟩ := i3 m rfl
      obtain ⟨B5, B6⟩ := V.B m
      have p1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      have hp : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      have v4 : H9v m = H9b (m + 1) * H9s m + (1 + 1 / 3 ^ (m + 1)) * (3 - H9s m) - 2 := by
        rw [H9v, H9b, H9s, hp]; push_cast; field_simp; ring
      have s3 : H9s m = 2 / (3 ^ m + 1) := rfl
      rw [hp] at s1 hM
      have key := H9_aff4 H (-2) (1 + 1 / 3 ^ (m + 1) - (c + H9b (m + 1) + 4 * e))
        (c + H9b (m + 1) + 4 * e) (- 4 * e)
        ((3 * (3 ^ m + 1) + 2 * (3 * 3 ^ m) * x - (3 * 3 ^ m + 1) * z) / (3 * (3 ^ m + 1)))
        ((z - 3 * x) * (3 * 3 ^ m + 1) / (3 * (3 ^ m + 1)))
        ((2 * y - (3 * 3 ^ m + 1) * (z - y)) * (3 * 3 ^ m + 1) / (12 * 3 ^ m))
        (((3 * 3 ^ m + 1) ^ 2 * z + 4 * (3 * 3 ^ m) * x - (3 * 3 ^ m + 3) * (3 * 3 ^ m + 1) * y)
          / (12 * 3 ^ m))
        (x := x) (y := y) (z := z)
        ⟨E1, by linarith⟩ ⟨A1, by rw [v1] at A2; linarith⟩
        ⟨B1, by rw [v3] at B2; linarith⟩ ⟨B5, by rw [v4] at B6; linarith⟩
        (div_nonneg (by linarith) (by positivity))
        (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
        (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
        (div_nonneg (by linarith) (by positivity))
        (by field_simp; ring) (by field_simp; ring)
        (by rw [s1, s3]; field_simp; ring) (by rw [s1]; field_simp; ring)
      linarith

/-- The symmetry `(x, y, z) ↦ (1 - x, 4 - z, 4 - y)`. -/
def H9sig (p : Space 3) : Space 3 := ![1 - p 0, 4 - p 2, 4 - p 1]

lemma H9sig_mk (x y z : ℝ) : H9sig ![x, y, z] = ![1 - x, 4 - z, 4 - y] := by
  simp [H9sig]

lemma H9sig_conc {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g) :
    ConcaveOn ℝ (H9sig ⁻¹' K) (fun p => g (H9sig p)) := by
  have e : ∀ (p q : Space 3) (a b : ℝ), a + b = 1 →
      H9sig (a • p + b • q) = a • H9sig p + b • H9sig q := by
    intro p q a b h
    funext i
    fin_cases i <;> simp [H9sig]
    · linear_combination (-1 : ℝ) * h
    · linear_combination (-4 : ℝ) * h
    · linear_combination (-4 : ℝ) * h
  constructor
  · intro p hp q hq a b ha hb h
    show H9sig (a • p + b • q) ∈ K
    rw [e p q a b h]
    exact H.1 hp hq ha hb h
  · intro p hp q hq a b ha hb h
    show _ ≤ g (H9sig (a • p + b • q))
    rw [e p q a b h]
    exact H.2 hp hq ha hb h

lemma H9sig_vert {K : Set (Space 3)} {g : Space 3 → ℝ} {c e : ℝ} (V : H9Vert K g c e) :
    H9Vert (H9sig ⁻¹' K) (fun p => g (H9sig p)) c e := by
  refine ⟨V.he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := V.D
    simp only [Set.mem_preimage, H9sig_mk]; norm_num; exact h
  · have h := V.E
    simp only [Set.mem_preimage, H9sig_mk]; norm_num; exact h
  · have h := V.V2
    simp only [Set.mem_preimage, H9sig_mk]
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, show (4 : ℝ) - 2 = 2 by norm_num,
      show (4 : ℝ) - 1 = 3 by norm_num]
    exact h
  · have h := V.V1
    simp only [Set.mem_preimage, H9sig_mk]
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, show (4 : ℝ) - 3 = 1 by norm_num,
      show (4 : ℝ) - 2 = 2 by norm_num]
    exact h
  · intro k
    have h := V.B k
    simp only [Set.mem_preimage, H9sig_mk]
    rw [show (1 : ℝ) - 0 = 1 by norm_num, show (4 : ℝ) - (1 + H9s k) = 3 - H9s k by ring,
      show (4 : ℝ) - 1 = 3 by norm_num]
    exact h
  · intro k
    have h := V.A k
    simp only [Set.mem_preimage, H9sig_mk]
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (4 : ℝ) - 3 = 1 by norm_num,
      show (4 : ℝ) - (3 - H9s k) = 1 + H9s k by ring]
    exact h

/-- The third piece, by symmetry. -/
lemma H9_cell3 {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g) {c e : ℝ}
    (V : H9Vert K g c e) (n : ℕ) {x y z : ℝ} (x0 : x ≤ 1) (x1 : y ≤ 1 + 3 * x)
    (x2 : z ≤ 2 + 2 * x) (x3 : 2 * z ≤ y + 4) (x4 : z ≤ y + 1)
    (i1 : (3 ^ n + 1) * (3 - z) ≤ 2 * 3 ^ n * (1 - x))
    (i2 : 2 * (4 - z) ≤ (3 * 3 ^ n + 1) * (z - y))
    (i3 : ∀ m, n = m + 1 → (3 * 3 ^ m + 1) * (z - y) ≤ 2 * (4 - z) ∧
      (3 * 3 ^ m + 1) * (4 - y) ≤ 3 * (3 ^ m + 1) + 2 * (3 * 3 ^ m) * (1 - x)) :
    c * (z - y) + H9P3 n x y z - 4 * e * (1 - (z - y)) ≤ g ![x, y, z] := by
  have h := H9_cell1 (H9sig_conc H) (H9sig_vert V) n (x := 1 - x) (y := 4 - z) (z := 4 - y)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by
      intro m hm
      obtain ⟨a, b⟩ := i3 m hm
      exact ⟨by linarith, by linarith⟩)
  simp only [H9sig_mk] at h
  rw [show 1 - (1 - x) = x by ring, show 4 - (4 - y) = y by ring,
    show 4 - (4 - z) = z by ring] at h
  rw [H9P1] at h
  rw [H9P3]
  have e : 4 - y - (4 - z) = z - y := by ring
  rw [e] at h
  linarith

/-- The polytope. -/
structure H9Poly (x y z : ℝ) : Prop where
  x0 : 0 ≤ x
  x1 : x ≤ 1
  a1 : 2 * x ≤ y
  a2 : y ≤ 1 + 3 * x
  a3 : y ≤ z
  a4 : z ≤ y + 1
  a5 : 3 * x ≤ z
  a6 : z ≤ 2 + 2 * x
  a7 : z ≤ 2 * y
  a8 : 2 * z ≤ y + 4

noncomputable def H9F (n : ℕ) (x y z : ℝ) : ℝ := min (min (H9P1 n x y z) (H9P2 n y z)) (H9P3 n x y z)

lemma H9_exists_min {x y z : ℝ} (P : H9Poly x y z) (hu : y < z) :
    ∃ n, ∀ m, H9F n x y z ≤ H9F m x y z := by
  have t : Tendsto (fun n : ℕ => H9F n x y z) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    have t1 : Tendsto (fun n : ℕ => ((n : ℝ) + (-2)) * (z - y)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
        (sub_pos.2 hu)
    refine tendsto_atTop_mono (fun n => ?_) t1
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 / 3 ^ n := ⟨_, rfl⟩
    have T0 : 0 ≤ T := by rw [hT]; positivity
    have T1 : T ≤ 1 := by
      rw [hT, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have b : ((n : ℝ) + (-2)) * (z - y) ≤ H9b n * (z - y) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [H9b, ← hT]; linarith
    have hy : 0 ≤ T * y := mul_nonneg T0 (by linarith [P.x0, P.a1])
    have hz : 0 ≤ T * (4 - z) := mul_nonneg T0 (by linarith [P.x1, P.a6])
    rw [H9F, H9P1, H9P2, H9P3, ← hT]
    refine le_min (le_min ?_ ?_) ?_
    · linarith [P.a1]
    · linarith
    · linarith [P.a6]
  exact t.exists_forall_le

/-- The lower bound on the whole polytope: `g - h* ≥ - 4 e (1 - u)`, where `psi` is the minimum
of the `H9F n`. -/
theorem H9_lower {K : Set (Space 3)} {g : Space 3 → ℝ} (H : ConcaveOn ℝ K g) {c e : ℝ}
    (V : H9Vert K g c e) {x y z : ℝ} (P : H9Poly x y z) (hu : y < z) :
    ∃ n, (∀ m, H9F n x y z ≤ H9F m x y z) ∧
      c * (z - y) + H9F n x y z - 4 * e * (1 - (z - y)) ≤ g ![x, y, z] := by
  obtain ⟨n, hn⟩ := H9_exists_min P hu
  refine ⟨n, hn, ?_⟩
  have L1 : ∀ m, H9F n x y z ≤ H9P1 m x y z := fun m =>
    (hn m).trans ((min_le_left _ _).trans (min_le_left _ _))
  have L2 : ∀ m, H9F n x y z ≤ H9P2 m y z := fun m =>
    (hn m).trans ((min_le_left _ _).trans (min_le_right _ _))
  have L3 : ∀ m, H9F n x y z ≤ H9P3 m x y z := fun m => (hn m).trans (min_le_right _ _)
  have hp : ∀ m : ℕ, (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := fun m => by rw [pow_succ, mul_comm]
  have hq : (0 : ℝ) < 3 ^ n := by positivity
  have a1 := L1 n
  have a2 := L2 n
  have a3 := L3 n
  have b1 := L1 (n + 1)
  have b3 := L3 (n + 1)
  have bb : H9b (n + 1) = H9b n + 1 + 1 / 3 ^ n / 3 := by
    rw [H9b, H9b, hp]; push_cast; field_simp; ring
  have tt : (1 : ℝ) / 3 ^ (n + 1) = 1 / 3 ^ n / 3 := by rw [hp]; field_simp
  have T0 : 3 ^ n * (1 / 3 ^ n) = (1 : ℝ) := by field_simp
  rw [H9P1] at a1 b1
  rw [H9P2] at a2
  rw [H9P3] at a3 b3
  rw [bb, tt] at b1 b3
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 / 3 ^ n := ⟨_, rfl⟩
  rw [← hT] at a1 a2 a3 b1 b3 T0
  have mul : ∀ {A : ℝ}, 0 ≤ A → 0 ≤ 3 ^ n * A := fun h => mul_nonneg hq.le h
  have prev : ∀ m, n = m + 1 → H9b n = H9b m + 1 + T ∧ (1 : ℝ) / 3 ^ m = 3 * T ∧
      (3 : ℝ) ^ m * T = 1 / 3 := by
    intro m hm
    subst hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hT, H9b, H9b, hp]; push_cast; field_simp; ring
    · rw [hT, hp]; field_simp
    · rw [hT, hp]; field_simp
  rcases min_choice (min (H9P1 n x y z) (H9P2 n y z)) (H9P3 n x y z) with h | h
  · rcases min_choice (H9P1 n x y z) (H9P2 n y z) with h' | h'
    · have hF : H9F n x y z = H9P1 n x y z := by rw [H9F, h, h']
      have hF' := hF
      rw [H9P1, ← hT] at hF'
      rw [hF]
      refine H9_cell1 H V n P.x0 P.a5 P.a1 P.a7 P.a4 ?_ ?_ ?_
      · have := mul (sub_nonneg.2 (hF' ▸ a2)); linear_combination this - (y - 1) * T0
      · have := mul (sub_nonneg.2 (hF' ▸ b1)); linear_combination 3 * this - (3 * y - z) * T0
      · intro m hm
        obtain ⟨c1, c2, c3⟩ := prev m hm
        have hq' : (0 : ℝ) < 3 ^ m := by positivity
        have d1 := L1 m
        have d2 := L2 m
        rw [hF', H9P1, c1, c2] at d1
        rw [hF', H9P2, c1, c2] at d2
        have f1 := mul_nonneg hq'.le (sub_nonneg.2 d1)
        have f2 := mul_nonneg hq'.le (sub_nonneg.2 d2)
        exact ⟨by linear_combination 3 * f1 - (3 * z - 9 * y) * c3,
          by linear_combination 3 * f2 - (3 * z - 9) * c3⟩
    · have hF : H9F n x y z = H9P2 n y z := by rw [H9F, h, h']
      have hF' := hF
      rw [H9P2, ← hT] at hF'
      rw [hF]
      refine H9_cell2 H V n ?_ ?_ ?_ ?_
      · have := mul (sub_nonneg.2 (hF' ▸ a1)); linear_combination this - (1 - y) * T0
      · have := mul (sub_nonneg.2 (hF' ▸ a3)); linear_combination this - (z - 3) * T0
      · have := mul (sub_nonneg.2 (hF' ▸ b3)); linear_combination 3 * this - (y - 1) * T0
      · have := mul (sub_nonneg.2 (hF' ▸ b1)); linear_combination 3 * this - (3 - z) * T0
  · have hF : H9F n x y z = H9P3 n x y z := by rw [H9F, h]
    have hF' := hF
    rw [H9P3, ← hT] at hF'
    rw [hF]
    refine H9_cell3 H V n P.x1 P.a2 P.a6 P.a8 P.a4 ?_ ?_ ?_
    · have := mul (sub_nonneg.2 (hF' ▸ a2)); linear_combination this - (3 - z) * T0
    · have := mul (sub_nonneg.2 (hF' ▸ b3)); linear_combination 3 * this - (8 + y - 3 * z) * T0
    · intro m hm
      obtain ⟨c1, c2, c3⟩ := prev m hm
      have hq' : (0 : ℝ) < 3 ^ m := by positivity
      have d1 := L3 m
      have d2 := L2 m
      rw [hF', H9P3, c1, c2] at d1
      rw [hF', H9P2, c1, c2] at d2
      have f1 := mul_nonneg hq'.le (sub_nonneg.2 d1)
      have f2 := mul_nonneg hq'.le (sub_nonneg.2 d2)
      exact ⟨by linear_combination 3 * f1 - (9 * z - 3 * y - 24) * c3,
        by linear_combination 3 * f2 - (3 - 3 * y) * c3⟩

/-- The class together with the six sample inequalities `g ≥ h*`. -/
structure H9Data (K : Set (Space 3)) (g : Space 3 → ℝ) (c : ℝ) : Prop extends H9Class K g where
  V1 : (![1/2, 1, 2] : Space 3) ∈ K
  V2 : (![1/2, 2, 3] : Space 3) ∈ K
  gE : 0 ≤ g ![0, 0, 0]
  gD : 0 ≤ g ![1, 4, 4]
  g2 : c ≤ g ![0, 1, 2]
  g1 : c ≤ g ![1, 2, 3]
  gV1 : c - 1 ≤ g ![1/2, 1, 2]
  gV2 : c - 1 ≤ g ![1/2, 2, 3]

/-- The excess of `g` over `h*` at the two centroids of the face triangles. -/
noncomputable def H9m (g : Space 3 → ℝ) (c : ℝ) : ℝ :=
  max (g ![1/2, 4/3, 7/3]) (g ![1/2, 5/3, 8/3]) - (c - 1/3)

lemma H9_m_nonneg {K : Set (Space 3)} {g : Space 3 → ℝ} {c : ℝ} (H : H9Data K g c) :
    0 ≤ H9m g c := by
  have h := H9_aff4 H.conc (-2) 2 0 (c - 2) (1/3) (1/3) (1/3) 0
    (x := 1/2) (y := 4/3) (z := 7/3)
    ⟨H.r2, by linarith [H.g2]⟩ ⟨H.r1, by linarith [H.g1]⟩ ⟨H.V1, by linarith [H.gV1]⟩
    ⟨H.r2, by linarith [H.g2]⟩ (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := le_max_left (g ![1/2, 4/3, 7/3]) (g ![1/2, 5/3, 8/3])
  rw [H9m]; linarith

lemma H9_vert {K : Set (Space 3)} {g : Space 3 → ℝ} {c : ℝ} (H : H9Data K g c) :
    H9Vert K g c (3 * H9m g c) := by
  have hm := H9_m_nonneg H
  have m1 := le_max_left (g ![1/2, 4/3, 7/3]) (g ![1/2, 5/3, 8/3])
  have m2 := le_max_right (g ![1/2, 4/3, 7/3]) (g ![1/2, 5/3, 8/3])
  have hd : H9m g c = max (g ![1/2, 4/3, 7/3]) (g ![1/2, 5/3, 8/3]) - (c - 1/3) := rfl
  have ch := H9_chain H.toH9Class c (3 * H9m g c) (by linarith) H.gE H.gD H.g2 H.g1 (by
      intro l l1 l2
      have p := (H9_conc (p := ![l, 1, 2]) H.conc H.r2 H.V1 (2 * l) (by linarith) (by linarith)
        (by intro i; fin_cases i <;> simp <;> ring)).1
      have k := H9_conc4 (p := ![1/2, 4/3, 7/3]) H.conc p H.r1 H.V1 H.r2 (1/3) (1/3)
        ((1 - 2 * l) / 3) (2 * l / 3) (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by ring) (by intro i; fin_cases i <;> simp <;> ring)
      have k1 := mul_le_mul_of_nonneg_left H.gV1 (by linarith : 0 ≤ (1 - 2 * l) / 3)
      have k2 := mul_le_mul_of_nonneg_left H.g2 (by linarith : 0 ≤ 2 * l / 3)
      have k3 := H.g1
      linarith) (by
      intro l l1 l2
      have p := (H9_conc (p := ![1 - l, 2, 3]) H.conc H.r1 H.V2 (2 * l) (by linarith) (by linarith)
        (by intro i; fin_cases i <;> simp <;> ring)).1
      have k := H9_conc4 (p := ![1/2, 5/3, 8/3]) H.conc p H.r2 H.V2 H.r1 (1/3) (1/3)
        ((1 - 2 * l) / 3) (2 * l / 3) (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by ring) (by intro i; fin_cases i <;> simp <;> ring)
      have k1 := mul_le_mul_of_nonneg_left H.gV2 (by linarith : 0 ≤ (1 - 2 * l) / 3)
      have k2 := mul_le_mul_of_nonneg_left H.g1 (by linarith : 0 ≤ 2 * l / 3)
      have k3 := H.g2
      linarith)
  have s0 : H9s 0 = 1 := by norm_num [H9s]
  have v0 : H9v 0 = 0 := by norm_num [H9v]
  have sk : ∀ k, H9s (k + 1) ≤ 1/2 := by
    intro k
    have q : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    rw [H9s, pow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨by linarith, ⟨H.E, H.gE⟩, ⟨H.D, H.gD⟩, ⟨H.V1, H.gV1⟩, ⟨H.V2, H.gV2⟩, ?_, ?_⟩
  · intro k
    refine ⟨(ch k).1.1, ?_⟩
    rcases k with _ | k
    · rw [s0, v0, show (1 : ℝ) + 1 = 2 by norm_num]; linarith [H.g2]
    · have := mul_nonneg hm (by linarith [sk k] : 0 ≤ 1/2 - H9s (k + 1))
      linarith [(ch (k + 1)).1.2]
  · intro k
    refine ⟨(ch k).2.1, ?_⟩
    rcases k with _ | k
    · rw [s0, v0, show (3 : ℝ) - 1 = 2 by norm_num]; linarith [H.g1]
    · have := mul_nonneg hm (by linarith [sk k] : 0 ≤ 1/2 - H9s (k + 1))
      linarith [(ch (k + 1)).2.2]

/-- Near the centroid `C` of a face triangle the excess is at least half of that at `C`. -/
lemma H9_box {K : Set (Space 3)} {g : Space 3 → ℝ} {c : ℝ} (cE : ConcaveOn ℝ K g)
    (V : ∃ e, H9Vert K g c e) (h02 : (![0, 1, 2] : Space 3) ∈ K ∧ c ≤ g ![0, 1, 2])
    (h01 : (![1, 2, 3] : Space 3) ∈ K ∧ c ≤ g ![1, 2, 3]) {x y z : ℝ}
    (h1 : 1/6 ≤ y - 2 * x) (h2 : 1/6 ≤ 2 * y - z) (h3 : 1/6 ≤ 2 * (x + z - 2 * y))
    (h4 : z ≤ y + 1) :
    c * (z - y) + H9P1 0 x y z + 1/2 * (g ![1/2, 4/3, 7/3] - (c - 1/3)) ≤ g ![x, y, z] := by
  obtain ⟨e, V⟩ := V
  have p := H9_conc4 (p := ![2 * x - 1/2, 2 * y - 4/3, 2 * z - 7/3]) cE V.E.1 h02.1 h01.1 V.V1.1
    (2 * (1 - (z - y))) (2 * (y - 2 * x) - 1/3) (2 * (2 * y - z) - 1/3)
    (4 * (x + z - 2 * y) - 1/3) (by linarith) (by linarith) (by linarith) (by linarith)
    (by ring) (by intro i; fin_cases i <;> simp <;> ring)
  have mem : (![2 * x - 1/2, 2 * y - 4/3, 2 * z - 7/3] : Space 3) ∈ K := by
    have h := cE.1.sum_mem (t := Finset.univ)
      (w := ![2 * (1 - (z - y)), 2 * (y - 2 * x) - 1/3, 2 * (2 * y - z) - 1/3,
        4 * (x + z - 2 * y) - 1/3])
      (z := ![![0, 0, 0], ![0, 1, 2], ![1, 2, 3], ![1/2, 1, 2]])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (by intro i _; fin_cases i
          · exact V.E.1
          · exact h02.1
          · exact h01.1
          · exact V.V1.1)
    convert h using 1
    funext j
    fin_cases j <;> simp [Fin.sum_univ_four] <;> ring
  have memc : (![1/2, 4/3, 7/3] : Space 3) ∈ K := by
    have a := (H9_conc (p := ![1/4, 1, 2]) cE h02.1 V.V1.1 (1/2) (by norm_num) (by norm_num)
      (by intro i; fin_cases i <;> norm_num)).1
    exact (H9_conc (p := ![1/2, 4/3, 7/3]) cE a h01.1 (1/3) (by norm_num) (by norm_num)
      (by intro i; fin_cases i <;> norm_num)).1
  have k := (H9_conc (p := ![x, y, z]) cE memc mem (1/2) (by norm_num) (by norm_num)
      (by intro i; fin_cases i <;> simp <;> ring)).2
  have k1 := mul_le_mul_of_nonneg_left V.E.2 (by linarith : 0 ≤ 2 * (1 - (z - y)))
  have k2 := mul_le_mul_of_nonneg_left h02.2 (by linarith : 0 ≤ 2 * (y - 2 * x) - 1/3)
  have k3 := mul_le_mul_of_nonneg_left h01.2 (by linarith : 0 ≤ 2 * (2 * y - z) - 1/3)
  have k4 := mul_le_mul_of_nonneg_left V.V1.2 (by linarith : 0 ≤ 4 * (x + z - 2 * y) - 1/3)
  have b0 : H9b 0 = -2 := by norm_num [H9b]
  rw [H9P1, b0]
  norm_num
  linarith

lemma H9_box' {K : Set (Space 3)} {g : Space 3 → ℝ} {c : ℝ} (cE : ConcaveOn ℝ K g)
    (V : ∃ e, H9Vert K g c e) (h02 : (![0, 1, 2] : Space 3) ∈ K ∧ c ≤ g ![0, 1, 2])
    (h01 : (![1, 2, 3] : Space 3) ∈ K ∧ c ≤ g ![1, 2, 3]) {x y z : ℝ}
    (h1 : 1/6 ≤ 2 + 2 * x - z) (h2 : 1/6 ≤ 4 + y - 2 * z) (h3 : 1/6 ≤ 2 * (2 * z - x - y - 3))
    (h4 : z ≤ y + 1) :
    c * (z - y) + H9P3 0 x y z + 1/2 * (g ![1/2, 5/3, 8/3] - (c - 1/3)) ≤ g ![x, y, z] := by
  obtain ⟨e, V⟩ := V
  have h := H9_box (H9sig_conc cE) ⟨e, H9sig_vert V⟩
    (by simp only [Set.mem_preimage, H9sig_mk]; norm_num; exact h01)
    (by simp only [Set.mem_preimage, H9sig_mk]; norm_num; exact h02)
    (x := 1 - x) (y := 4 - z) (z := 4 - y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [H9sig_mk] at h
  rw [show 1 - (1 - x) = x by ring, show 4 - (4 - y) = y by ring,
    show 4 - (4 - z) = z by ring, show (1 : ℝ) - 1/2 = 1/2 by norm_num,
    show (4 : ℝ) - 7/3 = 5/3 by norm_num, show (4 : ℝ) - 4/3 = 8/3 by norm_num] at h
  rw [H9P1] at h
  rw [H9P3]
  have e : 4 - y - (4 - z) = z - y := by ring
  rw [e] at h
  linarith

lemma H9_shear : MeasurePreserving (fun v : Space 3 => (![v 0, v 1, v 2 - v 1] : Space 3)) := by
  have h := Real.volume_preserving_transvectionStruct
    (⟨2, 1, by decide, -1⟩ : Matrix.TransvectionStruct (Fin 3) ℝ)
  convert h using 1
  funext v i
  fin_cases i <;> simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Matrix.single, Matrix.one_apply] <;> ring

lemma H9_J1 (c : ℝ) (hc : 0 < c) : ∫ w in Set.Icc (47/48 : ℝ) 1, Real.exp (c * w)
    = (Real.exp c - Real.exp (c * (47/48))) / c := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => Real.exp (c * w) / c)]
  · simp only [mul_one]; ring
  · intro w _
    have h := (((hasDerivAt_id w).const_mul c).exp).div_const c
    refine h.congr_deriv ?_
    show Real.exp (c * w) * (c * 1) / c = Real.exp (c * w)
    field_simp
  · exact (by fun_prop : Continuous fun w => Real.exp (c * w)).intervalIntegrable _ _

lemma H9_J2 (c : ℝ) (hc : 0 < c) : ∫ w in Set.Icc (0 : ℝ) 1, (1 - w) * Real.exp (c * w)
    ≤ Real.exp c / c ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w => ((1 - w) / c + 1 / c ^ 2) * Real.exp (c * w))]
  · have : 0 ≤ ((1 - 0) / c + 1 / c ^ 2) * Real.exp (c * 0) := by positivity
    have e : ((1 - 1) / c + 1 / c ^ 2) * Real.exp (c * 1) = Real.exp c / c ^ 2 := by
      rw [mul_one]; ring
    simp only [e]; linarith
  · intro w _
    have h1 := ((hasDerivAt_id w).const_mul c).exp
    have h2 := (((hasDerivAt_id w).const_sub 1).div_const c).add_const (1 / c ^ 2)
    refine (h2.mul h1).congr_deriv ?_
    show -1 / c * Real.exp (c * w) + ((1 - w) / c + 1 / c ^ 2) * (Real.exp (c * w) * (c * 1))
      = (1 - w) * Real.exp (c * w)
    field_simp; ring
  · exact (by fun_prop : Continuous fun w => (1 - w) * Real.exp (c * w)).intervalIntegrable _ _

def H9S : Set (Space 3) := {p | H9Poly (p 0) (p 1) (p 2) ∧ p 1 < p 2}

/-- `φ` is the minimum of the pieces. -/
def H9IsPsi (φ : Space 3 → ℝ) : Prop := ∀ p ∈ H9S,
  (∀ m, φ p ≤ H9F m (p 0) (p 1) (p 2)) ∧ ∃ m, φ p = H9F m (p 0) (p 1) (p 2)

lemma H9_psi_bounds {φ : Space 3 → ℝ} (hφ : H9IsPsi φ) {p : Space 3} (hp : p ∈ H9S) :
    -2 ≤ φ p ∧ φ p ≤ 2 := by
  obtain ⟨h1, m, h2⟩ := hφ p hp
  obtain ⟨P, hu⟩ := hp
  constructor
  · obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 / 3 ^ m := ⟨_, rfl⟩
    have T0 : 0 ≤ T := by rw [hT]; positivity
    have T1 : T ≤ 1 := by
      rw [hT, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have b : (-2) * (p 2 - p 1) ≤ H9b m * (p 2 - p 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [H9b, ← hT]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hy : 0 ≤ T * p 1 := mul_nonneg T0 (by linarith [P.x0, P.a1])
    have hz : 0 ≤ T * (4 - p 2) := mul_nonneg T0 (by linarith [P.x1, P.a6])
    rw [h2, H9F, H9P1, H9P2, H9P3, ← hT]
    refine le_min (le_min ?_ ?_) ?_
    · linarith [P.a1, P.a4]
    · linarith [P.a4]
    · linarith [P.a6, P.a4]
  · have h := (h1 0).trans ((min_le_left _ _).trans (min_le_right _ _))
    have b0 : H9b 0 = -2 := by norm_num [H9b]
    rw [H9P2, b0] at h
    norm_num at h
    linarith

/-- The comparison function in the coordinates `(x, y, u)`. -/
noncomputable def H9W (m c y0 : ℝ) (v : Space 3) : ℝ :=
  m / 2 * Real.exp (-2) * ∏ i, (![(Set.Icc (23/48 : ℝ) (25/48)).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (y0 - 1/48) (y0 + 1/48)).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (47/48 : ℝ) 1).indicator (fun w => Real.exp (c * w))] : Fin 3 → ℝ → ℝ) i (v i)
  - 12 * m * Real.exp 2 * ∏ i, (![(Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (0 : ℝ) 4).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (0 : ℝ) 1).indicator (fun w => (1 - w) * Real.exp (c * w))] : Fin 3 → ℝ → ℝ) i (v i)

lemma H9_W_integral (m c y0 : ℝ) (hm : 0 ≤ m) (hc : 10 ^ 7 ≤ c) :
    Integrable (H9W m c y0) ∧ 0 ≤ ∫ v, H9W m c y0 v := by
  have c0 : 0 < c := by linarith
  have i1 : ∀ a b : ℝ, Integrable ((Set.Icc a b).indicator (fun _ => (1 : ℝ))) := fun a b =>
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have i2 : Integrable ((Set.Icc (47/48 : ℝ) 1).indicator (fun w => Real.exp (c * w))) :=
    ((by fun_prop : Continuous fun w => Real.exp (c * w)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have i3 : Integrable ((Set.Icc (0 : ℝ) 1).indicator (fun w => (1 - w) * Real.exp (c * w))) :=
    ((by fun_prop : Continuous fun w => (1 - w) * Real.exp (c * w)).integrableOn_Icc
      ).integrable_indicator measurableSet_Icc
  have I1 : Integrable (fun v : Space 3 => ∏ i,
      (![(Set.Icc (23/48 : ℝ) (25/48)).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (y0 - 1/48) (y0 + 1/48)).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (47/48 : ℝ) 1).indicator (fun w => Real.exp (c * w))] : Fin 3 → ℝ → ℝ) i (v i)) := by
    apply Integrable.fintype_prod
    intro i
    fin_cases i
    · exact i1 _ _
    · exact i1 _ _
    · exact i2
  have I2 : Integrable (fun v : Space 3 => ∏ i,
      (![(Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (0 : ℝ) 4).indicator (fun _ => (1 : ℝ)),
      (Set.Icc (0 : ℝ) 1).indicator (fun w => (1 - w) * Real.exp (c * w))]
        : Fin 3 → ℝ → ℝ) i (v i)) := by
    apply Integrable.fintype_prod
    intro i
    fin_cases i
    · exact i1 _ _
    · exact i1 _ _
    · exact i3
  refine ⟨(I1.const_mul _).sub (I2.const_mul _), ?_⟩
  have e : ∫ v, H9W m c y0 v = m / 2 * Real.exp (-2) * ((1/24) * (1/24) *
      ((Real.exp c - Real.exp (c * (47/48))) / c)) - 12 * m * Real.exp 2 * (1 * 4 *
        ∫ w in Set.Icc (0 : ℝ) 1, (1 - w) * Real.exp (c * w)) := by
    unfold H9W
    rw [integral_sub (I1.const_mul _) (I2.const_mul _), integral_const_mul, integral_const_mul,
      integral_fintype_prod_volume_eq_prod, integral_fintype_prod_volume_eq_prod,
      Fin.prod_univ_three, Fin.prod_univ_three]
    have k : ∀ a b : ℝ, a ≤ b → ∫ x, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) x = b - a := by
      intro a b h
      rw [integral_indicator measurableSet_Icc]
      simp [h]
    have k1 := k (23/48) (25/48) (by norm_num)
    have k2 := k (y0 - 1/48) (y0 + 1/48) (by linarith)
    have k3 := k 0 1 (by norm_num)
    have k4 := k 0 4 (by norm_num)
    have k5 := H9_J1 c c0
    rw [← integral_indicator measurableSet_Icc] at k5
    have k6 := integral_indicator (μ := volume) (f := fun w : ℝ => (1 - w) * Real.exp (c * w))
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [k1, k2, k3, k4, k5, k6]
    ring
  rw [e]
  have J2 := H9_J2 c c0
  have x1 : Real.exp (c * (47/48)) ≤ Real.exp c / 2 := by
    have h : Real.exp (c * (47/48)) * 2 ≤ Real.exp c := by
      have h2 : (2 : ℝ) ≤ Real.exp (c / 48) := by
        have := Real.add_one_le_exp (c / 48); linarith
      calc Real.exp (c * (47/48)) * 2 ≤ Real.exp (c * (47/48)) * Real.exp (c / 48) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp c := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have x2 : Real.exp c / (2 * c) ≤ (Real.exp c - Real.exp (c * (47/48))) / c := by
    rw [div_le_div_iff₀ (by positivity) c0]
    have := mul_le_mul_of_nonneg_right x1 c0.le
    linarith
  have x3 : Real.exp 2 ≤ 55 * Real.exp (-2) := by
    have h : Real.exp 2 = Real.exp 4 * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
    have h4 : Real.exp 4 ≤ 55 := by
      have h1 := Real.exp_one_lt_d9
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h1.le 4
        _ ≤ 55 := by norm_num
    rw [h]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have x4 : Real.exp c / c ^ 2 ≤ Real.exp c / (2 * c) / 5000000 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Real.exp c * c)
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp c / (2 * c) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  rw [← hA] at x2 x4
  have y1 : Real.exp (-2) * ((1/24) * (1/24) * A) * (m / 2) ≤ m / 2 * Real.exp (-2) *
      ((1/24) * (1/24) * ((Real.exp c - Real.exp (c * (47/48))) / c)) := by
    have := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ m / 2 * Real.exp (-2) * (1/576))
    linarith
  have y2 : 12 * m * Real.exp 2 * (1 * 4 *
      ∫ w in Set.Icc (0 : ℝ) 1, (1 - w) * Real.exp (c * w)) ≤
      48 * m * (55 * Real.exp (-2)) * (A / 5000000) := by
    have a1 := mul_le_mul_of_nonneg_left (J2.trans x4) (by positivity : 0 ≤ 48 * m * Real.exp 2)
    have a2 := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ 48 * m * (A / 5000000))
    linarith
  have y3 : 0 ≤ m * Real.exp (-2) * A := by positivity
  linarith

lemma H9_W_le {m c y0 : ℝ} (hm : 0 ≤ m) {S : Set (Space 3)} {φ g : Space 3 → ℝ}
    (hS : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 4 ∧ 0 ≤ p 2 - p 1 ∧ p 2 - p 1 ≤ 1 ∧
      -2 ≤ φ p ∧ φ p ≤ 2 ∧ -(12 * m * (1 - (p 2 - p 1))) ≤ g p - (c * (p 2 - p 1) + φ p))
    (hB : ∀ p : Space 3, 23/48 ≤ p 0 → p 0 ≤ 25/48 → y0 - 1/48 ≤ p 1 → p 1 ≤ y0 + 1/48 →
      47/48 ≤ p 2 - p 1 → p 2 - p 1 ≤ 1 → p ∈ S ∧ m / 2 ≤ g p - (c * (p 2 - p 1) + φ p))
    (p : Space 3) :
    H9W m c y0 ![p 0, p 1, p 2 - p 1] ≤ S.indicator (fun p =>
      (g p - (c * (p 2 - p 1) + φ p)) * Real.exp (c * (p 2 - p 1) + φ p)) p := by
  have e2 := (Real.exp_pos 2).le
  have en := (Real.exp_pos (-2)).le
  unfold H9W
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨u, hu⟩ : ∃ u, u = p 2 - p 1 := ⟨_, rfl⟩
  rw [← hu]
  have neg0 : 0 ≤ 12 * m * Real.exp 2 * ((Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (p 0) *
      (Set.Icc (0 : ℝ) 4).indicator (fun _ => (1 : ℝ)) (p 1) *
      (Set.Icc (0 : ℝ) 1).indicator (fun w => (1 - w) * Real.exp (c * w)) u) := by
    have a1 : 0 ≤ (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (p 0) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have a2 : 0 ≤ (Set.Icc (0 : ℝ) 4).indicator (fun _ => (1 : ℝ)) (p 1) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have a3 : 0 ≤ (Set.Icc (0 : ℝ) 1).indicator (fun w => (1 - w) * Real.exp (c * w)) u :=
      Set.indicator_nonneg (fun w hw => mul_nonneg (by linarith [hw.2]) (Real.exp_pos _).le) _
    positivity
  by_cases hb : (23/48 ≤ p 0 ∧ p 0 ≤ 25/48) ∧ (y0 - 1/48 ≤ p 1 ∧ p 1 ≤ y0 + 1/48) ∧
      (47/48 ≤ u ∧ u ≤ 1)
  · obtain ⟨b1, b2, b3⟩ := hb
    obtain ⟨pS, k⟩ := hB p b1.1 b1.2 b2.1 b2.2 (hu ▸ b3.1) (hu ▸ b3.2)
    obtain ⟨-, -, -, -, -, -, f1, -⟩ := hS p pS
    rw [Set.indicator_of_mem pS, ← hu]
    rw [← hu] at k
    rw [Set.indicator_of_mem (show p 0 ∈ Set.Icc (23/48 : ℝ) (25/48) from b1),
      Set.indicator_of_mem (show p 1 ∈ Set.Icc (y0 - 1/48) (y0 + 1/48) from b2),
      Set.indicator_of_mem (show u ∈ Set.Icc (47/48 : ℝ) 1 from b3)]
    have x1 : Real.exp (-2) * Real.exp (c * u) ≤ Real.exp (c * u + φ p) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have x2 := mul_le_mul k x1 (by positivity) (by linarith)
    linarith
  · have z : (Set.Icc (23/48 : ℝ) (25/48)).indicator (fun _ => (1 : ℝ)) (p 0) *
        (Set.Icc (y0 - 1/48) (y0 + 1/48)).indicator (fun _ => (1 : ℝ)) (p 1) *
        (Set.Icc (47/48 : ℝ) 1).indicator (fun w => Real.exp (c * w)) u = 0 := by
      by_contra h
      apply hb
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
      have h3 := right_ne_zero_of_mul h
      have g1 : p 0 ∈ Set.Icc (23/48 : ℝ) (25/48) := Set.mem_of_indicator_ne_zero h1
      have g2 : p 1 ∈ Set.Icc (y0 - 1/48) (y0 + 1/48) := Set.mem_of_indicator_ne_zero h2
      have g3 : u ∈ Set.Icc (47/48 : ℝ) 1 := Set.mem_of_indicator_ne_zero h3
      exact ⟨g1, g2, g3⟩
    rw [z]
    by_cases pS : p ∈ S
    · obtain ⟨h1, h2, h3, h4, h5, h6, -, f2, k⟩ := hS p pS
      rw [← hu] at h5 h6 k
      rw [Set.indicator_of_mem pS, ← hu,
        Set.indicator_of_mem (show p 0 ∈ Set.Icc (0 : ℝ) 1 from ⟨h1, h2⟩),
        Set.indicator_of_mem (show p 1 ∈ Set.Icc (0 : ℝ) 4 from ⟨h3, h4⟩),
        Set.indicator_of_mem (show u ∈ Set.Icc (0 : ℝ) 1 from ⟨h5, h6⟩)]
      have x1 : Real.exp (c * u + φ p) ≤ Real.exp 2 * Real.exp (c * u) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have x2 := mul_le_mul_of_nonneg_left x1
        (mul_nonneg (by linarith) (by linarith) : 0 ≤ 12 * m * (1 - u))
      have x3 := mul_le_mul_of_nonneg_right k (Real.exp_pos (c * u + φ p)).le
      linarith
    · rw [Set.indicator_of_notMem pS]
      linarith

/-- KEY INEQUALITY (step S2). -/
theorem H9_key {K : Set (Space 3)} {g φ : Space 3 → ℝ} {c : ℝ} (H : H9Data K g c)
    (hφ : H9IsPsi φ) (hc : 10 ^ 7 ≤ c) :
    0 ≤ ∫ p in H9S, (g p - (c * (p 2 - p 1) + φ p)) * Real.exp (c * (p 2 - p 1) + φ p) := by
  have hm := H9_m_nonneg H
  have V := H9_vert H
  have vec : ∀ p : Space 3, ![p 0, p 1, p 2] = p := by
    intro p; funext i; fin_cases i <;> rfl
  have hS : ∀ p ∈ H9S, 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 4 ∧ 0 ≤ p 2 - p 1 ∧ p 2 - p 1 ≤ 1 ∧
      -2 ≤ φ p ∧ φ p ≤ 2 ∧
      -(12 * H9m g c * (1 - (p 2 - p 1))) ≤ g p - (c * (p 2 - p 1) + φ p) := by
    intro p hp
    obtain ⟨f1, f2⟩ := H9_psi_bounds hφ hp
    obtain ⟨n, -, h⟩ := H9_lower H.conc V hp.1 hp.2
    have h' := (hφ p hp).1 n
    rw [vec] at h
    obtain ⟨P, hu⟩ := hp
    exact ⟨P.x0, P.x1, by linarith [P.x0, P.a1], by linarith [P.x1, P.a2], by linarith,
      by linarith [P.a4], f1, f2, by linarith⟩
  have fin : ∀ y0 : ℝ, (∀ p : Space 3, 23/48 ≤ p 0 → p 0 ≤ 25/48 → y0 - 1/48 ≤ p 1 →
      p 1 ≤ y0 + 1/48 → 47/48 ≤ p 2 - p 1 → p 2 - p 1 ≤ 1 →
      p ∈ H9S ∧ H9m g c / 2 ≤ g p - (c * (p 2 - p 1) + φ p)) →
      0 ≤ ∫ p in H9S, (g p - (c * (p 2 - p 1) + φ p)) * Real.exp (c * (p 2 - p 1) + φ p) := by
    intro y0 hB
    obtain ⟨w1, w2⟩ := H9_W_integral (H9m g c) c y0 hm hc
    have mS : MeasurableSet H9S := by
      have e : H9S = {p : Space 3 | 0 ≤ p 0} ∩ {p | p 0 ≤ 1} ∩ {p | 2 * p 0 ≤ p 1} ∩
          {p | p 1 ≤ 1 + 3 * p 0} ∩ {p | p 1 ≤ p 2} ∩ {p | p 2 ≤ p 1 + 1} ∩ {p | 3 * p 0 ≤ p 2} ∩
          {p | p 2 ≤ 2 + 2 * p 0} ∩ {p | p 2 ≤ 2 * p 1} ∩ {p | 2 * p 2 ≤ p 1 + 4} ∩
          {p | p 1 < p 2} := by
        ext p
        constructor
        · rintro ⟨P, h⟩
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨P.x0, P.x1⟩, P.a1⟩, P.a2⟩, P.a3⟩, P.a4⟩, P.a5⟩, P.a6⟩, P.a7⟩, P.a8⟩, h⟩
        · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, l⟩
          exact ⟨⟨a, b, d, e, f, g, h, i, j, k⟩, l⟩
      rw [e]
      refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
        (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
        (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_)
        ?_) ?_) ?_) ?_
      any_goals exact measurableSet_le (by fun_prop) (by fun_prop)
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    by_cases hi : IntegrableOn (fun p : Space 3 =>
        (g p - (c * (p 2 - p 1) + φ p)) * Real.exp (c * (p 2 - p 1) + φ p)) H9S
    · rw [← integral_indicator mS]
      have sh := H9_shear
      have s1 : Integrable (fun p : Space 3 => H9W (H9m g c) c y0 ![p 0, p 1, p 2 - p 1]) :=
        (sh.integrable_comp w1.aestronglyMeasurable).2 w1
      have s2 : ∫ p : Space 3, H9W (H9m g c) c y0 ![p 0, p 1, p 2 - p 1]
          = ∫ v, H9W (H9m g c) c y0 v := by
        have h := integral_map (μ := volume) sh.measurable.aemeasurable
          (f := H9W (H9m g c) c y0) (by rw [sh.map_eq]; exact w1.aestronglyMeasurable)
        rw [sh.map_eq] at h
        exact h.symm
      calc (0 : ℝ) ≤ ∫ p : Space 3, H9W (H9m g c) c y0 ![p 0, p 1, p 2 - p 1] := by rw [s2]; exact w2
        _ ≤ _ := integral_mono s1 (hi.integrable_indicator mS) (fun p => H9_W_le hm hS hB p)
    · rw [integral_undef hi]
  rcases le_total (g ![1/2, 5/3, 8/3]) (g ![1/2, 4/3, 7/3]) with h | h
  · refine fin (4/3) (fun p b1 b2 b3 b4 b5 b6 => ?_)
    have pS : p ∈ H9S := ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    have k := H9_box H.conc ⟨_, V⟩ ⟨H.r2, H.g2⟩ ⟨H.r1, H.g1⟩ (x := p 0) (y := p 1) (z := p 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have k' := ((hφ p pS).1 0).trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [vec] at k
    refine ⟨pS, ?_⟩
    rw [H9m, max_eq_left h]
    linarith
  · refine fin (5/3) (fun p b1 b2 b3 b4 b5 b6 => ?_)
    have pS : p ∈ H9S := ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
    have k := H9_box' H.conc ⟨_, V⟩ ⟨H.r2, H.g2⟩ ⟨H.r1, H.g1⟩ (x := p 0) (y := p 1) (z := p 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have k' := ((hφ p pS).1 0).trans (min_le_right _ _)
    rw [vec] at k
    refine ⟨pS, ?_⟩
    rw [H9m, max_eq_right h]
    linarith

theorem L_min_of_key {n p : ℕ} (X : Fin n → Space 3) (V : Fin p → Space 3)
    (K : Set (Space 3)) (hK : IsCompact K) (hV : ∀ i, V i ∈ K)
    (hKV : K ⊆ convexHull ℝ (Set.range V)) (hKc : Convex ℝ K)
    (hKX : ∀ S : Set (Space 3), Convex ℝ S → (∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S ∧ x ⊔ y ∈ S) →
      (∀ i, X i ∈ S) → K ⊆ S)
    (hXK : ∀ i, X i ∈ K) (h : Space 3 → ℝ) (C : ℝ) (hhm : Measurable h) (hhb : ∀ x ∈ K, |h x| ≤ C) (f : Density 3)
    (hfK : ∀ x ∈ K, f x = Real.exp (h x)) (hf0 : ∀ x, x ∉ K → f x = 0)
    (hf : IsLogConcaveDensity f)
    (key : ∀ φ : Space 3 → ℝ, ConcaveOn ℝ K φ → IntegrableOn φ K volume →
      (∀ x ∈ K, ∀ y ∈ K, x ⊓ y ∈ K → x ⊔ y ∈ K → φ x + φ y ≤ φ (x ⊓ y) + φ (x ⊔ y)) →
      (∀ i, h (X i) ≤ φ (X i)) →
      IntegrableOn (fun x => (φ x - h x) * Real.exp (h x)) K volume →
      0 ≤ ∫ x in K, (φ x - h x) * Real.exp (h x)) :
    ∀ g : Density 3, IsLogConcaveDensity g → IsMTP2 g → ∀ c : ℝ, 0 < c →
      (∀ i, f (X i) ≤ c * g (X i)) → 1 ≤ c := by
  intro g hg hgm c hc hgX
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hgX0 : ∀ i, 0 < g (X i) := by
    intro i
    have h1 : 0 < c * g (X i) := lt_of_lt_of_le (by rw [hfK _ (hXK i)]; exact Real.exp_pos _) (hgX i)
    exact pos_of_mul_pos_right h1 hc.le
  have hpos : ∀ x ∈ K, 0 < g x := by
    refine hKX {x | 0 < g x} (H7_pos_convex hg.2.2.2) (fun x hx y hy => ?_) hgX0
    have h1 : 0 < g (x ⊓ y) * g (x ⊔ y) := lt_of_lt_of_le (mul_pos hx hy) (hgm x y)
    exact ⟨pos_of_mul_pos_left h1 (hg.1 _), pos_of_mul_pos_right h1 (hg.1 _)⟩
  obtain ⟨M, hM0, hM⟩ := H7_bounded hg
  have hlow : ∃ m, 0 < m ∧ ∀ x ∈ K, m ≤ g x := by
    rcases isEmpty_or_nonempty (Fin p) with he | he
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have h1 := hKV hx
      rw [Set.range_eq_empty, convexHull_empty] at h1
      exact h1.elim
    · obtain ⟨j, hj⟩ := Finite.exists_min fun i => g (V i)
      refine ⟨g (V j), hpos _ (hV j), fun x hx => ?_⟩
      by_contra hlt
      have h1 : convexHull ℝ (Set.range V) ⊆ {z | g x < g z} := convexHull_min
        (by rintro _ ⟨i, rfl⟩; exact lt_of_lt_of_le (not_le.1 hlt) (hj i))
        (H3_convex_level hg.1 hg.2.2.2 (g x))
      have h2 : g x < g x := h1 (hKV hx)
      exact lt_irrefl _ h2
  obtain ⟨m, hm0, hm⟩ := hlow
  set φ : Space 3 → ℝ := fun x => Real.log (g x) + Real.log c with hφ
  have hφe : ∀ x ∈ K, Real.exp (φ x) = c * g x := fun x hx => by
    rw [hφ]; simp only; rw [Real.exp_add, Real.exp_log hc, Real.exp_log (hpos x hx), mul_comm]
  have hφc : ConcaveOn ℝ K φ :=
    ((H6_log_concaveOn hg.2.2.2).subset hpos hKc).add_const _
  have hφi : IntegrableOn φ K volume := by
    refine Integrable.add ?_ (integrableOn_const hKf)
    refine Measure.integrableOn_of_bounded (M := max |Real.log m| |Real.log M|) hKf
      (Real.measurable_log.comp_aemeasurable hg.2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hKm] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (Real.log_le_log hm0 (hm x hx)) (Real.log_le_log (hpos x hx) (hM x))
  have hhi : IntegrableOn h K volume := by
    refine Measure.integrableOn_of_bounded (M := C) hKf hhm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact hhb x hx
  have heb : ∀ x ∈ K, ‖Real.exp (h x)‖ ≤ Real.exp C := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hhb x hx))
  have hei : IntegrableOn (fun x => Real.exp (h x)) K volume := by
    refine Measure.integrableOn_of_bounded (M := Real.exp C) hKf hhm.exp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact heb x hx
  have hFi : IntegrableOn (fun x => (φ x - h x) * Real.exp (h x)) K volume :=
    ((hφi.sub hhi).norm.const_mul (Real.exp C)).mono'
      ((hφi.sub hhi).aestronglyMeasurable.mul hhm.exp.aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem hKm] with x hx
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (heb x hx) (norm_nonneg _))
  have hs : ∀ x ∈ K, ∀ y ∈ K, x ⊓ y ∈ K → x ⊔ y ∈ K →
      φ x + φ y ≤ φ (x ⊓ y) + φ (x ⊔ y) := by
    intro x hx y hy h1 h2
    have h3 := Real.log_le_log (mul_pos (hpos x hx) (hpos y hy)) (hgm x y)
    rw [Real.log_mul (hpos x hx).ne' (hpos y hy).ne',
      Real.log_mul (hpos _ h1).ne' (hpos _ h2).ne'] at h3
    simp only [hφ]
    linarith
  have hX2 : ∀ i, h (X i) ≤ φ (X i) := by
    intro i
    rw [← Real.exp_le_exp, hφe _ (hXK i), ← hfK _ (hXK i)]
    exact hgX i
  have h1 := key φ hφc hφi hs hX2 hFi
  have h2 : (∫ x in K, ((φ x - h x) * Real.exp (h x) + Real.exp (h x))) ≤ ∫ x in K, c * g x := by
    refine setIntegral_mono_on (hFi.add hei) (hg.2.1.const_mul c).integrableOn hKm fun x hx => ?_
    rw [← hφe x hx]
    have h3 := Real.add_one_le_exp (φ x - h x)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (h x)).le
    rw [← Real.exp_add, sub_add_cancel] at h4
    linarith
  rw [integral_add hFi hei] at h2
  have h5 : ∫ x in K, Real.exp (h x) = 1 := by
    rw [← hf.2.2.1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
    exact setIntegral_congr_fun hKm fun x hx => (hfK x hx).symm
  have h6 : ∫ x in K, c * g x ≤ c := by
    rw [integral_const_mul]
    have := (setIntegral_le_integral (s := K) hg.2.1 (Eventually.of_forall hg.1)).trans_eq hg.2.2.1
    exact mul_le_of_le_one_right hc.le this
  linarith

/-- The candidate is not a tent, for every slope `c` and every `t > 0`. -/
theorem f8_not_tent {c t k : ℝ} (ht : 0 < t) (hk : (∫ v, f8 c t k v) = 1) :
    ¬ HasTentForm (f8 c t k) := by
  rintro ⟨m, poles, heights, hT⟩
  have hf : IsLogConcaveDensity (f8 c t k) :=
    ⟨f8_nonneg _ _ _, f8_integrable _ _ _, hk, f8_logConcave ht.le⟩
  obtain ⟨r1, r2, r3⟩ := H6_tent_regular poles heights hf (f8_isMTP2 ht.le) hT
  have hpos : ∀ x ∈ K8, 0 < tentDensity poles heights x := fun x hx =>
    lt_of_lt_of_le (by rw [f8_mem hx]; exact Real.exp_pos _) (r3 x)
  have L : ∀ x ∈ K8, Real.log (tentDensity poles heights x) =
      c * (x 2 - x 1) + t * psi8 x + k := by
    intro x hx
    obtain ⟨p, p1, -, p3⟩ := H6_eq_on_segments r1.1 (f8_nonneg c t k)
      (H6_log_concaveOn r1.2.2.2) (H6_log_concaveOn hf.2.2.2) hT.symm r1.2.2.1
    have h1 : tentDensity poles heights x ≤ f8 c t k x := by
      refine f8_ge_of_segment ht.le (hpos x hx) p1 (fun s h0 h1 => ?_)
        fun s h0 h1 => p3 x (Or.inl (hpos x hx)) s h0 h1
      have h2 := r1.2.2.2 x p (1 - s) (by linarith) (by linarith)
      rwa [sub_sub_cancel] at h2
    rw [le_antisymm h1 (r3 x), f8_mem hx, Real.log_exp]
  have lE : Real.log (tentDensity poles heights ![0, 0, 0]) = k := by
    rw [L _ K8_E, psi8_E]
    change c * ((0 : ℝ) - 0) + t * 0 + k = k
    ring
  have lD : Real.log (tentDensity poles heights ![1, 4, 4]) = k := by
    rw [L _ K8_D, psi8_D]
    change c * ((4 : ℝ) - 4) + t * 0 + k = k
    ring
  have l1 : Real.log (tentDensity poles heights ![1, 2, 3]) = c + k := by
    rw [L _ K8_r1, psi8_r1]
    change c * ((3 : ℝ) - 2) + t * 0 + k = c + k
    ring
  have l2 : Real.log (tentDensity poles heights ![0, 1, 2]) = c + k := by
    rw [L _ K8_r2, psi8_r2]
    change c * ((2 : ℝ) - 1) + t * 0 + k = c + k
    ring
  have lA : Real.log (tentDensity poles heights ![0, 1, 1]) = t + k := by
    rw [L _ K8_A, psi8_A]
    change c * ((1 : ℝ) - 1) + t * 1 + k = t + k
    ring
  have lB : Real.log (tentDensity poles heights ![1, 3, 3]) = t + k := by
    rw [L _ K8_B, psi8_B]
    change c * ((3 : ℝ) - 3) + t * 1 + k = t + k
    ring
  have lo : Real.log (tentDensity poles heights ![1/3, 1, 2]) = c - 2 / 3 * t + k := by
    rw [L _ K8_o1, psi8_o1]
    change c * ((2 : ℝ) - 1) + t * (-2 / 3) + k = c - 2 / 3 * t + k
    ring
  have lq : Real.log (tentDensity poles heights ![2/3, 2, 3]) = c - 2 / 3 * t + k := by
    rw [L _ K8_q, psi8_q]
    change c * ((3 : ℝ) - 2) + t * (-2 / 3) + k = c - 2 / 3 * t + k
    ring
  exact H6_tent_false poles heights _ rfl r2 (hpos _ K8_E) (hpos _ K8_D) (hpos _ K8_r2)
    (hpos _ K8_r1) (hpos _ K8_A) (hpos _ K8_B) (by linarith) (by linarith) (by linarith)

lemma L_isPsi : H9IsPsi psi8 := by
  intro p hp
  have hK : K3 (p 0) (p 1) (p 2) := by
    obtain ⟨⟨a, b, c, d, e, f, g, h, i, j⟩, -⟩ := hp
    exact ⟨a, b, c, d, e, f, g, h, i, j⟩
  have e : ∀ n : ℕ, R3 ((n + 1 : ℕ) : ℝ) (t8 (n + 1)) (p 0) (p 1) (p 2) = H9F n (p 0) (p 1) (p 2) := by
    intro n
    have ht : t8 (n + 1) = 1 / 3 ^ n := by
      unfold t8
      rw [pow_succ, one_div, one_div, inv_pow]
      ring
    unfold R3 H9F
    rw [ht]
    congr 1
    · congr 1
      · unfold Q1 H9P1 H9b; push_cast; ring
      · unfold Q2 H9P2 H9b; push_cast; ring
    · unfold Q3 H9P3 H9b; push_cast; ring
  have hle : ∀ m, psi8 p ≤ H9F m (p 0) (p 1) (p 2) := fun m => by
    rw [← e m]
    exact psi3_le ⟨m + 1, rfl, rfl⟩ hK
  refine ⟨hle, ?_⟩
  obtain ⟨n, hn⟩ := H9_exists_min hp.1 hp.2
  refine ⟨n, le_antisymm (hle n) (le_psi3 hK ?_)⟩
  rintro a t ⟨m, rfl, rfl⟩ hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
    have : 1 ≤ m := by exact_mod_cast hm
    omega⟩
  rw [e m']
  exact hn m'

lemma L_ae : K8 =ᵐ[volume] H9S := by
  have h0 : volume {v : Space 3 | v 1 = v 2} = 0 := by
    have h1 := Measure.addHaar_submodule (volume : Measure (Space 3))
      (LinearMap.ker ((LinearMap.proj 1 : Space 3 →ₗ[ℝ] ℝ) - LinearMap.proj 2)) (by
        intro h
        have h2 : (![0, 1, 0] : Space 3) ∈ LinearMap.ker
          ((LinearMap.proj 1 : Space 3 →ₗ[ℝ] ℝ) - LinearMap.proj 2) := by rw [h]; trivial
        simp at h2)
    refine measure_mono_null (fun v hv => ?_) h1
    have hv' : v 1 = v 2 := hv
    simp [hv']
  have h1 : ∀ᵐ v : Space 3, v 1 ≠ v 2 := by
    rw [ae_iff]
    simpa using h0
  filter_upwards [h1] with v hv
  apply propext
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i, j⟩
    exact ⟨⟨a, b, c, d, e, f, g, h, i, j⟩, lt_of_le_of_ne e hv⟩
  · rintro ⟨⟨a, b, c, d, e, f, g, h, i, j⟩, -⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1806_10120.main) := by
  intro hmain
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 10 ^ 7 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = -Real.log (∫ v, f8 c 1 0 v) := ⟨_, rfl⟩
  obtain ⟨d1, d2⟩ := f8_density c 1 zero_le_one
  rw [← hk] at d1 d2
  have hKX : ∀ S : Set (Space 3), Convex ℝ S → (∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S ∧ x ⊔ y ∈ S) →
      (∀ i, H7pts i ∈ S) → K8 ⊆ S := fun S hS _ hX => by
    change H7K ⊆ S
    rw [H7K_eq]
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hX i) hS
  have hmem : ∀ i, H7pts i ∈ K8 := H7pts_mem
  have hmin := L_min_of_key H7pts H7pts K8 K8_isCompact hmem H7K_eq.subset K8_convex hKX hmem
    (fun v => c * (v 2 - v 1) + 1 * psi8 v + k) (c * 1 + 4 + |k|)
    ((((measurable_pi_apply 2).sub (measurable_pi_apply 1)).const_mul c).add
      (psi8_measurable.const_mul 1) |>.add_const k)
    (fun v hv => by
      have h1 := abs_le.1 (psi8_abs_le hv)
      have h2 := abs_le.1 (le_refl |k|)
      obtain ⟨-, -, -, -, a, b, -⟩ := hv
      have h3 : 0 ≤ c * (v 2 - v 1) := mul_nonneg (by rw [hc]; norm_num) (by linarith)
      have h4 : c * (v 2 - v 1) ≤ c * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by rw [hc]; norm_num)
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    (f8 c 1 k) (fun x hx => f8_mem hx) (fun x hx => f8_not_mem hx) d1 (by
      intro φ p1 p2 p3 p4 p5
      have q : ∀ i, c * (H7pts i 2 - H7pts i 1) + psi8 (H7pts i) ≤ φ (H7pts i) + -k := fun i => by
        have := p4 i
        linarith
      have qE := q 0
      have qD := q 1
      have q2 := q 2
      have q1 := q 3
      have qV1 := q 6
      have qV2 := q 7
      change c * ((0 : ℝ) - 0) + psi8 ![0, 0, 0] ≤ φ ![0, 0, 0] + -k at qE
      change c * ((4 : ℝ) - 4) + psi8 ![1, 4, 4] ≤ φ ![1, 4, 4] + -k at qD
      change c * ((2 : ℝ) - 1) + psi8 ![0, 1, 2] ≤ φ ![0, 1, 2] + -k at q2
      change c * ((3 : ℝ) - 2) + psi8 ![1, 2, 3] ≤ φ ![1, 2, 3] + -k at q1
      change c * ((2 : ℝ) - 1) + psi8 ![1/2, 1, 2] ≤ φ ![1/2, 1, 2] + -k at qV1
      change c * ((3 : ℝ) - 2) + psi8 ![1/2, 2, 3] ≤ φ ![1/2, 2, 3] + -k at qV2
      rw [psi8_E] at qE
      rw [psi8_D] at qD
      rw [psi8_r2] at q2
      rw [psi8_r1] at q1
      rw [psi8_V1] at qV1
      rw [psi8_V2] at qV2
      have H : H9Data K8 (fun x => φ x + -k) c :=
        { conc := p1.add_const _
          inf_mem := fun x hx y hy => K8_inf hx hy
          sup_mem := fun x hx y hy => K8_sup hx hy
          super := fun x hx y hy => by
            have := p3 x hx y hy (K8_inf hx hy) (K8_sup hx hy)
            linarith
          E := K8_E
          D := K8_D
          r2 := K8_r2
          r1 := K8_r1
          V1 := K8_V1
          V2 := K8_V2
          gE := by linarith
          gD := by linarith
          g2 := by linarith
          g1 := by linarith
          gV1 := by linarith
          gV2 := by linarith }
      have h9 := H9_key H L_isPsi hc.ge
      rw [setIntegral_congr_set L_ae]
      have e : ∀ x : Space 3, (φ x - (c * (x 2 - x 1) + 1 * psi8 x + k)) *
          Real.exp (c * (x 2 - x 1) + 1 * psi8 x + k) =
          Real.exp k * ((φ x + -k - (c * (x 2 - x 1) + psi8 x)) *
            Real.exp (c * (x 2 - x 1) + psi8 x)) := by
        intro x
        rw [one_mul, Real.exp_add _ k]
        ring
      simp only [e]
      rw [integral_const_mul]
      exact mul_nonneg (Real.exp_pos k).le h9)
  obtain ⟨m, Y, w, w1, w2, w3⟩ := weights_of_min (by norm_num) H7pts H7pts_interior (f8 c 1 k) d1 d2
    (fun i => by rw [f8_mem (hmem i)]; exact Real.exp_pos _) hmin
  exact f8_not_tent one_pos d1.2.2.1 ((hmain 3 m Y w w1 w2).1 _ d1 d2 w3)
