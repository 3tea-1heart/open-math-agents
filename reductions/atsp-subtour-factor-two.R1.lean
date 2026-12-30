import OMAStatements.S_atsp_subtour_factor_two

-- Reduction atsp-subtour-factor-two.R1
-- Credit: @winsid96

namespace OMA.R_atsp_subtour_factor_two_R1

open OMA.S_atsp_subtour_factor_two Filter Set
open scoped Topology

/-- Shortcut a connected, balanced directed multigraph of degree two.
The cut bound follows from doubling a half-integral subtour solution. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (c : Fin n → Fin n → ℝ),
    c ∈ extremePoints ℝ {d | directedCosts d ∧ (∀ u v, d u v ≤ 1) ∧
      ∀ p, 1 ≤ cycleCost (by omega : 0 < n) d p} →
    ∀ m : Fin n → Fin n → ℕ, (∀ u, m u u = 0) →
    (∀ u, ∑ v, m u v = 2) → (∀ v, ∑ u, m u v = 2) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      2 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, m u v) →
    1 ≤ ∑ u, ∑ v, c u v * m u v

/-- The remaining inequality is indexed by two finite sets for each n.
No bound is required here for half-integral flows. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → Fin n → ℝ),
    x ∈ extremePoints ℝ {y | feasibleFlow y} →
    (∃ u v, ∀ k : ℕ, 2 * x u v ≠ k) →
    ∀ c : Fin n → Fin n → ℝ,
    c ∈ extremePoints ℝ {d | directedCosts d ∧ (∀ u v, d u v ≤ 1) ∧
      ∀ p, 1 ≤ cycleCost (by omega : 0 < n) d p} →
    1 ≤ 2 * flowCost c x

variable {n : ℕ}

/-- Take an extreme point of the compact face of minimizers. -/
lemma extreme_min {s : Set (Fin n → Fin n → ℝ)} (hs : IsCompact s)
    {x : Fin n → Fin n → ℝ} (hx : x ∈ s) (f : (Fin n → Fin n → ℝ) → ℝ)
    (hf : Continuous f)
    (lin : ∀ (a b : ℝ) y z, f (a • y + b • z) = a * f y + b * f z) :
    ∃ y ∈ extremePoints ℝ s, f y ≤ f x := by
  obtain ⟨w, hw, hwmin⟩ := hs.exists_isMinOn ⟨x, hx⟩ hf.continuousOn
  let F := s ∩ {y | f y = f w}
  have hF : IsCompact F := hs.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨y, hy⟩ := hF.extremePoints_nonempty ⟨w, hw, rfl⟩
  have hval : f y = f w := hy.1.2
  refine ⟨y, ⟨hy.1.1, ?_⟩, hval.le.trans (hwmin hx)⟩
  intro u hu v hv hseg
  refine hy.2 ?_ ?_ hseg
  all_goals
    obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
    have e := lin a b u v
    rw [he, hval] at e
    have h1 := mul_nonneg ha.le (sub_nonneg.mpr (hwmin hu))
    have h2 := mul_nonneg hb.le (sub_nonneg.mpr (hwmin hv))
    have h3 : (a + b) * f w = 1 * f w := by rw [hab]
  · exact ⟨hu, (mul_left_cancel₀ ha.ne' (show a * f u = a * f w by linarith only [e, h1, h2, h3]))⟩
  · exact ⟨hv, (mul_left_cancel₀ hb.ne' (show b * f v = b * f w by linarith only [e, h1, h2, h3]))⟩

lemma closed_all {α : Sort*} {p : (Fin n → Fin n → ℝ) → α → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact isClosed_iInter h

lemma closed_pair {p q : (Fin n → Fin n → ℝ) → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := hp.inter hq

lemma compact_flows : IsCompact {x : Fin n → Fin n → ℝ | feasibleFlow x} := by
  apply (isCompact_Icc (a := fun _ _ : Fin n => (0 : ℝ))
    (b := fun _ _ => 1)).of_isClosed_subset
  · unfold feasibleFlow
    repeat' first | apply closed_pair | apply closed_all; intro
    all_goals first | apply isClosed_le <;> fun_prop | apply isClosed_eq <;> fun_prop
  · intro x hx
    refine ⟨hx.1, fun u v => ?_⟩
    exact (Finset.single_le_sum (fun w _ => hx.1 u w)
      (Finset.mem_univ v)).trans (hx.2.2.1 u).le

lemma compact_costs (hn : 0 < n) :
    IsCompact {c : Fin n → Fin n → ℝ | directedCosts c ∧
      (∀ u v, c u v ≤ 1) ∧ ∀ p, 1 ≤ cycleCost hn c p} := by
  apply (isCompact_Icc (a := fun _ _ : Fin n => (0 : ℝ))
    (b := fun _ _ => 1)).of_isClosed_subset
  · unfold directedCosts cycleCost
    repeat' first | apply closed_pair | apply closed_all; intro
    all_goals first | apply isClosed_le <;> fun_prop | apply isClosed_eq <;> fun_prop
  · exact fun _ hx => ⟨hx.1.2.1, hx.2.1⟩

/-- A slack inequality persists locally. A tight one persists if the
second table also has equality there. -/
lemma extend_le {a b c d : ℝ} (h : a ≤ b) (he : a = b → c = d) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 + t) * a - t * c ≤ (1 + t) * b - t * d := by
  rcases h.eq_or_lt with e | e
  · exact Eventually.of_forall fun t => by rw [he e, e]
  · have ha : ContinuousAt (fun t : ℝ => (1 + t) * a - t * c) 0 := by fun_prop
    have hb : ContinuousAt (fun t : ℝ => (1 + t) * b - t * d) 0 := by fun_prop
    exact (ha.eventually_lt hb (by simpa using e)).mono fun _ ht => ht.le

lemma rigid {s : Set (Fin n → Fin n → ℝ)} {x y : Fin n → Fin n → ℝ}
    (hx : x ∈ extremePoints ℝ s) (hy : y ∈ s)
    (h : ∀ᶠ t : ℝ in 𝓝 0, (1 + t) • x - t • y ∈ s) : x = y := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hz⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have hpos : 0 < 1 + t := by linarith
  refine (hx.2 hy hz ⟨t / (1 + t), 1 / (1 + t), by positivity,
    by positivity, ?_, ?_⟩).symm
  · field_simp
    ring
  · funext i j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- Zero arcs and tight cuts identify a flow vertex uniquely. -/
lemma finite_flows :
    (extremePoints ℝ {x : Fin n → Fin n → ℝ | feasibleFlow x}).Finite := by
  let key := fun x : Fin n → Fin n → ℝ =>
    ({e : Fin n × Fin n | x e.1 e.2 = 0},
      {S : Finset (Fin n) | (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v) = 1})
  refine Set.Finite.of_injOn (f := key) (fun _ _ => mem_univ _) ?_ finite_univ
  intro x hx y hy he
  have fx : feasibleFlow x := hx.1
  have fy : feasibleFlow y := hy.1
  apply rigid hx hy.1
  have hzero : ∀ᶠ t : ℝ in 𝓝 0, ∀ u v, 0 ≤ (1 + t) * x u v - t * y u v := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    have h0 : 0 = x u v → 0 = y u v := by
      intro e
      have hmem : (u, v) ∈ (key x).1 := e.symm
      rw [he] at hmem
      exact Eq.symm hmem
    simpa using extend_le (fx.1 u v) h0
  have hcut : ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      1 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, ((1 + t) * x u v - t * y u v) := by
    refine eventually_all.mpr fun S => eventually_all.mpr fun hs => eventually_all.mpr fun hn => ?_
    have heq : 1 = (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v) →
        1 = (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, y u v) := by
      intro e
      have hmem : S ∈ (key x).2 := e.symm
      rw [he] at hmem
      exact Eq.symm hmem
    filter_upwards [extend_le (fx.2.2.2.2 S hs hn) heq] with t ht
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simpa only [mul_one, add_sub_cancel_right] using ht
  filter_upwards [hzero, hcut] with t ht hc
  refine ⟨ht, ?_, ?_, ?_, hc⟩
  · intro u
    simp [fx.2.1 u, fy.2.1 u]
  · intro u
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, fx.2.2.1, fy.2.2.1]
  · intro v
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, fx.2.2.2.1, fy.2.2.2.1]

/-- The tight bounds, triangles and tour constraints give a finite
encoding of the normalized cost vertices as well. -/
lemma finite_costs (hn : 0 < n) :
    (extremePoints ℝ {c : Fin n → Fin n → ℝ | directedCosts c ∧
      (∀ u v, c u v ≤ 1) ∧ ∀ p, 1 ≤ cycleCost hn c p}).Finite := by
  let key := fun c : Fin n → Fin n → ℝ =>
    ({e : Fin n × Fin n | c e.1 e.2 = 0}, {e : Fin n × Fin n | c e.1 e.2 = 1},
      {e : Fin n × Fin n × Fin n | c e.1 e.2.2 = c e.1 e.2.1 + c e.2.1 e.2.2},
      {p | cycleCost hn c p = 1})
  refine Set.Finite.of_injOn (f := key) (fun _ _ => mem_univ _) ?_ finite_univ
  intro c hc d hd he
  have dc : directedCosts c := hc.1.1
  have dd : directedCosts d := hd.1.1
  apply rigid hc hd.1
  have hlo : ∀ᶠ t : ℝ in 𝓝 0, ∀ u v, 0 ≤ (1 + t) * c u v - t * d u v := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    have h0 : 0 = c u v → 0 = d u v := by
      intro e
      have hmem : (u, v) ∈ (key c).1 := e.symm
      rw [he] at hmem
      exact Eq.symm hmem
    simpa using extend_le (dc.2.1 u v) h0
  have hhi : ∀ᶠ t : ℝ in 𝓝 0, ∀ u v, (1 + t) * c u v - t * d u v ≤ 1 := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    have h1 : c u v = 1 → d u v = 1 := by
      intro e
      have hmem : (u, v) ∈ (key c).2.1 := e
      rw [he] at hmem
      exact hmem
    simpa using extend_le (hc.1.2.1 u v) h1
  have htri : ∀ᶠ t : ℝ in 𝓝 0, ∀ u v w,
      (1 + t) * c u w - t * d u w ≤
        (1 + t) * (c u v + c v w) - t * (d u v + d v w) := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v =>
      eventually_all.mpr fun w => extend_le (dc.2.2 u v w) fun e => ?_
    have hmem : (u, v, w) ∈ (key c).2.2.1 := e
    rw [he] at hmem
    exact hmem
  have htour : ∀ᶠ t : ℝ in 𝓝 0, ∀ p,
      1 ≤ cycleCost hn ((1 + t) • c - t • d) p := by
    refine eventually_all.mpr fun p => ?_
    have h1 : 1 = cycleCost hn c p → 1 = cycleCost hn d p := by
      intro e
      have hmem : p ∈ (key c).2.2.2 := e.symm
      rw [he] at hmem
      exact Eq.symm hmem
    filter_upwards [extend_le (hc.1.2.2 p) h1] with t ht
    simpa [cycleCost, Finset.mul_sum, Finset.sum_sub_distrib] using ht
  filter_upwards [hlo, hhi, htri, htour] with t hl hu htr ht
  refine ⟨⟨?_, hl, ?_⟩, hu, ht⟩
  · intro u
    simp [dc.1 u, dd.1 u]
  · intro u v w
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [htr u v w]

/-- Divide by a positive shortest-tour cost and cap individual entries at one.
A tour meeting the cap already costs at least one on that single arc. -/
lemma normalize_costs (hn : 0 < n) {c x : Fin n → Fin n → ℝ}
    (hc : directedCosts c) (hx : feasibleFlow x) {M : ℝ} (hM : 0 < M)
    (hmin : ∀ p, M ≤ cycleCost hn c p) :
    ∃ d : Fin n → Fin n → ℝ, (directedCosts d ∧ (∀ u v, d u v ≤ 1) ∧
      ∀ p, 1 ≤ cycleCost hn d p) ∧ flowCost d x ≤ flowCost c x / M := by
  let d := fun u v => min (c u v / M) 1
  have hd : ∀ u v, 0 ≤ d u v :=
    fun u v => le_min (div_nonneg (hc.2.1 u v) hM.le) zero_le_one
  have hb : ∀ u v, d u v ≤ 1 := fun _ _ => min_le_right _ _
  refine ⟨d, ⟨⟨?_, hd, ?_⟩, hb, ?_⟩, ?_⟩
  · intro u
    simp [d, hc.1 u]
  · intro u v w
    rcases le_total 1 (c u v / M) with h | h
    · exact (hb u w).trans ((min_eq_right h).ge.trans (le_add_of_nonneg_right (hd v w)))
    rcases le_total 1 (c v w / M) with k | k
    · exact (hb u w).trans ((min_eq_right k).ge.trans (le_add_of_nonneg_left (hd u v)))
    unfold d
    rw [min_eq_left h, min_eq_left k, ← add_div]
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (hc.2.2 u v w) hM.le)
  · intro p
    let q := fun i : Fin n => p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    change 1 ≤ ∑ i, d (p i) (q i)
    by_cases h : ∃ i, 1 ≤ c (p i) (q i) / M
    · obtain ⟨i, hi⟩ := h
      have hi' : 1 ≤ d (p i) (q i) := le_min hi le_rfl
      exact hi'.trans (Finset.single_le_sum (fun j _ => hd (p j) (q j)) (Finset.mem_univ i))
    push Not at h
    have e : ∀ i, d (p i) (q i) = c (p i) (q i) / M :=
      fun i => min_eq_left (h i).le
    simp only [e, ← Finset.sum_div]
    exact (one_le_div hM).mpr (hmin p)
  · unfold flowCost
    simp only [Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hx.1 u v)

lemma finite_doubles :
    {m : Fin n → Fin n → ℕ | ∀ u, ∑ v, m u v = 2}.Finite := by
  have hrow : {r : Fin n → ℕ | ∀ v, r v ∈ Finset.range 3}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin n => (↑(Finset.range 3) : Set ℕ))
      (fun _ => Finset.finite_toSet _)
  refine (Set.Finite.pi' (t := fun _ : Fin n =>
    {r : Fin n → ℕ | ∀ v, r v ∈ Finset.range 3}) (fun _ => hrow)).subset ?_
  intro m hm u v
  have hle : m u v ≤ 2 :=
    (Finset.single_le_sum (f := m u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
      (hm u).le
  exact Finset.mem_range.mpr (by omega)

lemma doubled_flow (h : H1) (hn : 2 ≤ n) {c x : Fin n → Fin n → ℝ}
    (hc : c ∈ extremePoints ℝ {d | directedCosts d ∧ (∀ u v, d u v ≤ 1) ∧
      ∀ p, 1 ≤ cycleCost (by omega : 0 < n) d p})
    (hx : feasibleFlow x)
    (hi : ∀ u v, ∃ k : ℕ, 2 * x u v = k) :
    1 ≤ 2 * flowCost c x := by
  choose m hm using hi
  have hdiag : ∀ u, m u u = 0 := by
    intro u
    have e : (m u u : ℝ) = 0 := by rw [← hm, hx.2.1, mul_zero]
    exact_mod_cast e
  have hr : ∀ u, ∑ v, m u v = 2 := by
    intro u
    have e : (∑ v, (m u v : ℝ)) = 2 := by
      simp only [← hm, ← Finset.mul_sum, hx.2.2.1, mul_one]
    exact_mod_cast e
  have hs : ∀ v, ∑ u, m u v = 2 := by
    intro v
    have e : (∑ u, (m u v : ℝ)) = 2 := by
      simp only [← hm, ← Finset.mul_sum, hx.2.2.2.1, mul_one]
    exact_mod_cast e
  have hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      2 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, m u v := by
    intro S hS hne
    have e : 2 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (m u v : ℝ) := by
      simp only [← hm, ← Finset.mul_sum]
      linarith only [hx.2.2.2.2 S hS hne]
    exact_mod_cast e
  refine (h n hn c hc m hdiag hr hs hcut).trans_eq ?_
  simp only [flowCost, ← hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem main : H1 → H2 → type_of% @OMA.S_atsp_subtour_factor_two.main := by
  intro h₁ h₂ n hn c hc hpos x hx
  have hn' : 0 < n := by omega
  obtain ⟨y, hy, hyx⟩ := extreme_min compact_flows (x := x) hx (flowCost c)
    (by unfold flowCost; fun_prop) (by
      intro a b u v
      simp [flowCost, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm])
  suffices ∃ p, cycleCost hn' c p ≤ 2 * flowCost c y by
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp.trans (by linarith only [hyx])⟩
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ (cycleCost hn' c)
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  refine ⟨p, ?_⟩
  rcases le_or_gt (cycleCost hn' c p) 0 with h | h
  · exact h.trans (by linarith only [hpos y hy.1])
  obtain ⟨d, hd, hdval⟩ := normalize_costs hn' hc hy.1 h (fun q => hp q (Finset.mem_univ q))
  obtain ⟨e, he, hed⟩ := extreme_min (compact_costs hn') (x := d) hd (fun z => flowCost z y)
    (by unfold flowCost; fun_prop) (by
      intro a b u v
      simp [flowCost, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  have hl : 1 ≤ 2 * flowCost e y := by
    by_cases hi : ∀ u v, ∃ k : ℕ, 2 * y u v = k
    · exact doubled_flow h₁ hn he hy.1 hi
    push Not at hi
    exact h₂ n hn y hy hi e he
  have hbound : 1 / 2 ≤ flowCost c y / cycleCost hn' c p :=
    le_trans (by linarith only [hl] : 1 / 2 ≤ flowCost e y) (hed.trans hdval)
  linarith only [(le_div_iff₀ h).mp hbound]

end OMA.R_atsp_subtour_factor_two_R1
