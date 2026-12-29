import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1

-- Reduction metric-tsp-subtour-lp-integrality-gap.R1.H2.R1
-- Credit: @winsid96

/-!
Scale by the shortest tour, cap each edge at one and fix unused coordinates
to zero. The constraints on the resulting costs and on the fractional
solutions each have finitely many tight patterns. Each pattern identifies
at most one extreme point. Thus for each order both steps have finite domains.
The compactness and extrapolation arguments adapt the directed calculation in
https://github.com/lefttosolve2/open-math-agents/pull/397145 by @winsid96.
-/

namespace OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1

open OMA.S_metric_tsp_subtour_lp_integrality_gap Set Filter
open scoped Topology

/-- Every loopless degree-four multigraph with cut sizes at least four
should cost at least 3/2 on these normalized metrics. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ c ∈ extremePoints ℝ {d : Sym2 (Fin n) → ℝ | IsMetricCost n d ∧
      (∀ e, d e ≤ 1) ∧ (∀ e ∉ completeEdges n, d e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, d e},
    ∀ m : Sym2 (Fin n) → ℕ, (∀ e, m e ≤ 2) → (∀ e ∉ completeEdges n, m e = 0) →
    (∀ v : Fin n, ∑ e ∈ cut n {v}, m e = 4) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 4 ≤ ∑ e ∈ cut n S, m e) →
    3 / 2 ≤ ∑ e ∈ completeEdges n, c e * m e

/-- The remaining lower bound only concerns non-half-integral vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ c ∈ extremePoints ℝ {d : Sym2 (Fin n) → ℝ | IsMetricCost n d ∧
      (∀ e, d e ≤ 1) ∧ (∀ e ∉ completeEdges n, d e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, d e},
    ∀ x ∈ extremePoints ℝ {y : Sym2 (Fin n) → ℝ | IsSubtourFeasible n y ∧
      ∀ e ∉ completeEdges n, y e = 0},
    (∃ e ∈ completeEdges n, ∀ k : ℕ, 2 * x e ≠ k) →
    3 / 4 ≤ ∑ e ∈ completeEdges n, c e * x e

variable {n : ℕ}

/-- Take an extreme point of the compact face of minimizers. -/
lemma extreme_min {s : Set (Sym2 (Fin n) → ℝ)} (hs : IsCompact s)
    {x : Sym2 (Fin n) → ℝ} (hx : x ∈ s) (f : (Sym2 (Fin n) → ℝ) → ℝ)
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

lemma closed_all {α : Sort*} {p : (Sym2 (Fin n) → ℝ) → α → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact isClosed_iInter h

lemma closed_pair {p q : (Sym2 (Fin n) → ℝ) → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := hp.inter hq

/-- A slack inequality persists locally. A tight one persists if the
second table also has equality there. -/
lemma extend_le {a b c d : ℝ} (h : a ≤ b) (he : a = b → c = d) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 + t) * a - t * c ≤ (1 + t) * b - t * d := by
  rcases h.eq_or_lt with e | e
  · exact Eventually.of_forall fun t => by rw [he e, e]
  · have ha : ContinuousAt (fun t : ℝ => (1 + t) * a - t * c) 0 := by fun_prop
    have hb : ContinuousAt (fun t : ℝ => (1 + t) * b - t * d) 0 := by fun_prop
    exact (ha.eventually_lt hb (by simpa using e)).mono fun _ ht => ht.le

lemma rigid {s : Set (Sym2 (Fin n) → ℝ)} {x y : Sym2 (Fin n) → ℝ}
    (hx : x ∈ extremePoints ℝ s) (hy : y ∈ s)
    (h : ∀ᶠ t : ℝ in 𝓝 0, (1 + t) • x - t • y ∈ s) : x = y := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hz⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have hpos : 0 < 1 + t := by linarith
  refine (hx.2 hy hz ⟨t / (1 + t), 1 / (1 + t), by positivity,
    by positivity, ?_, ?_⟩).symm
  · field_simp
    ring
  · funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

lemma pair_mem {u v : Fin n} (huv : u ≠ v) : s(u, v) ∈ completeEdges n :=
  SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.top_adj u v).mpr huv)

/-- The two singleton cuts count their common edge twice. -/
lemma edge_upper (hn : 3 ≤ n) {x : Sym2 (Fin n) → ℝ}
    (hx : IsSubtourFeasible n x) (e : Sym2 (Fin n)) (he : e ∈ completeEdges n) :
    x e ≤ 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : u ≠ v := (SimpleGraph.top_adj u v).mp (SimpleGraph.mem_edgeFinset.mp he)
    have hne : ({u, v} : Finset (Fin n)) ≠ Finset.univ := by
      intro h
      have hcard := congrArg Finset.card h
      simp [huv] at hcard
      omega
    have identity :
        (∑ f ∈ cut n {u}, x f) + (∑ f ∈ cut n {v}, x f) =
          (∑ f ∈ cut n {u, v}, x f) + 2 * x s(u, v) := by
      have ht : (∑ f ∈ completeEdges n, if f = s(u, v) then 2 * x f else 0) =
          2 * x s(u, v) := by simp [huv]
      rw [← ht]
      simp only [cut, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hu : u ∈ f <;> by_cases hv : v ∈ f <;>
        simp [Finset.filter_insert, Finset.filter_singleton, hu, hv, huv,
          ← Sym2.mem_and_mem_iff huv, two_mul]
    linarith only [identity, hx.1 u, hx.1 v,
      hx.2.1 {u, v} (by simp) hne]

lemma compact_flows (hn : 3 ≤ n) :
    IsCompact {y : Sym2 (Fin n) → ℝ | IsSubtourFeasible n y ∧
      ∀ e ∉ completeEdges n, y e = 0} := by
  apply (isCompact_Icc (a := fun _ : Sym2 (Fin n) => (0 : ℝ))
    (b := fun _ => 1)).of_isClosed_subset
  · unfold IsSubtourFeasible
    repeat' first | apply closed_pair | apply closed_all; intro
    all_goals first | apply isClosed_le <;> fun_prop | apply isClosed_eq <;> fun_prop
  · intro x hx
    constructor
    · intro e
      by_cases h : e ∈ completeEdges n
      · exact hx.1.2.2 e h
      · exact (hx.2 e h).ge
    · intro e
      by_cases h : e ∈ completeEdges n
      · exact edge_upper hn hx.1 e h
      · exact (hx.2 e h).le.trans zero_le_one

lemma compact_costs :
    IsCompact {d : Sym2 (Fin n) → ℝ | IsMetricCost n d ∧
      (∀ e, d e ≤ 1) ∧ (∀ e ∉ completeEdges n, d e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, d e} := by
  apply (isCompact_Icc (a := fun _ : Sym2 (Fin n) => (0 : ℝ))
    (b := fun _ => 1)).of_isClosed_subset
  · unfold IsMetricCost
    repeat' first | apply closed_pair | apply closed_all; intro
    all_goals first | apply isClosed_le <;> fun_prop | apply isClosed_eq <;> fun_prop
  · intro c hc
    refine ⟨?_, hc.2.1⟩
    intro e
    by_cases h : e ∈ completeEdges n
    · exact hc.1.1 e h
    · exact (hc.2.2.1 e h).ge

lemma finite_doubles :
    {m : Sym2 (Fin n) → ℕ | ∀ e, m e ≤ 2}.Finite := by
  refine (Set.Finite.pi' (t := fun _ : Sym2 (Fin n) => (↑(Finset.range 3) : Set ℕ))
    fun _ => Finset.finite_toSet _).subset ?_
  intro m hm e
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hm e))

/-- Zero edges and tight cuts distinguish extreme solutions. -/
lemma finite_flows :
    (extremePoints ℝ {y : Sym2 (Fin n) → ℝ | IsSubtourFeasible n y ∧
      ∀ e ∉ completeEdges n, y e = 0}).Finite := by
  let key := fun x : Sym2 (Fin n) → ℝ =>
    ({e | x e = 0}, {S : Finset (Fin n) | (∑ e ∈ cut n S, x e) = 2})
  refine Set.Finite.of_injOn (f := key) (fun _ _ => mem_univ _) ?_ finite_univ
  intro x hx y hy he
  have fx : IsSubtourFeasible n x := hx.1.1
  have fy : IsSubtourFeasible n y := hy.1.1
  apply rigid hx hy.1
  have hzero : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ completeEdges n, 0 ≤ (1 + t) * x e - t * y e := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun hi => ?_
    have h0 : 0 = x e → 0 = y e := by
      intro h
      have hmem : e ∈ (key x).1 := h.symm
      rw [he] at hmem
      exact Eq.symm hmem
    simpa using extend_le (fx.2.2 e hi) h0
  have hcut : ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      2 ≤ ∑ e ∈ cut n S, ((1 + t) * x e - t * y e) := by
    refine eventually_all.mpr fun S => eventually_all.mpr fun hs => eventually_all.mpr fun hp => ?_
    have heq : 2 = (∑ e ∈ cut n S, x e) → 2 = (∑ e ∈ cut n S, y e) := by
      intro h
      have hmem : S ∈ (key x).2 := h.symm
      rw [he] at hmem
      exact Eq.symm hmem
    filter_upwards [extend_le (fx.2.1 S hs hp) heq] with t ht
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (1 + t) * 2 - t * 2 = 2 by ring] at ht
    exact ht
  filter_upwards [hzero, hcut] with t hz hc
  refine ⟨⟨?_, hc, hz⟩, ?_⟩
  · intro v
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, fx.1, fy.1]
    ring
  · intro e h
    simp [hx.1.2 e h, hy.1.2 e h]

/-- Equality flags for edge bounds, triangles and Hamiltonian edge sets
distinguish the normalized cost vertices. -/
lemma finite_costs :
    (extremePoints ℝ {d : Sym2 (Fin n) → ℝ | IsMetricCost n d ∧
      (∀ e, d e ≤ 1) ∧ (∀ e ∉ completeEdges n, d e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, d e}).Finite := by
  let key := fun c : Sym2 (Fin n) → ℝ =>
    ({e | c e = 0}, {e | c e = 1},
      {a : Fin n × Fin n × Fin n |
        c s(a.1, a.2.2) = c s(a.1, a.2.1) + c s(a.2.1, a.2.2)},
      {T : Finset (Sym2 (Fin n)) | (∑ e ∈ T, c e) = 1})
  refine Set.Finite.of_injOn (f := key) (fun _ _ => mem_univ _) ?_ finite_univ
  intro c hc d hd he
  have mc : IsMetricCost n c := hc.1.1
  apply rigid hc hd.1
  have hlo : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ completeEdges n, 0 ≤ (1 + t) * c e - t * d e := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun hi => ?_
    have h0 : 0 = c e → 0 = d e := by
      intro h
      have hmem : e ∈ (key c).1 := h.symm
      rw [he] at hmem
      exact Eq.symm hmem
    simpa using extend_le (mc.1 e hi) h0
  have hhi : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, (1 + t) * c e - t * d e ≤ 1 := by
    refine eventually_all.mpr fun e => ?_
    have h1 : c e = 1 → d e = 1 := by
      intro h
      have hmem : e ∈ (key c).2.1 := h
      rw [he] at hmem
      exact hmem
    simpa using extend_le (hc.1.2.1 e) h1
  have htri : ∀ᶠ t : ℝ in 𝓝 0, ∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w →
      (1 + t) * c s(u, w) - t * d s(u, w) ≤
        (1 + t) * (c s(u, v) + c s(v, w)) - t * (d s(u, v) + d s(v, w)) := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v =>
      eventually_all.mpr fun w => eventually_all.mpr fun huv =>
      eventually_all.mpr fun hvw => eventually_all.mpr fun huw =>
      extend_le (mc.2 u v w huv hvw huw) fun h => ?_
    have hmem : (u, v, w) ∈ (key c).2.2.1 := h
    rw [he] at hmem
    exact hmem
  have htour : ∀ᶠ t : ℝ in 𝓝 0, ∀ T : Finset (Sym2 (Fin n)),
      (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
        p.IsHamiltonianCycle ∧ T = p.edges.toFinset) →
      1 ≤ ∑ e ∈ T, ((1 + t) * c e - t * d e) := by
    refine eventually_all.mpr fun T => eventually_all.mpr fun hT => ?_
    have h1 : 1 = (∑ e ∈ T, c e) → 1 = (∑ e ∈ T, d e) := by
      intro h
      have hmem : T ∈ (key c).2.2.2 := h.symm
      rw [he] at hmem
      exact Eq.symm hmem
    filter_upwards [extend_le (hc.1.2.2.2 T hT) h1] with t ht
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simpa only [mul_one, add_sub_cancel_right] using ht
  filter_upwards [hlo, hhi, htri, htour] with t hl hu htr ht
  refine ⟨⟨hl, ?_⟩, hu, ?_, ht⟩
  · intro u v w huv hvw huw
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [htr u v w huv hvw huw]
  · intro e h
    simp [hc.1.2.2.1 e h, hd.1.2.2.1 e h]

lemma trim {x : Sym2 (Fin n) → ℝ} (hx : IsSubtourFeasible n x)
    (c : Sym2 (Fin n) → ℝ) :
    ∃ y ∈ {y : Sym2 (Fin n) → ℝ | IsSubtourFeasible n y ∧
      ∀ e ∉ completeEdges n, y e = 0},
      (∑ e ∈ completeEdges n, c e * y e) = ∑ e ∈ completeEdges n, c e * x e := by
  let y := fun e => if e ∈ completeEdges n then x e else 0
  have he : ∀ e ∈ completeEdges n, y e = x e := fun _ h => if_pos h
  have hcut : ∀ S, (∑ e ∈ cut n S, y e) = ∑ e ∈ cut n S, x e :=
    fun _ => Finset.sum_congr rfl fun e h => he e (Finset.mem_filter.mp h).1
  refine ⟨y, ⟨⟨fun v => (hcut {v}).trans (hx.1 v), ?_, ?_⟩,
    fun _ h => if_neg h⟩, ?_⟩
  · exact fun S hs hp => (hx.2.1 S hs hp).trans_eq (hcut S).symm
  · exact fun e h => (hx.2.2 e h).trans_eq (he e h).symm
  · exact Finset.sum_congr rfl fun e h => by rw [he e h]

lemma tour_floor {c : Sym2 (Fin n) → ℝ} (hc : IsMetricCost n c)
    {a : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk a a} (hp : p.IsHamiltonianCycle) :
    tsp n c ≤ ∑ e ∈ p.edges.toFinset, c e := by
  rw [List.sum_toFinset c hp.isCycle.isTrail.edges_nodup]
  unfold tsp
  refine csInf_le ⟨0, ?_⟩ ⟨a, p, hp, rfl⟩
  rintro t ⟨b, q, hq, rfl⟩
  rw [← List.sum_toFinset c hq.isCycle.isTrail.edges_nodup]
  exact Finset.sum_nonneg fun e he =>
    hc.1 e (SimpleGraph.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he)))

/-- A tour with a capped edge pays one already. Other tours just scale. -/
lemma normalize_costs {c x : Sym2 (Fin n) → ℝ} (hc : IsMetricCost n c)
    (hx : IsSubtourFeasible n x) (hM : 0 < tsp n c) :
    ∃ d ∈ {d : Sym2 (Fin n) → ℝ | IsMetricCost n d ∧
      (∀ e, d e ≤ 1) ∧ (∀ e ∉ completeEdges n, d e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, d e},
      (∑ e ∈ completeEdges n, d e * x e) ≤
      (∑ e ∈ completeEdges n, c e * x e) / tsp n c := by
  let M := tsp n c
  let d := fun e => if e ∈ completeEdges n then min (c e / M) 1 else 0
  have hd : ∀ e ∈ completeEdges n, d e = min (c e / M) 1 := fun _ h => if_pos h
  have hn : ∀ e, 0 ≤ d e := by
    intro e
    by_cases h : e ∈ completeEdges n
    · rw [hd e h]
      exact le_min (div_nonneg (hc.1 e h) hM.le) zero_le_one
    · exact (if_neg h : d e = 0).ge
  have hb : ∀ e, d e ≤ 1 := by
    intro e
    by_cases h : e ∈ completeEdges n
    · rw [hd e h]
      exact min_le_right _ _
    · exact (if_neg h : d e = 0).le.trans zero_le_one
  refine ⟨d, ⟨⟨fun e _ => hn e, ?_⟩, hb, fun _ h => if_neg h, ?_⟩, ?_⟩
  · intro u v w huv hvw huw
    rcases le_total 1 (c s(u, v) / M) with h | h
    · have h1 := (hd _ (pair_mem huv)).trans (min_eq_right h)
      exact (hb _).trans (h1.ge.trans (le_add_of_nonneg_right (hn _)))
    rcases le_total 1 (c s(v, w) / M) with k | k
    · have h1 := (hd _ (pair_mem hvw)).trans (min_eq_right k)
      exact (hb _).trans (h1.ge.trans (le_add_of_nonneg_left (hn _)))
    rw [hd _ (pair_mem huw), hd _ (pair_mem huv), hd _ (pair_mem hvw),
      min_eq_left h, min_eq_left k, ← add_div]
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (hc.2 u v w huv hvw huw) hM.le)
  · rintro T ⟨a, p, hp, rfl⟩
    have sub : p.edges.toFinset ⊆ completeEdges n := fun _ h =>
      SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp h))
    by_cases h : ∃ e ∈ p.edges.toFinset, 1 ≤ c e / M
    · obtain ⟨e, he, hv⟩ := h
      have heq := (hd _ (sub he)).trans (min_eq_right hv)
      exact heq.ge.trans (Finset.single_le_sum (fun f _ => hn f) he)
    push Not at h
    have eq : (∑ e ∈ p.edges.toFinset, d e) = (∑ e ∈ p.edges.toFinset, c e) / M := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun e he => (hd _ (sub he)).trans (min_eq_left (h e he).le)
    rw [eq]
    exact (one_le_div hM).mpr (tour_floor hc hp)
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hd e he, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hx.2.2 e he)

lemma quartic (h : H1) (hn : 3 ≤ n) {c x : Sym2 (Fin n) → ℝ}
    (hc : c ∈ extremePoints ℝ {d : Sym2 (Fin n) → ℝ | IsMetricCost n d ∧
      (∀ e, d e ≤ 1) ∧ (∀ e ∉ completeEdges n, d e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, d e})
    (hx : IsSubtourFeasible n x) (hz : ∀ e ∉ completeEdges n, x e = 0)
    (hi : ∀ e ∈ completeEdges n, ∃ k : ℕ, 2 * x e = k) :
    3 / 4 ≤ ∑ e ∈ completeEdges n, c e * x e := by
  have hall : ∀ e, ∃ k : ℕ, 2 * x e = k := by
    intro e
    by_cases he : e ∈ completeEdges n
    · exact hi e he
    · exact ⟨0, by simp [hz e he]⟩
  choose m hm using hall
  have hzero : ∀ e ∉ completeEdges n, m e = 0 := by
    intro e he
    have heq : (m e : ℝ) = 0 := by rw [← hm, hz e he, mul_zero]
    exact_mod_cast heq
  have hub : ∀ e, m e ≤ 2 := by
    intro e
    by_cases he : e ∈ completeEdges n
    · have hu : (m e : ℝ) ≤ 2 := by linarith only [hm e, edge_upper hn hx e he]
      exact_mod_cast hu
    · simp [hzero e he]
  have hdeg : ∀ v : Fin n, ∑ e ∈ cut n {v}, m e = 4 := by
    intro v
    have heq : (∑ e ∈ cut n {v}, (m e : ℝ)) = 4 := by
      simp only [← hm, ← Finset.mul_sum, hx.1]
      norm_num
    exact_mod_cast heq
  have hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ ∑ e ∈ cut n S, m e := by
    intro S hs hp
    have hle : 4 ≤ ∑ e ∈ cut n S, (m e : ℝ) := by
      simp only [← hm, ← Finset.mul_sum]
      linarith only [hx.2.1 S hs hp]
    exact_mod_cast hle
  have eq : (∑ e ∈ completeEdges n, c e * (m e : ℝ)) =
      2 * ∑ e ∈ completeEdges n, c e * x e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [← hm]; ring
  linarith only [eq, h n hn c hc m hub hzero hdeg hcut]

/-- Prove a lower bound for each feasible objective. This avoids assuming
that either infimum in the statement comes with a minimizing witness. -/
lemma comparison (h₁ : H1) (h₂ : H2) (hn : 3 ≤ n) {c x : Sym2 (Fin n) → ℝ}
    (hc : IsMetricCost n c) (hM : 0 < tsp n c) (hx : IsSubtourFeasible n x) :
    3 / 4 * tsp n c ≤ ∑ e ∈ completeEdges n, c e * x e := by
  obtain ⟨z, hz, hzval⟩ := trim hx c
  obtain ⟨y, hy, hyz⟩ := extreme_min (compact_flows hn) hz
    (fun w => ∑ e ∈ completeEdges n, c e * w e) (by fun_prop) (by
      intro a b u v
      simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm])
  obtain ⟨d, hd, hdval⟩ := normalize_costs hc hy.1.1 hM
  obtain ⟨f, hf, hfd⟩ := extreme_min (compact_costs (n := n)) hd
    (fun w => ∑ e ∈ completeEdges n, w e * y e) (by fun_prop) (by
      intro a b u v
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  have hlow : 3 / 4 ≤ ∑ e ∈ completeEdges n, f e * y e := by
    by_cases hi : ∀ e ∈ completeEdges n, ∃ k : ℕ, 2 * y e = k
    · exact quartic h₁ hn hf hy.1.1 hy.1.2 hi
    push Not at hi
    exact h₂ n hn f hf y hy hi
  exact ((le_div_iff₀ hM).mp (hlow.trans (hfd.trans hdval))).trans (hyz.trans_eq hzval)

theorem main : H1 → H2 → OMA.R_metric_tsp_subtour_lp_integrality_gap_R1.H2 := by
  intro h₁ h₂ n hn c hc hs
  rcases le_or_gt (tsp n c) 0 with h | h
  · linarith
  have hl : 3 / 4 * tsp n c ≤ sep n c := by
    unfold sep
    apply le_csInf
    · by_contra hempty
      unfold sep at hs
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sInf_empty] at hs
      norm_num at hs
    · rintro _ ⟨x, hx, rfl⟩
      exact comparison h₁ h₂ hn hc h hx
  linarith

end OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1
