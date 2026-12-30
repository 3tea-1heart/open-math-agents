import OMAReductions.R_arxiv_2302_12224_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H2

open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2302_12224
open scoped ENNReal
open Set

private def lateMeeting {V : Type} (n : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {w | ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}

private def infiniteSite {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  (G.connectedComponentMk x).supp.Infinite
private def traceForest {d : ℕ} (ω : Configuration d) :=
  edgeGraph fun e => ω e = true

private noncomputable def step {d : ℕ} (ω : Configuration d)
    (x z : Vertex ℤ d) : Vertex ℤ d := by
  classical
  exact if infiniteSite (traceForest ω) z then z else x

private noncomputable def prob {d : ℕ} (ω : Configuration d)
    (x y : Vertex ℤ d) : ℝ :=
  (∑ i : Fin d, ((if step ω x (x + Pi.single i 1) = y then 1 else 0) +
    (if step ω x (x - Pi.single i 1) = y then 1 else 0))) / (2*d : ℝ)

private def pathLaw {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d)
    (ρ : Measure (ℕ → Vertex ℤ d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ (u : ℕ → Vertex ℤ d) (n : ℕ),
    ρ.real {w | ∀ i ≤ n, w i = u i} =
      if u 0 = x then ∏ i ∈ Finset.range n, prob ω (u i) (u (i+1)) else 0

private def reachEvent {d : ℕ} (n : ℕ) : Set (Configuration d ×
    ((ℕ → Vertex ℤ d) × (ℕ → Vertex ℤ d))) :=
  {q | (traceForest q.1).Reachable (q.2.1 n) (q.2.2 n)}

private def PreservesSites {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ᵐ ω' ∂σ, ∀ x, infiniteSite (traceForest ω) x → infiniteSite (traceForest ω') x

private def PairBound {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ (x y : Vertex ℤ d) (ρ τ : Measure (ℕ → Vertex ℤ d)),
    infiniteSite (traceForest ω) x → infiniteSite (traceForest ω) y →
    pathLaw ω x ρ → pathLaw ω y τ →
    σ {ω' | (traceForest ω').Reachable x y} ≤ (ρ.prod τ) (lateMeeting 0)

private theorem open_measurable {d : ℕ} (e : Edge ℤ d) :
    MeasurableSet {ω : Configuration d | ω e = true} := by
  change MeasurableSet ((fun ω : Configuration d => ω e) ⁻¹' ({true} : Set Bool))
  exact (measurable_pi_apply e) (measurableSet_singleton true)

private theorem adj_measurable {d : ℕ} (x y : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | (traceForest ω).Adj x y} := by
  classical
  let A (u v : Vertex ℤ d) : Set (Configuration d) :=
    ⋃ i : Fin d, if v = u + Pi.single i 1 then {ω | ω (u, i) = true} else ∅
  have hA (u v) : MeasurableSet (A u v) := by
    refine MeasurableSet.iUnion fun i => ?_
    split_ifs
    · exact open_measurable _
    · exact MeasurableSet.empty
  rw [show {ω : Configuration d | (traceForest ω).Adj x y} =
      (if x = y then ∅ else A x y ∪ A y x) by
    ext ω
    by_cases h : x = y
    · subst y
      simp
    · have hmem (u v) : ω ∈ A u v ↔
          ∃ i : Fin d, ω (u, i) = true ∧ v = u + Pi.single i 1 := by
        simp only [A, Set.mem_iUnion]
        apply exists_congr
        intro i
        split_ifs <;> simp_all
      simp [h, traceForest, edgeGraph, SimpleGraph.fromRel_adj, hmem]]
  split_ifs
  · exact MeasurableSet.empty
  · exact (hA _ _).union (hA _ _)

private def reachIn {d : ℕ} (ω : Configuration d) :
    ℕ → Vertex ℤ d → Vertex ℤ d → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, (traceForest ω).Adj x z ∧ reachIn ω n z y

private theorem reachIn_measurable {d : ℕ} (n : ℕ) (x y : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | reachIn ω n x y} := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = y <;> simp [reachIn, h]
  | succ n ih =>
    rw [show {ω : Configuration d | reachIn ω (n + 1) x y} =
      ⋃ z : Vertex ℤ d, {ω | (traceForest ω).Adj x z} ∩ {ω | reachIn ω n z y} by
        ext ω; simp [reachIn]]
    exact MeasurableSet.iUnion fun z => (adj_measurable x z).inter (ih z)

private theorem reachable_measurable {d : ℕ} (x y : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | (traceForest ω).Reachable x y} := by
  have forward (ω : Configuration d) {u v : Vertex ℤ d} (p : (traceForest ω).Walk u v) :
      ∃ n, reachIn ω n u v := by
    induction p with
    | nil => exact ⟨0, rfl⟩
    | cons h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, h, hn⟩
  have backward (ω : Configuration d) {u v : Vertex ℤ d} {n : ℕ}
      (h : reachIn ω n u v) : (traceForest ω).Reachable u v := by
    induction n generalizing u with
    | zero =>
      change u = v at h
      subst v
      exact SimpleGraph.Reachable.rfl
    | succ n ih =>
      obtain ⟨z, hadj, hz⟩ := h
      exact hadj.reachable.trans (ih hz)
  rw [show {ω : Configuration d | (traceForest ω).Reachable x y} =
      ⋃ n : ℕ, {ω | reachIn ω n x y} by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨p⟩ => forward ω p, fun ⟨_, h⟩ => backward ω h⟩]
  exact MeasurableSet.iUnion fun n => reachIn_measurable n x y

private theorem infiniteSite_measurable {d : ℕ} (x : Vertex ℤ d) :
    MeasurableSet {ω : Configuration d | infiniteSite (traceForest ω) x} := by
  classical
  let A (s : Finset (Vertex ℤ d)) : Set (Configuration d) :=
    ⋂ y : Vertex ℤ d, if y ∈ s then Set.univ else {ω | (traceForest ω).Reachable x y}ᶜ
  have hA (s) : MeasurableSet (A s) := by
    refine MeasurableSet.iInter fun y => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact (reachable_measurable x y).compl
  have he : {ω : Configuration d | infiniteSite (traceForest ω) x} =
      (⋃ s : Finset (Vertex ℤ d), A s)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    change ¬ ((traceForest ω).connectedComponentMk x).supp.Finite ↔ _
    apply not_congr
    constructor
    · intro hf
      refine ⟨hf.toFinset, Set.mem_iInter.mpr fun y => ?_⟩

      split_ifs with hy
      · exact Set.mem_univ ω
      · intro hxy
        apply hy
        exact hf.mem_toFinset.mpr
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mpr (SimpleGraph.ConnectedComponent.sound hxy.symm))
    · rintro ⟨s, hs⟩
      refine s.finite_toSet.subset fun y hy => ?_
      have h := Set.mem_iInter.mp hs y
      split_ifs at h with hys
      · exact hys
      · exact (h ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mp hy)
          |> SimpleGraph.ConnectedComponent.exact |>.symm)).elim
  rw [he]
  exact (MeasurableSet.iUnion hA).compl

private def pathPrefix {V : Type} (n : ℕ) (u : ℕ → V) : Set (ℕ → V) :=
  {w | ∀ i ≤ n, w i = u i}

private def shift {V : Type} (n : ℕ) (w : ℕ → V) : ℕ → V :=
  fun i => w (n + i)

private theorem prefix_measurable {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    (n : ℕ) (u : ℕ → V) : MeasurableSet (pathPrefix n u) := by
  rw [show pathPrefix n u = ⋂ i : Fin (n + 1), (fun w => w i) ⁻¹' {u i} by
    ext w
    simp only [pathPrefix, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i => h i (Nat.lt_succ_iff.mp i.isLt),
      fun h i hi => h ⟨i, Nat.lt_succ_of_le hi⟩⟩]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)

private theorem shift_measurable {V : Type} [MeasurableSpace V] (n : ℕ) :
    Measurable (shift (V := V) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (n + i)

private def splice {V : Type} (n : ℕ) (u v : ℕ → V) (i : ℕ) : V :=
  if i < n then u i else v (i - n)

private theorem prefix_splice {V : Type} (n m : ℕ) (u v : ℕ → V) (h : v 0 = u n) :
    pathPrefix n u ∩ shift n ⁻¹' pathPrefix m v = pathPrefix (n + m) (splice n u v) := by
  ext w
  constructor
  · rintro ⟨hu, hv⟩ i hi
    unfold splice
    split_ifs with hlt
    · exact hu i hlt.le
    · have hni : n ≤ i := by omega
      have he := hv (i - n) (by omega)
      simpa only [shift, Nat.add_sub_of_le hni] using he
  · intro hw
    constructor
    · intro i hi
      have he := hw i (by omega)
      by_cases hh : i < n
      · simpa [splice, hh] using he
      · have : i = n := by omega
        subst i
        simpa [splice, h] using he
    · intro i hi
      have he := hw (n + i) (by omega)
      have hh : ¬ n + i < n := by omega
      simpa [splice, hh, shift] using he

private theorem prefix_splice_real {d : ℕ} {ω : Configuration d} {x : Vertex ℤ d}
    {ρ : Measure (ℕ → Vertex ℤ d)} (hρ : pathLaw ω x ρ)
    (n m : ℕ) (u v : ℕ → Vertex ℤ d) (h : v 0 = u n) :
    ρ.real (pathPrefix (n + m) (splice n u v)) =
      ρ.real (pathPrefix n u) * ∏ i ∈ Finset.range m, prob ω (v i) (v (i + 1)) := by
  have hp (i : ℕ) (hi : i ≤ n) : splice n u v i = u i := by
    by_cases hh : i < n
    · simp [splice, hh]
    · have : i = n := by omega
      subst i
      simp [splice, h]
  have hs (i : ℕ) : splice n u v (n + i) = v i := by
    have hh : ¬ n + i < n := by omega
    simp [splice, hh]
  have hl := hρ.2 (splice n u v) (n + m)
  have hr := hρ.2 u n
  change ρ.real (pathPrefix (n + m) (splice n u v)) = _ at hl
  change ρ.real (pathPrefix n u) = _ at hr
  rw [hl, hr, hp 0 (Nat.zero_le n)]
  split_ifs
  · rw [Finset.prod_range_add]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hp i (by omega), hp (i + 1) (by omega)]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [show n + i + 1 = n + (i + 1) by omega, hs, hs]
  · simp

private noncomputable def tailLaw {V : Type} [MeasurableSpace V]
    (ρ : Measure (ℕ → V)) (n : ℕ) (u : ℕ → V) : Measure (ℕ → V) :=
  (ρ (pathPrefix n u))⁻¹ • (ρ.restrict (pathPrefix n u)).map (shift n)

private theorem tailLaw_probability {V : Type} [MeasurableSpace V]
    (ρ : Measure (ℕ → V)) [IsFiniteMeasure ρ] (n : ℕ) (u : ℕ → V)
    (hu : ρ (pathPrefix n u) ≠ 0) : IsProbabilityMeasure (tailLaw ρ n u) := by
  constructor
  rw [tailLaw, Measure.smul_apply, Measure.map_apply (shift_measurable n) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hu (measure_ne_top ρ _)]

private theorem tailLaw_valid {d : ℕ} {ω : Configuration d} {x : Vertex ℤ d}
    {ρ : Measure (ℕ → Vertex ℤ d)} (hρ : pathLaw ω x ρ)
    (n : ℕ) (u : ℕ → Vertex ℤ d) (hu : ρ (pathPrefix n u) ≠ 0) :
    pathLaw ω (u n) (tailLaw ρ n u) := by
  let : IsProbabilityMeasure ρ := hρ.1
  refine ⟨⟨?_⟩, ?_⟩
  · rw [tailLaw, Measure.smul_apply, Measure.map_apply (shift_measurable n) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hu (measure_ne_top ρ _)]
  · intro v m
    change (tailLaw ρ n u).real (pathPrefix m v) = _
    rw [measureReal_def, tailLaw, Measure.smul_apply,
      Measure.map_apply (shift_measurable n) (prefix_measurable m v),
      Measure.restrict_apply ((shift_measurable n) (prefix_measurable m v)),
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm]
    split_ifs with h
    · rw [prefix_splice n m u v h]
      change (ρ.real (pathPrefix n u))⁻¹ * ρ.real (pathPrefix (n + m) (splice n u v)) = _
      rw [prefix_splice_real hρ n m u v h, ← mul_assoc,
        inv_mul_cancel₀ (show ρ.real (pathPrefix n u) ≠ 0 from ENNReal.toReal_ne_zero.mpr ⟨hu, measure_ne_top ρ _⟩), one_mul]
    · have hempty : pathPrefix n u ∩ shift n ⁻¹' pathPrefix m v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro w ⟨hw, hv⟩
        apply h
        exact (hv 0 (Nat.zero_le m)).symm.trans (hw n le_rfl)
      simp [hempty]

private theorem tailLaw_scale {V : Type} [MeasurableSpace V]
    (ρ : Measure (ℕ → V)) [IsFiniteMeasure ρ] (n : ℕ) (u : ℕ → V)
    (hu : ρ (pathPrefix n u) ≠ 0) :
    ρ (pathPrefix n u) • tailLaw ρ n u = (ρ.restrict (pathPrefix n u)).map (shift n) := by
  rw [tailLaw, smul_smul, ENNReal.mul_inv_cancel hu (measure_ne_top ρ _), one_smul]

private theorem pathPrefix_end {d : ℕ} {ω : Configuration d} {x : Vertex ℤ d}
    {ρ : Measure (ℕ → Vertex ℤ d)} (hρ : pathLaw ω x ρ)
    (hx : infiniteSite (traceForest ω) x)
    (n : ℕ) (u : ℕ → Vertex ℤ d) (hu : ρ (pathPrefix n u) ≠ 0) :
    infiniteSite (traceForest ω) (u n) := by
  classical
  let : IsProbabilityMeasure ρ := hρ.1
  have hr : ρ.real (pathPrefix n u) ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hu, measure_ne_top ρ _⟩
  change ρ.real {w | ∀ i ≤ n, w i = u i} ≠ 0 at hr
  rw [hρ.2 u n] at hr
  split_ifs at hr with h0
  · have htrans (i : ℕ) (hi : i < n) : prob ω (u i) (u (i + 1)) ≠ 0 :=
      fun hz => hr (Finset.prod_eq_zero (Finset.mem_range.mpr hi) hz)
    have hnext (a b : Vertex ℤ d) (ha : infiniteSite (traceForest ω) a)
        (hab : prob ω a b ≠ 0) : infiniteSite (traceForest ω) b := by
      by_contra hb
      have hs (z : Vertex ℤ d) : step ω a z ≠ b := by
        unfold step
        split_ifs with h
        · exact fun he => hb (he ▸ h)
        · exact fun he => hb (he ▸ ha)
      exact hab (by simp [prob, hs])
    have hh (i : ℕ) (hi : i ≤ n) : infiniteSite (traceForest ω) (u i) := by
      induction i with
      | zero => rwa [h0]
      | succ i ih => exact hnext _ _ (ih (by omega)) (htrans i (by omega))
    exact hh n le_rfl
  · exact (hr rfl).elim

private theorem meeting_measurable {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    [Countable V] (n : ℕ) : MeasurableSet (lateMeeting (V := V) n) := by
  rw [show lateMeeting (V := V) n =
    ⋃ i : {i : ℕ // n ≤ i}, ⋃ j : {j : ℕ // n ≤ j}, ⋃ z : V,
      (fun w : (ℕ → V) × (ℕ → V) => w.1 i) ⁻¹' {z} ∩
      (fun w : (ℕ → V) × (ℕ → V) => w.2 j) ⁻¹' {z} by
    ext w
    simp only [lateMeeting, mem_ofPred_eq, mem_iUnion, Subtype.exists, mem_inter_iff,
      mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hi, hj, h⟩
      exact ⟨i, hi, j, hj, w.2 j, h, rfl⟩
    · rintro ⟨i, hi, j, hj, z, h₁, h₂⟩
      exact ⟨i, j, hi, hj, h₁.trans h₂.symm⟩]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun z =>
      (((measurable_pi_apply (i : ℕ)).comp measurable_fst) (measurableSet_singleton z)).inter
      (((measurable_pi_apply (j : ℕ)).comp measurable_snd) (measurableSet_singleton z))

private theorem shift_meeting {V : Type} (n : ℕ) :
    Prod.map (shift (V := V) n) (shift n) ⁻¹' lateMeeting 0 = lateMeeting n := by
  ext w
  constructor
  · rintro ⟨i, j, _, _, h⟩
    exact ⟨n + i, n + j, by omega, by omega, h⟩
  · rintro ⟨i, j, hi, hj, h⟩
    refine ⟨i - n, j - n, Nat.zero_le _, Nat.zero_le _, ?_⟩
    simpa [shift, Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] using h

private theorem measure_partition {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Countable B] (ν : Measure A) {s : Set A}
    (hs : MeasurableSet s) {f : A → B} (hf : Measurable f) :
    ν s = ∑' a : B, ν (s ∩ f ⁻¹' {a}) := by
  have he : (⋃ a : B, s ∩ f ⁻¹' {a}) = s := by ext w; simp
  rw [← he, measure_iUnion]
  · simp only [he]
  · intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨_, ha⟩ ⟨_, hb⟩
    exact hab ((mem_singleton_iff.mp ha).symm.trans (mem_singleton_iff.mp hb))
  · exact fun a => hs.inter (hf (measurableSet_singleton a))

private def readPrefix {V : Type} (n : ℕ) (w : ℕ → V) : Fin (n + 1) → V :=
  fun i => w i

private def extendPrefix {V : Type} {n : ℕ} (a : Fin (n + 1) → V) : ℕ → V :=
  fun i => a ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem readPrefix_measurable {V : Type} [MeasurableSpace V] (n : ℕ) :
    Measurable (readPrefix (V := V) n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)

private theorem readPrefix_fiber {V : Type} {n : ℕ} (a : Fin (n + 1) → V) :
    readPrefix n ⁻¹' {a} = pathPrefix n (extendPrefix a) := by
  ext w
  simp only [mem_preimage, mem_singleton_iff, pathPrefix, mem_ofPred_eq]
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · have he := congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
    simpa [readPrefix, extendPrefix, min_eq_left hi] using he
  · funext i
    simpa [readPrefix, extendPrefix, min_eq_left (Nat.lt_succ_iff.mp i.isLt)] using
      h i (Nat.lt_succ_iff.mp i.isLt)

private theorem pathPair_fiber {V : Type} {n : ℕ} (a b : Fin (n + 1) → V) :
    Prod.map (readPrefix n) (readPrefix n) ⁻¹' {(a, b)} =
      pathPrefix n (extendPrefix a) ×ˢ pathPrefix n (extendPrefix b) := by
  rw [← readPrefix_fiber a, ← readPrefix_fiber b]
  ext w
  simp [Prod.map]

private theorem reachEvent_measurable {d : ℕ} (n : ℕ) :
    MeasurableSet (reachEvent (d := d) n) := by
  rw [show reachEvent (d := d) n =
    ⋃ x : Vertex ℤ d, ⋃ y : Vertex ℤ d,
      {ω | (traceForest ω).Reachable x y} ×ˢ
        (((fun u : ℕ → Vertex ℤ d => u n) ⁻¹' {x}) ×ˢ
          ((fun v : ℕ → Vertex ℤ d => v n) ⁻¹' {y})) by
    ext q
    simp only [reachEvent, mem_ofPred_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨q.2.1 n, q.2.2 n, h, rfl, rfl⟩
    · rintro ⟨x, y, h, hx, hy⟩
      simpa [hx, hy] using h]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    (reachable_measurable x y).prod (((measurable_pi_apply n) (measurableSet_singleton x)).prod
      ((measurable_pi_apply n) (measurableSet_singleton y)))

private theorem siteEvent_measurable {d : ℕ} (n : ℕ) :
    MeasurableSet {q : Configuration d × (ℕ → Vertex ℤ d) |
      infiniteSite (traceForest q.1) (q.2 n)} := by
  rw [show {q : Configuration d × (ℕ → Vertex ℤ d) |
      infiniteSite (traceForest q.1) (q.2 n)} =
    ⋃ x : Vertex ℤ d,
      {ω | infiniteSite (traceForest ω) x} ×ˢ ((fun u : ℕ → Vertex ℤ d => u n) ⁻¹' {x}) by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨q.2 n, h, rfl⟩, fun ⟨_, h, he⟩ => he.symm ▸ h⟩]
  exact MeasurableSet.iUnion fun x => (infiniteSite_measurable x).prod
    ((measurable_pi_apply n) (measurableSet_singleton x))

private theorem prefix_end_eq {V : Type} {n : ℕ} {w u : ℕ → V}
    (h : w ∈ pathPrefix n u) : w n = u n :=
  h n le_rfl

private theorem path_stays {d : ℕ} {ω : Configuration d} {x : Vertex ℤ d}
    {ρ : Measure (ℕ → Vertex ℤ d)} (hρ : pathLaw ω x ρ)
    (hx : infiniteSite (traceForest ω) x) (n : ℕ) :
    ∀ᵐ w ∂ρ, infiniteSite (traceForest ω) (w n) := by
  apply ae_iff.mpr
  have hm : MeasurableSet {w : ℕ → Vertex ℤ d | ¬ infiniteSite (traceForest ω) (w n)} := by
    have he : {w : ℕ → Vertex ℤ d | ¬ infiniteSite (traceForest ω) (w n)} =
      (fun w : ℕ → Vertex ℤ d => w n) ⁻¹' {y | ¬ infiniteSite (traceForest ω) y} := rfl
    rw [he]
    exact (measurable_pi_apply n) (Set.to_countable _).measurableSet
  rw [measure_partition ρ hm (readPrefix_measurable n)]
  apply ENNReal.tsum_eq_zero.mpr
  intro a
  rw [readPrefix_fiber]
  by_cases ha : ρ (pathPrefix n (extendPrefix a)) = 0
  · exact measure_mono_null inter_subset_right ha
  · have he := pathPrefix_end hρ hx n (extendPrefix a) ha
    have hempty : {w | ¬ infiniteSite (traceForest ω) (w n)} ∩
        pathPrefix n (extendPrefix a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro w ⟨hw, hpre⟩
      exact hw ((prefix_end_eq hpre).symm ▸ he)
    simp [hempty]

private theorem reach_prefix_eq {d : ℕ} (n : ℕ) (u v : ℕ → Vertex ℤ d) :
    reachEvent n ∩ (univ ×ˢ (pathPrefix n u ×ˢ pathPrefix n v)) =
      {ω : Configuration d | (traceForest ω).Reachable (u n) (v n)} ×ˢ
        (pathPrefix n u ×ˢ pathPrefix n v) := by
  ext q
  simp only [reachEvent, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  constructor
  · rintro ⟨h, hu, hv⟩
    exact ⟨by rwa [← prefix_end_eq hu, ← prefix_end_eq hv], hu, hv⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨by rwa [prefix_end_eq hu, prefix_end_eq hv], hu, hv⟩

private theorem pair_tail_measure {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    [Countable V] (ρ : Measure (ℕ → V)) [IsFiniteMeasure ρ]
    (n : ℕ) (u v : ℕ → V) (hu : ρ (pathPrefix n u) ≠ 0) (hv : ρ (pathPrefix n v) ≠ 0) :
    (ρ.prod ρ) (lateMeeting n ∩ (pathPrefix n u ×ˢ pathPrefix n v)) =
      (ρ (pathPrefix n u) * ρ (pathPrefix n v)) *
        ((tailLaw ρ n u).prod (tailLaw ρ n v)) (lateMeeting 0) := by
  letI := tailLaw_probability ρ n u hu
  letI := tailLaw_probability ρ n v hv
  have he := calc
    (ρ (pathPrefix n u) * ρ (pathPrefix n v)) • ((tailLaw ρ n u).prod (tailLaw ρ n v))
        = (ρ (pathPrefix n u) • tailLaw ρ n u).prod
            (ρ (pathPrefix n v) • tailLaw ρ n v) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    _ = (Measure.map (shift n) (ρ.restrict (pathPrefix n u))).prod
          (Measure.map (shift n) (ρ.restrict (pathPrefix n v))) := by
          rw [tailLaw_scale ρ n u hu, tailLaw_scale ρ n v hv]
    _ = Measure.map (Prod.map (shift n) (shift n))
          ((ρ.prod ρ).restrict (pathPrefix n u ×ˢ pathPrefix n v)) := by
          rw [Measure.map_prod_map _ _ (shift_measurable n) (shift_measurable n),
            Measure.prod_restrict]
  have ha := congrArg (fun μ : Measure ((ℕ → V) × (ℕ → V)) => μ (lateMeeting 0)) he
  change (_ • _ : Measure ((ℕ → V) × (ℕ → V))) (lateMeeting 0) =
    (Measure.map _ _) (lateMeeting 0) at ha
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply ((shift_measurable n).prodMap (shift_measurable n)) (meeting_measurable 0),
    shift_meeting, Measure.restrict_apply (meeting_measurable n)] at ha
  exact ha.symm

private theorem average_bound {d : ℕ} {ω : Configuration d} {x : Vertex ℤ d}
    {σ : Measure (Configuration d)} [IsProbabilityMeasure σ]
    {ρ : Measure (ℕ → Vertex ℤ d)} (hρ : pathLaw ω x ρ)
    (hx : infiniteSite (traceForest ω) x) (hpair : PairBound ω σ) (n : ℕ) :
    (σ.prod (ρ.prod ρ)) (reachEvent n) ≤ (ρ.prod ρ) (lateMeeting n) := by
  let : IsProbabilityMeasure ρ := hρ.1
  let f := Prod.map (readPrefix (V := Vertex ℤ d) n) (readPrefix (V := Vertex ℤ d) n)
  have hf : Measurable f :=
    (readPrefix_measurable n).prodMap (readPrefix_measurable n)
  rw [measure_partition _ (reachEvent_measurable n) (hf.comp measurable_snd),
    measure_partition _ (meeting_measurable n) hf]
  apply ENNReal.tsum_le_tsum
  rintro ⟨a, b⟩
  let u := extendPrefix a
  let v := extendPrefix b
  have hr : (f ∘ Prod.snd) ⁻¹' {(a, b)} =
      (univ : Set (Configuration d)) ×ˢ (pathPrefix n u ×ˢ pathPrefix n v) := by
    rw [preimage_comp, pathPair_fiber a b]
    ext q
    simp [u, v]
  change (σ.prod (ρ.prod ρ)) (reachEvent n ∩ (f ∘ Prod.snd) ⁻¹' {(a, b)}) ≤
    (ρ.prod ρ) (lateMeeting n ∩ f ⁻¹' {(a, b)})
  rw [hr, reach_prefix_eq, Measure.prod_prod, Measure.prod_prod, pathPair_fiber a b]
  change σ {ω' | (traceForest ω').Reachable (u n) (v n)} *
      (ρ (pathPrefix n u) * ρ (pathPrefix n v)) ≤ _
  by_cases hu : ρ (pathPrefix n u) = 0
  · simp [hu]
  by_cases hv : ρ (pathPrefix n v) = 0
  · simp [hv]
  rw [pair_tail_measure ρ n u v hu hv, mul_comm]
  exact mul_le_mul_of_nonneg_left (hpair _ _ _ _
    (pathPrefix_end hρ hx n u hu) (pathPrefix_end hρ hx n v hv)
    (tailLaw_valid hρ n u hu) (tailLaw_valid hρ n v hv)) zero_le

private theorem sites_after_resampling {d : ℕ} {ω : Configuration d} {x : Vertex ℤ d}
    {σ : Measure (Configuration d)} [IsProbabilityMeasure σ]
    {ρ : Measure (ℕ → Vertex ℤ d)} (hρ : pathLaw ω x ρ)
    (hx : infiniteSite (traceForest ω) x) (hs : PreservesSites ω σ) (n : ℕ) :
    ∀ᵐ q ∂σ.prod ρ, infiniteSite (traceForest q.1) (q.2 n) := by
  let : IsProbabilityMeasure ρ := hρ.1
  apply (Measure.ae_prod_iff_ae_ae (siteEvent_measurable n)).mpr
  filter_upwards [hs] with ω' hω'
  filter_upwards [path_stays hρ hx n] with w hw
  exact hω' (w n) hw

end OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H2

open OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1.H2 := by
  intro d ω x σ hσ ρ hx hρ hs hp
  exact ⟨sites_after_resampling hρ hx hs, average_bound hρ hx hp⟩
