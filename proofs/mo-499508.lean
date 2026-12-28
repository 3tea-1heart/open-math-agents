import OMAStatements.S_mo_499508

section
open OMA.S_mo_499508

namespace OMA.P_mo_499508
open MeasureTheory Set ProbabilityTheory
open scoped Classical

noncomputable def F : ℕ → List E → ℝ
  | 0, [a, b, c, d] => if fits5 ![a, b, c, d] then 1 else 0
  | 0, _ => 0
  | n + 1, l => ∫ x, F n (l ++ [x]) ∂volume[|feasible l]

lemma mem_feas (l : List E) (x : E) : x ∈ feasible l ↔ ‖x‖ ≤ 2 ∧ ∀ c ∈ l, 2 ≤ dist x c := by
  simp [feasible, C, not_lt]

lemma good (n : ℕ) : ∀ k, n + k = 3 →
    StronglyMeasurable (fun q : (Fin k → E) × E => F n (List.ofFn q.1 ++ [q.2])) ∧
      ∀ g x, F n (List.ofFn (n := k) g ++ [x]) ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero =>
    rintro k h
    obtain rfl : k = 3 := by omega
    have : CompactSpace C := by unfold C; infer_instance
    have hc : IsClosed {c | fits5 c} := by
      convert isClosedMap_fst_of_compactSpace (Y := C) {q : (Fin 4 → E) × C | ∀ i, 2 ≤ dist (q.1 i) q.2} (by
        rw [ofPred_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))
      ext; simp [fits5]
    refine ⟨(Measurable.ite (hc.measurableSet.preimage
        (by fun_prop : Measurable fun q : (Fin 3 → E) × E => ![q.1 0, q.1 1, q.1 2, q.2]))
        measurable_const measurable_const).stronglyMeasurable, fun g x => ?_⟩
    show (if fits5 ![g 0, g 1, g 2, x] then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1
    split_ifs <;> norm_num
  | succ n ih =>
    intro k h
    obtain ⟨hm, hb⟩ := ih (k + 1) (by omega)
    have e (g : Fin k → E) (x) : List.ofFn g ++ [x] = List.ofFn (Fin.snoc g x : Fin (k+1) → E) := by
      rw [List.ofFn_succ_last]; simp
    have hS : MeasurableSet {q : (Fin (k+1) → E) × E | q.2 ∈ feasible (List.ofFn q.1)} := by
      simp only [mem_feas, List.forall_mem_ofFn_iff]
      exact measurableSet_setOfPred.2 (by fun_prop)
    have hSg (g : Fin (k+1) → E) : MeasurableSet (feasible (List.ofFn g)) := measurable_prodMk_left (x := g) hS
    have hI : StronglyMeasurable fun g : Fin (k+1) → E => F (n+1) (List.ofFn g) := by
      simp only [F, ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator (hSg _)]
      exact (measurable_measure_prodMk_left hS).inv.ennreal_toReal.stronglyMeasurable.smul
        (hm.indicator hS).integral_prod_right'
    have hs : Measurable fun q : (Fin k → E) × E => (Fin.snoc q.1 q.2 : Fin (k+1) → E) := by fun_prop
    simp only [e]
    refine ⟨hI.comp_measurable hs, fun g x => ?_⟩
    rw [F]
    exact ⟨integral_nonneg fun y => (hb _ y).1,
      (integral_mono_of_nonneg (ae_of_all _ fun y => (hb _ y).1) (integrable_const 1)
        (ae_of_all _ fun y => (hb _ y).2)).trans (by simp [measureReal_le_one])⟩

noncomputable def pt (u v : ℝ) : E := !₂[u, v]

lemma sq_pt (x : E) (u v : ℝ) : dist x (pt u v) ^ 2 = (x 0 - u) ^ 2 + (x 1 - v) ^ 2 := by
  simp [pt, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, sq_abs, Real.dist_eq]

lemma far {x y : E} {u v s t : ℝ} (hx : dist x (pt u v) < 0.05) (hy : dist y (pt s t) < 0.05)
    (h : 4.41 ≤ (u - s) ^ 2 + (v - t) ^ 2 := by norm_num) : 2 ≤ dist x y := by
  have : 2.1 ≤ dist (pt u v) (pt s t) := le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg
    (by rw [sq_pt]; simp [pt]; linarith)
  linarith [dist_triangle4 (pt u v) x y (pt s t), dist_comm x (pt u v)]

lemma inC {x : E} {u v : ℝ} (hx : dist x (pt u v) < 0.05) (h : u ^ 2 + v ^ 2 ≤ 3.8 := by norm_num) :
    ‖x‖ ≤ 2 := by
  have : dist 0 (pt u v) ≤ 1.95 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    (by rw [sq_pt]; simp; linarith)
  rw [← dist_zero_right]
  linarith [dist_triangle x (pt u v) 0, dist_comm (pt u v) 0]

lemma key {n k : ℕ} (h : n + k = 3) (g : Fin k → E) (u v : ℝ)
    (hS : ∀ x ∈ Metric.ball (pt u v) 0.05, x ∈ feasible (List.ofFn g)) :
    ((∀ x ∈ Metric.ball (pt u v) 0.05, 0 < F n (List.ofFn g ++ [x])) → 0 < F (n+1) (List.ofFn g)) ∧
      ((∀ x ∈ Metric.ball (pt u v) 0.05, F n (List.ofFn g ++ [x]) < 1) → F (n+1) (List.ofFn g) < 1) := by
  obtain ⟨hm, h01⟩ := good n k h
  have hB := (Metric.measure_ball_pos volume (pt u v) (by norm_num : (0:ℝ) < 0.05)).ne'
  have hSt : volume (feasible (List.ofFn g)) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have := cond_isProbabilityMeasure_of_finite (fun h0 => hB (measure_mono_null hS h0)) hSt
  have hpos : 0 < volume[|feasible (List.ofFn g)] (Metric.ball (pt u v) 0.05) := by
    rw [cond_apply' measurableSet_ball, inter_eq_right.2 hS]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hSt) hB
  have hi : Integrable (fun x => F n (List.ofFn g ++ [x])) (volume[|feasible (List.ofFn g)]) := .of_mem_Icc 0 1
    (hm.comp_measurable (measurable_prodMk_left (x := g))).measurable.aemeasurable (ae_of_all _ (h01 g))
  rw [F]
  refine ⟨fun hF => ?_, fun hF => ?_⟩
  · exact (integral_pos_iff_support_of_nonneg (fun x => (h01 g x).1) hi).2
      (hpos.trans_le (measure_mono fun x hx => (hF x hx).ne'))
  · have := (integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.2 (h01 g x).2) ((integrable_const 1).sub hi)).2
      (hpos.trans_le (measure_mono fun x hx => (sub_pos.2 (hF x hx)).ne'))
    rw [integral_sub (integrable_const 1) hi] at this
    simpa using this

lemma block {a b c x : E} (ha : dist a (pt 1.6 0) < 0.05) (hb : dist b (pt (-0.8) 1.4) < 0.05)
    (hc : dist c (pt (-0.8) (-1.4)) < 0.05) (hx : x ∈ feasible [a, b, c]) : False := by
  simp [mem_feas] at hx
  obtain ⟨hx, d1, d2, d3⟩ := hx
  have k : ∀ y u v, dist y (pt u v) < 0.05 → 2 ≤ dist x y → 3.8 ≤ (x 0 - u) ^ 2 + (x 1 - v) ^ 2 :=
    fun y u v h d => by
      rw [← sq_pt]; nlinarith [dist_triangle_right x y (pt u v)]
  have h1 := k _ _ _ ha d1
  have h2 := k _ _ _ hb d2
  have h3 := k _ _ _ hc d3
  have hq := pow_le_pow_left₀ (norm_nonneg x) hx 2
  simp [EuclideanSpace.real_norm_sq_eq] at hq
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 hq)
      (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 - 1 by linarith)]

end OMA.P_mo_499508

open OMA.P_mo_499508 in
theorem OMA.solution : type_of% @OMA.S_mo_499508.main := by
  rw [show p = F 4 [] by rw [F, show feasible [] = C by simp [feasible]]; rfl]
  constructor
  · refine (key rfl ![] 0 1.9 fun x hx => by simp [mem_feas, inC hx]).1 fun a ha => ?_
    refine (key rfl ![a] 1.81 0.59 fun x hx => by simp [mem_feas, inC hx, far hx ha]).1 fun b hb => ?_
    refine (key rfl ![a, b] 1.12 (-1.54) fun x hx => by
      simp [mem_feas, inC hx, far hx ha, far hx hb]).1 fun c hc => ?_
    refine (key rfl ![a, b, c] (-1.12) (-1.54) fun x hx => by
      simp [mem_feas, inC hx, far hx ha, far hx hb, far hx hc]).1 fun d hd => ?_
    have h5 : dist (pt (-1.81) 0.59) (pt (-1.81) 0.59) < 0.05 := by norm_num
    show 0 < F 0 [a, b, c, d]
    simp [F, show fits5 ![a, b, c, d] from ⟨pt (-1.81) 0.59, mem_closedBall_zero_iff.2 (inC h5), fun i => by
      fin_cases i; exacts [far ha h5, far hb h5, far hc h5, far hd h5]⟩]
  · refine (key rfl ![] 1.6 0 fun x hx => by simp [mem_feas, inC hx]).2 fun a ha => ?_
    refine (key rfl ![a] (-0.8) 1.4 fun x hx => by simp [mem_feas, inC hx, far hx ha]).2 fun b hb => ?_
    refine (key rfl ![a, b] (-0.8) (-1.4) fun x hx => by
      simp [mem_feas, inC hx, far hx ha, far hx hb]).2 fun c hc => ?_
    show F 1 [a, b, c] < 1
    simp [F, Set.eq_empty_of_forall_notMem fun x => block ha hb hc]

end
