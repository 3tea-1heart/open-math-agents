import OMAStatements.S_mo_261373
import Mathlib

open MeasureTheory Measure Metric ProbabilityTheory ENNReal OMA.S_mo_261373

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν _
  have C : Convex ℝ (meanSpace ν) := by
    rintro _ ⟨P, _, a, b, rfl⟩ _ ⟨Q, _, c, e, rfl⟩ s t u v w
    let B := b.smul_measure (@ofReal_ne_top s)
    let E := e.smul_measure (@ofReal_ne_top t)
    refine ⟨_, ⟨by simp [← ofReal_add, *]⟩, (a.smul_left _).add_left (c.smul_left _), B.add_measure E, (integral_add_measure B E).trans ?_⟩
    simp [*]
  have h : convexSupport ν ⊆ closure (meanSpace ν) := by
    refine closure_minimal (convexHull_min (fun x h => Metric.mem_closure_iff.2 fun r p => ?_) C.closure) isClosed_closure
    have ⟨t,m,s,a,b⟩ := exists_subset_measure_lt_top measurableSet_ball ((mem_support_iff_forall _).1 h _ (ball_mem_nhds x (half_pos p)))
    let s := s.trans ball_subset_closedBall
    let i := continuousOn_id.integrableOn_of_subset_isCompact (isCompact_closedBall _ _) m s b.ne
    refine ⟨_, ⟨_, cond_isProbabilityMeasure_of_finite a.ne' b.ne, cond_absolutelyContinuous, i.smul_measure (by simp [a.ne']), rfl⟩, ?_⟩
    have := (convex_closedBall _ _).set_average_mem isClosed_closedBall a.ne' b.ne (ae_restrict_of_forall_mem m s) i
    simp [average, ProbabilityTheory.cond, dist_comm] at *
    linarith
  refine ⟨?_, h, fun x m => ?_⟩
  · rintro _ ⟨P, _, a, b, rfl⟩
    exact (convex_convexHull ℝ _).closure.integral_mem isClosed_closure (a.ae_le (Filter.mem_of_superset support_mem_ae ((subset_convexHull ℝ _).trans subset_closure))) b
  · let h := interior_mono h m
    have y := C.closure.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_, h⟩
    rw [← intrinsicClosure_eq_closure ℝ, affineSpan_intrinsicClosure, ← C.interior_nonempty_iff_affineSpan_eq_top] at y
    exact interior_subset (C.interior_closure_eq_interior_of_nonempty_interior y ▸ h)
