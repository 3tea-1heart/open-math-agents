import OMAStatements.S_mo_475779
import Mathlib

/-! Credit: @RiverMint78

Same construction as the previous proof: the new weight is constant, the new domain is the disk whose area is the weighted area of `Ω`, and the
new height is the generalized inverse of the weighted distribution. What is new is the shape of the argument. The height `φ` is used only through
one equivalence, `φ x ≤ s ↔ a ≤ s ∧ m s ≤ c x`, where `c x` is the area of the disk through `x`; monotonicity, range, semicontinuity, the bottom
level and the equality of masses all follow from it. The boundary of `Ω` enters through `{x ∈ Ω | a < ψ x} = interior Ω` (`J`). -/

open OMA.S_mo_475779 MeasureTheory Set Metric Topology ENNReal Real

theorem OMA.solution : type_of% @OMA.S_mo_475779.main := by
  intro Ω u ψ a b hab hu hp ha hr
  let m := mass Ω u ψ
  let c (x : Plane) := ENNReal.ofReal (‖x‖ ^ 2 * π)
  have hc : Continuous c := continuous_ofReal.comp (by fun_prop)
  have C x y : c x ≤ c y ↔ ‖x‖ ≤ ‖y‖ := (ofReal_le_ofReal_iff (by positivity)).trans (by simp [field, sq_le_sq])
  have E x : {y | c y ≤ c x} = closedBall 0 ‖x‖ := by ext; simp [C]
  have V M : volume {x | c x < M} = M ∧ volume {x | c x ≤ M} = M := by
    by_cases e : M = ⊤
    · simp [e, c, mul_lt_top]
    have ⟨y, z⟩ := exists_norm_eq Plane (sqrt_nonneg (M.toReal / π))
    obtain rfl : c y = M := by rw [← ofReal_toReal e]; simp only [c]; congr; simp [z, pi_nonneg, field]
    simp [E, lt_iff_lt_of_le_iff_le (C _ _), ← ball_zero_eq]
    simp [c]
  have N s : m s ≤ area u Ω := measure_mono fun _ h ↦ h.1
  have J : {x ∈ Ω | a < ψ x} = interior Ω := by
    rw [← self_diff_frontier, ← ha]; ext; grind [MapsTo]
  have Z x : a ≤ b ∧ m b ≤ c x := by
    simp [m, mass, hab, show {x ∈ Ω | b < ψ x} = ∅ by grind [MapsTo]]
  have G x : ∃ r, ∀ s, r ≤ s ↔ a ≤ s ∧ m s ≤ c x := by
    have B : BddBelow {s | a ≤ s ∧ m s ≤ c x} := ⟨a, fun _ h ↦ h.1⟩
    have ⟨v, _, T, g⟩ := exists_seq_tendsto_sInf ⟨b, Z x⟩ B
    exact ⟨_, fun s ↦ ⟨fun j ↦ ⟨(le_csInf ⟨b, Z x⟩ fun _ h ↦ h.1).trans j, (measure_mono fun x e ↦ let ⟨n, h⟩ := (T.eventually_lt_const (j.trans_lt e.2)).exists; mem_iUnion.2 ⟨n, e.1, h⟩).trans ((Monotone.measure_iUnion fun m n _ x ↦ by grind [Antitone]).trans_le (iSup_le fun n ↦ (g n).2))⟩, csInf_le B⟩⟩
  choose φ k using G
  have h x := (k x _).1 le_rfl
  have L := (lowerSemicontinuous_iff_isClosed_preimage (f := φ)).2 fun s ↦ by
    simpa [preimage, k] using isClosed_const.and (isClosed_le (by fun_prop) hc)
  let D := {x | c x ≤ area u Ω}
  have O : 0 ∈ D := by simp [c, D]
  have F : frontier D = {x | c x = area u Ω} := (frontier_le_subset_eq hc (by fun_prop)).antisymm fun x (e : c x = _) ↦ by
    simp [D, ← e, E, frontier_closedBall']
  have : ContractibleSpace D := (starConvex_zero_iff.2 fun x h t i j ↦ ((C _ x).2 <| by grw [norm_smul_of_nonneg i, j, one_mul]).trans h).contractibleSpace ⟨0, O⟩
  refine ⟨D, 0, φ, inferInstance, isClosed_le hc (by fun_prop), O, by grind, contDiff_const, by simp, L.measurable, 
    by grind, fun x _ ↦ by grind, by grind [N a], fun e ↦ by have : m a = _ := J ▸ measure_interior_of_null_frontier e; ext; grind, ?_, fun t ↦ ⟨?_, by simp [flux, gradient]⟩⟩
  · rw [← ha]
    intro q ⟨p, r⟩
    refine continuous_iff_lower_upperSemicontinuous.2 ⟨L, fun x y j ↦ ?_⟩
    have ⟨t, i, j⟩ := exists_between j
    have ⟨s, l, o⟩ := exists_between i
    have ⟨f, B⟩ := h x
    suffices ∀ᶠ z in 𝓝 x, m t ≤ c z from this.mono (by grind)
    obtain e | ⟨w, w', n⟩ := {x ∈ Ω | t < ψ x}.eq_empty_or_nonempty
    · simp [m, mass, e]
    have ⟨z, d, g⟩ := q.intermediate_value r.1 w' hp.continuousOn ⟨by linarith [r.2], (o.trans n).le⟩
    have O := (hp.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior (@isOpen_Ioo _ _ _ _ (φ x) t)
    have W : volume ≪ area u := withDensity_absolutelyContinuous' (have := hu.continuous; by fun_prop) (by simp [exp_pos])
    exact (hc.tendsto x).eventually_const_le ((lt_add_right (by grind [ofReal_ne_top]) fun e ↦ O.measure_ne_zero volume ⟨z, by grind⟩ (W e)).trans_le (B.trans' ((measure_union (disjoint_left.2 (by grind)) O.measurableSet).ge.trans (measure_mono (union_subset (by grind) (by grind [interior_subset]))))))
  · simp only [mass, show area 0 = volume by simp [area]]
    by_cases i : a ≤ t
    · exact (V (m t)).1.symm.trans (congrArg _ (ext fun x ↦ by grind [k x t, N t]))
    · convert (V (area u Ω)).2.symm using 2 <;> ext <;> grind [MapsTo, mem_Icc]
