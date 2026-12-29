import OMAStatements.S_arxiv_2609_12311
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12311.main := by
  intro E V _ _ R coord coord_inj inverted add_mem smul_mem signs W _ _ A totalDegree ground shift
    cutoff nice inh v hv hnv
  obtain ⟨r, hr, rfl⟩ := hv
  obtain ⟨r', hr', hr'eq⟩ := hnv
  obtain ⟨s0, hs0R, hs0c⟩ := inh
  have hA : A (r + r') = 0 := by rw [map_add, hr'eq]; simp
  have hw : r + r' = 0 := by
    by_contra hne
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall s0).1 nice
    have hpos : 0 < ‖r + r'‖ := norm_pos_iff.2 hne
    set t : ℝ := (C + 1) / ‖r + r'‖
    have ht : 0 ≤ C := by
      have := hC ⟨hs0R, hs0c⟩
      simp at this
      exact this
    have hmem : s0 + t • (r + r') ∈ {s : V | s - ground ∈ R ∧ totalDegree (A s) + shift ≤ cutoff} := by
      refine ⟨?_, ?_⟩
      · have : s0 + t • (r + r') - ground = (s0 - ground) + t • (r + r') := by abel
        rw [this]
        exact add_mem hs0R (smul_mem t (by positivity) (add_mem hr hr'))
      · rw [map_add, map_smul, hA]
        simpa using hs0c
    have := hC hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by positivity)] at this
    have : t * ‖r + r'‖ = C + 1 := by
      simp only [t]; field_simp
    linarith
  have hr'' : r' = -r := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hw
  subst hr''
  have : r = 0 := by
    apply coord_inj
    funext e
    have h1 := signs r hr e
    have h2 := signs (-r) hr' e
    simp only [map_neg, Pi.neg_apply] at h2
    rw [map_zero]
    rcases h : inverted e <;> simp only [h, Bool.false_eq_true, if_true, if_false] at h1 h2 <;>
      (try simp only [Pi.zero_apply]) <;> linarith
  simp [this]
