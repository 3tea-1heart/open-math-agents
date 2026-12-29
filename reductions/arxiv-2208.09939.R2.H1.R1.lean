import OMAReductions.R_arxiv_2208_09939_R2

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #394964. Local model: @shingokmg.
-- Sadykov and Trunov, arXiv:2208.09939v2, Conjecture 1.

namespace OMA.R_arxiv_2208_09939_R2_H1_R1
open Set Filter Topology OMA.S_arxiv_2208_09939
open scoped ContDiff

/-- At a point isolated in its level, isolate a compact piece of the slab
with the required geometry just by cutting with an open neighborhood. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Coordinates n)) (f : Coordinates n → ℝ) (x₀ : Coordinates n),
    n % 2 = 0 → IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
    (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
    (∀ᶠ x in 𝓝 x₀, f x = f x₀ → x = x₀) →
    ∃ ε > (0 : ℝ), ∃ V : Set (Coordinates n), IsOpen V ∧
      let low := f x₀ - ε
      let high := f x₀ + ε
      let H := {x ∈ U | f x ∈ Icc low high} ∩ V
      IsCompact H ∧ x₀ ∈ interior H ∧
      Nonempty (H ≃ₜ Metric.closedBall (0 : Coordinates n) 1) ∧ HasSmoothCorners H ∧
      IsSmoothFace (H ∩ f ⁻¹' {low}) ∧ IsSmoothFace (H ∩ f ⁻¹' {high}) ∧
      ∃ X, IsMetricGradient U f X

/-- At an accumulation point of its level, give local defining inequalities
in the slab. Only their first derivatives along the field are constrained.
An empty family suffices in the relative interior. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Coordinates n)) (f : Coordinates n → ℝ) (x₀ : Coordinates n),
    n % 2 = 0 → IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
    (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
    (∃ᶠ x in 𝓝 x₀, f x = f x₀ ∧ x ≠ x₀) →
    ∃ H : Set (Coordinates n), IsCompact H ∧ x₀ ∈ interior H ∧
      Nonempty (H ≃ₜ Metric.closedBall (0 : Coordinates n) 1) ∧ HasSmoothCorners H ∧
      ∃ ε > (0 : ℝ), ∃ X : Coordinates n → Coordinates n,
        let low := f x₀ - ε
        let high := f x₀ + ε
        let slab := {x ∈ U | f x ∈ Icc low high}
        H ⊆ slab ∧ IsSmoothFace (H ∩ f ⁻¹' {low}) ∧ IsSmoothFace (H ∩ f ⁻¹' {high}) ∧
        IsMetricGradient U f X ∧
        ∀ x ∈ H, ∃ V : Set (Coordinates n), IsOpen V ∧ x ∈ V ∧
          ∃ F : Set (Coordinates n → ℝ), ∀ y ∈ V ∩ slab,
            (y ∈ H ↔ ∀ g ∈ F, g y ≤ 0) ∧
            ∀ g ∈ F, DifferentiableAt ℝ g y ∧ fderiv ℝ g y (X y) = 0

/-- A local first integral is constant on a convex piece of a trajectory.
Using within-derivatives includes both endpoints and singleton intervals. -/
lemma along {n : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {γ : ℝ → Coordinates n} {X : Coordinates n → Coordinates n}
    (flow : ∀ t ∈ I, HasDerivWithinAt γ (X (γ t)) I t)
    {g : Coordinates n → ℝ}
    (hg : ∀ t ∈ I, DifferentiableAt ℝ g (γ t) ∧ fderiv ℝ g (γ t) (X (γ t)) = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : g (γ t) = g (γ s) := by
  have zero : ∀ r ∈ I, HasDerivWithinAt (g ∘ γ) 0 I r := by
    intro r hr
    obtain ⟨diff, vanish⟩ := hg r hr
    rw [← vanish]
    exact diff.hasFDerivAt.comp_hasDerivWithinAt r (flow r hr)
  have bound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (C := 0) zero (by simp) hs ht
  simpa [sub_eq_zero] using bound

/-- The preimage of H is closed in the time interval. Local first integrals
make it relatively open as well, even when the trajectory meets a corner. -/
theorem saturated {n : ℕ} {H slab : Set (Coordinates n)}
    {X : Coordinates n → Coordinates n} (closed : IsClosed H)
    (charts : ∀ x ∈ H, ∃ V : Set (Coordinates n), IsOpen V ∧ x ∈ V ∧
      ∃ F : Set (Coordinates n → ℝ), ∀ y ∈ V ∩ slab,
        (y ∈ H ↔ ∀ g ∈ F, g y ≤ 0) ∧
        ∀ g ∈ F, DifferentiableAt ℝ g y ∧ fderiv ℝ g y (X y) = 0) :
    IsFlowSaturated slab H X := by
  intro γ s t _ inside flow hit
  obtain ⟨r, hr, hhit⟩ := hit
  have step (u : ℝ) (hu : u ∈ Icc s t) :
      ∀ᶠ v in 𝓝[Icc s t] u, γ u ∈ H ↔ γ v ∈ H := by
    have cont := (flow u hu).continuousWithinAt
    by_cases h : γ u ∈ H
    · obtain ⟨V, op, mem, F, spec⟩ := charts _ h
      obtain ⟨δ, pos, sub⟩ := Metric.mem_nhdsWithin_iff.mp (cont.preimage_mem_nhdsWithin (op.mem_nhds mem))
      let J := Metric.ball u δ ∩ Icc s t
      have uj : u ∈ J := ⟨Metric.mem_ball_self pos, hu⟩
      have inV (w : ℝ) (hw : w ∈ J) : γ w ∈ V ∩ slab := ⟨sub hw, inside hw.2⟩
      apply Metric.mem_nhdsWithin_iff.mpr
      refine ⟨δ, pos, ?_⟩
      intro v hv
      refine iff_of_true h ((spec _ (inV v hv)).1.mpr ?_)
      intro g hg
      have eq : g (γ v) = g (γ u) := along ((convex_ball u δ).inter (convex_Icc s t))
        (fun w hw => (flow w hw.2).mono inter_subset_right)
        (fun w hw => (spec _ (inV w hw)).2 g hg) uj hv
      rw [eq]
      exact (spec _ (inV u uj)).1.mp h g hg
    · filter_upwards [cont.preimage_mem_nhdsWithin (closed.isOpen_compl.mem_nhds h)] with v hv
      exact iff_of_false h hv
  intro v hv
  exact (isPreconnected_Icc.induction₂ (fun a b => γ a ∈ H ↔ γ b ∈ H) step
    (fun _ _ _ _ _ _ ab bc => ab.trans bc) (fun _ _ _ _ ab => ab.symm) hr hv).mp hhit

theorem main : H1 → H2 → OMA.R_arxiv_2208_09939_R2.H1 := by
  intro isolated accum n U f x₀ even op hx smooth crit sole
  by_cases h : ∀ᶠ x in 𝓝 x₀, f x = f x₀ → x = x₀
  · obtain ⟨ε, pos, V, hv, compact, center, ball, corners, lo, hi, X, metric⟩ :=
      isolated n U f x₀ even op hx smooth crit sole h
    refine ⟨_, compact, center, fun _ hy => hy.1.1, ball, corners, ε, pos, X,
      inter_subset_left, lo, hi, metric, saturated compact.isClosed ?_⟩
    intro x hmem
    refine ⟨V, hv, hmem.2, ∅, ?_⟩
    intro y hy
    exact ⟨iff_of_true ⟨hy.2, hy.1⟩ (by simp), by simp⟩
  · have freq : ∃ᶠ x in 𝓝 x₀, f x = f x₀ ∧ x ≠ x₀ := by
      simpa only [Filter.Frequently, not_and, not_not, ne_eq] using h
    obtain ⟨H, compact, center, ball, corners, ε, pos, X, sub, lo, hi, metric, charts⟩ :=
      accum n U f x₀ even op hx smooth crit sole freq
    exact ⟨H, compact, center, fun _ hy => (sub hy).1, ball, corners, ε, pos, X,
      sub, lo, hi, metric, saturated compact.isClosed charts⟩

end OMA.R_arxiv_2208_09939_R2_H1_R1
