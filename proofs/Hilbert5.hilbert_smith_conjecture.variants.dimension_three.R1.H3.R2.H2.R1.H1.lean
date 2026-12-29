import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2_H2_R1

-- Step Hilbert5.hilbert_smith_conjecture.variants.dimension_three.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Hilbert5.hilbert_smith_conjecture.variants.dimension_three.R1.H3.R2.H2.R1
-- Credit: @benfavre
-- H1 := ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]     (e : Y → EuclideanSpace ℝ (Fin 3)), CompactSpace Y → IsOpenEmbedding e → ∀ (y₀ : Y) (r : ℝ), 0 < r →     Metric.ball (e y₀) r ⊆ range e → range e ⊆ Metric.ball (e y₀) (r+r/1024) →     ∀ (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],       (∀ (z : ℤ_[p]) (y : Y), dist (e (z +ᵥ y)) (e y) ≤ r/1024) →       FaithfulVAdd ℤ_[p] Y →       ∃ W : Set Y, IsOpen W ∧ y₀ ∈ W ∧ ∃ m : ℕ, ∀ y ∈ W, (p:ℤ_[p])^m +ᵥ y=y

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2_H2_R1.H1 := by
  intro Y _ _ _ e hcomp he
  have hcr : IsCompact (Set.range e) := isCompact_range he.continuous
  have hclopen : IsClopen (Set.range e) := ⟨hcr.isClosed, he.isOpen_range⟩
  have huniv : Set.range e = Set.univ := hclopen.eq_univ (Set.range_nonempty e)
  have hcu : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := huniv ▸ hcr
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))).mp hcu.isBounded
  let v : EuclideanSpace ℝ (Fin 3) := (max r 0 + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r := hr (Set.mem_univ v)
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hnorm : ‖v‖ = max r 0 + 1 := by
    simp only [v, norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_one, mul_one]
    exact abs_of_pos (by linarith [le_max_right r 0])
  linarith [le_max_left r 0]

