import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H3.R1 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H3
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R1

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047 Filter Topology

-- Classical compactness result, cf. https://arxiv.org/abs/math/0204198
-- Test equilibrium against an arbitrary, fixed vector of positions.
private theorem test {μ w : ℝ} {q : Fin 6 → Vec2}
    (hf : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i)
    (r : Fin 6 → Vec2) :
    (∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
      inner ℝ (q j - q i) (r j - r i)) =
    2 * w * ∑ i, mass μ i * inner ℝ (q i) (r i) := by
  let T := fun i j => mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
    inner ℝ (q j - q i) (r i)
  have row (i : Fin 6) : ∑ j, T i j = -w * (mass μ i * inner ℝ (q i) (r i)) := by
    have force : ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        -w • q i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simpa using hf i
    calc
      _ = mass μ i * inner ℝ (∑ j, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i)) (r i) := by
        rw [sum_inner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [T]
        rw [real_inner_smul_left]
        ring
      _ = _ := by rw [force, real_inner_smul_left]; ring
  have pair (i j : Fin 6) : mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
      inner ℝ (q j - q i) (r j - r i) = -(T i j + T j i) := by
    dsimp [T]
    rw [norm_sub_rev (q i) (q j), inner_sub_right, ← neg_sub (q j) (q i), inner_neg_left]
    ring
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => T j i)]
  simp_rw [row, ← Finset.mul_sum]
  ring

private theorem bound {μ w : ℝ} (hm : ∀ i, 0 < mass μ i)
    {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (hf : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i)
    {i j : Fin 6} (hne : j ≠ i) :
    mass μ i * mass μ j ≤ 2 * w * ‖q j - q i‖ := by
  have h := test hf q
  simp_rw [real_inner_self_eq_norm_sq, hq.2.2.1, mul_one] at h
  have hd := norm_sub_pos_iff.mpr (hq.1.ne hne)
  let F := fun i j => mass μ i * mass μ j / ‖q j - q i‖ ^ 3 * ‖q j - q i‖ ^ 2
  have nn (a b) : 0 ≤ F a b :=
    mul_nonneg (div_nonneg (mul_pos (hm a) (hm b)).le (by positivity)) (sq_nonneg _)
  have le : F i j ≤ 2 * w := by
    rw [← h]
    exact (Finset.single_le_sum (f := F i) (fun k _ => nn i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, F a b)
        (fun a _ => Finset.sum_nonneg fun b _ => nn a b) (Finset.mem_univ i))
  have p := mul_le_mul_of_nonneg_right le hd.le
  calc
    _ = F i j * ‖q j - q i‖ := by dsimp [F]; field_simp
    _ ≤ _ := p

private theorem closed_config {μ : ℝ} (hm : ∀ i, 0 < mass μ i) :
    IsClosed {q | IsCentralConfig μ q} := by
  apply isClosed_of_closure_subset
  intro r hr
  let L := 𝓝[{q | IsCentralConfig μ q}] r
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
  have ev : ∀ᶠ q in L, IsCentralConfig μ q := self_mem_nhdsWithin
  have pos (i : Fin 6) : Tendsto (fun q => q i) L (𝓝 (r i)) :=
    (continuous_apply i).continuousAt.continuousWithinAt
  have mom : ∑ i, mass μ i * ‖r i‖ ^ 2 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((pos i).norm.pow 2))
      tendsto_const_nhds (ev.mono fun _ h => h.2.2.1)
  have center : ∑ i, mass μ i • r i = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (pos i))
      tendsto_const_nhds (ev.mono fun _ h => h.2.1)
  let M := fun q : Fin 6 → Vec2 => ∑ i, mass μ i * inner ℝ (q i) (r i)
  let E := fun q : Fin 6 → Vec2 => ∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖ ^ 3 *
      inner ℝ (q j - q i) (r j - r i)
  have mr : M r = 1 := by unfold M; simp_rw [real_inner_self_eq_norm_sq]; exact mom
  have tm : Tendsto M L (𝓝 1) := by
    rw [← mr]
    exact tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul ((pos i).inner tendsto_const_nhds)
  -- A collapsing pair contributes identically zero for the fixed test r.
  have te : Tendsto E L (𝓝 (E r)) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    by_cases h : r j = r i
    · simp [h]
    have ne := pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have v := (pos j).sub (pos i)
    exact (tendsto_const_nhds.div (v.norm.pow 3) ne).mul (v.inner tendsto_const_nhds)
  have lower (i j : Fin 6) (ne : j ≠ i) : mass μ i * mass μ j ≤ E r * ‖r j - r i‖ := by
    have lhs := (tendsto_const_nhds (x := mass μ i * mass μ j)).mul tm
    rw [mul_one] at lhs
    apply le_of_tendsto_of_tendsto lhs (te.mul ((pos j).sub (pos i)).norm)
    filter_upwards [ev, tm.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq hpos
    obtain ⟨ω, _, hf⟩ := hq.2.2.2
    have eq : E q = 2 * ω ^ 2 * M q := test hf r
    change mass μ i * mass μ j * M q ≤ E q * ‖q j - q i‖
    rw [eq, mul_right_comm (2 * ω ^ 2)]
    exact mul_le_mul_of_nonneg_right (bound hm hq hf ne) (le_of_lt hpos)
  have inj : Function.Injective r := by
    intro j i he
    by_contra hn
    have g := lower i j hn
    rw [he, sub_self, norm_zero, mul_zero] at g
    exact (mul_pos (hm i) (hm j)).not_ge g
  have ep : 0 < E r := by
    have p := lt_of_lt_of_le (mul_pos (hm 0) (hm 1)) (lower 0 1 (by decide))
    exact pos_of_mul_pos_left p (norm_nonneg _)
  have wp : 0 < E r / 2 := half_pos ep
  refine ⟨inj, center, mom, Real.sqrt (E r / 2), Real.sqrt_pos.mpr wp, ?_⟩
  intro i
  rw [Real.sq_sqrt wp.le]
  have tw : Tendsto (fun q => E q / (2 * M q)) L (𝓝 (E r / 2)) := by
    simpa [Pi.div_def] using te.div (tendsto_const_nhds.mul tm) (by norm_num : (2 : ℝ) * 1 ≠ 0)
  have tf : Tendsto (fun q : Fin 6 → Vec2 => ∑ j ∈ Finset.univ.erase i,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i)) L
      (𝓝 (∑ j ∈ Finset.univ.erase i, (mass μ j / ‖r j - r i‖ ^ 3) • (r j - r i))) := by
    apply tendsto_finsetSum
    intro j hj
    have ne := inj.ne (Finset.mem_erase.mp hj).1
    have v := (pos j).sub (pos i)
    exact (tendsto_const_nhds.div (v.norm.pow 3)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)))).smul v
  apply tendsto_nhds_unique_of_eventuallyEq tf (tw.neg.smul (pos i))
  filter_upwards [ev, tm.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq hpos
  obtain ⟨ω, _, hf⟩ := hq.2.2.2
  have eq : E q = 2 * ω ^ 2 * M q := test hf r
  have nz : M q ≠ 0 := ne_of_gt hpos
  have e : E q / (2 * M q) = ω ^ 2 := by rw [eq]; field_simp
  simpa only [e] using hf i

private theorem compact_config {μ : ℝ} (hμ : 0 < μ) :
    IsCompact {q | IsCentralConfig μ q} := by
  have hm (i : Fin 6) : 0 < mass μ i := by unfold mass; split <;> simp [hμ]
  have hp := lt_min zero_lt_one hμ
  apply (isCompact_closedBall (0 : Fin 6 → Vec2) (Real.sqrt (1 / min 1 μ))).of_isClosed_subset
    (closed_config hm)
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have one : mass μ i * ‖q i‖ ^ 2 ≤ 1 := by
    rw [← hq.2.2.1]
    exact Finset.single_le_sum (f := fun j => mass μ j * ‖q j‖ ^ 2)
      (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ _)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀' hp]
  have hi : min 1 μ ≤ mass μ i := by unfold mass; split; exact min_le_left _ _; exact min_le_right _ _
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans one

-- Uniform separation for each fixed positive mass, including equal masses.
private theorem separation {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, IsCentralConfig μ q →
      ∀ p : PairIdx, ε ≤ squaredDistanceVector q p := by
  let K := {q | IsCentralConfig μ q}
  have hk : IsCompact K := compact_config hμ
  let D := ⋃ p : PairIdx, (fun q => squaredDistanceVector q p) '' K
  have hd : IsCompact D := by
    refine isCompact_iUnion fun p => hk.image ?_
    unfold squaredDistanceVector
    fun_prop
  by_cases he : D.Nonempty
  · obtain ⟨x, hx, hx'⟩ := hd.exists_isMinOn he continuous_id.continuousOn
    obtain ⟨p, q, hq, rfl⟩ := Set.mem_iUnion.mp hx
    have h : IsCentralConfig μ q := hq
    have hn := norm_sub_pos_iff.mpr (h.1.ne (ne_of_lt p.2))
    exact ⟨_, pow_pos hn 2, fun r hr k =>
      hx' (Set.mem_iUnion.mpr ⟨k, r, hr, rfl⟩)⟩
  exact ⟨1, one_pos, fun q hq p =>
    (he ⟨squaredDistanceVector q p, Set.mem_iUnion.mpr ⟨p, q, hq, rfl⟩⟩).elim⟩

-- The neighbourhood may depend on the configuration and the pair.
def H1 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ q, IsCentralConfig μ q → ∀ p : PairIdx, p.val.2 ≠ 5 →
    ∀ᶠ r in 𝓝[{x | IsCentralConfig μ x}] q,
      squaredDistanceVector r p = squaredDistanceVector q p

def H2 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ q, IsCentralConfig μ q → ∀ p : PairIdx, p.val.2 = 5 →
    ∀ᶠ r in 𝓝[{x | IsCentralConfig μ x}] q,
      squaredDistanceVector r p = squaredDistanceVector q p

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H3 := by
  intro h₁ h₂ μ hμ
  let K := {q | IsCentralConfig μ q}
  have hk : IsCompact K := compact_config (zero_lt_one.trans hμ)
  have fin : (squaredDistanceVector '' K).Finite := by
    apply hk.induction_on (p := fun s => (squaredDistanceVector '' s).Finite)
    · simp
    · exact fun _ _ h ht => ht.subset (Set.image_mono h)
    · intro s t hs ht
      rw [Set.image_union]
      exact hs.union ht
    intro q hq
    have loc : ∀ᶠ r in 𝓝[K] q, squaredDistanceVector r = squaredDistanceVector q := by
      simp only [funext_iff, eventually_all]
      intro p
      by_cases hp : p.val.2 = 5
      · exact h₂ μ hμ q hq p hp
      exact h₁ μ hμ q hq p hp
    refine ⟨{r | squaredDistanceVector r = squaredDistanceVector q}, loc, ?_⟩
    apply (Set.finite_singleton (squaredDistanceVector q)).subset
    rintro _ ⟨r, hr, rfl⟩
    exact hr
  apply fin.subset
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, hq, rfl⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R1
