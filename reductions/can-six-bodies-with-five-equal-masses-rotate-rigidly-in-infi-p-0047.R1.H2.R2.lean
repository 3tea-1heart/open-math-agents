import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2

-- Compactness argument from my PR #395424.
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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R1.lean#L18-L191 (via LTS Wiki)
-- Credit: @minimumnz (collinear and relabelling lemmas, final finite union argument)
private lemma finite_vectors {α : Type} [Finite α] {S : Set ℝ} (hs : S.Finite) :
    {v : α → ℝ | ∀ i, v i ∈ S}.Finite := by
  classical
  let := hs.to_subtype
  refine (Set.finite_range (fun w : α → S => fun i => (w i : ℝ))).subset ?_
  intro v hv
  exact ⟨fun i => ⟨v i, hv i⟩, rfl⟩

private lemma project_line {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    {e : Vec2} {x : Fin 6 → ℝ} (he : ‖e‖ = 1) (hx : ∀ i, q i = x i • e) :
    Function.Injective x ∧ (∑ i, mass μ i * |x i| ^ 2 = 1) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ i, ∑ j ∈ Finset.univ.erase i,
      (mass μ j / |x j - x i| ^ 3) * (x j - x i) = -a * x i := by
  obtain ⟨hinj, _, hI, ω, hω, hf⟩ := hq
  refine ⟨fun i j hij => hinj (by rw [hx, hx, hij]), ?_, ω ^ 2, sq_pos_of_pos hω, ?_⟩
  · simpa only [hx, norm_smul, he, mul_one, Real.norm_eq_abs] using hI
  · intro i
    have hne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    apply smul_left_injective ℝ hne
    simpa only [hx, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
      Finset.sum_smul, mul_smul] using hf i

/-- On either half-line the scalar inverse-square force decreases. -/
private lemma line_force_sign (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (ho : 0 < s ↔ 0 < t) :
    0 ≤ (t - s) * (s / |s| ^ 3 - t / |t| ^ 3) := by
  by_cases h : 0 < s
  · have k := ho.mp h
    rw [abs_of_pos h, abs_of_pos k]
    have id : (t - s) * (s / s ^ 3 - t / t ^ 3) =
        (t - s) ^ 2 * (s + t) / (s ^ 2 * t ^ 2) := by
      field_simp
      ring
    rw [id]
    positivity
  · have h' : s < 0 := lt_of_le_of_ne (le_of_not_gt h) hs
    have k : t < 0 := lt_of_le_of_ne (le_of_not_gt (mt ho.mpr h)) ht
    rw [abs_of_neg h', abs_of_neg k]
    have id : (t - s) * (s / (-s) ^ 3 - t / (-t) ^ 3) =
        (t - s) ^ 2 * (-s + -t) / (s ^ 2 * t ^ 2) := by
      field_simp
      ring
    rw [id]
    have ps : 0 < -s := neg_pos.mpr h'
    have pt : 0 < -t := neg_pos.mpr k
    positivity

/-- The uniqueness part of Moulton's theorem. Pair opposite directed force
terms first, then use equal moments of inertia to compare possibly different
positive rotation parameters. -/
private lemma line_unique (m x y : Fin 6 → ℝ) (hm : ∀ i, 0 < m i)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ho : ∀ i j, x i < x j ↔ y i < y j)
    (ix : ∑ i, m i * |x i| ^ 2 = 1) (iy : ∑ i, m i * |y i| ^ 2 = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (fx : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / |x j - x i| ^ 3) * (x j - x i) = -a * x i)
    (fy : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / |y j - y i| ^ 3) * (y j - y i) = -b * y i) :
    x = y := by
  let K (i j : Fin 6) := m i * (x i - y i) *
    ((m j / |x j - x i| ^ 3) * (x j - x i) - (m j / |y j - y i| ^ 3) * (y j - y i))
  have pair (i j : Fin 6) : 0 ≤ K i j + K j i := by
    by_cases hij : j = i
    · subst j
      simp [K]
    have h := line_force_sign (x j - x i) (y j - y i)
      (sub_ne_zero.mpr (hx.ne hij)) (sub_ne_zero.mpr (hy.ne hij))
      (by simpa only [sub_pos] using ho i j)
    refine (mul_nonneg (mul_pos (hm i) (hm j)).le h).trans_eq ?_
    unfold K
    rw [abs_sub_comm (x i) (x j), abs_sub_comm (y i) (y j)]
    ring
  have paired : 0 ≤ 2 * ∑ i, ∑ j, K i j := by
    have h : 0 ≤ ∑ i, ∑ j, (K i j + K j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair i j
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm (f := fun i j => K j i), ← two_mul] at h
    exact h
  have row (i : Fin 6) :
      ∑ j, K i j = m i * (x i - y i) * (-a * x i - -b * y i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), show K i i = 0 by simp [K], add_zero]
    dsimp only [K]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, fx i, fy i]
  have balance : 2 * ∑ i, ∑ j, K i j =
      (b - a) * ((∑ i, m i * |x i| ^ 2) - ∑ i, m i * |y i| ^ 2) -
        (a + b) * ∑ i, m i * (x i - y i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row, sq_abs, sq_abs]
    ring
  rw [balance, ix, iy, sub_self, mul_zero, zero_sub, neg_nonneg] at paired
  have hsum : (∑ i, m i * (x i - y i) ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right paired (add_pos ha hb)
  funext i
  have hi := (Finset.single_le_sum
    (f := fun j => m j * (x j - y j) ^ 2)
    (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)).trans hsum
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hi (hm i)) (sq_nonneg _)))

/-- Each strict order contributes at most one labelled vector. -/
private lemma line_finite {μ : ℝ} (hμ : 0 < μ) :
    {d : PairIdx → ℝ | ∃ (q : Fin 6 → Vec2) (e : Vec2) (x : Fin 6 → ℝ),
      IsCentralConfig μ q ∧ ‖e‖ = 1 ∧ (∀ i, q i = x i • e) ∧
      d = squaredDistanceVector q}.Finite := by
  classical
  let S := fun o : Fin 6 → Fin 6 → Bool =>
    {d : PairIdx → ℝ | ∃ (q : Fin 6 → Vec2) (e : Vec2) (x : Fin 6 → ℝ),
      IsCentralConfig μ q ∧ ‖e‖ = 1 ∧ (∀ i, q i = x i • e) ∧
      (∀ i j, x i < x j ↔ o i j = true) ∧ d = squaredDistanceVector q}
  have hS : ∀ o, (S o).Finite := by
    intro o
    apply Set.Subsingleton.finite
    rintro _ ⟨q, e, x, hq, he, hx, ox, rfl⟩ _ ⟨p, f, y, hp, hf, hy, oy, rfl⟩
    obtain ⟨ix, ux, a, ha, fx⟩ := project_line hq he hx
    obtain ⟨iy, uy, b, hb, fy⟩ := project_line hp hf hy
    have hm : ∀ i, 0 < mass μ i := by
      intro i
      unfold mass
      split <;> positivity
    have hxy := line_unique (mass μ) x y hm ix iy
      (fun i j => (ox i j).trans (oy i j).symm) ux uy a b ha hb fx fy
    subst y
    funext k
    simp only [squaredDistanceVector, hx, hy, ← sub_smul, norm_smul, he, hf]
  refine (Set.finite_iUnion hS).subset ?_
  rintro _ ⟨q, e, x, hq, he, hx, rfl⟩
  exact Set.mem_iUnion.mpr ⟨fun i j => decide (x i < x j), q, e, x, hq, he, hx,
    fun i j => by simp, rfl⟩

private lemma relabel {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (σ : Equiv.Perm (Fin 6)) (hσ : σ 5 = 5) : IsCentralConfig μ (q ∘ σ) := by
  have hm (i : Fin 6) : mass μ (σ i) = mass μ i := by
    have h : σ i = 5 ↔ i = 5 := by
      simpa only [hσ] using (σ.injective.eq_iff : σ i = σ 5 ↔ i = 5)
    have hlt (k : Fin 6) : k.val < 5 ↔ k ≠ 5 := by omega
    simp only [mass, hlt, ne_eq, h]
  obtain ⟨hinj, hcm, hmoi, ω, hω, hf⟩ := hq
  refine ⟨hinj.comp σ.injective, ?_, ?_, ω, hω, ?_⟩
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp σ (fun i => mass μ i • q i)).trans hcm
  · simpa only [Function.comp_apply, hm] using
      (Equiv.sum_comp σ (fun i => mass μ i * ‖q i‖ ^ 2)).trans hmoi
  · intro i
    refine Eq.trans ?_ (hf (σ i))
    refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
    · intro j hj
      simpa only [Finset.mem_erase, Finset.mem_univ, σ.injective.ne_iff] using hj
    · exact fun _ _ _ _ h => σ.injective h
    · intro j hj
      obtain ⟨k, rfl⟩ := σ.surjective j
      exact ⟨k, by simpa only [Finset.mem_erase, Finset.mem_univ, σ.injective.ne_iff]
        using hj, rfl⟩
    · intro j _
      simp only [Function.comp_apply, hm]

private lemma move_pair (i j : Fin 6) (hi : i ≠ 5) (hj : j ≠ 5) (hne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 6), σ 5 = 5 ∧ σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap 0 i
  have h₀ : τ 0 = i := Equiv.swap_apply_left _ _
  have h₅ : τ 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  have ha : τ 5 ≠ τ 1 := τ.injective.ne (by decide)
  have hb : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  refine ⟨τ.trans (Equiv.swap (τ 1) j), ?_, ?_, ?_⟩
  · exact (Equiv.swap_apply_of_ne_of_ne ha (by rw [h₅]; exact hj.symm : τ 5 ≠ j)).trans h₅
  · exact (Equiv.swap_apply_of_ne_of_ne hb (by rw [h₀]; exact hne : τ 0 ≠ j)).trans h₀
  · exact Equiv.swap_apply_left _ _

private lemma off_line {q : Fin 6 → Vec2}
    (hn : ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e)
    (σ : Equiv.Perm (Fin 6)) :
    ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, (q ∘ σ) i = x i • e := by
  rintro ⟨e, x, he, hx⟩
  exact hn ⟨e, x ∘ σ.symm, he, fun i => by simpa using hx (σ.symm i)⟩

-- In a strict distance order, the force difference at an extremal
-- secant forces every projected point to lie on that same secant.
private theorem slope {μ : ℝ} (hμ : 0 < μ) {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) (e v : Vec2)
    (x : Fin 6 → ℝ) (hx : ∀ i, inner ℝ (q i) e = x i) (hi : Function.Injective x)
    (ho : ∀ a b c, x a < x b → x b < x c →
      ‖q a - q b‖ < ‖q a - q c‖ ∧ ‖q b - q c‖ < ‖q a - q c‖) :
    ∃ s : ℝ, ∀ i, inner ℝ (q i) v = s * x i := by
  classical
  let y := fun i => inner ℝ (q i) v
  let S := Finset.univ.filter fun p : Fin 6 × Fin 6 => x p.1 < x p.2
  have pair (i j) (h : x i < x j) : (i,j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have ne : S.Nonempty := by
    rcases lt_or_gt_of_ne (hi.ne (by decide : (0 : Fin 6) ≠ 1)) with g | g
    · exact ⟨_, pair _ _ g⟩
    exact ⟨_, pair _ _ g⟩
  let f := fun p : Fin 6 × Fin 6 => (y p.2 - y p.1) / (x p.2 - x p.1)
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := Finset.exists_max_image S f ne
  have ab : x a < x b := (Finset.mem_filter.mp hab).2
  let s := f (a,b)
  let z := fun i => y i - s * x i
  have zz : z a = z b := by
    have eq : s * (x b - x a) = y b - y a := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
    unfold z
    linarith
  have mono (i j) (h : x i < x j) : z j ≤ z i := by
    have g : (y j - y i) / (x j - x i) ≤ s := hmax _ (pair i j h)
    have g' := (div_le_iff₀ (sub_pos.mpr h)).mp g
    unfold z
    linarith
  obtain ⟨ω, hw, hf⟩ := hq.2.2.2
  let A := fun i j => mass μ j / ‖q j - q i‖ ^ 3
  have force (i) : ∑ j, A i j * (z j - z i) = -(ω ^ 2) * z i := by
    have g : ∑ j, A i j • (q j - q i) = -(ω ^ 2) • q i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simpa [A] using hf i
    have l := congrArg (fun u => inner ℝ u v - s * inner ℝ u e) g
    simp only [sum_inner, real_inner_smul_left, inner_sub_left, hx, Finset.mul_sum,
      ← Finset.sum_sub_distrib] at l
    calc
      _ = ∑ j, (A i j * (y j - y i) - s * (A i j * (x j - x i))) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold z
        ring
      _ = _ := by unfold z y; rw [l]; ring
  have sum : ∑ j, (A a j - A b j) * (z j - z a) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [force, zz, force, sub_self]
  have strict (j) (h : z j ≠ z a) : 0 < (A a j - A b j) * (z j - z a) := by
    have hm : 0 < mass μ j := by unfold mass; split <;> simp [hμ]
    rcases lt_or_gt_of_ne h with g | g
    · have hbj : x b < x j := by
        by_contra! hle
        rcases hle.eq_or_lt with he | hl
        · exact h ((congrArg z (hi he)).trans zz.symm)
        exact g.not_ge (zz.le.trans (mono j b hl) : z a ≤ z j)
      have hd := (ho a b j ab hbj).2
      rw [norm_sub_rev (q b), norm_sub_rev (q a)] at hd
      have hp := norm_sub_pos_iff.mpr (hq.1.ne (fun he => hbj.ne' (congrArg x he)))
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (div_lt_div_of_pos_left hm (pow_pos hp 3)
        (pow_lt_pow_left₀ hd hp.le (by decide)))) (sub_neg.mpr g)
    · have hja : x j < x a := by
        by_contra! hle
        rcases hle.eq_or_lt with he | hl
        · exact h (congrArg z (hi he.symm))
        exact g.not_ge (mono a j hl)
      have hd := (ho j a b hja ab).1
      have hp := norm_sub_pos_iff.mpr (hq.1.ne (fun he => hja.ne (congrArg x he)))
      exact mul_pos (sub_pos.mpr (div_lt_div_of_pos_left hm (pow_pos hp 3)
        (pow_lt_pow_left₀ hd hp.le (by decide)))) (sub_pos.mpr g)
  have nn (j) : 0 ≤ (A a j - A b j) * (z j - z a) := by
    by_cases h : z j = z a
    · simp [h]
    exact (strict j h).le
  have const (j) : z j = z a := by
    by_contra h
    exact (strict j h).ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp sum j
      (Finset.mem_univ _))
  have zero := force a
  simp [const] at zero
  refine ⟨s, fun i => sub_eq_zero.mp ?_⟩
  change z i = 0
  rw [const]
  exact zero.resolve_left hw.ne'
private theorem ordered_line {μ : ℝ} (hμ : 0 < μ) {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) (e : Vec2) (x : Fin 6 → ℝ)
    (hx : ∀ i, inner ℝ (q i) e = x i) (hi : Function.Injective x)
    (ho : ∀ a b c, x a < x b → x b < x c →
      ‖q a - q b‖ < ‖q a - q c‖ ∧ ‖q b - q c‖ < ‖q a - q c‖) :
    ∃ (u : Vec2) (t : Fin 6 → ℝ), ‖u‖ = 1 ∧ ∀ i, q i = t i • u := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! h
    exact hi.ne (by decide : (0 : Fin 6) ≠ 1) ((h 0).trans (h 1).symm)
  have hn : q a ≠ 0 := fun h => ha (by rw [← hx, h, inner_zero_left])
  refine ⟨‖q a‖⁻¹ • q a, fun i => (x i / x a) * ‖q a‖, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  intro i
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), mul_one]
  let v := q i - (x i / x a) • q a
  obtain ⟨s, hs⟩ := slope hμ hq e v x hx hi ho
  have hv : inner ℝ v v = 0 := by
    change inner ℝ (q i - (x i / x a) • q a) v = 0
    rw [inner_sub_left, real_inner_smul_left, hs, hs]
    field_simp
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)


-- Reflect the first vector about the axis e.
private theorem acute {u v e : Vec2} (he : ‖e‖ = 1)
    (hu : 0 < inner ℝ u e) (hv : 0 < inner ℝ v e)
    (au : ‖u‖ ^ 2 ≤ 2 * inner ℝ u e ^ 2)
    (av : ‖v‖ ^ 2 ≤ 2 * inner ℝ v e ^ 2) : 0 ≤ inner ℝ u v := by
  let w := (2 * inner ℝ u e) • e - u
  have hw : ‖w‖ = ‖u‖ := by
    have eq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      unfold w
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
        real_inner_smul_left, real_inner_comm e u]
      ring
    nlinarith [norm_nonneg w, norm_nonneg u]
  have h : ‖u‖ * ‖v‖ ≤ 2 * inner ℝ u e * inner ℝ v e := by
    have p := mul_le_mul au av (sq_nonneg _) (by positivity)
    nlinarith [show 0 ≤ 2 * inner ℝ u e * inner ℝ v e by positivity]
  have le := (le_abs_self _).trans (abs_real_inner_le_norm w v)
  rw [hw] at le
  unfold w at le
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm v e] at le
  linarith

private theorem cone_line {μ : ℝ} (hμ : 0 < μ) {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q) {e : Vec2} (he : ‖e‖ = 1)
    (hc : ∀ i j, ‖q i - q j‖ ^ 2 ≤ 2 * inner ℝ (q i - q j) e ^ 2) :
    ∃ (u : Vec2) (t : Fin 6 → ℝ), ‖u‖ = 1 ∧ ∀ i, q i = t i • u := by
  let x := fun i => inner ℝ (q i) e
  have hi : Function.Injective x := by
    intro i j h
    have p := hc i j
    rw [inner_sub_left, show inner ℝ (q i) e = inner ℝ (q j) e from h, sub_self] at p
    apply hq.1
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith
  have ho : ∀ a b c, x a < x b → x b < x c →
      ‖q a - q b‖ < ‖q a - q c‖ ∧ ‖q b - q c‖ < ‖q a - q c‖ := by
    intro a b c hab hbc
    have p : 0 < inner ℝ (q b - q a) e := by rw [inner_sub_left]; exact sub_pos.mpr hab
    have r : 0 < inner ℝ (q c - q b) e := by rw [inner_sub_left]; exact sub_pos.mpr hbc
    have d := acute he p r (hc b a) (hc c b)
    have h := norm_add_sq_real (q b - q a) (q c - q b)
    rw [show q b - q a + (q c - q b) = q c - q a by abel] at h
    have hp := norm_sub_pos_iff.mpr (hq.1.ne (fun g => hab.ne' (congrArg x g)))
    have hr := norm_sub_pos_iff.mpr (hq.1.ne (fun g => hbc.ne' (congrArg x g)))
    rw [norm_sub_rev (q a) (q b), norm_sub_rev (q b) (q c), norm_sub_rev (q a) (q c)]
    constructor <;> nlinarith [norm_nonneg (q c - q a)]
  exact ordered_line hμ hq e x (fun _ => rfl) hi ho

-- If the minimum pair distance is at least 2b, every strip containing
-- a noncollinear configuration has squared width at least 3b².
private theorem strip {μ : ℝ} (hμ : 0 < μ) {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q)
    (hn : ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e)
    {b : ℝ} (hb : 0 < b) (hd : ∀ i j, i ≠ j → 4 * b ^ 2 ≤ ‖q i - q j‖ ^ 2)
    (e : Vec2) (he : ‖e‖ = 1) :
    ∃ i j, 3 * b ^ 2 ≤ ‖q i - q j‖ ^ 2 - inner ℝ (q i - q j) e ^ 2 := by
  by_contra! h
  let x := fun i => inner ℝ (q i) e
  have w (i j) : ‖q i - q j‖ ^ 2 < 3 * b ^ 2 + (x i - x j) ^ 2 := by
    have H := h i j
    rw [inner_sub_left] at H
    exact sub_lt_iff_lt_add.mp H
  have sep (i j) (n : i ≠ j) : b ^ 2 < (x i - x j) ^ 2 := by
    linarith [hd i j n, w i j]
  have hi : Function.Injective x := by
    intro i j hx
    by_contra n
    have g := sep i j n
    rw [hx, sub_self] at g
    nlinarith
  have inc (i j) (lt : x i < x j) : b < x j - x i := by
    have g := sep j i (fun eq => lt.ne' (congrArg x eq))
    nlinarith
  have ho : ∀ i j k, x i < x j → x j < x k →
      ‖q i - q j‖ < ‖q i - q k‖ ∧ ‖q j - q k‖ < ‖q i - q k‖ := by
    intro i j k hij hjk
    have proj := abs_real_inner_le_norm (q i - q k) e
    rw [inner_sub_left, he, mul_one] at proj
    have le : (x i - x k) ^ 2 ≤ ‖q i - q k‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) proj 2
    have p := inc i j hij
    have r := inc j k hjk
    have cross := mul_lt_mul_of_pos_right p (hb.trans r)
    have small := mul_lt_mul_of_pos_left r hb
    constructor
    · nlinarith [w i j, norm_nonneg (q i - q k)]
    · nlinarith [w j k, norm_nonneg (q i - q k)]
  exact hn (ordered_line hμ hq e x (fun _ => rfl) hi ho)

-- The width in the direction transverse to the chosen unit axis is
-- at least sqrt(3)/2 times any positive lower bound on pair distances.
private theorem width_bound {μ : ℝ} (hμ : 0 < μ) {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q)
    (hn : ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e)
    {d : ℝ} (hd : 0 < d) (lower : ∀ i j, i ≠ j → d ≤ ‖q i - q j‖)
    (e : Vec2) (he : ‖e‖ = 1) :
    ∃ i j, Real.sqrt 3 / 2 * d ≤
      ‖(q i - q j) - inner ℝ (q i - q j) e • e‖ := by
  have sq (i j) (ne : i ≠ j) : 4 * (d / 2) ^ 2 ≤ ‖q i - q j‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ hd.le (lower i j ne) 2]
  obtain ⟨i,j,h⟩ := strip hμ hq hn (half_pos hd) sq e he
  refine ⟨i,j,?_⟩
  let v := q i - q j
  have eq : ‖v - inner ℝ v e • e‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ v e ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    ring
  have c : (Real.sqrt 3 / 2 * d) ^ 2 = 3 * (d / 2) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  change Real.sqrt 3 / 2 * d ≤ ‖v - inner ℝ v e • e‖
  have le : (Real.sqrt 3 / 2 * d) ^ 2 ≤ ‖v - inner ℝ v e • e‖ ^ 2 := by
    rw [eq,c]
    exact h
  nlinarith [norm_nonneg (v - inner ℝ v e • e)]

-- No noncollinear configuration can fit inside a 45-degree double cone
-- of pair directions, even with its boundary included.
private theorem wide {μ : ℝ} (hμ : 0 < μ) {q : Fin 6 → Vec2}
    (hq : IsCentralConfig μ q)
    (hn : ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e)
    (e : Vec2) (he : ‖e‖ = 1) :
    ∃ i j, 2 * inner ℝ (q i - q j) e ^ 2 < ‖q i - q j‖ ^ 2 := by
  by_contra! h
  exact hn (cone_line hμ hq he h)

private theorem transverse_gap {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, IsCentralConfig μ q →
    (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
    ∀ e : Vec2, ‖e‖ = 1 → ∃ i j,
      ε < ‖q i - q j‖ ^ 2 - inner ℝ (q i - q j) e ^ 2 := by
  obtain ⟨δ, hδ, lower⟩ := separation hμ
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro q hq hn e he
  obtain ⟨i, j, h⟩ := wide hμ hq hn e he
  have ne : i ≠ j := by intro h'; subst j; simp at h
  have l : δ ≤ ‖q i - q j‖ ^ 2 := by
    rcases lt_or_gt_of_ne ne with a | a
    · exact lower q hq ⟨(i,j),a⟩
    rw [norm_sub_rev]
    exact lower q hq ⟨(j,i),a⟩
  exact ⟨i,j, by linarith⟩

private theorem compact_off {μ : ℝ} (hμ : 0 < μ) :
    IsCompact {q | IsCentralConfig μ q ∧
      ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e} := by
  let W := ⋂ e : Vec2, ⋂ (_ : ‖e‖ = 1), ⋃ p : PairIdx,
    {q : Fin 6 → Vec2 | 2 * inner ℝ (q p.val.1 - q p.val.2) e ^ 2 ≤
      ‖q p.val.1 - q p.val.2‖ ^ 2}
  have hw : IsClosed W := by
    refine isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_iUnion_of_finite fun p => isClosed_le ?_ ?_ <;> fun_prop
  have eq : {q | IsCentralConfig μ q ∧
      ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e} =
      {q | IsCentralConfig μ q} ∩ W := by
    ext q
    constructor
    · rintro ⟨hq, hn⟩
      refine ⟨hq, Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr fun he => ?_⟩
      obtain ⟨i,j,h⟩ := wide hμ hq hn e he
      have ne : i ≠ j := by intro g; subst j; simp at h
      rcases lt_or_gt_of_ne ne with a | a
      · exact Set.mem_iUnion.mpr ⟨⟨(i,j),a⟩, h.le⟩
      refine Set.mem_iUnion.mpr ⟨⟨(j,i),a⟩, ?_⟩
      change 2 * inner ℝ (q j - q i) e ^ 2 ≤ ‖q j - q i‖ ^ 2
      rw [← neg_sub, inner_neg_left, neg_sq, norm_neg]
      exact h.le
    rintro ⟨hq, hwq⟩
    refine ⟨hq, ?_⟩
    rintro ⟨e,x,he,hx⟩
    obtain ⟨⟨⟨i,j⟩,hij⟩, h⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp
      (Set.mem_iInter.mp hwq e) he)
    change 2 * inner ℝ (q i - q j) e ^ 2 ≤ ‖q i - q j‖ ^ 2 at h
    have ne : x i ≠ x j := fun g => ne_of_lt hij (hq.1 (by rw [hx, hx, g]))
    rw [hx, hx, ← sub_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs] at h
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  rw [eq]
  exact (compact_config hμ).inter_right hw

private theorem finite_image_local {K : Set (Fin 6 → Vec2)} (hk : IsCompact K)
    (f : (Fin 6 → Vec2) → ℝ)
    (hl : ∀ q ∈ K, ∀ᶠ r in 𝓝[K] q, f r = f q) : (f '' K).Finite := by
  apply hk.induction_on (p := fun s => (f '' s).Finite)
  · simp
  · exact fun _ _ h ht => ht.subset (Set.image_mono h)
  · intro s t hs ht
    rw [Set.image_union]
    exact hs.union ht
  intro q hq
  refine ⟨{r | f r = f q}, hl q hq, ?_⟩
  apply (Set.finite_singleton (f q)).subset
  rintro _ ⟨r, hr, rfl⟩
  exact hr

-- The two local constancy questions have no collinear limit points.
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 →
    let K := {q | IsCentralConfig μ q ∧
      ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e}
    ∀ q ∈ K, ∀ᶠ r in 𝓝[K] q, ‖r 0 - r 5‖ ^ 2 = ‖q 0 - q 5‖ ^ 2

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 → ∀ v : Fin 6 → ℝ,
    let K := {q | IsCentralConfig μ q ∧
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) ∧
      ∀ i, ‖q i - q 5‖ ^ 2 = v i}
    ∀ q ∈ K, ∀ᶠ r in 𝓝[K] q, ‖r 0 - r 1‖ ^ 2 = ‖q 0 - q 1‖ ^ 2

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H2 := by
  classical
  intro h1 h2 μ hμ hlt
  let K := {q | IsCentralConfig μ q ∧
      ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e}
  let R := (fun q : Fin 6 → Vec2 => ‖q 0 - q 5‖ ^ 2) '' K
  have hR : R.Finite := finite_image_local (compact_off hμ) _ (h1 μ hμ hlt)
  have radius (q) (hq : IsCentralConfig μ q)
      (hn : ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) :
      ‖q 0 - q 5‖ ^ 2 ∈ R := ⟨q, ⟨hq, hn⟩, rfl⟩
  let F := fun v : Fin 6 → ℝ => {q | IsCentralConfig μ q ∧
      (¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) ∧
      ∀ i, ‖q i - q 5‖ ^ 2 = v i}
  have compact (v) : IsCompact (F v) := by
    have eq : F v = K ∩ ⋂ i, {q : Fin 6 → Vec2 | ‖q i - q 5‖ ^ 2 = v i} := by
      ext q
      simp only [F, K, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    rw [eq]
    apply (compact_off hμ).inter_right
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  let C := fun v => (fun q : Fin 6 → Vec2 => ‖q 0 - q 1‖ ^ 2) '' F v
  have hc (v) : (C v).Finite := finite_image_local (compact v) _ (h2 μ hμ hlt v)
  let P := {r : Fin 6 → ℝ | ∀ i, r i ∈ insert (0 : ℝ) R}
  have hP : P.Finite := finite_vectors (hR.insert 0)
  have hC : (⋃ r ∈ P, C r).Finite := hP.biUnion (fun r _ => hc r)
  refine ((line_finite hμ).union (finite_vectors (hR.union hC))).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  by_cases hn : ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e
  · obtain ⟨e, x, he, hx⟩ := hn
    exact Or.inl ⟨q, e, x, hq, he, hx, rfl⟩
  have hr (i : Fin 6) (hi : i ≠ 5) : ‖q i - q 5‖ ^ 2 ∈ R := by
    let σ := Equiv.swap (0 : Fin 6) i
    have hσ : σ 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
    have h0 : σ 0 = i := Equiv.swap_apply_left _ _
    simpa only [Function.comp_apply, h0, hσ] using
      radius _ (relabel hq σ hσ) (off_line hn σ)
  right
  rintro ⟨⟨i, j⟩, hij⟩
  change i < j at hij
  change ‖q i - q j‖ ^ 2 ∈ R ∪ ⋃ r ∈ P, C r
  have hi : i ≠ 5 := by omega
  by_cases hj : j = 5
  · subst j
    exact Or.inl (hr i hi)
  obtain ⟨σ, hσ, h0, h1'⟩ := move_pair i j hi hj hij.ne
  let r := fun k => ‖q (σ k) - q 5‖ ^ 2
  have hp : r ∈ P := by
    intro k
    by_cases hk : σ k = 5
    · simp [r, hk]
    · exact Set.mem_insert_of_mem _ (hr _ hk)
  refine Or.inr (Set.mem_iUnion₂.mpr ⟨r, hp, ?_⟩)
  have hh : ‖(q ∘ σ) 0 - (q ∘ σ) 1‖ ^ 2 ∈ C r :=
    ⟨q ∘ σ, ⟨relabel hq σ hσ, off_line hn σ, fun k => by simp only [Function.comp_apply, hσ, r]⟩, rfl⟩
  simpa only [Function.comp_apply, h0, h1'] using hh

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2
