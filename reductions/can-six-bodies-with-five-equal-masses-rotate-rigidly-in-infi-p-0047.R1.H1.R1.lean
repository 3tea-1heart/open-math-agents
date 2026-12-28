import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H1.R1 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H1
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R1

-- Compactness and the force projection reuse my proofs in #395424 and #395292.
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047 Filter Topology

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

-- Project both force equations on the line joining the two bodies.
private theorem project {μ w : ℝ} {q : Fin 6 → Vec2}
    (hf : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i)
    (i k : Fin 6) :
    let a := fun i j => mass μ j / ‖q j - q i‖ ^ 3
    (∑ j, (a i j - a k j) * (‖q j - q k‖ ^ 2 - ‖q j - q i‖ ^ 2)) +
      (2*w - ∑ j, (a i j + a k j)) * ‖q i - q k‖ ^ 2 = 0 := by
  intro a
  let y := q i - q k
  have force (l : Fin 6) : ∑ j, a l j • (q j - q l) = -w • q l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l)]
    simpa [a] using hf l
  have dot := congrArg (fun z : Vec2 => inner ℝ z y)
    (show (∑ j, a i j • (q j - q i)) - (∑ j, a k j • (q j - q k)) = -w • y by
      rw [force, force, ← smul_sub])
  rw [← Finset.sum_sub_distrib, sum_inner, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at dot
  have pair (j : Fin 6) :
      (a i j - a k j) * (‖q j - q k‖ ^ 2 - ‖q j - q i‖ ^ 2) =
      2 * inner ℝ (a i j • (q j - q i) - a k j • (q j - q k)) y +
      (a i j + a k j) * ‖y‖ ^ 2 := by
    have e : q j - q k = q j - q i + y := by unfold y; abel
    rw [e, inner_sub_left, norm_add_sq_real, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, real_inner_self_eq_norm_sq]
    ring
  simp_rw [pair]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, dot, ← Finset.sum_mul]
  unfold y
  ring

-- Eliminate the speed by the virial and use only distances.
private theorem equation {q : Fin 6 → Vec2} (hq : IsCentralConfig 1 q) (i k : Fin 6) :
    let d := fun i j => ‖q j - q i‖
    let a := fun i j => 1 / d i j
    (∑ j, (a i j ^ 3 - a k j ^ 3) * (d k j ^ 2 - d i j ^ 2)) +
      ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * d i k ^ 2 = 0 := by
  intro d a
  obtain ⟨ω, _, hf⟩ := hq.2.2.2
  have vir := test hf q
  simp_rw [real_inner_self_eq_norm_sq, hq.2.2.1, mul_one] at vir
  have eq (x : ℝ) : 1 / x ^ 3 * x ^ 2 = 1 / x := by
    by_cases h : x = 0
    · simp [h]
    field_simp
  have m (j) : mass 1 j = 1 := by simp [mass]
  simp_rw [m, one_mul, eq] at vir
  have h := project hf i k
  dsimp only at h
  rw [← vir] at h
  unfold a d
  simp only [one_div_pow, m] at *
  rw [norm_sub_rev (q k) (q i)]
  exact h

private theorem plus {t x y : ℕ → ℝ} {a b u v : ℝ}
    (hx : Tendsto x atTop (𝓝 a) ∧ Tendsto (fun n => t n * (x n - a)) atTop (𝓝 u))
    (hy : Tendsto y atTop (𝓝 b) ∧ Tendsto (fun n => t n * (y n - b)) atTop (𝓝 v)) :
    Tendsto (fun n => x n + y n) atTop (𝓝 (a + b)) ∧
    Tendsto (fun n => t n * (x n + y n - (a + b))) atTop (𝓝 (u + v)) := by
  refine ⟨hx.1.add hy.1, (hx.2.add hy.2).congr' ?_⟩
  filter_upwards with n
  ring

private theorem minus {t x y : ℕ → ℝ} {a b u v : ℝ}
    (hx : Tendsto x atTop (𝓝 a) ∧ Tendsto (fun n => t n * (x n - a)) atTop (𝓝 u))
    (hy : Tendsto y atTop (𝓝 b) ∧ Tendsto (fun n => t n * (y n - b)) atTop (𝓝 v)) :
    Tendsto (fun n => x n - y n) atTop (𝓝 (a - b)) ∧
    Tendsto (fun n => t n * (x n - y n - (a - b))) atTop (𝓝 (u - v)) := by
  refine ⟨hx.1.sub hy.1, (hx.2.sub hy.2).congr' ?_⟩
  filter_upwards with n
  ring

private theorem times {t x y : ℕ → ℝ} {a b u v : ℝ}
    (hx : Tendsto x atTop (𝓝 a) ∧ Tendsto (fun n => t n * (x n - a)) atTop (𝓝 u))
    (hy : Tendsto y atTop (𝓝 b) ∧ Tendsto (fun n => t n * (y n - b)) atTop (𝓝 v)) :
    Tendsto (fun n => x n * y n) atTop (𝓝 (a * b)) ∧
    Tendsto (fun n => t n * (x n * y n - (a * b))) atTop (𝓝 (u * b + a * v)) := by
  refine ⟨hx.1.mul hy.1, ((hx.2.mul hy.1).add (hy.2.const_mul a)).congr' ?_⟩
  filter_upwards with n
  ring

private theorem total {t : ℕ → ℝ} {x : Fin 6 → ℕ → ℝ} {a u : Fin 6 → ℝ}
    (h : ∀ i, Tendsto (x i) atTop (𝓝 (a i)) ∧
      Tendsto (fun n => t n * (x i n - a i)) atTop (𝓝 (u i))) :
    Tendsto (fun n => ∑ i, x i n) atTop (𝓝 (∑ i, a i)) ∧
    Tendsto (fun n => t n * ((∑ i, x i n) - ∑ i, a i)) atTop (𝓝 (∑ i, u i)) := by
  refine ⟨tendsto_finsetSum _ (fun i _ => (h i).1), ?_⟩
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => (h i).2
-- Linearized projected equilibrium in the fifteen independent lengths.
private theorem linearized {q : Fin 6 → Vec2} (hq : IsCentralConfig 1 q)
    {r : ℕ → Fin 6 → Vec2} (hr : ∀ n, IsCentralConfig 1 (r n))
    (lim : Tendsto r atTop (𝓝 q)) {t : ℕ → ℝ} {h : Fin 6 → Fin 6 → ℝ}
    (ht : ∀ i j, Tendsto (fun n => t n * (‖r n j - r n i‖ - ‖q j - q i‖))
      atTop (𝓝 (h i j))) (i k : Fin 6) :
    let d := fun i j => ‖q j - q i‖
    let a := fun i j => 1 / d i j
    let b := fun i j => -a i j ^ 2 * h i j
    let c := fun i j => 3 * a i j ^ 2 * b i j
    let e := fun i j => 2 * d i j * h i j
    (∑ j, ((c i j - c k j) * (d k j ^ 2 - d i j ^ 2) +
      (a i j ^ 3 - a k j ^ 3) * (e k j - e i j))) +
      (((∑ l, ∑ j, b l j) - ∑ j, (c i j + c k j)) * d i k ^ 2 +
      ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * e i k) = 0 := by
  intro d a b c e
  let D := fun i j (n : ℕ) => ‖r n j - r n i‖
  let A := fun i j n => 1 / D i j n
  have td (i j) : Tendsto (D i j) atTop (𝓝 (d i j)) :=
    ((tendsto_pi_nhds.mp lim j).sub (tendsto_pi_nhds.mp lim i)).norm
  have ta (i j) : Tendsto (A i j) atTop (𝓝 (a i j)) ∧
      Tendsto (fun n => t n * (A i j n - a i j)) atTop (𝓝 (b i j)) := by
    by_cases hij : j = i
    · subst j
      simp [A, D, a, b, d]
    have hn := norm_sub_pos_iff.mpr (hq.1.ne hij)
    have l : Tendsto (A i j) atTop (𝓝 (a i j)) :=
      tendsto_const_nhds.div (td i j) hn.ne'
    refine ⟨l, ?_⟩
    have le := ((l.mul tendsto_const_nhds).neg.mul (ht i j) :
      Tendsto _ _ (𝓝 (-(a i j * a i j) * h i j)))
    rw [← sq] at le
    apply le.congr'
    filter_upwards with n
    have hp := norm_sub_pos_iff.mpr ((hr n).1.ne hij)
    dsimp [A, D, a, d]
    field_simp
    ring
  have tc (i j) : Tendsto (fun n => A i j n ^ 3) atTop (𝓝 (a i j ^ 3)) ∧
      Tendsto (fun n => t n * (A i j n ^ 3 - a i j ^ 3)) atTop (𝓝 (c i j)) := by
    have H := times (times (ta i j) (ta i j)) (ta i j)
    have eq : c i j = (b i j * a i j + a i j * b i j) * a i j + a i j * a i j * b i j := by
      unfold c
      ring
    rw [eq]
    simpa only [pow_succ, pow_zero, one_mul] using H
  have te (i j) : Tendsto (fun n => D i j n ^ 2) atTop (𝓝 (d i j ^ 2)) ∧
      Tendsto (fun n => t n * (D i j n ^ 2 - d i j ^ 2)) atTop (𝓝 (e i j)) := by
    have eq : e i j = h i j * d i j + d i j * h i j := by unfold e; ring
    rw [eq]
    simp only [sq]
    exact times ⟨td i j, ht i j⟩ ⟨td i j, ht i j⟩
  have L := plus (total fun j => times (minus (tc i j) (tc k j)) (minus (te k j) (te i j)))
    (times (minus (total fun l => total (ta l)) (total fun j => plus (tc i j) (tc k j))) (te i k))
  apply tendsto_nhds_unique_of_eventuallyEq L.2 tendsto_const_nhds
  filter_upwards with n
  have H := equation (hr n) i k
  have G := equation hq i k
  dsimp only [A, D, a, d]
  rw [H, G, sub_zero, mul_zero]

private theorem isolate {q : Fin 6 → Vec2} (hq : IsCentralConfig 1 q)
    (rank : ∀ h : Fin 6 → Fin 6 → ℝ,
      (∀ i, h i i = 0) → (∀ i j, h i j = h j i) →
      (∀ i k : Fin 6,
    let d := fun i j => ‖q j - q i‖
    let a := fun i j => 1 / d i j
    let b := fun i j => -a i j ^ 2 * h i j
    let c := fun i j => 3 * a i j ^ 2 * b i j
    let e := fun i j => 2 * d i j * h i j
    (∑ j, ((c i j - c k j) * (d k j ^ 2 - d i j ^ 2) +
      (a i j ^ 3 - a k j ^ 3) * (e k j - e i j))) +
      (((∑ l, ∑ j, b l j) - ∑ j, (c i j + c k j)) * d i k ^ 2 +
      ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * e i k) = 0) → h = 0) :
    ∀ᶠ r in 𝓝[{x | IsCentralConfig 1 x}] q,
      squaredDistanceVector r = squaredDistanceVector q := by
  by_contra hn
  rw [eventually_nhdsWithin_iff, not_eventually] at hn
  have hc : q ∈ closure {x | IsCentralConfig 1 x ∧
      squaredDistanceVector x ≠ squaredDistanceVector q} := by
    apply mem_closure_iff_frequently.mpr
    exact hn.mono fun _ h => Classical.not_imp.mp h
  obtain ⟨r, hr, lim⟩ := mem_closure_iff_seq_limit.mp hc
  let D := fun n i j => ‖r n j - r n i‖ - ‖q j - q i‖
  have nz (n) : D n ≠ 0 := by
    intro he
    apply (hr n).2
    funext p
    have e : ‖r n p.val.1 - r n p.val.2‖ - ‖q p.val.1 - q p.val.2‖ = 0 :=
      congrFun (congrFun he p.val.2) p.val.1
    exact congrArg (fun x : ℝ => x ^ 2) (sub_eq_zero.mp e)
  let t := fun n => ‖D n‖⁻¹
  let H := fun n => t n • D n
  have hu (n) : H n ∈ Metric.sphere (0 : Fin 6 → Fin 6 → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold H t
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz n))]
  obtain ⟨h, hh, φ, hφ, th⟩ := (isCompact_sphere _ _).tendsto_subseq hu
  have ht (i j) : Tendsto (fun n => t (φ n) * D (φ n) i j) atTop (𝓝 (h i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp th i) j
  have z : h = 0 := by
    apply rank
    · intro i
      apply tendsto_nhds_unique_of_eventuallyEq (ht i i) tendsto_const_nhds
      filter_upwards with n
      simp [D]
    · intro i j
      apply tendsto_nhds_unique_of_eventuallyEq (ht i j) (ht j i)
      filter_upwards with n
      dsimp [D]
      rw [norm_sub_rev (r (φ n) j) (r (φ n) i), norm_sub_rev (q j) (q i)]
    · exact linearized hq (r := r ∘ φ) (fun n => (hr (φ n)).1)
        (lim.comp hφ.tendsto_atTop) (t := t ∘ φ) (h := h) ht
  simp [z] at hh

def H1 : Prop :=
  ∀ q, IsCentralConfig 1 q →
    (∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
    ∀ h : Fin 6 → Fin 6 → ℝ,
      (∀ i, h i i = 0) → (∀ i j, h i j = h j i) →
      (∀ i k : Fin 6,
    let d := fun i j => ‖q j - q i‖
    let a := fun i j => 1 / d i j
    let b := fun i j => -a i j ^ 2 * h i j
    let c := fun i j => 3 * a i j ^ 2 * b i j
    let e := fun i j => 2 * d i j * h i j
    (∑ j, ((c i j - c k j) * (d k j ^ 2 - d i j ^ 2) +
      (a i j ^ 3 - a k j ^ 3) * (e k j - e i j))) +
      (((∑ l, ∑ j, b l j) - ∑ j, (c i j + c k j)) * d i k ^ 2 +
      ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * e i k) = 0) → h = 0

def H2 : Prop :=
  ∀ q, IsCentralConfig 1 q →
    ¬ (∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e) →
    ∀ h : Fin 6 → Fin 6 → ℝ,
      (∀ i, h i i = 0) → (∀ i j, h i j = h j i) →
      (∀ i k : Fin 6,
    let d := fun i j => ‖q j - q i‖
    let a := fun i j => 1 / d i j
    let b := fun i j => -a i j ^ 2 * h i j
    let c := fun i j => 3 * a i j ^ 2 * b i j
    let e := fun i j => 2 * d i j * h i j
    (∑ j, ((c i j - c k j) * (d k j ^ 2 - d i j ^ 2) +
      (a i j ^ 3 - a k j ^ 3) * (e k j - e i j))) +
      (((∑ l, ∑ j, b l j) - ∑ j, (c i j + c k j)) * d i k ^ 2 +
      ((∑ l, ∑ j, a l j) - ∑ j, (a i j ^ 3 + a k j ^ 3)) * e i k) = 0) → h = 0
theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H1 := by
  intro h₁ h₂
  let K := {q | IsCentralConfig 1 q}
  have hk : IsCompact K := compact_config zero_lt_one
  have fin : (squaredDistanceVector '' K).Finite := by
    apply hk.induction_on (p := fun s => (squaredDistanceVector '' s).Finite)
    · simp
    · exact fun _ _ h ht => ht.subset (Set.image_mono h)
    · intro s t hs ht
      rw [Set.image_union]
      exact hs.union ht
    intro q hq
    have loc : ∀ᶠ r in 𝓝[K] q, squaredDistanceVector r = squaredDistanceVector q := by
      apply isolate hq
      by_cases hl : ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, q i = x i • e
      · exact h₁ q hq hl
      exact h₂ q hq hl
    refine ⟨{r | squaredDistanceVector r = squaredDistanceVector q}, loc, ?_⟩
    apply (Set.finite_singleton (squaredDistanceVector q)).subset
    rintro _ ⟨r, hr, rfl⟩
    exact hr
  apply fin.subset
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, hq, rfl⟩

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H1_R1
