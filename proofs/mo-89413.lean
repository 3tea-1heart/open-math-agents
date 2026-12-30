import OMAStatements.S_mo_89413
import Mathlib

/-! Let `w n k = ∏ i < k, (n - i) / (n + i + 1)` (the central binomial `(2n).choose (n + k)` over `(2n).choose n`) and
`f n q = 2 ∑ k, (-1) ^ k w n k q ^ (k ^ 2) - 1`, a polynomial. Then `f n → theta` on `[0, 1)`, and `f n 1 = 0` for `n ≥ 1`, the value
of `thetaBar` at `1`. As a pointwise limit of convex functions is convex, it is enough that `f n` is convex on `[0, 1]`.
From `(n ^ 2 - k ^ 2) w n k = n ^ 2 w (n - 1) k` (theorems `W`, `R`), the function `g n = q ^ 2 (f n)'' / 2` satisfies
`q (g n)' = n ^ 2 (g n - g (n - 1))`. At an interior minimum this gives `g n = g (n - 1) ≥ 0`; `g n` vanishes at `0`, and its value at
`1` is explicit and nonnegative (theorem `Z`). So `g n ≥ 0` by induction (theorem `G`). There is no modular transformation, no case
split on `q` and no separate argument at the endpoint. (`f n (exp (-t))` is the distribution function of a sum of independent
exponential variables of rates `1, 4, ..., n ^ 2`.) -/

noncomputable section

open Finset Filter Topology OMA.S_mo_89413

abbrev I := Set.Icc (0:ℝ) 1

def w (n k : ℕ) : ℝ := ∏ i ∈ range k, ((n : ℝ) - i) / (n + i + 1)

theorem W (n k : ℕ) : ((n + 1 : ℝ) ^ 2 - k ^ 2) * w (n + 1) k = (n + 1) ^ 2 * w n k := by
  induction k with
  | zero => simp [w]
  | succ k h =>
    have e (n : ℕ) : w n (k + 1) = w n k * ((n - k) / (n + k + 1)) := prod_range_succ _ _
    rw [e, e]
    push_cast
    field_simp
    linear_combination (n - k : ℝ) * (n + k + 2) * h

def s (K n j : ℕ) (q : ℝ) : ℝ := ∑ k ∈ range K, (-1) ^ k * w n k * (k ^ 2) ^ j * q ^ k ^ 2

theorem R (K n j : ℕ) (q : ℝ) : s K (n + 1) (j + 1) q = (n + 1) ^ 2 * (s K (n + 1) j q - s K n j q) := by
  simp only [s, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ => by linear_combination (-(-1) ^ k * (k ^ 2) ^ j * q ^ k ^ 2) * W n k

theorem D (K n j : ℕ) {q : ℝ} (h : 0 < q) : HasDerivAt (s K n j) (s K n (j + 1) q / q) q := by
  refine (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow (k ^ 2) q).const_mul _).congr_deriv ?_
  rw [s, sum_div]
  refine sum_congr rfl fun k _ => ?_
  cases k
  · simp
  · rw [← pow_sub_one_mul (n := (_ + 1) ^ 2) (by positivity) q]
    field_simp
    push_cast
    ring

theorem Z {K n : ℕ} (h : n < K) : s K n 0 1 = if n = 0 then 1 else 1 / 2 := by
  obtain _ | n := n
  · obtain _ | K := K
    · omega
    simp [s, sum_range_succ', w, prod_range_succ']
  have (m : ℕ) : s m (n + 1) 0 1 = 1 / 2 - (-1) ^ m * w (n + 1) m * (n + 1 + m) / (2 * (n + 1)) := by
    induction m with
    | zero => simp [s, w]; grind
    | succ m i =>
      simp only [s, w, sum_range_succ, prod_range_succ] at *
      rw [i]
      push_cast
      field_simp
      ring
  rw [this, w, prod_eq_zero (mem_range.2 h) (by simp)]
  simp

theorem G {K n : ℕ} (h : n < K) : ∀ q ∈ I, 0 ≤ s K n 2 q - s K n 1 q := by
  have z {n j q} (h : n = 0 ∨ q = 0) : s K n (j + 1) q = 0 := sum_eq_zero fun k _ => by
    obtain rfl | rfl := h <;> cases k <;> simp [w, prod_range_succ']
  induction n with
  | zero => simp [z]
  | succ n i =>
    obtain ⟨x, hx, m⟩ := isCompact_Icc.exists_isMinOn (s := I) (f := fun q => s K (n + 1) 2 q - s K (n + 1) 1 q) ⟨0, by simp⟩ (by unfold s; fun_prop)
    refine fun q hq => (m hq).trans' ?_
    obtain rfl | x0 := hx.1.eq_or_lt
    · simp [z]
    obtain rfl | x1 := hx.2.eq_or_lt
    · have y m (l : m ≤ n + 1) := Z (l.trans_lt h)
      obtain _ | _ | n := n <;> simp [R, z, y]
      norm_num
    · have := (m.isLocalMin (Icc_mem_nhds x0 x1)).hasDerivAt_eq_zero ((D _ _ _ x0).sub (D _ _ _ x0))
      have e := R K n 1 x
      rw [R] at this
      field_simp at this
      by_contra! u
      nlinarith [mul_lt_mul_of_pos_left (u.trans_le (i (by omega) x hx)) (by positivity : 0 < (n + 1 : ℝ) ^ 2)]

theorem V {K n : ℕ} (h : n < K) : ConvexOn ℝ I (s K n 0) := by
  have p {q} (h : q ∈ interior I) : 0 < q := by simp_all
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (by unfold s; fun_prop) (fun q h => (D _ _ _ (p h)).hasDerivWithinAt) (fun q h => ((D _ _ _ (p h)).div (hasDerivAt_id q) (p h).ne').hasDerivWithinAt) fun q i => ?_
  rw [id, div_mul_cancel₀ _ (p i).ne', mul_one]
  exact div_nonneg (G h q (interior_subset i)) (sq_nonneg q)

theorem OMA.solution : type_of% @OMA.S_mo_89413.main := by
  have T x (h : x ∈ I) : Tendsto (fun n => 2 * s (n + 2) (n + 1) 0 x - 1) atTop (𝓝 (thetaBar x)) := by
    obtain i | rfl := h.2.lt_or_eq
    · rw [thetaBar, if_pos i, theta]
      refine (((tendsto_tsum_of_dominated_convergence (f := fun n k => (-1) ^ (k + 1) * w (n + 1) (k + 1) * x ^ (k + 1) ^ 2) (summable_geometric_of_lt_one h.1 i) (fun k => ?_) (.of_forall fun n k => ?_)).const_mul 2).const_add 1).congr fun n => ?_
      · have : Tendsto (w · (k + 1)) atTop (𝓝 1) := by
          simpa [w] using tendsto_finset_prod (range (k + 1)) fun i _ => ((tendsto_add_mul_div_add_mul_atTop_nhds (-i : ℝ) (i + 1) 1 one_ne_zero).congr fun n => by congr 1 <;> ring : Tendsto (fun n : ℕ => (n - i : ℝ) / (n + i + 1)) atTop _)
        simpa using ((this.comp (tendsto_add_atTop_nat 1)).const_mul ((-1) ^ (k + 1))).mul_const (x ^ (k + 1) ^ 2)
      · have : |w (n + 1) (k + 1)| ≤ 1 := by
          rw [w, abs_prod]
          exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ => abs_div (_ : ℝ) _ ▸ div_le_one_of_le₀ (by grind) (abs_nonneg _)
        simp [abs_of_nonneg h.1]
        exact (mul_le_of_le_one_left (pow_nonneg h.1 _) this).trans (pow_le_pow_of_le_one h.1 h.2 (by nlinarith))
      · rw [tsum_eq_sum (s := range (n + 1)) fun k h => ?_, s, sum_range_succ' _ (n + 1)]
        · simp [w]
          ring
        · rw [w, prod_eq_zero (i := n + 1) (by simp at *; omega) (by simp)]
          simp
    · simp [thetaBar, Z]
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => le_of_tendsto_of_tendsto' (T _ (convex_Icc _ _ hx hy ha hb hab)) (((T x hx).const_smul a).add ((T y hy).const_smul b)) fun n => ?_⟩
  have := (V (n + 1).lt_succ_self).2 hx hy ha hb hab
  simp at *
  linear_combination 2 * this + hab
