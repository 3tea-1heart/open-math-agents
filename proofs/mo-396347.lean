import OMAStatements.S_mo_396347
import Mathlib

/-! On the space `X` of bounded functions `ℕ → ℂ`, let `T` be multiplication by the indicator of the even numbers and let `K` be
multiplication by `2⁻ⁿ`, written as a norm-convergent sum of rank-one operators, hence compact (theorem `c`).
`T` is in the double commutant of `K` (theorem `t'`): let `S` commute with `K`. The function `y = T x - t n • x` vanishes at `n`, and
`y = K z - 2⁻ⁿ • z` for a bounded `z`, because `(2⁻ᵐ - 2⁻ⁿ)⁻¹` is bounded in `m`. So `S y` vanishes at `n`, that is
`S (T x) n = t n * S x n = T (S x) n`. No density of the unit vectors `e k` is needed.
If a compact `C` commutes with everything that commutes with `T`, it commutes with `x ↦ x m • e k` for `k ≡ m (mod 2)`, so
`C (x m • e k) = C x m • e k`. For `k = m + 2 j` a subsequence converges, which forces `C x m = 0`. The previous proof used
the same two diagonal operators on `ℓ²`. -/

noncomputable section

open BoundedContinuousFunction ContinuousLinearMap Filter Topology OMA.S_mo_396347

abbrev X := ℕ →ᵇ ℂ

def e (k : ℕ) : X := .ofNormedAddCommGroupDiscrete (Pi.single k 1) 1 fun n => by
  obtain rfl | h := eq_or_ne n k <;> simp [*]

def R (k m : ℕ) : X →L[ℂ] X := (evalCLM ℂ m).smulRight (e k)

def t (n : ℕ) : ℂ := if Even n then 1 else 0

def T : X →L[ℂ] X := .mul ℂ X (.ofNormedAddCommGroupDiscrete t 1 fun n => by unfold t; split_ifs <;> simp)

def K : X →L[ℂ] X := ∑' n, (2 ^ n : ℂ)⁻¹ • R n n

theorem r (k m : ℕ) (x : X) : ‖x m • e k‖ ≤ ‖x‖ := (norm_le (norm_nonneg _)).2 fun n => by
  obtain rfl | h := eq_or_ne n k <;> simp [e, *, norm_coe_le_norm]

theorem k (x : X) (n : ℕ) : K x n = (2 ^ n)⁻¹ * x n := by
  have s : Summable fun n => (2 ^ n : ℂ)⁻¹ • R n n := .of_norm_bounded summable_geometric_two fun n => by
    rw [norm_smul]
    simpa using opNorm_le_bound _ zero_le_one fun x => by simpa [R] using r n n x
  have := ((evalCLM ℂ n).comp (ContinuousLinearMap.apply ℂ X x)).map_tsum s
  simp at this
  rw [K, this, tsum_eq_single n] <;> simp +contextual [R, e, eq_comm]

theorem c : IsCompactOperator K := tsum_mem (s := compactOperator (RingHom.id ℂ) X X) isClosed_setOf_isCompactOperator fun n =>
  Submodule.smul_mem _ _ ((isCompactOperator_of_locallyCompactSpace_dom (evalCLM ℂ n)).clm_comp (toSpanSingleton ℂ (e n)))

theorem t' : T ∈ doubleCommutant K := fun S h => by
  ext x n
  have b : Tendsto (fun m => ((2 ^ m : ℂ)⁻¹ - (2 ^ n)⁻¹)⁻¹) atTop (𝓝 (0 - (2 ^ n)⁻¹)⁻¹) :=
    (Tendsto.sub_const (by simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (2⁻¹ : ℂ)) (by norm_num)) _).inv₀ (by simp)
  obtain ⟨C, i⟩ := (Metric.isBounded_range_of_tendsto _ b).exists_norm_le
  let z : X := .ofNormedAddCommGroupDiscrete _ C (fun m => i _ ⟨m, rfl⟩) * (T x - t n • x)
  have y : T x - t n • x = K z - (2 ^ n : ℂ)⁻¹ • z := by
    ext m
    simp [k, z]
    obtain rfl | h := eq_or_ne m n
    · simp [T]
    · have : (2 ^ n - 2 ^ m : ℂ) ≠ 0 := sub_ne_zero.2 (mod_cast (Nat.pow_right_injective le_rfl).ne h.symm)
      field_simp
  have u := congr(S $y n)
  have v := congr($h z n)
  change t n * S x n = S (T x) n
  simp [k] at u v
  linear_combination -u - v

theorem OMA.solution : type_of% @OMA.S_mo_396347.main := fun h => by
  obtain ⟨C, c0, c1, c2⟩ := h X K (fun i => by simpa [i, e] using k (e 0) 0) c T t' (by
    rintro ⟨c, h⟩
    have i := congr($h (e 0) 0)
    have j := congr($h (e 1) 1)
    simp [T, t, e] at i j
    simp [← i] at j)
  refine c0 ?_
  ext x m
  have a j : C (x m • e (m + 2 * j)) = C x m • e (m + 2 * j) := by
    refine congr($(c2 (R (m + 2 * j) m) ?_) x)
    ext y i
    obtain rfl | h := eq_or_ne i (m + 2 * j) <;> simp [T, t, R, e, *, parity_simps] <;> split_ifs <;> simp [*]
  obtain ⟨A, i, b⟩ := c1.image_closedBall_subset_compact ‖x‖
  obtain ⟨_, -, φ, s, g⟩ := i.tendsto_subseq (x := fun j => C x m • e (m + 2 * j)) fun j => b ⟨_, by simpa using r (m + 2 * j) m x, a j⟩
  by_contra z
  obtain ⟨N, i⟩ := Metric.cauchySeq_iff'.1 g.cauchySeq ‖C x m‖ (norm_pos_iff.2 z)
  have := (dist_coe_le_dist (m + 2 * φ (N + 1))).trans_lt (i (N + 1) (by simp))
  simp [e, (s N.lt_succ_self).ne'] at this
