import OMAStatements.S_mo_178873
import Mathlib

/-! Put `h y m = w (-(m s)) * head y m`. Then `h y (m + 1) ^ q = κ * (h y m ^ q + E m y ^ q)` with `κ = w (-(s q)) < 1` (`R`), and this one
recursion gives both halves of the proof. First, by induction on `m`, `edist y z + h y m ≤ B * (edist y z + h z m)` (`J`), which yields the
two bounds on the K functional: compare `head` with `N` for the lower one, and take `g ∈ V m`, where `N g = head g m`, for the upper one.
Second, a discrete Hardy inequality (`H`): if `Y 0 = 0` and `Y (m + 1) = κ * (Y m + Z m)` with `κ < 1`, then `∑ Y ^ p ≤ C * ∑ Z ^ p`
for every `p > 0`. Its proof splits on whether `κ Z m ≤ (μ - κ) Y m` for some `κ < μ < 1`, and bounds the partial sums by induction,
so no double sum is exchanged and the cases `r ≤ q` and `q ≤ r` need no separate treatment. -/

open ENNReal OMA.S_mo_178873 Finset
theorem G {κ : ℝ≥0∞} (h : κ < 1) : ∃ G ≠ ∞, 1 + κ * G = G := by
  have d := (tsub_pos_of_lt h).ne'
  refine ⟨(1 - κ)⁻¹, by simpa, ?_⟩
  nth_rw 1 [← ENNReal.mul_inv_cancel d (by finiteness), ← add_mul, tsub_add_cancel_of_le h.le, one_mul]
theorem T {p : ℝ} (h : 0 ≤ p) (a b : ℝ≥0∞) : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  wlog k : a ≤ b
  · simpa [add_comm] using this h b a (le_of_not_ge k)
  grw [k, ← two_mul, mul_rpow_of_nonneg _ _ h, ← le_add_self]
theorem W (a b : ℝ) : w (a + b) = w a * w b := rpow_add _ _ two_ne_zero ofNat_ne_top
theorem U (a b : ℝ) : w a ^ b = w (a * b) := (rpow_mul ..).symm
theorem Q {a : ℝ} (h : a < 0) : w a < 1 := rpow_lt_one_of_one_lt_of_neg (by simp) h
theorem H {κ : ℝ≥0∞} (h : κ < 1) {p : ℝ} (e : 0 < p) : ∃ C ≠ ∞, ∀ Y Z : ℕ → ℝ≥0∞, Y 0 = 0 → (∀ m, Y (m + 1) = κ * (Y m + Z m)) → ∑' m, Y m ^ p ≤ C * ∑' m, Z m ^ p := by
  obtain ⟨μ, a, b⟩ := exists_between h
  obtain ⟨G, g, k⟩ := G (rpow_lt_one b e)
  have := h.ne_top
  have d : μ - κ ≠ 0 := (tsub_pos_of_lt a).ne'
  refine ⟨G * ((κ * (μ - κ)⁻¹ + 1) * κ) ^ p, by finiteness, fun Y Z y z ↦ tsum_le_of_sum_range_le fun n ↦ ?_⟩
  have u m : Y (m + 1) ^ p ≤ μ ^ p * Y m ^ p + ((κ * (μ - κ)⁻¹ + 1) * κ) ^ p * Z m ^ p := by
    grw [z, mul_add, ← mul_rpow_of_nonneg _ _ e.le, ← mul_rpow_of_nonneg _ _ e.le]
    rcases le_total ((μ - κ) * Y m) (κ * Z m) with q | q
    · grw [(mul_le_iff_le_inv d (by finiteness)).1 q, ← le_add_self]
      exact le_of_eq (by ring)
    · grw [q, ← add_mul, add_tsub_cancel_of_le a.le, ← le_self_add]
  induction n with
  | zero => simp
  | succ n v =>
    simp [sum_range_succ', y, e]
    grw [sum_le_sum fun m _ ↦ u m, sum_add_distrib, ← mul_sum, ← mul_sum, v, ENNReal.sum_le_tsum]
    nth_rw 2 [← k]
    ring_nf
    rfl
theorem OMA.solution : type_of% @OMA.S_mo_178873.main := by
  intro s q θ r a b c d e
  have j := Q (by nlinarith : -(s * q) < 0)
  obtain ⟨G, g, k⟩ := G j
  obtain ⟨C, f, H⟩ := H (Q (by nlinarith [mul_pos a b] : (θ - 1) * s * q < 0)) (div_pos e b)
  let B := 1 + 2 * (G + 1) ^ (1 / q)
  have u : B ≠ ∞ := by finiteness
  refine ⟨(B + B ^ r * 2 ^ r * (1 + C)).toNNReal, fun X _ V v _ x ↦ ?_⟩
  rw [coe_toNNReal (by finiteness)]
  have M x y := mul_rpow_of_nonneg x y b.le
  have S (x y : ℝ≥0∞) : (x * y ^ (1 / q)) ^ q = x ^ q * y := by
    rw [M, ← rpow_mul, one_div_mul_cancel b.ne', rpow_one]
  let h y (m : ℕ) := w (-(m * s)) * head V s q y m
  have R y m : h y (m + 1) ^ q = w (-(s * q)) * (h y m ^ q + E V m y ^ q) := by
    simp only [h, head, S, M, U, sum_range_succ, mul_add, ← mul_assoc, ← W]
    push_cast
    ring_nf
  have I m y z : E V m y ≤ edist y z + E V m z := Metric.infEDist_le_edist_add_infEDist
  have J y z m : edist y z + h y m ≤ B * (edist y z + h z m) := by
    have t : h y m ^ q ≤ 2 ^ q * (G * edist y z ^ q + h z m ^ q) := by
      induction m with
      | zero => simp [h, head, b]
      | succ m t =>
        grw [R, R, t, I m y z, T b.le]
        nth_rw 2 [← k]
        grw [← j]
        ring_nf
        rfl
    rw [add_mul, one_mul]
    refine add_le_add le_self_add ((rpow_le_rpow_iff b).1 ?_)
    rw [M (2 * _), S]
    grw [t, mul_assoc, add_mul, one_mul]
    gcongr
    exacts [le_self_add, le_add_self]
  have k m : E V m x ≤ K V s q x m := le_iInf fun y ↦ by
    grw [I m x y]
    gcongr
    rw [← rpow_le_rpow_iff b, N, S]
    grw [← ENNReal.le_tsum m]
    simp [M, ← mul_assoc, U, ← W]
    simp [w]
  have y (m : ℕ) : h x m ≤ B * K V s q x m := by
    rw [K, mul_iInf_of_ne (by simp [B]) u]
    refine le_iInf fun y ↦ le_add_self.trans ((J x y m).trans ?_)
    grw [N, ← ENNReal.sum_le_tsum (range m)]
    rfl
  have z m : K V s q x m ≤ B * (E V m x + h x m) := by
    simp only [E, iInf_add, mul_iInf_of_ne (by simp [B]) u]
    refine le_iInf₂ fun y t ↦ iInf_le_of_le y ?_
    rw [show N V s q y = head V s q y m from congrArg (· ^ (1 / q)) (tsum_eq_sum (s := range m) fun n i ↦ by
      simp [show E V n y = 0 from Metric.infEDist_zero_of_mem (v (by simpa using i) t), b]), edist_comm]
    exact J y x m
  refine ⟨fun m ↦ ⟨k m, (y m).trans (mul_le_mul_left le_self_add _), (z m).trans (mul_le_mul_left le_self_add _)⟩, ENNReal.tsum_le_tsum fun m ↦ by grw [k], ?_⟩
  have t := H (fun m ↦ (w (m * (θ * s)) * h x m) ^ q) (fun m ↦ (w (m * (θ * s)) * E V m x) ^ q) (by simp [h, head, b]) fun m ↦ by
    simp only [M, R, U, mul_add, ← mul_assoc, ← W]
    push_cast
    ring_nf
  simp only [← rpow_mul, mul_div_cancel₀ _ b.ne'] at t
  grw [ENNReal.tsum_le_tsum fun m : ℕ ↦ show (w (m * (θ * s)) * K V s q x m) ^ r ≤ B ^ r * 2 ^ r * ((w (m * (θ * s)) * E V m x) ^ r + (w (m * (θ * s)) * h x m) ^ r) by
    grw [z, mul_left_comm, mul_rpow_of_nonneg _ _ e.le, mul_add, T e.le (_ * _), mul_assoc], ENNReal.tsum_mul_left, ENNReal.tsum_add, t, add_mul B]
  exact le_add_left (le_of_eq (by ring))
