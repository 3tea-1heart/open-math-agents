import OMAStatements.S_mo_122306
import Mathlib

-- Credit: @t1c1

/-! Upper bound as in the previous proof: `8 (t - round t)² ≤ 1 - cos (2πt)` (now Mathlib's `cos_le_one_sub_mul_cos_sq`), summed over all pairs of centres, where the
double sum of cosines is a sum of squares, gives `8 n ≤ d n + 8`. The examples in all three dimensions come from one table of eight 7-bit words
with pairwise distance at least 4 on the first `d` bits for the first `n` words (checked by `decide`), read as points of `{0, 1/2}^d`.
Both halves are proved once, for general `d` and `n`. -/

open OMA.S_mo_122306 Finset Real
theorem OMA.solution : type_of% @OMA.S_mo_122306.main := by
  let w (j i : ℕ) := ([0, 15, 58, 53, 108, 99, 86, 89].getD j 0).testBit i
  have V d n (h : ∀ j k : Fin n, j ≠ k → 4 ≤ #{i : Fin d | w j i ≠ w k i}) (e : ∀ m, 8 * m ≤ d * m + 8 → m ≤ n) : IsGreatest {n | Fits d n} n := by
    constructor
    · let p (j : Fin n) (i : Fin d) : ℝ := if w j i then 1 / 2 else 0
      have G j k (g : j ≠ k) : Sep (p j) (p k) := fun m ↦ by
        have := (card_nsmul_le_sum {i : Fin d | w j i ≠ w k i} (fun i ↦ (p j i - p k i - m i) ^ 2) 4⁻¹ fun i h ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _)
        · have := h j k g
          simp at *
          rify at this
          linarith
        · have a := Int.le_self_sq (m i)
          have b := Int.le_self_sq (-m i)
          simp [p] at *
          rify at a b
          split_ifs <;> grind
      exact ⟨univ.image p, by rw [card_image_of_injective _ fun j k e ↦ by_contra fun h ↦ by have := G j k h 0; norm_num [e] at this, card_fin], by simp; exact fun j k h ↦ G j k (by grind)⟩
    rintro _ ⟨S, rfl, H⟩
    apply e
    have B i : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, cos (2 * π * (x i - y i)) := by
      simp [mul_sub, cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul, ← sq]
      positivity
    have K (t : ℝ) : 8 * (t - round t) ^ 2 ≤ 1 - cos (2 * π * t) := by
      have := cos_le_one_sub_mul_cos_sq (x := 2 * π * t - round t * (2 * π)) (by have := abs_le.1 (abs_sub_round t); rw [abs_le]; constructor <;> nlinarith [pi_pos])
      rw [cos_sub_int_mul_two_pi] at this
      field_simp at this
      grind
    have A x (h : x ∈ S) y (g : y ∈ S) : (8 : ℝ) ≤ ∑ i, (1 - cos (2 * π * (x i - y i))) + if x = y then 8 else 0 := by
      split_ifs with e
      · simp [e]
      · have := H x h y g e fun i ↦ round (x i - y i)
        have := univ.sum_le_sum fun i _ ↦ K (x i - y i)
        rw [← mul_sum] at this
        linarith
    have := sum_le_sum fun x h ↦ sum_le_sum (A x h)
    have C := univ.sum_nonneg fun i _ ↦ B i
    simp_rw [sum_comm (s := univ)] at C
    simp [sum_add_distrib] at this
    by_contra! h
    rify at h
    nlinarith [show (0 : ℝ) ≤ d * #S by positivity]
  exact ⟨V _ _ (by decide) (by omega), V _ _ (by decide) (by omega), V _ _ (by decide) (by omega)⟩
