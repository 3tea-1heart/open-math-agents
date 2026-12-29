import OMAStatements.S_mo_373692
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_373692.Pf

open OMA.S_mo_373692 Finset

theorem sumFin_eq (n : ℕ) (F : ℕ → ℚ) : sumFin n F = ∑ i ∈ range n, F i := by
  induction n <;> simp [sumFin, sum_range_succ, *]

theorem prodFin_eq (n : ℕ) (F : ℕ → ℚ) : prodFin n F = ∏ i ∈ range n, F i := by
  induction n <;> simp [prodFin, prod_range_succ, *]

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n <;> simp [fact, Nat.factorial_succ, *]

theorem prod_ne (c : ℚ) (k r : ℕ) :
    ∏ j ∈ range (k + 1 + r), (if j = k then 1 else c * ((k : ℚ) - j)) =
      c ^ k * k.factorial * ((-c) ^ r * r.factorial) := by
  induction r with
  | zero =>
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ']
      simp_all [pow_succ, Nat.factorial_succ]
      ring
  | succ r ih =>
    rw [← add_assoc, prod_range_succ, ih, if_neg (by omega), Nat.factorial_succ]
    push_cast; ring

theorem sign (m k r : ℕ) (h : k + r = 2 * m + 1) : (-1 : ℚ) ^ r = (-1) ^ (k + 1) :=
  neg_one_pow_congr (by simp only [Nat.even_iff]; omega)

theorem prod_weight (m k r : ℕ) (a : ℚ) (h : k + r = 2 * m + 1) :
    prodFin (2 * m + 2) (fun j => if j = k then 1 else sl2Weight m j / a - sl2Weight m k / a) =
      (-1) ^ (k + 1) * (2 / a) ^ (2 * m + 1) * fact k * fact r := by
  have w : ∀ j, sl2Weight m j / a - sl2Weight m k / a = 2 / a * ((k : ℚ) - j) := fun j => by
    unfold sl2Weight; ring
  simp only [prodFin_eq, w]
  rw [show 2 * m + 2 = k + 1 + r by omega, prod_ne, ← h, ← sign m k r h, neg_pow, fact_eq, fact_eq]
  ring

theorem tangent (m k r : ℕ) (h : k + r = 2 * m + 1) :
    tangentEuler m k = (-1) ^ (k + 1) * 2 ^ (2 * m + 1) * fact k * fact r := by
  simpa [tangentEuler] using prod_weight m k r 1 h

theorem part1 : Part1 := by
  intro m hm
  have wr : ∀ k ≤ 2 * m + 1, sl2Weight m (2 * m + 1 - k) = -sl2Weight m k := fun k hk => by
    unfold sl2Weight
    push_cast [hk]; ring
  have refl : ∀ k ≤ 2 * m + 1, tangentEuler m (2 * m + 1 - k) = -tangentEuler m k := fun k hk => by
    rw [tangent m _ k (by omega), tangent m k (2 * m + 1 - k) (by omega), pow_succ,
      sign m k _ (by omega)]
    ring
  refine ⟨fun k hk => ⟨tangent m k _ (by omega), ?_⟩, fun k hk => ⟨wr k hk, refl k hk⟩, ?_⟩
  · rw [tangent m k (2 * m + 1 - k) (by omega)]
    simp [fact_eq, Nat.factorial_ne_zero]
  · have res : ∀ j ∈ range (2 * m + 2),
        fixedPointResidue m (2 * m + 1 - j) = -fixedPointResidue m j := fun j hj => by
      have hj : j ≤ 2 * m + 1 := by rw [mem_range] at hj; omega
      rw [fixedPointResidue, wr j hj, refl j hj,
        (show Even (2 * m - 2) from ⟨m - 1, by omega⟩).neg_pow, div_neg, fixedPointResidue]
    have h := (sum_range_reflect (fixedPointResidue m) (2 * m + 2)).symm.trans (sum_congr rfl res)
    rw [sum_neg_distrib] at h
    rw [jkPositiveSum, jkNegativeSum, sumFin_eq, sumFin_eq, ← sum_range_add,
      show m + 1 + (m + 1) = 2 * m + 2 by omega]
    linarith

theorem part2 : Part2 := by
  intro m hm
  constructor <;>
    simp only [sl2IntersectionNumber, psl2IntersectionNumber, kirwanBinomialFormula, jkPositiveSum,
      sumFin_eq, mul_sum] <;>
    refine sum_congr rfl fun k hk => ?_ <;>
    rw [mem_range] at hk <;>
    rw [fixedPointResidue, tangent m k (2 * m + 1 - k) (by omega)]
  · rw [show 2 * m + 1 = 2 * m - 1 + 2 by omega]
    obtain s | s := neg_one_pow_eq_or ℚ (k + 1) <;> rw [s] <;> ring
  · rw [prod_weight m k (2 * m + 1 - k) 2 (by omega),
      show 2 * m + 1 = 2 * m - 2 + 3 by omega, div_pow]
    ring

theorem part34 : Part3 ∧ Part4 := by
  norm_num [Part3, Part4, weightedProjSelfIntersection, sl2IntersectionNumber, jkPositiveSum,
    fixedPointResidue, tangentEuler, sl2Weight, sumFin, prodFin]

end OMA.S_mo_373692.Pf

theorem OMA.solution : type_of% @OMA.S_mo_373692.main :=
  ⟨OMA.S_mo_373692.Pf.part1, OMA.S_mo_373692.Pf.part2, OMA.S_mo_373692.Pf.part34⟩
