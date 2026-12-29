import OMAStatements.S_oeis_a390208
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace A390208Proof

open Finset PowerSeries OMA.S_oeis_a390208
open scoped BigOperators

abbrev S := PowerSeries ℂ
abbrev M (n : ℕ) := Fin n → Fin 3 → Fin (n + 1)
noncomputable def W (n : ℕ) (q : ℂ) : S :=
  ∏ j : Fin n, ∏ c : Fin 3, ∑ k : Fin (n + 1), (C (q ^ c.val) * (X : S) ^ (j.val + 1)) ^ k.val

lemma cW_sum (n : ℕ) (q : ℂ) :
    coeff n (W n q) = ∑ m : M n, if (∑ j, ∑ c, (j.val + 1) * (m j c).val) = n then
      q ^ (∑ j, ∑ c, c.val * (m j c).val) else 0 := by
  unfold W
  simp_rw [Fintype.prod_sum]
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_pow, ← map_pow C, ← pow_mul, prod_mul_distrib, ← map_prod C,
    prod_pow_eq_pow_sum, coeff_C_mul, coeff_X_pow]
  simp [mul_ite, eq_comm]

/-- A product modulo X^k depends only on each factor modulo X^k. -/
lemma tp {ι} (s : Finset ι) (k : ℕ) (f g : ι → S) (h : ∀ i ∈ s, trunc k (f i) = trunc k (g i)) :
    trunc k (∏ i ∈ s, f i) = trunc k (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ← trunc_trunc_mul_trunc, h i (mem_insert_self ..),
      ih fun j hj => h j (mem_insert_of_mem hj), trunc_trunc_mul_trunc]

/-- The omitted tail starts in degree at least n + 1. -/
lemma tg (n d : ℕ) (a : ℂ) :
    trunc (n + 1) (∑ k ∈ range (n + 1), (C a * (X : S) ^ (d + 1)) ^ k) =
      trunc (n + 1) (1 - C a * (X : S) ^ (d + 1))⁻¹ := by
  set y : S := C a * X ^ (d + 1)
  have hy : constantCoeff (1 - y) ≠ 0 := by simp [y, zero_pow (Nat.succ_ne_zero d)]
  have hg : ∑ k ∈ range (n + 1), y ^ k = (1 - y ^ (n + 1)) * (1 - y)⁻¹ :=
    (eq_mul_inv_iff_mul_eq hy).2 (geom_sum_mul_neg y (n + 1))
  have hp : y ^ (n + 1) = X ^ (n + 1) * (C a ^ (n + 1) * X ^ (d * (n + 1))) := by
    rw [mul_pow, ← pow_mul, add_mul, one_mul, pow_add]; ring
  rw [hg, sub_mul, one_mul, map_sub, hp, mul_assoc, trunc_X_pow_self_mul, sub_zero]

noncomputable def E : Polynomial ℤ →+* S := (Polynomial.coeToPowerSeries.algHom ℂ).toRingHom

lemma eX : E Polynomial.X = (X : S) := by simp [E, Polynomial.coeToPowerSeries.algHom_apply]
lemma cE (n : ℕ) (f : Polynomial ℤ) : coeff n (E f) = (f.coeff n : ℂ) := by
  simp [E, Polynomial.coeToPowerSeries.algHom_apply, coeff_map]

lemma coeff_of_trunc {n : ℕ} {f g : S} (h : trunc (n + 1) f = trunc (n + 1) g) :
    coeff n f = coeff n g := by
  simpa [coeff_trunc] using congrArg (fun p : Polynomial ℂ => p.coeff n) h

/-- At a primitive cube root, the three color factors combine to a single geometric series. -/
lemma cW_root (n : ℕ) (q : ℂ) (h3 : q ^ 3 = 1) (hs : 1 + q + q ^ 2 = 0) :
    coeff n (W n q) =
      ((∏ j ∈ range n, geometric n (3 * (j + 1))).coeff n : ℂ) := by
  rw [← cE, map_prod, ← Fin.prod_univ_eq_prod_range, W]
  refine coeff_of_trunc (tp _ _ _ _ fun j _ => ?_)
  trans trunc (n + 1) (∏ c : Fin 3, (1 - C (q ^ c.val) * (X : S) ^ (j.val + 1))⁻¹)
  · refine tp _ _ _ _ fun c _ => ?_
    rw [Fin.sum_univ_eq_sum_range]
    exact tg n j.val _
  have ht := tg n (3 * j.val + 2) 1
  simp only [map_one, one_mul, show 3 * j.val + 2 + 1 = 3 * (j.val + 1) by ring] at ht
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · set y : S := X ^ (j.val + 1)
    have hu3 : (C q : S) ^ 3 = 1 := by simpa using congrArg C h3
    have hus : 1 + C q + (C q : S) ^ 2 = 0 := by simpa using congrArg C hs
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, map_one, one_mul,
      map_pow, ← PowerSeries.mul_inv_rev]
    congr 2
    rw [show (X : S) ^ (3 * (j.val + 1)) = y ^ 3 by rw [← pow_mul, mul_comm]]
    linear_combination (-y + C q * y ^ 2) * hus - y ^ 3 * hu3
  · simp [geometric, eX, pow_mul]

end A390208Proof

open A390208Proof PowerSeries Finset OMA.S_oeis_a390208 in
theorem OMA.solution : type_of% @OMA.S_oeis_a390208.main := by
  intro n
  obtain ⟨q, hq⟩ : ∃ q : ℂ, IsPrimitiveRoot q 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have h3 : q ^ 3 = 1 := hq.pow_eq_one
  have hs : 1 + q + q ^ 2 = 0 := by
    simpa [sum_range_succ] using hq.geom_sum_eq_zero (by decide : 1 < 3)
  -- The roots-of-unity filter retains precisely the color sums congruent to 1.
  have hcnt : coeff n (W n 1) + q ^ 2 * coeff n (W n q) + q * coeff n (W n (q ^ 2)) =
      3 * (a n : ℂ) := by
    rw [cW_sum, cW_sum, cW_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib, a, natCast_card_filter, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : (∑ j : Fin n, ∑ c : Fin 3, (j.val + 1) * (m j c).val) = n
    · set c := ∑ j : Fin n, ∑ k : Fin 3, k.val * (m j k).val
      simp only [hm, if_true, one_pow, true_and]
      rw [pow_right_comm q 2 c, pow_eq_pow_mod c h3]
      have := Nat.mod_lt c (by decide : 0 < 3)
      interval_cases c % 3 <;> norm_num
      · linear_combination hs
      · linear_combination 2 * h3
      · linear_combination (q + q ^ 2) * h3 + hs
    · simp [hm]
  have h1 : coeff n (W n 1) =
      ((∏ j ∈ range n, geometric n (j + 1) ^ 3).coeff n : ℂ) := by
    rw [← cE, map_prod, ← Fin.prod_univ_eq_prod_range, W]
    simp [geometric, eX, Fin.sum_univ_eq_sum_range, pow_mul]
  rw [h1, cW_root n q h3 hs,
    cW_root n (q ^ 2) (by linear_combination (q ^ 3 + 1) * h3)
      (by linear_combination q * h3 + hs)] at hcnt
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination -hcnt + hs * ((∏ j ∈ range n,
    geometric n (3 * (j + 1))).coeff n : ℂ)
