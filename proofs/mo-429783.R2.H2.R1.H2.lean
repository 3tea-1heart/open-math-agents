import OMAReductions.R_mo_429783_R2_H2_R1
import Mathlib

-- Credit: @longvvy

/- Split at `m = n / (K+1)`, where `1 / (K+1) < ε / 2`. Every bad `x > m` lies in a prime gap longer than
`s = m.sqrt.sqrt`, so `s` times the number of such `x` is at most the sum of the squared gaps below `n`. -/
open Finset in
theorem OMA.solution : OMA.R_mo_429783_R2_H2_R1.H2 := by
  intro hmom
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [(hmom.const_mul (((K:ℝ)+1)*2)).eventually_lt_const (u := ε/2) (by linarith),
    Filter.eventually_ge_atTop (16*(K+1))] with n hn hnK
  have hn0 : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm : 16 ≤ n/(K+1) := (Nat.le_div_iff_mul_le K.succ_pos).2 hnK
  have hm' : ((n/(K+1) : ℕ):ℝ) ≤ n*(1/(K+1)) := Nat.cast_div_le.trans_eq (by simp [div_eq_mul_inv])
  set m := n/(K+1)
  set s := m.sqrt.sqrt
  have hs : 2 ≤ s := Nat.le_sqrt.2 (Nat.le_sqrt.2 hm)
  have hC : √√(n:ℝ) ≤ ((K:ℝ)+1)*(2*s) := by
    rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity), mul_pow, mul_pow]
    have h1 : m < ((2*s)^2)^2 := Nat.sqrt_lt'.1 (Nat.sqrt_lt'.1 (by omega : s < 2*s))
    exact_mod_cast (Nat.lt_mul_div_succ n K.succ_pos).le.trans
      (Nat.mul_le_mul ((Nat.le_self_pow four_ne_zero _).trans_eq (pow_mul _ 2 2)) h1)
  set p := Nat.nth Nat.Prime
  let B := ((range n.primeCounting).filter fun k => s < p (k+1) - p k).biUnion fun k => Ico (p k) (p (k+1))
  have h2 : s * B.card ≤ ∑ k ∈ range n.primeCounting, (p (k+1) - p k)^2 := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    rw [Nat.card_Ico, sq]
    exact Nat.mul_le_mul_right _ (mem_filter.1 hk).2.le
  have hB : (B.card:ℝ) < ε/2*n := by
    refine lt_of_mul_lt_mul_right ?_ (Real.sqrt_nonneg √(n:ℝ))
    rw [← Nat.cast_sum, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn
    have h3 := mul_le_mul_of_nonneg_left hC (B.card.cast_nonneg (α := ℝ))
    have h4 := mul_le_mul_of_nonneg_left (a := ((K:ℝ)+1)*2) (Nat.cast_le.2 h2) (by positivity)
    rw [Nat.cast_mul] at h4
    linarith
  rw [div_lt_iff₀ hn0]
  refine (Nat.cast_le.2 ((card_le_card (t := Icc 1 m ∪ B) fun x hx => ?_).trans (card_union_le _ _))).trans_lt ?_
  · rw [mem_filter, mem_Icc] at hx
    obtain ⟨⟨h3, hxn⟩, hno⟩ := hx
    rcases le_or_gt x m with h | h
    · exact mem_union_left _ (mem_Icc.2 ⟨h3, h⟩)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le'
      (show 1 ≤ x.primeCounting from Nat.monotone_primeCounting (by omega : 2 ≤ x))
    have h4 : p k < x+1 := Nat.nth_lt_of_lt_count (by omega : k < x.primeCounting)
    have h5 : x+1 ≤ p (k+1) := hk ▸ Nat.le_nth_count Nat.infinite_setOfPred_prime _
    have h6 : x + x.sqrt.sqrt < p (k+1) := by
      by_contra! h
      exact hno ⟨_, mem_filter.2 ⟨mem_Ioc.2 ⟨h5, h⟩, Nat.prime_nth_prime _⟩⟩
    have h7 : s ≤ x.sqrt.sqrt := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (by omega))
    have h8 := Nat.monotone_primeCounting hxn
    exact mem_union_right _ (mem_biUnion.2
      ⟨k, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, mem_Ico.2 ⟨by omega, h5⟩⟩)
  · simp [Nat.card_Icc]
    linarith [mul_lt_mul_of_pos_left hK hn0]
