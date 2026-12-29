import OMAReductions.R_arxiv_2303_02832_R2_H1_R1

-- Reduction arxiv-2303.02832.R2.H1.R1.H2.R2 of step arxiv-2303.02832.R2.H1.R1.H2
-- Credit: @GTXFerrari

/-!
For a prefix of rational terms put D = product of their reduced denominators
and C = lcm of the squares of those denominators. Removing one term at a
time shows C divides D times the reduced denominator of the prefix sum.
This measures cancellation without examining any of the numerators.

At the last endpoint the quantity Q_r = n P(r,n) satisfies
Q_(r+1) = Q_r h_(r+1)(n-1) + 1. Thus a product of heights in the
preceding column controls the denominator of the last increment.
The remaining estimates concern growth and overlap of the denominators
of individual terms. Neither uses the value of the order-j sum.
-/

namespace OMA.R_arxiv_2303_02832_R2_H1_R1_H2_R2

open OMA.S_arxiv_2303_02832

/-- The product of term denominators outgrows the squared height bound. -/
def H1 : Prop :=
  ∀ j m : ℕ, 300 < j → 2 ≤ m + 1 →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] 2 < (h 1 (m+1) : ℝ) →
    ((m+1) * ∏ i ∈ Finset.range (j-1),
      ((h (i+1) m).num.natAbs + (h (i+1) m).den)) ^ 2 <
      ∏ k ∈ Finset.Icc 1 m, (1 / ((k : ℚ) * P (j-1) k)).den

/-- The lcm retains at least three quarters of the log of the product. -/
def H2 : Prop :=
  ∀ j m : ℕ, 300 < j → 2 ≤ m + 1 →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] 2 < (h 1 (m+1) : ℝ) →
    (∏ k ∈ Finset.Icc 1 m, (1 / ((k : ℚ) * P (j-1) k)).den) ^ 3 ≤
      ((Finset.Icc 1 m).lcm fun k => (1 / ((k : ℚ) * P (j-1) k)).den ^ 2) ^ 2

theorem lcm_squares_dvd (s : Finset ℕ) (f : ℕ → ℚ) :
    (s.lcm fun k => (f k).den ^ 2) ∣ (∏ k ∈ s, (f k).den) * (∑ k ∈ s, f k).den := by
  apply Finset.lcm_dvd
  intro k hk
  have he : (∑ i ∈ s, f i) - (∑ i ∈ s.erase k, f i) = f k :=
    sub_eq_of_eq_add' (s.sum_erase_add f hk).symm
  have hd := Rat.sub_den_dvd (∑ i ∈ s, f i) (∑ i ∈ s.erase k, f i)
  rw [he] at hd
  have hd' := hd.trans (mul_dvd_mul_left _ (Finset.Rat.den_sum_dvd_prod_den (s.erase k) f))
  rw [sq, ← s.prod_erase_mul (fun i => (f i).den) hk]
  convert mul_dvd_mul (dvd_refl (f k).den) hd' using 1
  ac_rfl

theorem no_integer_endpoint (s : Finset ℕ) (f : ℕ → ℚ) (x : ℚ)
    (hg : x.den ^ 2 < ∏ k ∈ s, (f k).den)
    (ho : (∏ k ∈ s, (f k).den) ^ 3 ≤ (s.lcm fun k => (f k).den ^ 2) ^ 2)
    (z : ℤ) : (∑ k ∈ s, f k) + x ≠ z := by
  intro he
  have hd : (∑ k ∈ s, f k).den = x.den := by
    rw [show (∑ k ∈ s, f k) = (z : ℚ) - x from eq_sub_of_add_eq he, Rat.intCast_sub_den]
  have hv := lcm_squares_dvd s f
  rw [hd] at hv
  have hp : 0 < ∏ k ∈ s, (f k).den := by exact lt_of_le_of_lt (Nat.zero_le _) hg
  have hb := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos hp x.den_pos) hv) 2
  refine (not_lt_of_ge (ho.trans hb)) ?_
  rw [mul_pow, pow_succ _ 2]
  exact Nat.mul_lt_mul_of_pos_left hg (by positivity)

private theorem positive_product (r n : ℕ) (hn : 1 ≤ n) : 0 < P r n := by
  induction r generalizing n with
  | zero => simp [P]
  | succ r ih =>
    rw [P]
    refine mul_pos (ih n hn) (Finset.sum_pos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩)
    intro k hk
    have hk' : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact div_pos one_pos (mul_pos (Nat.cast_pos.mpr hk') (ih k hk'))

theorem affine_step (r m : ℕ) :
    ((m+1 : ℕ) : ℚ) * P (r+1) (m+1) =
      ((m+1 : ℕ) : ℚ) * P r (m+1) * h (r+1) m + 1 := by
  have hq : 0 < ((m+1 : ℕ) : ℚ) * P r (m+1) :=
    mul_pos (by positivity) (positive_product _ _ (by omega))
  rw [P, Finset.sum_Icc_succ_top (by omega), ← mul_assoc, mul_add, mul_one_div_cancel hq.ne']
  rfl

theorem height_witness (r m : ℕ) :
    ∃ (a : ℤ) (b : ℕ), 0 < b ∧ ((m+1 : ℕ) : ℚ) * P r (m+1) * b = a ∧
      max a.natAbs b ≤ (m+1) * ∏ i ∈ Finset.range r,
        ((h (i+1) m).num.natAbs + (h (i+1) m).den) := by
  induction r with
  | zero =>
    refine ⟨↑(m+1 : ℕ), 1, by decide, ?_, ?_⟩
    · simp [P]
    · rw [Int.natAbs_natCast]
      simp
  | succ r ih =>
    obtain ⟨a,b,hb,he,hl⟩ := ih
    let y := h (r+1) m
    refine ⟨a * y.num + b * (y.den : ℤ), b * y.den, Nat.mul_pos hb y.den_pos, ?_, ?_⟩
    · rw [affine_step, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast, ← he, ← Rat.mul_den_eq_num]
      change (_ * y + 1) * _ = _
      ring
    · rw [Finset.prod_range_succ, ← mul_assoc, mul_add]
      obtain ⟨ha,hb'⟩ := max_le_iff.mp hl
      apply max_le
      · refine (Int.natAbs_add_le _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb')
      · exact le_add_left (Nat.mul_le_mul_right _ hb')

theorem increment_bound (r m : ℕ) :
    (1 / (((m+1 : ℕ) : ℚ) * P r (m+1))).den ≤
      (m+1) * ∏ i ∈ Finset.range r, ((h (i+1) m).num.natAbs + (h (i+1) m).den) := by
  obtain ⟨a,b,hb,he,hl⟩ := height_witness r m
  have hp : 0 < (a : ℚ) := by
    rw [← he]
    exact mul_pos (mul_pos (by positivity) (positive_product _ _ (by omega))) (by positivity)
  have hn : a ≠ 0 := by exact_mod_cast hp.ne'
  have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd (b : ℤ) a)
  rw [Int.natAbs_natCast, Rat.divInt_eq_div, Int.cast_natCast, ← he,
    mul_comm (((m+1 : ℕ) : ℚ) * P r (m+1)), ← div_div] at hd
  rw [div_self (show (b : ℚ) ≠ 0 by positivity)] at hd
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)) hd).trans
    (max_le_iff.mp hl).1

theorem main : H1 → H2 → OMA.R_arxiv_2303_02832_R2_H1_R1.H2 := by
  intro hg ho j n hj _ hn hc
  obtain _ | m := n
  · omega
  unfold h
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hb := (Nat.pow_le_pow_left (increment_bound (j-1) m) 2).trans_lt (hg j m hj hn hc)
  simpa only [Int.cast_ofNat] using
    no_integer_endpoint (Finset.Icc 1 m) (fun k => 1 / ((k : ℚ) * P (j-1) k))
      (1 / (((m+1 : ℕ) : ℚ) * P (j-1) (m+1))) hb (ho j m hj hn hc) 2

end OMA.R_arxiv_2303_02832_R2_H1_R1_H2_R2
