import OMAReductions.R_oeis_a119498_R1

-- Reduction oeis-a119498.R1.H1.R1 of step oeis-a119498.R1.H1
-- Credit: @Cube-Oakley

namespace OMA.R_oeis_a119498_R1_H1_R1
open OMA.S_oeis_a119498 Finset Filter

-- Expanding a moving window, each of the h diagonal terms is exactly n.
-- Take a loss at most n/(2h) per off-diagonal pair.
private theorem window_energy (s : ℕ → ℤ) (hs : ∀ i, |s i| = 1)
    (corr : ∀ i j : ℕ, i ≠ j → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      -(n : ℤ) ≤ (m : ℤ) * ∑ k ∈ range n, s (k+i) * s (k+j))
    (h : ℕ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, (h : ℤ) * n ≤
      2 * ∑ k ∈ range n, (∑ i ∈ range h, s (k+i))^2 := by
  have pairs : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range h, ∀ j ∈ range h,
      (if j = i then 2*(h:ℤ)*n else 0) - n ≤
      2*(h:ℤ) * ∑ k ∈ range n, s (k+i) * s (k+j) := by
    refine (Finset.eventually_all _).mpr fun i _ =>
      (Finset.eventually_all _).mpr fun j _ => ?_
    by_cases hij : j = i
    · subst j
      have sq (k : ℕ) : s (k+i) * s (k+i) = 1 := by
        rw [← sq, ← sq_abs, hs, one_pow]
      exact Eventually.of_forall fun n => by simp [sq]
    · simpa [hij] using corr i j (Ne.symm hij) (2*h)
  filter_upwards [pairs] with n hn
  have row (i : ℕ) (hi : i ∈ range h) :
      (h:ℤ) * n ≤ 2 * (h:ℤ) *
        ∑ k ∈ range n, s (k+i) * ∑ j ∈ range h, s (k+j) := by
    have u := sum_le_sum (hn i hi)
    rw [sum_sub_distrib, sum_ite_eq', if_pos hi, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, sum_comm] at u
    simp_rw [← mul_sum] at u
    linarith
  have t := sum_le_sum row
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_comm] at t
  simp_rw [← sum_mul, ← sq] at t
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hh : (0:ℤ) < h)
  linarith

-- A length-h window is bounded by h as well as by the sum of the
-- absolute values of its endpoints. Both endpoints can therefore be clipped.
private theorem window_upper (s P : ℕ → ℤ) (hs : ∀ i, |s i| = 1)
    (hp : ∀ i, P i = ∑ j ∈ range i, s j) (h n : ℕ) :
    (∑ k ∈ range n, (∑ i ∈ range h, s (k+i))^2) ≤
    4 * ∑ k ∈ range (n+h), (min |P k| (h:ℤ))^2 := by
  let f (i : ℕ) := (min |P i| (h:ℤ))^2
  have each (k : ℕ) :
      (∑ i ∈ range h, s (k+i))^2 ≤ 2 * (f k + f (k+h)) := by
    have a1 : |∑ i ∈ range h, s (k+i)| ≤ (h:ℤ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      simp [hs]
    have a2 : (∑ i ∈ range h, s (k+i)) = P (k+h) - P k := by
      rw [hp, hp, sum_range_add]
      ring
    have a3 := abs_sub (P (k+h)) (P k)
    have a4 : |∑ i ∈ range h, s (k+i)| ≤ min |P k| (h:ℤ) + min |P (k+h)| (h:ℤ) := by
      rw [a2] at a1 ⊢
      have := abs_nonneg (P k)
      have := abs_nonneg (P (k+h))
      omega
    unfold f
    apply (sq_le_sq.mpr (a4.trans (le_abs_self _))).trans
    nlinarith [sq_nonneg (min |P k| (h:ℤ) - min |P (k+h)| (h:ℤ))]
  have nn (i) : 0 ≤ f i := sq_nonneg _
  have a : (∑ k ∈ range n, f k) ≤ ∑ k ∈ range (n+h), f k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right _ _)) (fun i _ _ => nn i)
  have b : (∑ k ∈ range n, f (k+h)) ≤ ∑ k ∈ range (n+h), f k := by
    rw [Nat.add_comm n h, sum_range_add]
    simp_rw [Nat.add_comm h]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => nn i)
  apply (sum_le_sum fun k (_ : k ∈ range n) => each k).trans
  rw [← mul_sum, sum_add_distrib]
  change _ ≤ 4 * ∑ k ∈ range (n+h), f k
  linarith

-- At each fixed scale h, sufficiently long prefixes must have clipped
-- second moment at least h/16. The threshold is allowed to depend on h.
private theorem clipped (s P : ℕ → ℤ) (hs : ∀ i, |s i| = 1)
    (hp : ∀ i, P i = ∑ j ∈ range i, s j)
    (corr : ∀ i j : ℕ, i ≠ j → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      -(n : ℤ) ≤ (m : ℤ) * ∑ k ∈ range n, s (k+i) * s (k+j))
    (h : ℕ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, (h:ℤ) * n ≤ 16 * ∑ i ∈ range n, (min |P i| (h:ℤ))^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (window_energy s hs corr h hh)
  filter_upwards [eventually_ge_atTop (M+h+h)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show h ≤ n by omega)
  have a := hM m (by omega)
  have b := window_upper s P hs hp h m
  have c := mul_le_mul_of_nonneg_left
    (show ((m+h:ℕ):ℤ) ≤ 2 * m by omega) (Int.natCast_nonneg h)
  linarith

-- For t ≥ 0 set V_h(t) = 2h min(t,h) - min(t,h)^2. The gain in
-- V_h / h on doubling h pays for the clipped second moment divided by 2h.
private theorem doubled (t h : ℤ) (hh : 0 ≤ h) :
    2 * (2*h * min t h - (min t h)^2) + (min t h)^2 ≤
      2*(2*h) * min t (2*h) - (min t (2*h))^2 := by
  rcases le_total t h with a | a
  · rw [min_eq_left a, min_eq_left (show t ≤ 2*h by omega)]
    exact le_of_eq (by ring)
  rw [min_eq_right a]
  rcases le_total t (2*h) with b | b
  · rw [min_eq_left b]
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 3*h - t by omega)]
  · rw [min_eq_right b]
    nlinarith [sq_nonneg h]

private theorem many_scales (P : ℕ → ℤ)
    (energy : ∀ h : ℕ, 0 < h → ∀ᶠ n : ℕ in atTop,
      (h:ℤ) * n ≤ 16 * ∑ i ∈ range n, (min |P i| (h:ℤ))^2) (K : ℕ) :
    ∃ h : ℕ, 0 < h ∧ ∀ᶠ n : ℕ in atTop, (K:ℤ) * h * n ≤
      32 * ∑ i ∈ range n, (2*(h:ℤ) * min |P i| (h:ℤ) - (min |P i| (h:ℤ))^2) := by
  induction K with
  | zero =>
    refine ⟨1, by decide, Eventually.of_forall fun n => ?_⟩
    rw [Nat.cast_zero, zero_mul, zero_mul]
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro i _
    have h0 : 0 ≤ min |P i| ((1:ℕ):ℤ) := le_min (abs_nonneg _) (by norm_num)
    nlinarith [min_le_right |P i| ((1:ℕ):ℤ)]
  | succ K ih =>
    obtain ⟨h,hh,he⟩ := ih
    refine ⟨2*h, by omega, ?_⟩
    filter_upwards [he, energy h hh] with n a b
    have c := sum_le_sum fun i (_ : i ∈ range n) => doubled |P i| h (Int.natCast_nonneg h)
    rw [sum_add_distrib, ← mul_sum] at c
    push_cast
    linarith

-- A bounded upper side would make the mean absolute value bounded on
-- the same subsequence as in H2. The dyadic lower bounds contradict this.
private theorem excursion (P : ℕ → ℤ)
    (energy : ∀ h : ℕ, 0 < h → ∀ᶠ n : ℕ in atTop,
      (h:ℤ) * n ≤ 16 * ∑ i ∈ range n, (min |P i| (h:ℤ))^2)
    (area : ∃ C : ℤ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ C * n ≤ ∑ k ∈ range n, P k)
    (B : ℤ) : ∃ n : ℕ, B < P n := by
  by_contra! bounded
  obtain ⟨C,hC⟩ := area
  obtain ⟨K, hK⟩ := exists_nat_gt (64 * (2*|B| - C))
  obtain ⟨h,hh,he⟩ := many_scales P energy K
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨n,hn,ha⟩ := hC (N+1)
  have t := hN n (by omega)
  have ub : (∑ i ∈ range n, (2*(h:ℤ) * min |P i| (h:ℤ) - (min |P i| (h:ℤ))^2)) ≤
      2*(h:ℤ) * ∑ i ∈ range n, (2*|B| - P i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply (sub_le_self _ (sq_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (min_le_left _ _).trans
    have b := (bounded i).trans (le_abs_self B)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg B]
  conv_rhs at ub => rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hh' : 0 < (h:ℤ) := by exact_mod_cast hh
  have hn' : 0 < (n:ℤ) := by omega
  have strict := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hK hh') hn'
  linarith [mul_le_mul_of_nonneg_left ha hh'.le]

/-- Each fixed pair of distinct translates has nonnegative lower mean correlation.
No cancellation rate or uniformity in the shifts is assumed. -/
def H1 : Prop :=
  let s (i : ℕ) := (2 : ℤ) * (a (i + 1) : ℤ) - 1
  ∀ i j : ℕ, i ≠ j → ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    -(n : ℤ) ≤ (m : ℤ) * ∑ k ∈ Finset.range n, s (k+i) * s (k+j)

/-- The signed area of the walk has an average bounded below along a subsequence. -/
def H2 : Prop :=
  ∃ C : ℤ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    C * n ≤ ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range k, ((2 : ℤ) * (a (i+1) : ℤ) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a119498_R1.H1 := by
  intro corr area B
  let s (i : ℕ) := (2 : ℤ) * (a (i+1) : ℤ) - 1
  let P (n : ℕ) := ∑ i ∈ range n, s i
  have hs (i) : |s i| = 1 := by
    simp only [s, a]
    split <;> norm_num
  exact excursion P (clipped s P hs (fun _ => rfl) corr) area B

end OMA.R_oeis_a119498_R1_H1_R1
