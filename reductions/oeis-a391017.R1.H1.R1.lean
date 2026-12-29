import OMAReductions.R_oeis_a391017_R1
import Mathlib

-- Credit: @kumagi
/-!
Separate an exact small-seed bound from a visit count on a high excursion.
For T = 2^52 the allowed count doubles every time the scale quadruples.
Thus the total loss before crossing T is at most 2048/T, independently
of the length, height and number of changes of direction of the excursion.
-/

namespace OMA.R_oeis_a391017_R1_H1_R1

open OMA.S_oeis_a391017 Finset Function

private theorem prefix_loss (s : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    1 - ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1 - w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ w j ∧ w j ≤ 1 :=
      fun j hj => hw j (mem_insert_of_mem hj)
    obtain ⟨h0,h1⟩ := hw i (mem_insert_self _ _)
    have hn : 0 ≤ ∑ j ∈ s, w j := sum_nonneg fun j hj => (hs j hj).1
    rw [sum_insert hi, prod_insert hi]
    exact le_trans (by nlinarith [mul_nonneg h0 hn])
      (mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h1))

/-- The loss of the first r shells is at most the full budget minus its
geometric remainder. S counts indices, so no injectivity lemma is needed. -/
private theorem shell_loss (s : Finset ℕ) (v : ℕ → ℕ)
    (large : ∀ i ∈ s, 2^52 ≤ v i)
    (count : ∀ k : ℕ, #{i ∈ s | 2^52 * 4^k ≤ v i ∧ v i < 2^52 * 4^(k+1)}
      ≤ 1024 * 2^k) :
    (∑ i ∈ s, (1:ℚ) / v i) ≤ 2048 / 2^52 := by
  let t (k : ℕ) := 2^52 * 4^k
  let w (i : ℕ) : ℚ := 1 / v i
  have bound (r : ℕ) :
      (∑ i ∈ s with v i < t r, w i) ≤ 2048 / 2^52 - 2048 / (2^52 * 2^r) := by
    induction r with
    | zero =>
      have he : {i ∈ s | v i < t 0} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hs,hl⟩ := mem_filter.mp hi
        exact (not_lt.mpr (large i hs)) (by simpa [t] using hl)
      rw [he, sum_empty]
      norm_num
    | succ r ih =>
      let b := {i ∈ s | t r ≤ v i ∧ v i < t (r+1)}
      have eq : (∑ i ∈ s with v i < t (r+1), w i) =
          (∑ i ∈ s with v i < t r, w i) + ∑ i ∈ b, w i := by
        unfold b
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        have ht : t r ≤ t (r+1) := by unfold t; rw [pow_succ]; omega
        split_ifs <;> first | omega | simp only [add_zero, zero_add]
      have c : #b ≤ 1024 * 2^r := count r
      have pos : (0:ℚ) < t r := by unfold t; positivity
      have cost : (∑ i ∈ b, w i) ≤ 1024 * (2:ℚ)^r * (1 / t r) := by
        refine le_trans (sum_le_card_nsmul b w (1 / (t r : ℚ)) ?_) ?_
        · intro i hi
          apply one_div_le_one_div_of_le pos
          exact_mod_cast (mem_filter.mp hi).2.1
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
      rw [eq]
      refine (add_le_add ih cost).trans (le_of_eq ?_)
      unfold t
      push_cast
      rw [show (4:ℚ)^r = (2^r)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        pow_succ]
      field_simp
      ring
  let r := s.sup v
  have he : {i ∈ s | v i < t r} = s := by
    apply filter_true_of_mem
    intro i hi
    have h : v i ≤ r := le_sup hi
    apply lt_of_le_of_lt h
    exact lt_of_lt_of_le Nat.lt_two_pow_self (by
      calc
        2^r ≤ 4^r := Nat.pow_le_pow_left (by decide) _
        _ ≤ t r := Nat.le_mul_of_pos_left _ (by decide))
  have h := bound r
  rw [he] at h
  exact h.trans (sub_le_self _ (by positivity))

private theorem split_at (x d m : ℕ) :
    orbitProduct x (d + m) =
    (∏ i ∈ range d with collatz^[i] x % 6 = 4, (1 - (1:ℚ) / (collatz^[i] x : ℕ))) *
      orbitProduct (collatz^[d] x) m := by
  unfold orbitProduct
  rw [Nat.add_assoc, prod_range_add, prod_filter]
  congr 1
  · apply prod_congr rfl
    intro i _
    split_ifs with hi
    · have hn : (collatz^[i] x : ℚ) ≠ 0 := by
        exact_mod_cast (show collatz^[i] x ≠ 0 by omega)
      rw [sub_div, div_self hn]
    · rfl
  · apply prod_congr rfl
    intro i _
    rw [Nat.add_comm d i, iterate_add_apply]

/-- A finite certificate problem. The product floor leaves room for a tail. -/
def H1 : Prop := ∀ y : ℕ, 1 ≤ y → y ≤ 2^52 →
  ∃ m : ℕ, m ≤ 4096 ∧ collatz^[m] y = 1 ∧ (∀ j < m, collatz^[j] y ≠ 1) ∧
    (5152048334193 : ℚ) / 10^13 ≤ orbitProduct y m

/-- Count visits on a long excursion up to its first crossing of the cutoff.
Only terminating trajectories from the specified residue class are needed. -/
def H2 : Prop := ∀ x d : ℕ, 3 ∣ x → x % 4 = 1 → 1024 < d →
  (∀ i < d, 2^52 < collatz^[i] x) → collatz^[d] x ≤ 2^52 →
  (∃ m : ℕ, collatz^[m] (collatz^[d] x) = 1) →
  ∀ k : ℕ, #{i ∈ range d | collatz^[i] x % 6 = 4 ∧
    2^52 * 4^k ≤ collatz^[i] x ∧ collatz^[i] x < 2^52 * 4^(k+1)} ≤ 1024 * 2^k

theorem main : H1 → H2 → OMA.R_oeis_a391017_R1.H1 := by
  intro small sparse x n h3 h4 hit first
  have ex : ∃ i : ℕ, collatz^[i] x ≤ 2^52 := ⟨n, by rw [hit]; decide⟩
  let d := Nat.find ex
  have low : collatz^[d] x ≤ 2^52 := Nat.find_spec ex
  have high : ∀ i < d, 2^52 < collatz^[i] x :=
    fun _ hi => lt_of_not_ge (Nat.find_min ex hi)
  have dn : d ≤ n := Nat.find_min' ex (by rw [hit]; decide)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le dn
  have step (j : ℕ) : collatz^[d+j] x = collatz^[j] (collatz^[d] x) := by
    rw [Nat.add_comm, iterate_add_apply]
  rw [step] at hit
  have nonzero : 1 ≤ collatz^[d] x := by
    by_contra! h
    have hz : collatz^[d] x = 0 := by omega
    rw [hz, iterate_fixed (show collatz 0 = 0 by rfl) m] at hit
    contradiction
  obtain ⟨l, _, hl, clean, floorBound⟩ := small _ nonzero low
  have same : l = m := by
    rcases lt_trichotomy l m with h | h | h
    · exact (first (d+l) (by omega) ((step l).trans hl)).elim
    · exact h
    · exact (clean m h hit).elim
  subst l
  let s := {i ∈ range d | collatz^[i] x % 6 = 4}
  let v := fun i : ℕ => collatz^[i] x
  have large : ∀ i ∈ s, 2^52 ≤ v i :=
    fun i hi => (high i (mem_range.mp (mem_filter.mp hi).1)).le
  have count : ∀ k : ℕ, #{i ∈ s | 2^52 * 4^k ≤ v i ∧ v i < 2^52 * 4^(k+1)}
      ≤ 1024 * 2^k := by
    intro k
    by_cases hd : 1024 < d
    · simpa only [s, v, filter_filter] using sparse x d h3 h4 hd high low ⟨m, hit⟩ k
    · have hs : #s ≤ d := (card_filter_le _ _).trans_eq (card_range _)
      exact (card_filter_le _ _).trans (hs.trans ((le_of_not_gt hd).trans
        (Nat.le_mul_of_pos_right _ (by positivity))))
  have loss := shell_loss s v large count
  have weights : ∀ i ∈ s, 0 ≤ (1:ℚ) / v i ∧ (1:ℚ) / v i ≤ 1 := by
    intro i hi
    have h : (1:ℚ) ≤ v i := by exact_mod_cast (show 1 ≤ v i from le_trans (by decide) (large i hi))
    exact ⟨by positivity, (div_le_one (by linarith : (0:ℚ) < v i)).mpr h⟩
  rw [split_at]
  have pre := (sub_le_sub_left loss 1).trans (prefix_loss s _ weights)
  exact le_trans (by norm_num [a391016])
    (mul_le_mul pre floorBound (by norm_num) (le_trans (by norm_num) pre))

end OMA.R_oeis_a391017_R1_H1_R1
