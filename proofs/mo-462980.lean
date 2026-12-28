import OMAStatements.S_mo_462980
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace OMA.Mo462980

open OMA.S_mo_462980 Finset

theorem binom_choose : binom = Nat.choose := by
  funext n k
  induction n generalizing k <;> cases k <;> simp [binom, Nat.choose_succ_succ, *]

theorem natSum_range (n : ℕ) (f : ℕ → ℕ) : natSum n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [natSum, sum_range_succ, *]

theorem memo_poly (N k m : ℕ) (hk : k ≤ N) : keelMemo N k m = keelPoly k m := by
  induction N, hk using Nat.le_induction with
  | base => rfl
  | succ N h ih => simpa [keelMemo, show k ≠ N + 1 by omega] using ih

theorem conv_sum (f : ℕ → ℕ → ℕ) (n m : ℕ) : keelConvWith f n m = ∑ i ∈ range (n - 3),
    n.choose (i + 2) * ∑ p ∈ antidiagonal m, f (i + 3) p.1 * f (n - (i + 2) + 1) p.2 := by
  simp only [keelConvWith, natSum_range, binom_choose, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]

theorem poly_succ (n m : ℕ) : keelPoly (n + 1) m = keelStep (keelMemo n) n m := by
  simp [keelPoly, keelMemo]

theorem poly_zero (n : ℕ) : keelPoly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly_succ, keelStep, memo_poly, ih]

theorem poly_step (n m : ℕ) (hn : 3 ≤ n) :
    keelPoly (n + 1) (m + 1) = keelPoly n (m + 1) + keelPoly n m + keelConv n m / 2 := by
  have hc : keelConvWith (keelMemo n) n m = keelConv n m := by
    rw [keelConv, conv_sum, conv_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    simp (disch := omega) only [memo_poly]
  rw [poly_succ, keelStep, if_neg (by omega : ¬ n < 3)]
  simp (disch := omega) only [memo_poly, hc]

theorem conv_comm (A B : ℕ → ℕ) (m : ℕ) :
    ∑ p ∈ antidiagonal m, A p.1 * B p.2 = ∑ p ∈ antidiagonal m, B p.1 * A p.2 := by
  rw [← Nat.sum_antidiagonal_swap]
  simp [mul_comm]

theorem conv_even (n m : ℕ) (hn : 3 ≤ n) : 2 ∣ keelConv n m := by
  rw [← ZMod.natCast_eq_zero_iff, keelConv, conv_sum, Nat.cast_sum]
  refine sum_involution (fun i _ => n - 4 - i) (fun i hi => ?_) (fun i hi h e => h ?_)
    (fun i hi => mem_range.2 (by have := mem_range.1 hi; omega))
    fun i hi => by have := mem_range.1 hi; omega
  · have := mem_range.1 hi
    rw [show n - (n - 4 - i + 2) + 1 = i + 3 by omega,
      show n - 4 - i + 3 = n - (i + 2) + 1 by omega,
      Nat.choose_symm_of_eq_add (show n = n - 4 - i + 2 + (i + 2) by omega), conv_comm]
    exact CharTwo.add_self_eq_zero _
  · rw [ZMod.natCast_eq_zero_iff]
    have : n = 2 * (i + 2) := by have := mem_range.1 hi; omega
    exact dvd_mul_of_dvd_left (this ▸ Nat.two_dvd_centralBinom_of_one_le (by omega)) _

theorem conv_mirror (A B : ℕ → ℕ) (a b m m' : ℕ)
    (ha : ∀ x, a < x → A x = 0) (hsa : ∀ x ≤ a, A x = A (a - x))
    (hb : ∀ y, b < y → B y = 0) (hsb : ∀ y ≤ b, B y = B (b - y)) (hm : m + m' = a + b) :
    ∑ p ∈ antidiagonal m, A p.1 * B p.2 = ∑ p ∈ antidiagonal m', A p.1 * B p.2 := by
  have key k : ∑ p ∈ antidiagonal k with p.1 ≤ a ∧ p.2 ≤ b, A p.1 * B p.2 =
      ∑ p ∈ antidiagonal k, A p.1 * B p.2 :=
    sum_filter_of_ne fun p _ h =>
      ⟨not_lt.1 fun c => h (by simp [ha _ c]), not_lt.1 fun c => h (by simp [hb _ c])⟩
  rw [← key, ← key]
  refine sum_nbij' (fun p => (a - p.1, b - p.2)) (fun p => (a - p.1, b - p.2)) ?_ ?_ ?_ ?_
    fun p hp => by simp at hp; rw [← hsa _ hp.2.1, ← hsb _ hp.2.2]
  all_goals intro p hp; simp [Prod.ext_iff] at hp ⊢; omega

theorem poly_dual (n : ℕ) (hn : 3 ≤ n) :
    (∀ m, n - 3 < m → keelPoly n m = 0) ∧
    ∀ m ≤ n - 3, keelPoly n m = keelPoly n (n - 3 - m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  rw [Nat.add_sub_cancel]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => exact ⟨fun m hm => by cases m; exacts [by omega, rfl],
        fun m hm => by simp [Nat.le_zero.1 hm]⟩
    | succ j =>
      obtain ⟨hv, hs⟩ := ih j (by omega)
      have hcv (m) (hm : j ≤ m) : keelConv (j + 3) m = 0 := by
        rw [keelConv, conv_sum]
        refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun p hp => ?_)
        rw [mem_range] at hi
        rw [mem_antidiagonal] at hp
        rcases lt_or_ge i p.1 with h | h
        · rw [(ih i (by omega)).1 _ h, zero_mul]
        · obtain ⟨t, rfl⟩ : ∃ t, j = i + 1 + t := ⟨j - i - 1, by omega⟩
          rw [show i + 1 + t + 3 - (i + 2) + 1 = t + 3 by omega,
            (ih t (by omega)).1 p.2 (by omega), mul_zero]
      have htop : keelPoly (j + 1 + 3) (j + 1) = 1 := by
        rw [poly_step (j + 3) j (by omega), hv _ (by omega), hs _ le_rfl, Nat.sub_self,
          poly_zero, hcv _ le_rfl]
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        rw [poly_step (j + 3) r (by omega), hv _ (by omega), hv r (by omega), hcv r (by omega)]
      · by_cases h0 : m = 0
        · rw [h0, Nat.sub_zero, poly_zero, htop]
        by_cases ht : m = j + 1
        · rw [ht, Nat.sub_self, poly_zero, htop]
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        obtain ⟨s, rfl⟩ : ∃ s, j = r + s + 1 := ⟨j - r - 1, by omega⟩
        have hcs : keelConv (r + s + 1 + 3) r = keelConv (r + s + 1 + 3) s := by
          simp only [keelConv, conv_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          obtain ⟨t, ht⟩ : ∃ t, r + s + 1 = i + 1 + t := ⟨r + s - i, by omega⟩
          rw [show r + s + 1 + 3 - (i + 2) + 1 = t + 3 by omega,
            conv_mirror (keelPoly (i + 3)) (keelPoly (t + 3)) i t r s (ih i (by omega)).1
              (ih i (by omega)).2 (ih t (by omega)).1 (ih t (by omega)).2 (by omega)]
        rw [show r + s + 1 + 1 - (r + 1) = s + 1 by omega, poly_step (r + s + 1 + 3) r (by omega),
          poly_step (r + s + 1 + 3) s (by omega), hs (r + 1) (by omega), hs r (by omega),
          show r + s + 1 - (r + 1) = s by omega, show r + s + 1 - r = s + 1 by omega, hcs]
        omega

theorem middle_sum (f : ℕ → ℕ) (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ range (n + 1), f j = f 0 + f 1 + ∑ i ∈ range (n - 3), f (i + 2) + f (n - 1) + f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ']
  simp [add_comm, add_left_comm, add_assoc]

theorem two_pow_step (n : ℕ) (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) :=
  (mul_pow_sub_one (by omega : n ≠ 0) 2).symm

theorem poly_one_add (n : ℕ) (hn : 3 ≤ n) : keelPoly n 1 + n.choose 2 + 1 = 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hsum := middle_sum n.choose n hn
    have hconv : keelConv n 0 = ∑ i ∈ range (n - 3), n.choose (i + 2) := by
      simp [keelConv, conv_sum, poly_zero]
    rw [Nat.sum_range_choose, Nat.choose_zero_right, Nat.choose_symm (by omega : 1 ≤ n),
      Nat.choose_one_right, Nat.choose_self, ← hconv] at hsum
    have h2 : (n + 1).choose 2 = n + n.choose 2 := by simp [Nat.choose_succ_succ']
    have := two_pow_step n (by omega)
    rw [poly_step n 0 hn, poly_zero, zero_add, Nat.add_sub_cancel]
    omega

theorem poly_lower_shift (k i : ℕ) (hk : 3 ≤ k) : keelPoly k 1 ≤ keelPoly (k + i) (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← add_assoc k, poly_step _ _ (by omega)]
    omega

theorem exists_pow_lt (C d : ℕ) : ∃ n ≥ 3, C * n ^ d < 2 ^ n := by
  let t := C * (d + 1) ^ d + 3
  refine ⟨t * (d + 1), le_trans (Nat.le_add_left 3 _ : 3 ≤ t)
    (Nat.le_mul_of_pos_right _ d.succ_pos), ?_⟩
  calc
    C * (t * (d + 1)) ^ d = C * (d + 1) ^ d * t ^ d := by rw [mul_pow]; ring
    _ ≤ t * t ^ d := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ = t ^ (d + 1) := (pow_succ' _ _).symm
    _ < (2 ^ t) ^ (d + 1) := Nat.pow_lt_pow_left Nat.lt_two_pow_self d.succ_ne_zero
    _ = 2 ^ (t * (d + 1)) := (pow_mul _ _ _).symm

theorem poly_one_not_bounded : ¬ IsPolyBounded (fun n => keelPoly n 1) := by
  rintro ⟨C, d, hC⟩
  obtain ⟨n, hn, hlt⟩ := exists_pow_lt (2 * (C + 2)) (d + 2)
  have h0 : 0 < n := by omega
  have hP : keelPoly n 1 ≤ C * n ^ (d + 2) :=
    (hC n hn).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right h0 (by omega)))
  have hB := (Nat.choose_le_pow n 2).trans (Nat.pow_le_pow_right h0 (by omega : 2 ≤ d + 2))
  have h1 := Nat.one_le_pow (d + 2) n h0
  have he := poly_one_add n hn
  rw [two_pow_step n h0, mul_assoc, add_mul] at hlt
  omega

theorem poly_exp (m : ℕ) : ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => exact ⟨1, fun n _ => by simp [poly_zero]⟩
    | succ m =>
      choose! D hD using ih
      let E r := D r * (r + 1)
      let S := ∑ p ∈ antidiagonal m, E p.1 * E p.2
      refine ⟨D m + S, fun n hn => ?_⟩
      induction n, hn using Nat.le_induction with
      | base => exact Nat.zero_le _
      | succ n hn ihn =>
        have hp : keelPoly n m ≤ D m * (m + 1 + 1) ^ n :=
          (hD m (by omega) n hn).trans (by gcongr; omega)
        have hconv : keelConv n m ≤ S * (m + 1 + 1) ^ n := by
          simp only [keelConv, conv_sum, mul_sum, S, sum_mul]
          rw [sum_comm]
          refine sum_le_sum fun p hp => ?_
          rw [mem_antidiagonal] at hp
          have h := add_pow (p.1 + 1) (p.2 + 1) n
          rw [show p.1 + 1 + (p.2 + 1) = m + 1 + 1 by omega, middle_sum _ n hn] at h
          simp only [Nat.cast_id] at h
          calc _ ≤ ∑ i ∈ range (n - 3), E p.1 * E p.2 *
                ((p.1 + 1) ^ (i + 2) * (p.2 + 1) ^ (n - (i + 2)) * n.choose (i + 2)) := by
                refine sum_le_sum fun i hi => ?_
                have := mem_range.1 hi
                refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul
                  (hD p.1 (by omega) (i + 3) (by omega))
                  (hD p.2 (by omega) (n - (i + 2) + 1) (by omega)))).trans_eq ?_
                simp only [E]
                ring
            _ ≤ _ := by
              rw [← mul_sum]
              exact Nat.mul_le_mul_left _ (by omega)
        rw [poly_step n m hn, pow_succ]
        have := (Nat.div_le_self _ 2).trans hconv
        nlinarith [Nat.mul_le_mul_left ((D m + S) * (m + 1 + 1) ^ n) (by omega : 2 ≤ m + 1 + 1)]

theorem genus_formula (g n : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) :
    arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have := Nat.lt_two_pow_self (n := n - 1)
  have h : 2 * 2 ^ (n - 1) - n - 1 + (n + 1) = 2 * 2 ^ (n - 1) := by omega
  simp only [arbarelloCornalbaB2, boundaryDivisorCount, two_pow_step n hn]
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [if_neg (by omega), show (2 * k + 3 - 1) / 2 = k + 1 by omega]
    linarith
  · rw [if_pos (by omega), show (2 * k + 1 + 3 - 1) / 2 = k + 1 by omega]
    linarith

theorem genus_lower (g n : ℕ) (hn : 3 ≤ n) : keelPoly n 1 ≤ arbarelloCornalbaB2 g n := by
  have := poly_one_add n hn
  have := two_pow_step n (by omega)
  have := Nat.lt_two_pow_self (n := n - 1)
  rcases g with _ | _ | _ | j <;> simp only [arbarelloCornalbaB2, binom_choose] <;> try omega
  nlinarith

end OMA.Mo462980

open OMA.S_mo_462980 OMA.Mo462980 in
theorem OMA.solution : type_of% @OMA.S_mo_462980.main := by
  refine ⟨⟨conv_even, fun n _ => by simp [bettiM0, poly_zero], by decide, fun n hn => ?_⟩,
    ⟨fun j => ⟨fun hz => ?_, fun ho n _ => by simp [bettiM0, ho]⟩, fun j => ?_,
      fun m n hm hn => ?_⟩,
    ⟨fun n m hn => (poly_dual n hn).1 m, fun n m hn => (poly_dual n hn).2 m⟩,
    ⟨poly_exp, fun j => ?_⟩,
    ⟨genus_formula, fun g ⟨C, d, hC⟩ =>
      poly_one_not_bounded ⟨C, d, fun n hn => (genus_lower g n hn).trans (hC n hn)⟩,
      fun c k hc _ => ?_⟩⟩
  · have := poly_one_add n hn
    rw [binom_choose]
    change keelPoly n 1 = _
    omega
  · by_contra ho
    have hs := hz (j / 2 + 3) (by omega)
    rw [bettiM0, if_pos (by omega), (poly_dual (j / 2 + 3) (by omega)).2 (j / 2) (by omega),
      Nat.add_sub_cancel, Nat.sub_self, poly_zero] at hs
    omega
  · refine ⟨fun ⟨C, d, hC⟩ => ?_, ?_⟩
    · by_contra hj
      obtain ⟨m, rfl⟩ : ∃ m, j = 2 * (m + 1) := ⟨j / 2 - 1, by omega⟩
      refine poly_one_not_bounded ⟨C * (m + 2) ^ d, d, fun k hk => ?_⟩
      refine (poly_lower_shift k m hk).trans
        (le_trans (by simp [bettiM0]) ((hC (k + m) (by omega)).trans ?_))
      rw [mul_assoc, ← mul_pow]
      gcongr
      nlinarith
    · rintro (rfl | ho)
      exacts [⟨1, 0, fun n _ => by simp [bettiM0, poly_zero]⟩,
        ⟨0, 0, fun n _ => by simp [bettiM0, ho]⟩]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨k, rfl⟩ : ∃ k, n = k + i := ⟨n - i, by omega⟩
    simpa [bettiM0] using poly_lower_shift k i (by omega)
  · obtain ⟨C, hC⟩ := poly_exp (j / 2)
    refine ⟨C, j / 2 + 1, by omega, fun n hn => ?_⟩
    rw [bettiM0]
    split
    exacts [hC n hn, Nat.zero_le _]
  · rw [binom_choose]
    exact ⟨fun hz => (Nat.mul_pos hc (Nat.choose_pos (Nat.le_add_right k 3))).ne'
      (hz (k + 3) (by omega)), c, k, fun n _ => Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)⟩
