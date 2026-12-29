import OMAStatements.S_oeis_a101312_c2

namespace OMA.P_oeis_a101312_c2
open OMA.S_oeis_a101312_c2

/-- The starting point for the weekday `s` of the first of the month. -/
def ks (s : ℕ) : ℕ := [16, 4, 20, 8, 24, 12, 0].getD s 0

lemma count_first (y d w : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 28) (hw : w < 7) :
    count y d w = count y 1 ((w + 28 - (d - 1)) % 7) := by
  unfold count
  congr 1
  apply List.filter_congr
  intro i _
  unfold weekday
  generalize daysBeforeYear y + daysBeforeMonth y (i + 1) = A
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  omega

lemma isLeap_add (y : ℕ) : isLeap (y + 400) = isLeap y := by
  unfold isLeap
  have h1 : (y + 400) % 4 = y % 4 := by omega
  have h2 : (y + 400) % 100 = y % 100 := by omega
  have h3 : (y + 400) % 400 = y % 400 := by omega
  rw [h1, h2, h3]

lemma daysBeforeMonth_add (y m : ℕ) : daysBeforeMonth (y + 400) m = daysBeforeMonth y m := by
  unfold daysBeforeMonth monthLength
  simp only [isLeap_add]

lemma daysBeforeYear_add (y : ℕ) (hy : 1 ≤ y) :
    daysBeforeYear (y + 400) = daysBeforeYear y + 146097 := by
  unfold daysBeforeYear
  omega

lemma count_add (y s : ℕ) (hy : 1 ≤ y) : count (y + 400) 1 s = count y 1 s := by
  unfold count
  congr 1
  apply List.filter_congr
  intro i _
  unfold weekday
  rw [daysBeforeMonth_add, daysBeforeYear_add y hy]
  congr 1
  omega

lemma skips_eq (n : ℕ) : skips (1900 + n) = (1900 + n) / 100 - (1900 + n) / 400 - 15 := by
  induction n with
  | zero => simp [skips]
  | succ n ih =>
    have h : Finset.Icc 1901 (1900 + (n + 1)) = insert (1900 + (n + 1)) (Finset.Icc 1901 (1900 + n)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    unfold skips at ih ⊢
    rw [h, Finset.filter_insert]
    split_ifs with hs
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      unfold IsSkip at hs
      omega
    · rw [ih]
      unfold IsSkip at hs
      omega

/-- The values of the basic pattern. -/
def pat (i : ℕ) : ℕ :=
  [2, 1, 3, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 3, 1, 1, 2, 2, 1, 2, 1, 2, 2, 1, 3, 1, 1, 3].getD i 0

lemma pat_eq : ∀ i < 28, a (1901 + i) = pat i := by decide +kernel

lemma basic_eq (i : ℕ) : basic i = pat (i % 28) := pat_eq _ (Nat.mod_lt _ (by norm_num))

/-- Days before month `i + 1`, for a leap year (`true`) or a common year (`false`). -/
def off (b : Bool) (i : ℕ) : ℕ :=
  if b then [0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335].getD i 0
  else [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334].getD i 0

lemma off_eq (y i : ℕ) (hi : i < 12) : daysBeforeMonth y (i + 1) = off (isLeap y) i := by
  unfold daysBeforeMonth monthLength
  generalize isLeap y = b
  revert b
  revert i
  decide

/-- The count for the first days of the months, by leap type and weekday of 1 January. -/
def cnt (b : Bool) (D s : ℕ) : ℕ :=
  ((List.range 12).filter (fun i => (D + off b i) % 7 == s)).length

/-- The values of `cnt`, by leap type and `(s - D) % 7`. -/
def val (b : Bool) (t : ℕ) : ℕ :=
  if b then [3, 1, 1, 2, 2, 1, 2].getD t 0 else [2, 1, 1, 3, 1, 2, 2].getD t 0

lemma cnt_eq : ∀ b : Bool, ∀ D < 7, ∀ s < 7, cnt b D s = val b ((s + 7 - D) % 7) := by
  decide +kernel

lemma count_eq (y s : ℕ) (hs : s < 7) :
    count y 1 s = val (isLeap y) ((s + 7 - daysBeforeYear y % 7) % 7) := by
  rw [← cnt_eq _ _ (Nat.mod_lt _ (by norm_num)) s hs]
  unfold count cnt
  congr 1
  apply List.filter_congr
  intro i hi
  unfold weekday
  rw [off_eq y i (List.mem_range.mp hi)]
  congr 1
  omega

/-- One entry of the finite table, as a Boolean. -/
def entry (s r : ℕ) : Bool :=
  ((1901 + r) % 100 == 0 && (1901 + r) % 400 != 0) ||
    val (isLeap (1901 + r)) ((s + 7 - daysBeforeYear (1901 + r) % 7) % 7) == pat ((r + 16 * ((1901 + r) / 100 - (1901 + r) / 400 - 15) + ks s) % 28)

lemma table0 : (List.range 400).all (entry 0) = true := by decide +kernel
lemma table1 : (List.range 400).all (entry 1) = true := by decide +kernel
lemma table2 : (List.range 400).all (entry 2) = true := by decide +kernel
lemma table3 : (List.range 400).all (entry 3) = true := by decide +kernel
lemma table4 : (List.range 400).all (entry 4) = true := by decide +kernel
lemma table5 : (List.range 400).all (entry 5) = true := by decide +kernel
lemma table6 : (List.range 400).all (entry 6) = true := by decide +kernel

lemma table (s : ℕ) (hs : s < 7) (r : ℕ) (hr : r < 400)
    (h : ¬ ((1901 + r) % 100 = 0 ∧ (1901 + r) % 400 ≠ 0)) :
    count (1901 + r) 1 s =
      basic (r + 16 * ((1901 + r) / 100 - (1901 + r) / 400 - 15) + ks s) := by
  have key : entry s r = true := by
    have hm := List.mem_range.mpr hr
    interval_cases s
    · exact List.all_eq_true.mp table0 r hm
    · exact List.all_eq_true.mp table1 r hm
    · exact List.all_eq_true.mp table2 r hm
    · exact List.all_eq_true.mp table3 r hm
    · exact List.all_eq_true.mp table4 r hm
    · exact List.all_eq_true.mp table5 r hm
    · exact List.all_eq_true.mp table6 r hm
  rw [basic_eq]
  unfold entry at key
  rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, beq_iff_eq] at key
  rw [count_eq _ s hs]
  exact key.resolve_left h

lemma ks_lt : ∀ s < 7, ks s < 28 := by decide

lemma all_years (s : ℕ) (hs : s < 7) (q r : ℕ) (hr : r < 400)
    (h : ¬ IsSkip (1901 + r + 400 * q)) :
    count (1901 + r + 400 * q) 1 s =
      basic (1901 + r + 400 * q - 1901 + 16 * skips (1901 + r + 400 * q) + ks s) := by
  have hc : count (1901 + r + 400 * q) 1 s = count (1901 + r) 1 s := by
    generalize hz : 1901 + r = z
    have hz1 : 1 ≤ z := by omega
    clear h hz
    induction q with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ q ih =>
      have e : z + 400 * (q + 1) = z + 400 * q + 400 := by ring
      rw [e, count_add _ s (by omega), ih]
  have hk := skips_eq (1 + r + 400 * q)
  have e : 1900 + (1 + r + 400 * q) = 1901 + r + 400 * q := by omega
  rw [e] at hk
  rw [hc, hk, table s hs r hr (by unfold IsSkip at h; omega)]
  rw [basic_eq, basic_eq]
  exact congrArg pat (by omega)

end OMA.P_oeis_a101312_c2

open OMA.S_oeis_a101312_c2 OMA.P_oeis_a101312_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a101312_c2.main := by
  intro d w h1 h2 hw
  have hs : (w + 28 - (d - 1)) % 7 < 7 := Nat.mod_lt _ (by norm_num)
  refine ⟨ks ((w + 28 - (d - 1)) % 7), ks_lt _ hs, ?_⟩
  intro y hy hskip
  rw [count_first y d w h1 h2 hw]
  have e : y = 1901 + (y - 1901) % 400 + 400 * ((y - 1901) / 400) := by omega
  rw [e] at hskip ⊢
  exact all_years _ hs _ _ (Nat.mod_lt _ (by norm_num)) hskip
