import OMAReductions.R_mo_514678_R1_H1_R2_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_514678_R1_H1_R2_H2_R1

private def row (i : ℕ) : ℤ :=
  let k := (i / 3 : ℕ)
  if i % 3 = 0 then 93 + 6 * (k : ℤ)
  else if i % 3 = 1 then 91 + 6 * (k : ℤ)
  else 190 + 12 * (k : ℤ)

private def armA (i : ℕ) : ℤ :=
  if i < 5 then ([8,4,24,28,20] : List ℤ)[i]?.getD 0 else row (i-5)

private def armB (i : ℕ) : ℤ :=
  if i < 7 then ([78,25,2,23,11,34,40] : List ℤ)[i]?.getD 0 else 2 * row (i-7)

private def maxA (n : ℕ) := (n-190)/12+1

private def maxB (n : ℕ) := (n-380)/24+1

private def sizeA (r : ℕ) := 5+3*r

private def sizeB (s : ℕ) := 7+3*s

private def counts (n r s : ℕ) : Prop :=
  r ≤ maxA n ∧ s ≤ maxB n ∧ maxA n ≤ r+6 ∧ maxB n ≤ s+6

private def inside (n : ℕ) (x : ℤ) : Prop := 1 ≤ x ∧ x ≤ n ∧ ¬ (32 : ℤ) ∣ x

private theorem row_cases (i : ℕ) :
    (i % 3 = 0 ∧ row i = 93 + 6*(↑(i/3) : ℤ)) ∨
    (i % 3 = 1 ∧ row i = 91 + 6*(↑(i/3) : ℤ)) ∨
    (i % 3 = 2 ∧ row i = 190 + 12*(↑(i/3) : ℤ)) := by
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with h | h | h
  · exact Or.inl ⟨h, by simp [row,h]⟩
  · exact Or.inr (Or.inl ⟨h, by simp [row,h]⟩)
  · exact Or.inr (Or.inr ⟨h, by simp [row,h]⟩)

private theorem armA_row {i : ℕ} (h : 5 ≤ i) : armA i = row (i-5) := if_neg (by omega)
private theorem armB_row {i : ℕ} (h : 7 ≤ i) : armB i = 2 * row (i-7) := if_neg (by omega)

private theorem row_lower (i : ℕ) : 91 ≤ row i := by
  rcases row_cases i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private theorem armA_injective : Function.Injective armA := by
  intro i j eq
  by_cases hi : i < 5 <;> by_cases hj : j < 5
  · interval_cases i <;> interval_cases j <;> norm_num [armA] at eq <;> rfl
  · rw [armA_row (i := j) (by omega)] at eq
    have low := row_lower (j-5)
    interval_cases i <;> norm_num [armA] at eq <;> omega
  · rw [armA_row (i := i) (by omega)] at eq
    have low := row_lower (i-5)
    interval_cases j <;> norm_num [armA] at eq <;> omega
  · rw [armA_row (i := i) (by omega), armA_row (i := j) (by omega)] at eq
    rcases row_cases (i-5) with ⟨hi0, ha⟩ | ⟨hi0, ha⟩ | ⟨hi0, ha⟩ <;>
      rcases row_cases (j-5) with ⟨hj0, hb⟩ | ⟨hj0, hb⟩ | ⟨hj0, hb⟩ <;> omega

private theorem armB_injective : Function.Injective armB := by
  intro i j eq
  by_cases hi : i < 7 <;> by_cases hj : j < 7
  · interval_cases i <;> interval_cases j <;> norm_num [armB] at eq <;> rfl
  · rw [armB_row (i := j) (by omega)] at eq
    have low := row_lower (j-7)
    interval_cases i <;> norm_num [armB] at eq <;> omega
  · rw [armB_row (i := i) (by omega)] at eq
    have low := row_lower (i-7)
    interval_cases j <;> norm_num [armB] at eq <;> omega
  · rw [armB_row (i := i) (by omega), armB_row (i := j) (by omega)] at eq
    rcases row_cases (i-7) with ⟨hi0, ha⟩ | ⟨hi0, ha⟩ | ⟨hi0, ha⟩ <;>
      rcases row_cases (j-7) with ⟨hj0, hb⟩ | ⟨hj0, hb⟩ | ⟨hj0, hb⟩ <;> omega

private theorem arms_disjoint (i j : ℕ) : armA i ≠ armB j := by
  intro eq
  by_cases hi : i < 5 <;> by_cases hj : j < 7
  · interval_cases i <;> interval_cases j <;> norm_num [armA, armB] at eq
  · rw [armB_row (i := j) (by omega)] at eq
    have low := row_lower (j-7)
    interval_cases i <;> norm_num [armA] at eq <;> omega
  · rw [armA_row (i := i) (by omega)] at eq
    have low := row_lower (i-5)
    interval_cases j <;> norm_num [armB] at eq <;> omega
  · rw [armA_row (i := i) (by omega), armB_row (i := j) (by omega)] at eq
    rcases row_cases (i-5) with ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ <;>
      rcases row_cases (j-7) with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

private theorem armA_inside {n r i : ℕ} (hn : 960 < n) (hr : r ≤ maxA n)
    (hi : i < sizeA r) : inside n (armA i) := by
  by_cases small : i < 5
  · interval_cases i <;> norm_num [inside, armA] <;> omega
  · rw [armA_row (by omega)]
    have hk : (i-5)/3 < r := by unfold sizeA at hi; omega
    unfold maxA at hr
    rcases row_cases (i-5) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      refine ⟨by omega, by omega, ?_⟩ <;>
      rintro ⟨d, hd⟩ <;> omega

private theorem armB_inside {n s i : ℕ} (hn : 960 < n) (hs : s ≤ maxB n)
    (hi : i < sizeB s) : inside n (armB i) := by
  by_cases small : i < 7
  · interval_cases i <;> norm_num [inside, armB] <;> omega
  · rw [armB_row (by omega)]
    have hk : (i-7)/3 < s := by unfold sizeB at hi; omega
    unfold maxB at hs
    rcases row_cases (i-7) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      refine ⟨by omega, by omega, ?_⟩ <;>
      rintro ⟨d, hd⟩ <;> omega

private theorem h1_checked : H1 := by
  change
    ∀ n r s : ℕ, 960 < n → counts n r s →
        n/4 ≤ sizeA r + sizeB s ∧ sizeA r + sizeB s + 2 ≤ n-n/32 ∧
        Set.InjOn armA (Set.Iio (sizeA r)) ∧ Set.InjOn armB (Set.Iio (sizeB s)) ∧
        (∀ i < sizeA r, ∀ j < sizeB s, armA i ≠ armB j) ∧
        (∀ i < sizeA r, inside n (armA i)) ∧ (∀ j < sizeB s, inside n (armB j))
  intro n r s hn hcount
  obtain ⟨hr, hs, hrr, hss⟩ := hcount
  refine ⟨?_, ?_, armA_injective.injOn, armB_injective.injOn,
    fun i _ j _ => arms_disjoint i j,
    fun _ hi => armA_inside hn hr hi, fun _ hi => armB_inside hn hs hi⟩
  all_goals unfold sizeA sizeB maxA maxB at *
  all_goals omega

end OMA.R_mo_514678_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_mo_514678_R1_H1_R2_H2_R1.H1 :=
  OMA.R_mo_514678_R1_H1_R2_H2_R1.h1_checked
