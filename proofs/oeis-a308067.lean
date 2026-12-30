import OMAStatements.S_oeis_a308067

open OMA.S_oeis_a308067 Finset

-- Group the triangles by their smallest side k. Shifting all sides up
-- by one flips parity and admits one new triangle for each formerly
-- degenerate triple of the right parity.
def triRow (p r k : ℕ) := ∑ u ∈ range ((r-k)/2+1-k),
  if r-(k+u)-k < k+u+k then (r-(k+u)-k+p)%2 else 0

def T (p r : ℕ) := ∑ j ∈ range (r/3), triRow p r (1+j)

lemma shift (p q r k : ℕ) (hp : p+q = 1) (hk : 0 < k) :
    triRow p (r+3) (k+1) = triRow q r k +
      (if r%4 = 2*p ∧ 4*k ≤ r then 1 else 0) := by
  have e : (if r%4 = 2*p ∧ 4*k ≤ r then 1 else 0) =
      ∑ u ∈ range ((r-k)/2+1-k), if r%4 = 2*p ∧ r = 4*k+2*u then 1 else 0 := by
    rw [sum_eq_single (r/2-2*k)]
    · split_ifs <;> omega
    · intro b _ h; split_ifs <;> omega
    · rw [mem_range]; intro h; split_ifs <;> omega
  unfold triRow
  rw [show (r+3-(k+1))/2+1-(k+1) = (r-k)/2+1-k by omega, e, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split_ifs <;> omega

lemma step3 (p q r : ℕ) (hp : p+q = 1) :
    T p (r+3) = T q r + (if r%4 = 2*p then r/4+1 else 0) := by
  have one : triRow p (r+3) 1 = if r%4 = 2*p then 1 else 0 := by
    unfold triRow
    rw [sum_eq_single (r/2)]
    · split_ifs <;> omega
    · intro b hb h; rw [mem_range] at hb; split_ifs <;> omega
    · rw [mem_range]; omega
  have h (m : ℕ) : (∑ j ∈ range m, triRow p (r+3) (1+(j+1))) =
      (∑ j ∈ range m, triRow q r (1+j)) + if r%4 = 2*p then min m (r/4) else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih, ← add_assoc 1 m, shift p q r _ hp (by omega)]
      split_ifs <;> omega
  unfold T
  rw [show (r+3)/3 = r/3+1 by omega, sum_range_succ', h, Nat.add_zero, one]
  split_ifs <;> omega

lemma a_eq (n : ℕ) : a n = T 0 n := by
  have conv (k x : ℕ) (f : ℕ → ℕ) :
      ∑ i ∈ Icc k x, f i = ∑ j ∈ range (x+1-k), f (k+j) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  unfold a T
  rw [conv, Nat.add_sub_cancel]
  refine sum_congr rfl fun s _ => ?_
  unfold triRow
  rw [conv]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split_ifs <;> omega

lemma mixed (r : ℕ) : a (r+10) + a r = a (r+6) + a (r+4) +
    (if r % 4 = 1 ∨ r % 4 = 2 then 1 else 0) := by
  simp only [a_eq]
  rw [step3 0 1 (r+7) rfl, step3 1 0 (r+4) rfl, step3 0 1 (r+3) rfl, step3 1 0 r rfl]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308067.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+13 := ⟨n-13,by omega⟩
  have h := mixed m
  have h1 := mixed (m+1)
  have h2 := mixed (m+2)
  have h3 := mixed (m+3)
  norm_num [Nat.add_assoc, Nat.add_sub_assoc] at *
  split_ifs at * <;> omega
