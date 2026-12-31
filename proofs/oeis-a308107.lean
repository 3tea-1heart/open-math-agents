import OMAStatements.S_oeis_a308107

open OMA.S_oeis_a308107 Finset PowerSeries

-- Shifting each side up by one adds the old degenerate triangles to
-- the count. Their contribution is a single arithmetic progression.
def triRow (g : ℕ → ℕ) (r k : ℕ) := ∑ u ∈ range ((r-k)/2+1-k),
  if k < k+u ∧ k+u < r-(k+u)-k ∧ r-(k+u)-k < k+u+k then g k else 0

def T (g : ℕ → ℕ) (r : ℕ) := ∑ j ∈ range (r/3), triRow g r (1+j)

lemma shift (g : ℕ → ℕ) (r k : ℕ) (hk : 0 < k) :
    triRow g (r+3) (k+1) = triRow (fun i => g (i+1)) r k +
      (if r%2 = 0 ∧ 4*k < r then g (k+1) else 0) := by
  have e : (if r%2 = 0 ∧ 4*k < r then g (k+1) else 0) =
      ∑ u ∈ range ((r-k)/2+1-k), if 4*k < r ∧ r = 4*k+2*u then g (k+1) else 0 := by
    rw [sum_eq_single (r/2-2*k)]
    · split_ifs <;> omega
    · intro b _ h; split_ifs <;> omega
    · rw [mem_range]; intro h; split_ifs <;> omega
  unfold triRow
  rw [show (r+3-(k+1))/2+1-(k+1) = (r-k)/2+1-k by omega, e, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split_ifs <;> first | omega | simp only [add_zero]

lemma step3 (g : ℕ → ℕ) (r : ℕ) :
    T g (r+3) = T (fun i => g (i+1)) r +
      if r%2 = 0 then ∑ j ∈ range ((r-1)/4), g (2+j) else 0 := by
  unfold T
  have hz : triRow g (r+3) 1 = 0 := by
    unfold triRow
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    exact if_neg (by omega)
  rw [show (r+3)/3 = r/3+1 by omega, sum_range_succ', Nat.add_zero, hz, add_zero]
  simp only [← Nat.add_assoc 1]
  rw [sum_congr rfl (fun j _ => shift g r (1+j) (by omega)),sum_add_distrib]
  congr 1
  split
  · rw [← sum_filter]
    have eq : (range (r/3)).filter (fun j => r%2 = 0 ∧ 4*(1+j) < r) = range ((r-1)/4) := by
      ext j; simp; omega
    rw [eq]
    simp [add_comm,add_left_comm]
  · exact sum_eq_zero fun j _ => if_neg (by omega)

lemma a_eq (n : ℕ) : a n = T id n := by
  have conv (k x : ℕ) (f : ℕ → ℕ) :
      ∑ i ∈ Icc k x, f i = ∑ j ∈ range (x+1-k), f (k+j) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  unfold a T
  rw [conv, Nat.add_sub_cancel]
  refine sum_congr rfl fun s _ => ?_
  unfold triRow
  rw [conv]; rfl

def N := T (fun _ => 1)
def D (r : ℕ) := if r%2 = 0 then ∑ j ∈ range ((r-1)/4), (2+j) else 0

lemma addN (r : ℕ) : N (r+3) = N r + if r%2 = 0 then (r-1)/4 else 0 := by
  unfold N
  rw [step3]; simp

lemma addS (r : ℕ) : a (r+3) = a r + N r + D r := by
  rw [a_eq,a_eq,step3]
  unfold N D
  simp only [id_eq]
  congr 1
  unfold T triRow
  simp only [← sum_add_distrib, id_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp

lemma delta (r : ℕ) (hr : 1 ≤ r) :
    D (r+8) + D r = 2*D (r+4) + if r%2 = 0 then 1 else 0 := by
  simp only [D, show (r+4)%2 = r%2 by omega, show (r+8)%2 = r%2 by omega,
    show (r+4-1)/4 = (r-1)/4+1 by omega,show (r+8-1)/4 = (r-1)/4+1+1 by omega,
    sum_range_succ]
  split <;> omega

lemma mixed (r : ℕ) (hr : 1 ≤ r) :
    a (r+11) + a (r+3) + 2*a (r+4) + 2*N (r+4) =
      a (r+8) + a r + 2*a (r+7) + N (r+8) + N r +
        (if r%2 = 0 then 1 else 0) := by
  rw [addS (r+8),addS (r+4),addS r]
  have := delta r hr
  omega

lemma dbl (r : ℕ) (hr : 1 ≤ r) :
    (a (r+14) : ℤ) - 2*a (r+11) - 2*a (r+10) + a (r+8) + 4*a (r+7)
      + a (r+6) - 2*a (r+4) - 2*a (r+3) + a r =
    if r%2 = 0 then -1 else 1 := by
  have h := mixed r hr
  have h' := mixed (r+3) (by omega)
  rw [addN (r+8),addN (r+4),addN r] at h'
  norm_num [Nat.add_assoc] at h'
  split_ifs at * <;> omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308107.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+15 := ⟨n-15,by omega⟩
  have h := dbl m (by omega)
  have h' := dbl (m+1) (by omega)
  norm_num [Nat.add_assoc,Nat.add_sub_assoc] at h' ⊢
  split_ifs at * <;> omega
