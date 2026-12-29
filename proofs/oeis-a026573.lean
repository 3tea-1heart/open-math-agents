import OMAStatements.S_oeis_a026573

open OMA.S_oeis_a026573

-- Centre the rows. At displacement i a horizontal step is allowed
-- exactly when i has the prescribed parity.
private def W : ℕ → ℤ → ℤ
  | 0,i => if i=0 then 1 else 0
  | n+1,i => W n (i-1) + W n (i+1) + if i%2=0 then W n i else 0

private lemma sym (n : ℕ) (i : ℤ) : W n (-i) = W n i := by
  induction n generalizing i with
  | zero => simp [W]
  | succ n ih =>
    rw [W,W,show -i-1=-(i+1) by ring,show -i+1=-(i-1) by ring,
      show -i%2=i%2 by omega,ih,ih,ih]
    ring

private lemma far (n : ℕ) (i : ℤ) (h : n < i) : W n i = 0 := by
  induction n generalizing i with
  | zero => simp [W,show i ≠ 0 by omega]
  | succ n ih => simp (disch := omega) [W,ih]

private lemma edge (n : ℕ) : W n n = 1 ∧ W n (n-1) = ((n+1)/2 : ℕ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [W]
    push_cast
    simp (disch := omega) only [add_sub_cancel_right,ih.1,ih.2,far]
    split_ifs <;> omega

private lemma matchRow (n k : ℕ) (h : k ≤ 2*n) : (T n k : ℤ) = W n ((n:ℤ)-k) := by
  induction n generalizing k with
  | zero => have : k=0 := by omega
            subst k
            decide
  | succ n ih =>
    rw [T,if_neg (by omega)]
    split
    · rename_i e
      rcases e with rfl | rfl
      · simpa using (edge (n+1)).1.symm
      rw [show (↑(n+1:ℕ):ℤ)- ↑(2*(n+1):ℕ) = -↑(n+1:ℕ) by omega,sym,(edge _).1]
      rfl
    split
    · rename_i e
      rcases e with rfl | rfl
      · exact (edge (n+1)).2.symm
      rw [show (↑(n+1:ℕ):ℤ)- ↑(2*(n+1)-1:ℕ) = -(↑(n+1:ℕ)-1) by omega,sym,(edge _).2]
    rw [W]
    have hh : ((↑(n+1:ℕ):ℤ)-k)%2=0 ↔ (n+1+k)%2=0 := by omega
    rw [if_congr hh rfl rfl]
    split <;> simp (disch := omega) only [Nat.cast_add,ih,Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,Nat.cast_ofNat] <;> ring_nf

-- Two steps eliminate the odd columns.
private lemma step (n : ℕ) (i : ℤ) :
    W (n+2) (2*i) = W (n+1) (2*i) + W n (2*(i-1)) + 2*W n (2*i) + W n (2*(i+1)) := by
  simp (disch := omega) only [W,if_pos,if_neg]
  ring_nf

private def E : ℕ → ℤ → ℤ
  | 0,i | 1,i => if i=0 then 1 else 0
  | n+2,i => E (n+1) i + E n (i-1) + 2*E n i + E n (i+1)

private lemma negE (n : ℕ) (i : ℤ) : E n (-i) = E n i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero | one => simp [E]
  | more n ih jh =>
    rw [E,E,show -i-1=-(i+1) by ring,show -i+1=-(i-1) by ring,jh,ih,ih,ih]
    ring

private lemma evenCol (n : ℕ) (i : ℤ) : W n (2*i) = E n i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [W,E]
  | one => simp [W,E]; split_ifs <;> omega
  | more n ih jh => rw [step,jh,ih,ih,ih]; rfl

-- A first-order relation between adjacent columns. Its left side
-- satisfies the same two-step recursion as E, with zero initial rows.
private lemma row (n : ℕ) (i : ℤ) :
    ((n:ℤ)+1+2*i)*E (n+1) i - (n+1+i)*E n i -
    (n+3-2*i)*E (n+1) (i-1) + (n+2-i)*E n (i-1) = 0 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [E]; split_ifs <;> omega
  | one => simp [E]; split_ifs <;> omega
  | more n ih jh =>
    linear_combination (norm := (simp only [E,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      add_sub_cancel_right,sub_add_cancel]; ring))
      jh i + ih (i-1) + 2*ih i + ih (i+1)

private lemma closed (n : ℕ) (h : 4 ≤ n) :
    (a n : ℤ) = E n 2 := by
  rw [a,matchRow _ _ (by omega),show (↑n:ℤ)-↑(n-4:ℕ)=2*2 by omega]
  exact evenCol n 2

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026573.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+4 := ⟨n-4,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [closed (m+4) (by omega),
    closed (m+3) (by omega),
    closed (m+2) (by omega),
    closed (m+1) (by omega),
    closed m (by omega)]
  let z : ℤ := m
  linear_combination (norm := (dsimp [z]; norm_num [E,negE]; ring))
    (-z-2)*row m 2 + (z+2)*row m 3 + (-2)*row (m+1) 1
    + (2*(z+9))*row (m+1) 2 + (-2*z)*row (m+1) 3
