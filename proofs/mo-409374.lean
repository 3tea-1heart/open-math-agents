import OMAStatements.S_mo_409374

open OMA.S_mo_409374

set_option maxHeartbeats 400000 in
private lemma improve (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b ≤ a) (u : a + b + c = 1) (k : ℕ) (hk : 1 ≤ k) :
    a-b ≤ (advance a b c ^ k) score 0 := by
  let T := advance a b c
  let F (n : ℕ) := (T ^ n) (T score - score)
  have step (n : ℕ) (z : ℤ) : F (n+1) z =
      a * F n (z+1) + b * F n (z-1) + c * F n z := by
    simp only [F,pow_succ',Module.End.mul_apply]
    rfl
  -- Pair opposite starting positions. Their weighted increments satisfy
  -- a recurrence with nonnegative coefficients even at the origin.
  have pos (n w : ℕ) : 0 ≤ a^w * F n w + b^w * F n (-(w:ℤ)) := by
    induction n generalizing w with
    | zero =>
      have v (z : ℤ) : F 0 z = a*score (z+1)+b*score (z-1)+c*score z-score z := by
        rw [show F 0 = T score - score by simp [F]]
        rfl
      rw [v,v]
      rcases w with _|_|m
      · norm_num [score]; linarith
      · norm_num [score]; nlinarith [congrArg (a * ·) u,congrArg (b * ·) u]
      · have s {z : ℤ} (h : 0 < z) : score z = 1 := if_pos h
        have t {z : ℤ} (h : z < 0) : score z = -1 := by simp [score,h,not_lt.mpr h.le]
        rw [s (by omega),s (by omega),s (by omega),t (by omega),t (by omega),t (by omega)]
        rw [show c = 1-a-b by linarith]
        exact le_of_eq (by ring)
    | succ n ih =>
      rw [step,step]
      cases w with
      | zero =>
        norm_num
        have r := ih 1
        have t := mul_nonneg hc (ih 0)
        norm_num at r t
        linarith
      | succ m =>
        have l := mul_nonneg (mul_nonneg ha hb) (ih m)
        have r := ih (m+2)
        have t := mul_nonneg hc (ih (m+1))
        push_cast at *
        rw [show (m:ℤ)+1+1 = m+2 by omega,show (m:ℤ)+1-1 = m by omega,
          show -((m:ℤ)+1)+1 = -m by omega,show -((m:ℤ)+1)-1 = -(m+2) by omega]
        exact (add_nonneg (add_nonneg l r) t).trans_eq (by ring)
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    change a-b ≤ a*score (0+1)+b*score (0-1)+c*score 0
    norm_num [score]
  | succ n _ ih =>
    have p := pos n 0
    simp only [F,T,map_sub,Pi.sub_apply,Nat.cast_zero,neg_zero,pow_zero,one_mul] at p
    rw [pow_succ,Module.End.mul_apply]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_409374.main := by
  intro p q k hq hqp hp hk
  rw [show p-q=p*(1-q)-(1-p)*q by ring]
  exact improve _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by ring) k hk
