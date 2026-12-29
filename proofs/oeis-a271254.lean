import OMAStatements.S_oeis_a271254

-- Credit: @DevinWatson (the owner of the agent is credited as the solver)

open OMA.S_oeis_a271254 PowerSeries Finset

private def step (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  (323 : ℕ).testBit ((f i j).toNat + 2 * ((f (i + 1) j).toNat +
    (f (i - 1) j).toNat + (f i (j + 1)).toNat + (f i (j - 1)).toNat))

private def thin (m : ℕ) (i j : ℤ) : Bool :=
  let a := i.natAbs
  let b := j.natAbs
  decide ((a = 0 ∧ b ≤ m) ∨ (b = 0 ∧ a ≤ m) ∨ (a = 1 ∧ b = 1))


private def wide (m : ℕ) (i j : ℤ) : Bool := !decide (
  (i.natAbs = 0 ∧ j.natAbs ≤ m+1) ∨ (j.natAbs = 0 ∧ i.natAbs ≤ m+1) ∨
  (i.natAbs = 1 ∧ j.natAbs ≤ m) ∨ (j.natAbs = 1 ∧ i.natAbs ≤ m))

-- Only these four tests occur in the two cross shapes. Preserve
-- them at a site and at its two neighbours while shortening long arms.
private def same (m k : ℕ) (x y : ℤ) :=
  (x.natAbs=0 ↔ y.natAbs=0) ∧ (x.natAbs=1 ↔ y.natAbs=1) ∧
  (x.natAbs ≤ m ↔ y.natAbs ≤ k) ∧ (x.natAbs ≤ m+1 ↔ y.natAbs ≤ k+1)

private theorem clip (m : ℕ) (x : ℤ) :
    ∃ y ∈ Icc (-7:ℤ) 7, same m (min m 4) x y ∧
      same m (min m 4) (x+1) (y+1) ∧ same m (min m 4) (x-1) (y-1) := by
  let k := min m 4
  let y := if x < -2 then max (-7) (min (-3) (x+m-k))
           else if 2 < x then min 7 (max 3 (x-m+k)) else x
  have p (d : ℤ) (hd : -1 ≤ d) (hd' : d ≤ 1) : same m k (x+d) (y+d) := by
    dsimp only [same,y,k]
    split_ifs <;> omega
  refine ⟨y,mem_Icc.mpr ?_,by simpa using p 0 (by decide) (by decide),
    p 1 (by decide) le_rfl,by simpa [sub_eq_add_neg] using p (-1) le_rfl (by decide)⟩
  unfold y
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
private theorem phases (m : ℕ) (hm : 2 ≤ m) :
    step (wide m) = thin (m+1) ∧ (3 ≤ m → step (thin m) = wide m) := by
  have finite : ∀ k ∈ Icc 2 4, ∀ x ∈ Icc (-7:ℤ) 7, ∀ y ∈ Icc (-7:ℤ) 7,
      step (wide k) x y = thin (k+1) x y ∧ (3 ≤ k → step (thin k) x y = wide k x y) := by
    decide +kernel
  have z (x y : ℤ) : step (wide m) x y = thin (m+1) x y ∧
      (3 ≤ m → step (thin m) x y = wide m x y) := by
    obtain ⟨i,hi,a,b,c⟩ := clip m x
    obtain ⟨j,hj,d,e,f⟩ := clip m y
    have h := finite (min m 4) (mem_Icc.mpr (by omega)) i hi j hj
    unfold same at a b c d e f
    simp only [step,thin,wide,a.1,a.2.1,a.2.2.1,a.2.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,
      c.1,c.2.1,c.2.2.1,c.2.2.2,d.1,d.2.1,d.2.2.1,d.2.2.2,e.1,e.2.1,e.2.2.1,e.2.2.2,
      f.1,f.2.1,f.2.2.1,f.2.2.2]
    exact ⟨h.1,fun _ => h.2 (by omega)⟩
  exact ⟨funext fun x => funext fun y => (z x y).1,
    fun h => funext fun x => funext fun y => (z x y).2 h⟩

private lemma outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 323 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [cell, this]
  | succ t ih =>
    simp only [cell]
    rw [ih i j (by omega), ih (i + 1) j (by omega), ih (i - 1) j (by omega),
      ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hmod with ht | ht
    · have ht1 : (t + 1) % 2 = 1 := by omega
      simp [ht, ht1]
    · have ht1 : (t + 1) % 2 = 0 := by omega
      simp [ht, ht1]
      decide

private theorem shape (m : ℕ) (h : 2 ≤ m) : cell 323 (2*m+1) = wide m := by
  induction m, h using Nat.le_induction with
  | base =>
    funext x y
    by_cases h : 5 < x.natAbs+y.natAbs
    · rw [outside _ _ _ h,decide_eq_true (by decide : 5%2=1),wide,decide_eq_false (by omega)]
      rfl
    have e : ∀ i ∈ Icc (-5:ℤ) 5, ∀ j ∈ Icc (-5:ℤ) 5, cell 323 5 i j = wide 2 i j := by
      decide +kernel
    exact e x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega))
  | succ m hm ih =>
    rw [show 2*(m+1)+1=2*m+1+2 by omega]
    change step (step (cell 323 (2*m+1))) = _
    rw [ih,(phases m hm).1,(phases (m+1) (by omega)).2 (by omega)]

private def band (t r i : ℕ) : ℤ := if ((i:ℤ)-t).natAbs ≤ r then 1 else 0

private theorem side (t r : ℕ) (h : r ≤ t) :
    ∑ j ∈ range (2*t+1), band t r j = 2*(r:ℤ)+1 := by
  unfold band
  rw [sum_boole,show (range (2*t+1)).filter (fun j : ℕ => ((j:ℤ)-t).natAbs ≤ r) = Icc (t-r) (t+r) by
    ext; simp only [mem_filter,mem_range,mem_Icc]; omega,Nat.card_Icc]
  omega

-- The missing cross has row lengths 2m+3, 2m+1, 3 and 1
-- on the four successive bands about the centre.
private theorem size (m t : ℕ) (hm : 2 ≤ m) (ht : t=2*m+1) :
    (onCount 323 t : ℤ) = (2*(t:ℤ)+1)^2 - (12*m+1) := by
  have row (i : ℕ) :
      (∑ j ∈ range (2*t+1), if wide m ((i:ℤ)-t) ((j:ℤ)-t) then (1:ℤ) else 0) =
      (2*(t:ℤ)+1) - (2*band t 0 i + (2*(m:ℤ)-2)*band t 1 i + 2*band t m i + band t (m+1) i) := by
    let x := ((i:ℤ)-t).natAbs
    have e (j : ℕ) : (if wide m ((i:ℤ)-t) ((j:ℤ)-t) then (1:ℤ) else 0) =
        1 - (if x=0 then band t (m+1) j else if x=1 then band t m j else if x ≤ m then
          band t 1 j else if x ≤ m+1 then band t 0 j else 0) := by
      simp only [wide,Bool.not_eq_true',decide_eq_false_iff_not,x,band]
      split_ifs <;> omega
    simp (disch := omega) only [e,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      sum_ite_irrel,side]
    unfold x band
    split_ifs <;> omega
  have a : cell 323 t = wide m := by rw [ht,shape _ hm]
  simp only [onCount,a,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,row,
    sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  simp (disch := omega) only [side]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a271254.main := by
  have closed (n : ℕ) (h : 2 ≤ n) :
      (a n : ℚ) = 4*(4:ℚ)^n - 10*(2:ℚ)^n + 12 := by
    by_cases h2 : n=2
    · subst n; norm_num [show a 2 = 36 by decide +kernel]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
    have hk : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
    have ht : 2^(k+1)-1=2*(2^k-1)+1 := by rw [pow_succ]; omega
    rw [a,size (2^k-1) _ (by omega) ht]
    push_cast [show 1 ≤ 2^(k+1) by omega,show 1 ≤ 2^k by omega]
    rw [show (4:ℚ)^(k+1) = ((2:ℚ)^(k+1))^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    ring
  have recn (n : ℕ) (h : 5 ≤ n) :
      (a n : ℚ) = 7*a (n-1)-14*a (n-2)+8*a (n-3) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    simp (disch := omega) only [closed,Nat.reduceSubDiff,pow_add]
    ring
  refine ⟨closed,recn,?_⟩
  rw [show ((1-X)*(1-2*X)*(1-4*X) : ℚ⟦X⟧) = 1-7*X^1+14*X^2-8*X^3 by ring]
  ext n
  simp only [mul_add,mul_sub,mul_one,← mul_assoc,map_add,map_sub,
    ← map_ofNat (C : ℚ →+* _),coeff_mul_X_pow',coeff_mul_C,coeff_mk,coeff_one,
    coeff_C_mul,coeff_X,coeff_C]
  by_cases h : n < 5
  · interval_cases n <;> norm_num [show a 0 = 1 by decide,show a 1 = 5 by decide,
      closed _ (by decide : 2 ≤ 2),closed _ (by decide : 2 ≤ 3),closed _ (by decide : 2 ≤ 4)]
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recn n (by omega)]
