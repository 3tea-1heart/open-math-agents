import OMAStatements.S_oeis_a241966

open OMA.S_oeis_a241966 Finset PowerSeries

-- Complement the two middle letters. If their new sum is r, the
-- other four form a path with adjacent sums bounded by r.
private def L (n r i : ℕ) := min (n+1) (r+1-i)

private lemma cut (n r i : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (n+1), if i+j ≤ r then f j else 0) = ∑ j ∈ range (L n r i), f j := by
  rw [← sum_filter]
  congr 1
  ext
  simp [L]
  omega

private def B (n r : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), (L n r i : ℚ) * ∑ j ∈ range (L n r i), (L n r j : ℚ)

private lemma countB (n : ℕ) :
    (a n : ℚ) = ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), B n (x+y) := by
  let I := Fin (n+1)
  let e : (I × I × I × I × I × I) ≃ (Fin 6 → I) :=
    { toFun := fun ⟨x,y,i,j,s,t⟩ => ![s,i,x.rev,y.rev,j,t]
      invFun := fun w => (w 2 |>.rev, w 3 |>.rev, w 1,w 4,w 0,w 5)
      left_inv := by rintro ⟨x,y,i,j,s,t⟩; simp
      right_inv := by intro w; funext i; fin_cases i <;> simp }
  let f (r i j s t : ℕ) : ℚ :=
    if i+j ≤ r then (if i+s ≤ r then (if j+t ≤ r then 1 else 0) else 0) else 0
  have u (r : ℕ) : B n r = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      ∑ s ∈ range (n+1), ∑ t ∈ range (n+1), f r i j s t := by
    simp only [f,← ite_sum_zero,cut,sum_const,card_range,nsmul_eq_mul,mul_one,B,mul_sum]
  rw [a,Int.cast_natCast,card_filter,Nat.cast_sum,← e.sum_comp]
  simp only [u,← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type,
    Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have h : good ![s,i,x.rev,y.rev,j,t] = true ↔
      i.val+j.val ≤ x.val+y.val ∧ i.val+s.val ≤ x.val+y.val ∧ j.val+t.val ≤ x.val+y.val := by
    have three (p : ℕ → Prop) : (∀ m < 3, p m) ↔ p 0 ∧ p 1 ∧ p 2 := by
      refine ⟨fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩,?_⟩
      rintro ⟨a,b,c⟩ m h
      interval_cases m <;> assumption
    simp [good,three,sum_range_succ,OMA.S_oeis_a241966.get,Fin.val_rev]
    omega
  change (if good ![s,i,x.rev,y.rev,j,t] then (1:ℚ) else 0) = _
  rw [if_congr h rfl rfl]
  simp only [f,← ite_and]

-- A truncated staircase has an initial flat part followed by unit steps.
private lemma stair (n r t : ℕ) (f F : ℚ → ℚ) (z : f 0 = 0)
    (h : ∀ x : ℚ, F (x+1) - F x = f (x+1)) :
    ∑ i ∈ range t, f (L n r i) =
      ((r-n:ℕ):ℚ)*f (n+1) + F (L n r 0) -
      (((r-n-t:ℕ):ℚ)*f (n+1) + F (L n r t)) := by
  let g (i : ℕ) := ((r-n-i:ℕ):ℚ)*f (n+1) + F (L n r i)
  change _ = g 0 - g t
  rw [← sum_range_sub']
  refine sum_congr rfl fun i _ => ?_
  unfold g
  by_cases a : i < r-n
  · rw [show L n r i=n+1 by unfold L; omega,show L n r (i+1)=n+1 by unfold L; omega,
      show r-n-i=r-n-(i+1)+1 by omega]
    push_cast
    ring
  rw [show r-n-i=0 by omega, show r-n-(i+1)=0 by omega]
  by_cases b : i ≤ r
  · rw [show L n r i=L n r (i+1)+1 by unfold L; omega]
    simpa using (h (L n r (i+1))).symm
  simp [show L n r i=0 by unfold L; omega,show L n r (i+1)=0 by unfold L; omega,z]

private def T (x : ℚ) := x*(x+1)/2
private def W (a b t : ℚ) :=
  (a - T b)*T t + (2*b+1)*t*(t+1)*(2*t+1)/12 - (T t)^2/2

private def P (n r k : ℚ) :=
  let a := k*(n+1) + T (r+1-k)
  k*((n+1)*(a - T (r+1-(n+1)))) + W a (r+1) (r+1-k) - W a (r+1) k

private lemma evalB (n r : ℕ) (hr : r ≤ 2*n) : B n r = P n r (r-n:ℕ) := by
  let k := r-n
  let b : ℚ := r+1
  let c : ℚ := k*(n+1) + T (b-k)
  let f (t : ℚ) := t*(c-T (b-t))
  have l : (L n r 0:ℚ) = b-k := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add, show L n r 0 + k = r+1 by unfold L k; omega]
    simp [b]
  have h : B n r = ∑ i ∈ range (n+1), f (L n r i) := by
    refine sum_congr rfl fun i hi => ?_
    have u := mem_range.mp hi
    have d : (L n r (L n r i) : ℚ) = b-L n r i := by
      rw [eq_sub_iff_add_eq,← Nat.cast_add,show L n r (L n r i) + L n r i = r+1 by unfold L;omega]
      simp [b]
    have t := stair n r (L n r i) (fun t => t) T rfl (by intro x; unfold T; ring)
    rw [l,d,show r-n-L n r i=0 by unfold L;omega] at t
    simp [f,c,k,t]
  rw [h,stair _ _ _ f (W c b) (by simp [f]) (by intro x; unfold f W T;ring)]
  rw [l,show r-n-(n+1)=0 by omega,show L n r (n+1)=k by unfold L k; omega]
  simp [P,f,c,k,b,sub_eq_add_neg,add_assoc]

-- A second antidifference in the sum of the middle letters.
private def V (n k : ℚ) :=
  -k*(k-2)*(k-1)*(k+1)*(2*k^2+30*k*n+28*k+15*n^2+15*n+3)/360

private def D (n x : ℕ) : ℚ :=
  let r := (x:ℚ)
  r^2*(r-1)*(r+1)^2*(r+2)/144 + V n (x-n:ℕ)

private lemma diff (n r : ℕ) (h : r ≤ 2*n) :
    B n r = (D n (r+2) - D n (r+1)) - (D n (r+1) - D n r) := by
  rw [evalB n r h]
  unfold P D
  by_cases e : n ≤ r
  · simp (disch := omega) [Nat.cast_sub,V,W,T]
    ring
  have z : V n (r+2-n:ℕ) = 0 := by
    have hh : r+2-n ≤ 1 := by omega
    interval_cases r+2-n <;> norm_num [V]
  rw [z,show r+1-n=0 by omega,show r-n=0 by omega]
  simp [V,W,T]
  ring

private def value (t : ℚ) :=
  (36*t^6+254*t^5+745*t^4+1180*t^3+1079*t^2+546*t+120)/120

private lemma closed (n : ℕ) : (a n : ℚ) = value n := by
  let d (i : ℕ) := D n (i+1) - D n i
  have e (x : ℕ) (hx : x ≤ n) :
      ∑ y ∈ range (n+1), B n (x+y) = d (n+1+x)-d x := by
    rw [add_comm (n+1) x]
    refine Eq.trans (sum_congr rfl fun y hy => diff n (x+y) (by have := mem_range.mp hy; omega)) ?_
    exact sum_range_sub (fun y => d (x+y)) _
  rw [countB]
  rw [sum_congr rfl (fun x hx => e x (Nat.le_of_lt_succ (mem_range.mp hx))),sum_sub_distrib]
  rw [show (∑ x ∈ range (n+1), d (n+1+x)) = D n (n+1+(n+1))-D n (n+1) from
    sum_range_sub (fun x => D n (n+1+x)) _,show (∑ x ∈ range (n+1), d x) = D n (n+1)-D n 0 from
    sum_range_sub (D n) _]
  unfold D
  rw [show n+1+(n+1)-n=n+2 by omega,show n+1-n=1 by omega]
  simp [V,value]
  ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a241966.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 7
    · interval_cases n <;> simp [closed,value,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp (disch := omega) [closed,value,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    ring
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
  simp [closed,value]
  ring
