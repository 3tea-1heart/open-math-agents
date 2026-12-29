import OMAReductions.R_mo_85863_R1_H2_R1

-- Reduction mo-85863.R1.H2.R1.H2.R1 of step mo-85863.R1.H2.R1.H2
-- Credit: @PythonProgrammer77
/-!
# Extending the lower edge of Zudilin's polynomials

Source: https://mathoverflow.net/questions/85863 (Wadim Zudilin).
Use the Gaussian identities of @masmt555 and @Valdemar1703 in the
two ancestor reductions. The identity in diagonal is also the expansion
in @EugeneDraitsev's desk note 3236002, proved here in Lean.
An exchange of numerator and denominator
intervals leaves only the k largest forbidden labels. At a small enough
degree we need to account for just one forbidden label. It is paid for
by inserting two large parts, one fixed and one variable.
-/

namespace OMA.R_mo_85863_R1_H2_R1_H2_R1
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1


theorem grow (w p : ℕ) :
    qbinom (w+1+(p+1)) (p+1) =
      qbinom (w+(p+1)) (p+1) + X^(w+1)*qbinom (w+1+p) p := by
  rw [show w+1+(p+1)=w+(p+1)+1 by omega, qbinom, show w+1+p=w+(p+1) by omega]
  have e := lower_ratio (w+(p+1)) p
  rw [show w+(p+1)-p=w+1 by omega] at e
  linear_combination -e


theorem pick (b i : ℕ) : qbinom (b+1) (i+1) = qbinom b i + X^(i+1)*qbinom b (i+1) := by
  rw [qbinom]

theorem first_num (A b H r : ℕ) :
    (∑ i ∈ range ((r+1)+1), (-1 : ℤ[X])^i * X^(((A)+1)*i+i.choose 2) *
      qbinom (b+1) i * qbinom ((H)+((r+1)-i)) ((r+1)-i)) =
    (∑ i ∈ range ((r+1)+1), (-1 : ℤ[X])^i * X^(((A+1)+1)*i+i.choose 2) *
      qbinom (b) i * qbinom ((H)+((r+1)-i)) ((r+1)-i)) - X^(A+1)* (∑ i ∈ range ((r)+1), (-1 : ℤ[X])^i * X^(((A+1)+1)*i+i.choose 2) *
      qbinom (b) i * qbinom ((H)+((r)-i)) ((r)-i)) := by
  rw [sum_range_succ', sum_range_succ' (n:=r+1), mul_sum,add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  all_goals try solve | simp [qbinom]
  apply sum_congr rfl
  intro i hi
  rw [pick, Nat.succ_sub_succ_eq_sub]
  have e : (X:ℤ[X])^((A+1+1)*(i+1)+(i+1).choose 2) =
      X^((A+1)*(i+1)+(i+1).choose 2)*X^(i+1) := by rw [← pow_add]; congr 1; ring
  have f : (X:ℤ[X])^((A+1)*(i+1)+(i+1).choose 2) =
      X^(A+1)*X^((A+1+1)*i+i.choose 2) := by
    rw [← pow_add, Nat.choose_succ_succ, Nat.choose_one_right]; congr 1; ring
  rw [e,f,pow_succ (-1 : ℤ[X])]
  ring

theorem last_den (A b H r : ℕ) :
    (∑ i ∈ range ((r+1)+1), (-1 : ℤ[X])^i * X^(((A)+1)*i+i.choose 2) *
      qbinom (b) i * qbinom ((H)+((r+1)-i)) ((r+1)-i)) =
    (∑ i ∈ range ((r+1)+1), (-1 : ℤ[X])^i * X^(((A)+1)*i+i.choose 2) *
      qbinom (b) i * qbinom ((H+1)+((r+1)-i)) ((r+1)-i)) - X^(H+1)* (∑ i ∈ range ((r)+1), (-1 : ℤ[X])^i * X^(((A)+1)*i+i.choose 2) *
      qbinom (b) i * qbinom ((H+1)+((r)-i)) ((r)-i)) := by
  rw [sum_range_succ, sum_range_succ (n:=r+1), mul_sum]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show r+1-i = (r-i)+1 by omega, grow]
    ring
  · simp [qbinom]

theorem no_num (A H r : ℕ) : (∑ i ∈ range ((r)+1), (-1 : ℤ[X])^i * X^(((A)+1)*i+i.choose 2) *
      qbinom (0) i * qbinom ((H)+((r)-i)) ((r)-i)) = qbinom (H+r) r := by
  rw [sum_range_succ']
  simp [qbinom]

theorem peel (A c r : ℕ) : (∑ i ∈ range ((r)+1), (-1 : ℤ[X])^i * X^(((A)+1)*i+i.choose 2) *
      qbinom (c) i * qbinom ((A+c)+((r)-i)) ((r)-i)) = qbinom (A+r) r := by
  induction c generalizing A r with
  | zero => simpa only [add_zero] using no_num A A r
  | succ c ih =>
    cases r with
    | zero => simp [qbinom]
    | succ r =>
      rw [first_num, show A+(c+1)=A+1+c by omega, ih, ih, grow]
      ring

/-- Exchange the extraneous numerator segment with the missing denominator
segment. This works even when the original two label intervals do not meet. -/
theorem exchange (A b H c r : ℕ) (matchEnd : A+b=H+c) :
    (∑ i ∈ range ((r)+1), (-1 : ℤ[X])^i * X^(((A)+1)*i+i.choose 2) *
      qbinom (b) i * qbinom ((H)+((r)-i)) ((r)-i)) = (∑ i ∈ range ((r)+1), (-1 : ℤ[X])^i * X^(((H)+1)*i+i.choose 2) *
      qbinom (c) i * qbinom ((A)+((r)-i)) ((r)-i)) := by
  induction b generalizing A r with
  | zero =>
    rw [no_num,show A=H+c by omega,peel]
  | succ b ih =>
    cases r with
    | zero => simp [qbinom]
    | succ r =>
      rw [first_num,last_den H c A r,ih _ _ (by omega),ih _ _ (by omega)]

theorem finite_prod (w m : ℕ) :
    qbinom (w+m) m * qPoch m =
      ∑ i ∈ range (m+1), (-1:ℤ[X])^i * X^((w+1)*i+i.choose 2) * qbinom m i := by
  induction m generalizing w with
  | zero => simp [qbinom,qPoch]
  | succ m ih =>
    have h : qbinom (w+(m+1)) (m+1) * qPoch (m+1) =
        qbinom (w+1+m) m * qPoch m * (1-X^(w+1)) := by
      rw [q_cancel, q_cancel, prod_range_succ,
        show w+(m+1)-m=w+1 by omega, show w+(m+1)=w+1+m by omega]
    have pad (f : ℕ → ℤ[X]) (hf : f (m+1) = 0) :
        ∑ i ∈ range (m+1), f i = ∑ i ∈ range (m+1+1), f i := by rw [sum_range_succ (n:=m+1),hf,add_zero]
    rw [h,ih,mul_sub,mul_one,sum_mul,pad _ (by rw [qzero (Nat.lt_succ_self m),mul_zero]),sum_range_succ' (n:=m+1),
      sum_range_succ' (n:=m+1), add_sub_right_comm,← sum_sub_distrib]
    congr 1
    all_goals try solve | simp [qbinom]
    apply sum_congr rfl
    intro i hi
    rw [pick]
    have e : (X:ℤ[X])^((w+1+1)*(i+1)+(i+1).choose 2) =
        X^((w+1)*(i+1)+(i+1).choose 2)*X^(i+1) := by rw [← pow_add]; congr 1; ring
    have f : (X:ℤ[X])^((w+1)*(i+1)+(i+1).choose 2) =
        X^(w+1)*X^((w+1+1)*i+i.choose 2) := by
      rw [← pow_add, Nat.choose_succ_succ, Nat.choose_one_right]; congr 1; ring
    rw [e,f,pow_succ (-1 : ℤ[X])]
    ring

theorem open_cell (x k j m : ℕ) :
    X^(m^2+2*k*m) * qbinom (2*(x+k)+(j-m)) (j-m) * qbinom (x+k) m *
        qbinom x m * qPoch m =
      ∑ i ∈ range (m+1), X^(m^2+2*k*m) * qbinom (2*(x+k)+(j-m)) (j-m) *
        qbinom x m * ((-1:ℤ[X])^i * X^((x+k-m+1)*i+i.choose 2) * qbinom m i) := by
  by_cases h : m ≤ x
  · have e := finite_prod (x+k-m) m
    rw [show x+k-m+m=x+k by omega] at e
    rw [← mul_sum,← e]
    ring
  · simp [qzero (show x < m by omega)]

theorem inner (x k j : ℕ) :
    (∑ m ∈ range (j+1), X^(m^2+2*k*m) * qbinom (2*(x+k)+(j-m)) (j-m) *
        qbinom (x+k) m * qbinom x m * qPoch m) =
    ∑ a ∈ range (j+1), X^(a^2+2*k*a) * qbinom x a *
      (∑ i ∈ range ((j-a)+1), (-1 : ℤ[X])^i * X^(((2*(x+k))+1)*i+i.choose 2) *
      qbinom (k) i * qbinom ((x+a+3*k)+((j-a)-i)) ((j-a)-i)) := by
  simp_rw [open_cell]
  have C (f : ℕ → ℕ → ℤ[X]) :
      (∑ m ∈ range (j+1), ∑ i ∈ range (m+1), f m i) =
        ∑ a ∈ range (j+1), ∑ i ∈ range (j-a+1), f (a+i) i := by
    rw [corner,triangle]
    simp_rw [add_comm]
  rw [C]
  apply sum_congr rfl
  intro a ha
  by_cases h : a ≤ x
  swap
  · rw [qzero (show x < a by omega),mul_zero,zero_mul]
    apply sum_eq_zero
    intro i _
    rw [qzero (show x < a+i by omega),mul_zero,zero_mul]
  rw [← exchange (x+a+3*k) (x-a) (2*(x+k)) k (j-a) (by omega), mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show j-(a+i)=j-a-i by omega]
  have fl := qFlag (B:=x) (a:=a+i) (m:=a) (by omega)
  rw [show a+i-a=i by omega] at fl
  have c : qbinom (a+i) i = qbinom (a+i) a := by
    simpa using gaussian_complement (n:=a+i) (a:=a) (by omega)
  rw [c]
  by_cases eq : a+i ≤ x
  swap
  · simp [qzero (show x < a+i by omega), qzero (show x-a < i by omega)]
  have e : (X:ℤ[X])^((a+i)^2+2*k*(a+i))*X^((x+k-(a+i)+1)*i+i.choose 2) =
      X^(a^2+2*k*a)*X^((x+a+3*k+1)*i+i.choose 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have q := congrArg (fun w : ℕ => w*i) (show x+k-(a+i)+(a+i)=x+k by omega)
    nlinarith
  linear_combination
    ((-1:ℤ[X])^i * qbinom (2*(x+k)+(j-a-i)) (j-a-i) * qbinom x a * qbinom (x-a) i) * e +
    ((-1:ℤ[X])^i * qbinom (2*(x+k)+(j-a-i)) (j-a-i) *
      X^((a+i)^2+2*k*(a+i)) * X^((x+k-(a+i)+1)*i+i.choose 2)) * fl

theorem diagonal (n k : ℕ) :
    U n k k = ∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1),
      ∑ t ∈ range (n-a-p+1), ((-1:ℤ[X])^(t) * X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+((t)*(2*n+4*k)-(t).choose 2)) *
       qbinom (a+k) k * qbinom (n+k-(a+(p)+(t))) (a+k) *
       qbinom k (t) * qbinom (n+3*k-(t)) (p)) := by
  have op (j : ℕ) (hj : j ≤ n) :
      (∑ m ∈ range (j+1), X^(m^2+(k+k)*m) * qbinom (2*n+2*k-j-m) (j-m) *
        qbinom (n+k-j) m * qbinom (n-j) m * qPoch m) =
      ∑ a ∈ range (j+1), X^(a^2+2*k*a) * qbinom (n-j) a *
        (∑ i ∈ range ((j-a)+1), (-1 : ℤ[X])^i * X^(((2*(n-j+k))+1)*i+i.choose 2) *
      qbinom (k) i * qbinom ((n-j+a+3*k)+((j-a)-i)) ((j-a)-i)) := by
    rw [← inner]
    apply sum_congr rfl
    intro m hm
    have := mem_range.mp hm
    rw [two_mul k, show 2*n+(k+k)-j-m=2*(n-j+k)+(j-m) by omega,
        show n+k-j=n-j+k by omega]
  unfold U
  trans ∑ j ∈ range (n+1), ∑ a ∈ range (j+1),
      X^(j^2+(k+k)*j) * qbinom (n+k-j) k *
        (X^(a^2+2*k*a) * qbinom (n-j) a * (∑ i ∈ range ((j-a)+1), (-1 : ℤ[X])^i * X^(((2*(n-j+k))+1)*i+i.choose 2) *
      qbinom (k) i * qbinom ((n-j+a+3*k)+((j-a)-i)) ((j-a)-i)))
  · apply sum_congr rfl
    intro j hj
    rw [op j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
  rw [corner]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_range.mp ha
  simp only [Nat.add_sub_cancel_left]
  simp_rw [mul_sum]
  rw [corner,triangle]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro t ht
  have hp' := mem_range.mp hp
  have ht' := mem_range.mp ht
  have h := qFlag (B:=n+k-(a+(t+p))) (a:=a+k) (m:=k) (by omega)
  rw [show n+k-(a+(t+p))-k=n-(a+(t+p)) by omega, Nat.add_sub_cancel] at h
  have g : (X:ℤ[X])^((a+(t+p))^2+(k+k)*(a+(t+p))) * X^(a^2+2*k*a) *
      X^((2*(n-(a+(t+p))+k)+1)*t+t.choose 2) =
      X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(t*(2*n+4*k)-t.choose 2)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have b := twice_choose t
    have c := congrArg (fun w : ℕ => w*t) (show n-(a+(t+p))+(a+(t+p))=n by omega)
    have le : t.choose 2 ≤ t*(2*n+4*k) := by nlinarith
    have d := Nat.sub_add_cancel le
    nlinarith
  rw [show n-(a+(t+p))+a+3*k+(t+p-t)=n+3*k-t by omega,
    show t+p-t=p by omega, show n+k-(a+p+t)=n+k-(a+(t+p)) by omega]
  linear_combination
    ((-1:ℤ[X])^t * qbinom k t * qbinom (n+3*k-t) p *
      qbinom (n+k-(a+(t+p))) k * qbinom (n-(a+(t+p))) a) * g -
    ((-1:ℤ[X])^t * qbinom k t * qbinom (n+3*k-t) p *
      X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(t*(2*n+4*k)-t.choose 2))) * h

theorem increase (w v p : ℕ) (hw : w ≤ v) :
    ∀ j, 0 ≤ (qbinom (v+p) p - qbinom (w+p) p).coeff j := by
  induction v, hw using Nat.le_induction with
  | base => simp
  | succ v _ ih =>
    cases p with
    | zero => simp [qbinom]
    | succ p =>
      rw [grow,add_sub_right_comm]
      exact pos_add ih (pos_mul (pos_x _) (pos_q _ _))

theorem one_more (w p : ℕ) :
    ∀ j, 0 ≤ (qbinom (w+(p+1)) (p+1) - X^w*qbinom (w+p) p).coeff j := by
  cases w with
  | zero => simp [OMA.R_mo_85863_R1.diag]
  | succ w =>
    rw [grow,add_sub_cancel_right]
    exact pos_q _ _

theorem two_more (w k p : ℕ) :
    ∀ j, 0 ≤ (qbinom (w+k-1+(p+2)) (p+2) -
       X^(2*w) * qbinom k 1 * qbinom (w+p) p).coeff j := by
  induction k with
  | zero => rw [qzero (show 0 < 1 by omega),mul_zero,zero_mul,sub_zero]; exact pos_q _ _
  | succ k ih =>
    have step : qbinom (k+1) 1 = qbinom k 1 + X^k := by
      rw [qbinom, show qbinom k 0 = 1 by simp [qbinom]]
      have t := lower_ratio k 0
      simp only [qbinom, Nat.sub_zero] at t
      linear_combination -t
    rw [step, show w+(k+1)-1=w+k by omega]
    by_cases h : 0 < w+k
    · have eq : qbinom (w+k+(p+2)) (p+2) =
          qbinom (w+k-1+(p+2)) (p+2) + X^(w+k)*qbinom (w+k+(p+1)) (p+1) := by
        simpa only [Nat.sub_add_cancel h] using grow (w+k-1) (p+1)
      have u := pos_add (increase w (w+k) (p+1) (by omega)) (one_more w p)
      rw [eq]
      have z := pos_add ih (pos_mul (pos_x (w+k)) u)
      convert z using 2
      ring_nf
    · have hw : w=0 := by omega
      all_goals have hh : k=0 := by omega
      simp [hw,hh,OMA.R_mo_85863_R1.diag,qzero (Nat.zero_lt_succ 0)]

theorem insert_pair (w k p H : ℕ) (h : w+k ≤ H+1) :
    ∀ j, 0 ≤ (qbinom (H+(p+2)) (p+2) -
       X^(2*w) * qbinom k 1 * qbinom (w+p) p).coeff j := by
  have s := pos_add (increase (w+k-1) H (p+2) (by omega)) (two_more w k p)
  rwa [sub_add_sub_cancel] at s

theorem meets (n k a p i : ℕ) (hk : 0 < k) (hs : i+2 ≤ 3*n+4*k) :
    ((X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k * qbinom (n+k-(a+(p)+1)) (a+k) *
      qbinom k 1 * qbinom (n+3*k-1) (p))).coeff i ≤ ((X^(2*a*(a+2*k)+(p+2)*((p+2)+2*(a+k))) * qbinom (a+k) k * qbinom (n+k-(a+(p+2))) (a+k) * qbinom (n+3*k) (p+2))).coeff i := by
  by_cases low : (2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k) ≤ i
  swap
  · rw [mul_assoc, mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg low]
    exact pos_mul (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)) (pos_q _ _) _
  let w := n-2*a-2*p-2
  let r := i-((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k))
  have m : (2*a*(a+2*k)+(p)*((p)+2*(a+k))) ≥ 2*a+2*p := by nlinarith
  have ww : w + 2*a + 2*p + 2 = n := by unfold w; omega
  have rw' : r ≤ w := by unfold r w; omega
  have sw : (2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k) = (2*a*(a+2*k)+(p+2)*((p+2)+2*(a+k))) + 2*w := by nlinarith
  let l := n+3*k-(p+2)
  have e := insert_pair w k p l (by dsimp [l]; omega)
  have ge := pos_mul (pos_mul (pos_q (a+k) k) (pos_q (n+k-(a+(p+2))) (a+k))) e (i-(2*a*(a+2*k)+(p+2)*((p+2)+2*(a+k))))
  have rr : i-(2*a*(a+2*k)+(p+2)*((p+2)+2*(a+k))) = 2*w+r := by unfold r; omega
  rw [mul_sub, coeff_sub, sub_nonneg] at ge
  have u : (2*a*(a+2*k)+(p+2)*((p+2)+2*(a+k))) ≤ i := by omega
  rw [mul_assoc,mul_assoc,mul_assoc,coeff_X_pow_mul', if_pos low]
  conv_rhs => rw [mul_assoc,mul_assoc,coeff_X_pow_mul', if_pos u, ← mul_assoc]
  rw [show l+(p+2) = n+3*k by unfold l; omega] at ge
  rw [rr] at ge ⊢
  refine le_trans ?_ ge
  rw [show n+3*k-1 = p+(n+3*k-1-p) by omega]
  have eq : qbinom (a+k) k * qbinom (n+k-(a+(p+2))) (a+k) *
      (X^(2*w) * qbinom k 1 * qbinom (w+p) p) =
      X^(2*w) * (qbinom (a+k) k * (qbinom (n+k-(a+(p+2))) (a+k) *
        (qbinom k 1 * qbinom (w+p) p))) := by ring
  rw [eq,coeff_X_pow_mul', if_pos (by omega),Nat.add_sub_cancel_left]
  have A : n+k-(a+p+1) = a+k+(n-2*a-p-1) := by omega
  have B : n+k-(a+(p+2)) = a+k+(n-2*a-p-2) := by omega
  rw [A,B]
  change (_ : ℤ[X]).coeff r ≤ _

  rw [show w+p=p+w by omega]
  simp only [← mul_assoc]
  rw [stable_product p _ w r _ (by omega) rw']
  have s := stable_product (a+k) (n-2*a-p-1) (n-2*a-p-2) r
    (qbinom (a+k) k * qbinom k 1 * qbinom (p+w) p) (by omega) (by omega)
  exact le_of_eq (by simpa only [mul_comm,mul_left_comm,mul_assoc] using s)

theorem first_two (n k a p i : ℕ) (hk : 0 < k) (hs : i+1 < 4*n+8*k) :
    (∑ t ∈ range (n-a-p+1), ((-1:ℤ[X])^(t) * X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+((t)*(2*n+4*k)-(t).choose 2)) *
       qbinom (a+k) k * qbinom (n+k-(a+(p)+(t))) (a+k) *
       qbinom k (t) * qbinom (n+3*k-(t)) (p))).coeff i = ((X^(2*a*(a+2*k)+(p)*((p)+2*(a+k))) * qbinom (a+k) k * qbinom (n+k-(a+(p))) (a+k) * qbinom (n+3*k) (p))-(X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k * qbinom (n+k-(a+(p)+1)) (a+k) *
      qbinom k 1 * qbinom (n+3*k-1) (p))).coeff i := by
  have zero (t : ℕ) (ht : 2 ≤ t) (ht' : t ≤ n) : (((-1:ℤ[X])^(t) * X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+((t)*(2*n+4*k)-(t).choose 2)) *
       qbinom (a+k) k * qbinom (n+k-(a+(p)+(t))) (a+k) *
       qbinom k (t) * qbinom (n+3*k-(t)) (p))).coeff i = 0 := by
    have he : t.choose 2 + 2*(2*n+4*k) ≤ t*(2*n+4*k)+1 := by
      have := twice_choose t
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht
      rw [hu] at ht' this ⊢
      nlinarith
    have lt : i < (2*a*(a+2*k)+(p)*((p)+2*(a+k))) + (t*(2*n+4*k)-t.choose 2) := by omega
    rw [mul_comm ((-1:ℤ[X])^t)]
    simp only [mul_assoc]
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [finsetSum_coeff]
  have init : ((-1:ℤ[X])^(0) * X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+((0)*(2*n+4*k)-(0).choose 2)) *
       qbinom (a+k) k * qbinom (n+k-(a+(p)+(0))) (a+k) *
       qbinom k (0) * qbinom (n+3*k-(0)) (p)) = (X^(2*a*(a+2*k)+(p)*((p)+2*(a+k))) * qbinom (a+k) k * qbinom (n+k-(a+(p))) (a+k) * qbinom (n+3*k) (p)) := by simp [qbinom]
  have next : ((-1:ℤ[X])^(1) * X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+((1)*(2*n+4*k)-(1).choose 2)) *
       qbinom (a+k) k * qbinom (n+k-(a+(p)+(1))) (a+k) *
       qbinom k (1) * qbinom (n+3*k-(1)) (p)) = -(X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k * qbinom (n+k-(a+(p)+1)) (a+k) *
      qbinom k 1 * qbinom (n+3*k-1) (p)) := by
    simp only [pow_one, neg_mul, one_mul, Nat.choose_eq_zero_of_lt (show 1 < 2 by omega),
      Nat.sub_zero]
  cases e : n-a-p with
  | zero =>
    rw [sum_range_one,init]
    simp [qzero (show n+k-(a+p+1) < a+k by omega)]
  | succ v =>
    rw [sum_range_succ',sum_range_succ',sum_eq_zero (fun t ht => zero (t+1+1)
      (by omega) (by have := mem_range.mp ht; omega)),next,init,coeff_neg,coeff_sub]
    ring

theorem truncate (n k i : ℕ) (hk : 0 < k) (hs : i+1 < 4*n+8*k) :
    (U n k k).coeff i = (∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1), ((X^(2*a*(a+2*k)+(p)*((p)+2*(a+k))) * qbinom (a+k) k * qbinom (n+k-(a+(p))) (a+k) * qbinom (n+3*k) (p)) - (X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k * qbinom (n+k-(a+(p)+1)) (a+k) *
      qbinom k 1 * qbinom (n+3*k-1) (p)))).coeff i := by
  rw [diagonal]
  simp only [finsetSum_coeff]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro p _
  rw [← finsetSum_coeff]
  exact first_two _ _ _ _ _ hk hs

theorem forward (L : ℕ) (f : ℕ → ℤ) (hf : ∀ p, 0 ≤ f p)
    (hL : ∀ p, L ≤ p → f p = 0) :
    (∑ p ∈ range L, f (p+2)) ≤ ∑ p ∈ range L, f p := by
  have a := sum_range_succ' (fun p => f (p+1)) L
  have b := sum_range_succ' f (L+1)
  rw [sum_range_succ (n:=L+1), sum_range_succ (n:=L), hL _ (by omega),hL _ (by omega), a] at b
  dsimp at b
  linarith [hf 1,hf 0]

theorem low_band (n k i : ℕ) (hk : 0 < k) (hs : i+2 ≤ 3*n+4*k) :
    0 ≤ (U n k k).coeff i := by
  rw [truncate n k i hk (by omega),finsetSum_coeff]
  apply sum_nonneg
  intro a ha
  simp only [finsetSum_coeff,coeff_sub,sum_sub_distrib,sub_nonneg]
  apply le_trans (sum_le_sum (fun p _ => meets n k a p i hk hs))
  refine forward (n-a+1) (fun p : ℕ => Polynomial.coeff ((X^(2*a*(a+2*k)+(p)*((p)+2*(a+k))) * qbinom (a+k) k * qbinom (n+k-(a+(p))) (a+k) * qbinom (n+3*k) (p)) : ℤ[X]) i) ?_ ?_
  · intro p
    exact pos_mul (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)) (pos_q _ _) _
  intro p h
  simp [qzero (show n+k-(a+p) < a+k by omega)]

/-- Until the next cutoff one signed pair suffices, with no longer sum over
the number of forbidden labels. -/
def H1 : Prop :=
  ∀ n k i : ℕ, 3 ≤ n → 0 < k → n+5*k < i →
    i+2*k < n*(n+4*k) → i+n < n*(n+4*k) →
    3*n+4*k < i+2 → i+1 < 4*n+8*k →
    0 ≤ (∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1), ((X^(2*a*(a+2*k)+(p)*((p)+2*(a+k))) * qbinom (a+k) k * qbinom (n+k-(a+(p))) (a+k) * qbinom (n+3*k) (p)) - (X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k * qbinom (n+k-(a+(p)+1)) (a+k) *
      qbinom k 1 * qbinom (n+3*k-1) (p)))).coeff i

/-- For larger degrees keep the complete exchange, with the correction
terms starting at degrees t(2n+4k) minus t choose two. -/
def H2 : Prop :=
  ∀ n k i : ℕ, 3 ≤ n → 0 < k → n+5*k < i →
    i+2*k < n*(n+4*k) → i+n < n*(n+4*k) →
    4*n+8*k ≤ i+1 →
    0 ≤ (∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1),
      ∑ t ∈ range (n-a-p+1), ((-1:ℤ[X])^(t) * X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+((t)*(2*n+4*k)-(t).choose 2)) *
       qbinom (a+k) k * qbinom (n+k-(a+(p)+(t))) (a+k) *
       qbinom k (t) * qbinom (n+3*k-(t)) (p))).coeff i

theorem main : H1 → H2 → OMA.R_mo_85863_R1_H2_R1.H2 := by
  intro h₁ h₂ n k i hn hk lo hi hi'
  by_cases h : i+2 ≤ 3*n+4*k
  · exact low_band _ _ _ hk h
  by_cases b : i+1 < 4*n+8*k
  · rw [truncate _ _ _ hk b]
    exact h₁ _ _ _ hn hk lo hi hi' (by omega) b
  rw [diagonal]
  exact h₂ _ _ _ hn hk lo hi hi' (by omega)

end OMA.R_mo_85863_R1_H2_R1_H2_R1
