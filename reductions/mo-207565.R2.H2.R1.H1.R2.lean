import OMAReductions.R_mo_207565_R2_H2_R1

-- Reduction mo-207565.R2.H2.R1.H1.R2 of step mo-207565.R2.H2.R1.H1
-- Credit: @V16-git

/-!
# A square-root allowance for unweighted sums of signed prime gaps

The first hypothesis has finite range. The second contains only ordinary
interval sums of x j = (-1)^j (p_{j+1} - p_j), with p_0 = 2. It can be
tested in one pass by updating two integers from zero with
r' = max(0, r + x j - 1) and s' = max(0, s - x j - 1).
The maximum after j steps is the largest excess of the absolute sum
over the length among intervals ending at j.

On [0, k+3] the cumulative sums of x can then be approximated by a
sequence with increments at most one in absolute value. This gives
2x = 2f + Dw, with |f| ≤ 1, w² ≤ k+3 and D the forward difference.
Applying an orthogonal bound to D²f and D³w gives a total constant
at most 17/12 + 49/20 = 58/15. The integer 1311025 is 1145².
The hypotheses remain explicit throughout.

The conversion from prime differences to gaps and the estimates on
the two omitted tails are reused from mo-207565.R2.H2.R1.H1.R1.
-/
namespace OMA.R_mo_207565_R2_H2_R1_H1_R2
open Finset OMA.S_mo_207565

/-- Control one finite range, including the beginning of the sequence. -/
def H1 : Prop :=
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n/4 ≤ i ∧ n/4 ≤ n-i then
      (-1:ℤ)^i * (n.choose i:ℤ) * (Nat.nth Nat.Prime (n-i):ℤ) else 0
  ∀ k : ℕ, 100 < k → k ≤ 1311021 →
    (k:ℤ)*|4*C (k+1)+4*C (k+2)+C (k+3)| ≤ 2^(k+4)

/-- An unweighted interval estimate for signed prime gaps. -/
def H2 : Prop :=
  let x := fun j : ℕ => (-1:ℤ)^j*((Nat.nth Nat.Prime (j+1):ℤ)-Nat.nth Nat.Prime j)
  let P := fun j : ℕ => ∑ i ∈ range j,x i
  ∀ i j : ℕ, i ≤ j →
    |P j-P i| ≤ (j:ℤ)-i+(Nat.sqrt (max 1311025 j):ℤ)

lemma pull_row (m : ℕ) (x : ℕ → ℤ) :
    (∑ j ∈ range (m+1+1), ((m+1).choose j : ℤ) * x j) =
    ∑ j ∈ range (m+1), (m.choose j : ℤ)*(x j+x (j+1)) := by
  rw [sum_range_succ']
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,mul_add]
  rw [sum_add_distrib,sum_add_distrib]
  have e : (∑ j ∈ range (m+1), (m.choose j:ℤ)*x j) =
      (∑ j ∈ range (m+1), (m.choose (j+1):ℤ)*x (j+1))+x 0 := by
    rw [← show (∑ j ∈ range (m+1+1), (m.choose j:ℤ)*x j) =
      (∑ j ∈ range (m+1), (m.choose (j+1):ℤ)*x (j+1))+x 0 from by
        rw [sum_range_succ']; simp]
    rw [sum_range_succ _ (m+1)]; simp
  rw [e]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  ring

lemma rows (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (n : ℕ) (x : ℕ → ℤ) (M : ℤ) (h : ∀ i ≤ n, (x i)^2 ≤ M) :
    R n (fun i => (x i)^2) ≤ 2^n*M := by
  rw [hr]
  have e : ∑ j ∈ range (n+1), (n.choose j:ℤ) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← e,sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (h i (by simpa using hi)) (by positivity)

lemma pythagoras (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D U : (ℕ → ℤ) → (ℕ → ℤ))
    (hd : ∀ x i, D x i=x (i+1)-x i)
    (hu : ∀ x i, U x i=x i+x (i+1))
    (n : ℕ) (x : ℕ → ℤ) :
    R n (fun i => (U x i)^2)+R n (fun i => (D x i)^2)=
      2*R (n+1) (fun i => (x i)^2) := by
  have e : R (n+1) (fun i => (x i)^2) =
      ∑ j ∈ range (n+1), (n.choose j:ℤ)*((x j)^2+(x (j+1))^2) := by
    rw [hr];exact pull_row n _
  rw [e,hr,hr,← sum_add_distrib,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [hd,hu]
  ring

lemma commute (D U : (ℕ → ℤ) → (ℕ → ℤ))
    (hd : ∀ x i, D x i=x (i+1)-x i)
    (hu : ∀ x i, U x i=x i+x (i+1))
    (x : ℕ → ℤ) (d : ℕ) : D^[d] (U x)=U (D^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext i
    simp only [hd,hu]
    ring

lemma orthogonal (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D : (ℕ → ℤ) → (ℕ → ℤ)) (hd : ∀ x i, D x i=x (i+1)-x i)
    (m n d : ℕ) (x : ℕ → ℤ) (e : m=n+d) :
    (m.choose d:ℤ)*(R n (D^[d] x))^2 ≤ 2^m*R m (fun i => (x i)^2) := by
  let U := fun (f : ℕ → ℤ) i => f i+f (i+1)
  have hu : ∀ f i, U f i=f i+f (i+1) := fun _ _ => rfl
  have step (j : ℕ) (f : ℕ → ℤ) : R (j+1) f=R j (U f) := by
    rw [hr,hr];exact pull_row j f
  induction m generalizing n d x with
  | zero =>
    have hn : n=0 := by omega
    have ht : d=0 := by omega
    subst n d
    simp [hr]
  | succ m ih =>
    have eq : (2:ℤ)^(m+1)*R (m+1) (fun i => (x i)^2) =
        2^m*R m (fun i => (D x i)^2)+2^m*R m (fun i => (U x i)^2) := by
      rw [pow_succ,mul_assoc,← pythagoras R hr D U hd hu,mul_add,add_comm]
    rw [eq]
    cases d with
    | zero =>
      rw [show n=m+1 by omega,step,Function.iterate_zero_apply,
        Nat.choose_zero_right,Nat.cast_one,one_mul]
      have g := ih m 0 (U x) rfl
      rw [Nat.choose_zero_right,Nat.cast_one,one_mul,Function.iterate_zero_apply] at g
      apply g.trans
      apply le_add_of_nonneg_left
      rw [hr]
      exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
    | succ d =>
      have u := ih n d (D x) (by omega)
      rw [Nat.choose_succ_succ,Nat.cast_add,add_mul]
      apply add_le_add
      · rw [Function.iterate_succ_apply];exact u
      · cases n with
        | zero =>
          rw [Nat.choose_eq_zero_of_lt (by omega : m<d+1),Nat.cast_zero,zero_mul,hr]
          exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
        | succ n =>
          have v := ih n (d+1) (U x) (by omega)
          rw [commute D U hd hu] at v
          rw [step]
          exact v

lemma counts (n : ℕ) :
    2*((n+2).choose 2:ℤ) = ((n:ℤ)+1)*((n:ℤ)+2) ∧
    6*((n+3).choose 3:ℤ) = ((n:ℤ)+1)*((n:ℤ)+2)*((n:ℤ)+3) := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ n ih =>
    have w : 2*((n+3).choose 2:ℤ)=((n:ℤ)+2)*((n:ℤ)+3) := by
      rw [Nat.choose_succ_succ (n+2) 1,Nat.choose_one_right]
      push_cast
      linarith only [ih.1]
    constructor
    · change 2*((n+3).choose 2:ℤ)=_
      push_cast
      linarith only [w]
    · change 6*((n+4).choose 3:ℤ)=_
      rw [Nat.choose_succ_succ (n+3) 2]
      push_cast
      linarith only [w,ih.2]

lemma row_bound (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D : (ℕ → ℤ) → (ℕ → ℤ)) (hd : ∀ x i, D x i=x (i+1)-x i)
    (n d : ℕ) (x : ℕ → ℤ) (M : ℤ) (h : ∀ i ≤ n+d, (x i)^2 ≤ M) :
    ((n+d).choose d:ℤ)*(R n (D^[d] x))^2 ≤ (2^(n+d))^2*M := by
  rw [sq (2^(n+d):ℤ),mul_assoc]
  exact (orthogonal R hr D hd _ n d x rfl).trans
    (mul_le_mul_of_nonneg_left (rows R hr _ x M h) (by positivity))

lemma small (n : ℕ) (a b : ℤ) (hb : 0 ≤ b)
    (h : ((n+2).choose 2:ℤ)*a^2 ≤ b^2*1) :
    12*((n:ℤ)+1)*|a| ≤ 17*b := by
  have e : ((n:ℤ)+1)*((n:ℤ)+2)*a^2 ≤ 2*b^2 := by
    rw [← (counts n).1,mul_assoc]
    linarith only [h]
  have g : (((n:ℤ)+1)*|a|)^2 ≤ 2*b^2 := by
    rw [mul_pow,sq_abs]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [Int.natCast_nonneg n]) (sq_nonneg a)).trans e
  rw [mul_assoc]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (12:ℤ),mul_pow (17:ℤ)]
  linarith only [g,sq_nonneg b]

lemma large (n : ℕ) (a b : ℤ) (hb : 0 ≤ b)
    (h : ((n+3).choose 3:ℤ)*a^2 ≤ b^2*(n+3)) :
    20*((n:ℤ)+1)*|a| ≤ 49*b := by
  have e : ((n:ℤ)+1)*((n:ℤ)+2)*a^2 ≤ 6*b^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℤ)+3 by positivity)
    rw [mul_right_comm,← (counts n).2]
    linarith only [h]
  have g : (((n:ℤ)+1)*|a|)^2 ≤ 6*b^2 := by
    rw [mul_pow,sq_abs]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [Int.natCast_nonneg n]) (sq_nonneg a)).trans e
  rw [mul_assoc]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (20:ℤ),mul_pow (49:ℤ)]
  linarith only [g,sq_nonneg b]

lemma decompose (n : ℕ) (P x : ℕ → ℤ)
    (hp : ∀ i, P (i+1)=P i+x i) (b : ℤ) (hb : b^2 ≤ (n:ℤ)+3)
    (h : ∀ i j, i ≤ j → j ≤ n+3 → |P j-P i| ≤ (j:ℤ)-i+b) :
    ∃ f w : ℕ → ℤ, (∀ i, 2*x i = 2*f i+(w (i+1)-w i)) ∧
      (∀ i ≤ n+2, (f i)^2 ≤ 1) ∧ (∀ i ≤ n+3, (w i)^2 ≤ (n:ℤ)+3) := by
  let s := range (n+3+1)
  have hn : s.Nonempty := nonempty_range_iff.mpr (by omega)
  let U := fun i : ℕ => s.sup' hn (fun r => P r - |(i:ℤ)-r|)
  have lo (i r : ℕ) (hr : r ≤ n+3) : P r - |(i:ℤ)-r| ≤ U i :=
    le_sup' (f:=fun j => P j-|(i:ℤ)-j|) (mem_range.mpr (by omega))
  have lip (i j : ℕ) : U i-U j ≤ |(j:ℤ)-i| := by
    rw [sub_le_iff_le_add]
    apply sup'_le
    intro r hr
    have t := lo j r (by simpa [s] using hr)
    linarith only [t,abs_sub_le (j:ℤ) i r]
  have hi (i : ℕ) (hi : i ≤ n+3) : U i ≤ P i+b := by
    apply sup'_le
    intro j hj
    have hj' : j ≤ n+3 := by simpa [s] using hj
    rcases le_total j i with t|t
    · rw [abs_of_nonneg (by omega : 0 ≤ (i:ℤ)-j)]
      linarith only [h j i t hi,neg_le_abs (P i-P j)]
    · rw [abs_of_nonpos (by omega : (i:ℤ)-j ≤ 0)]
      linarith only [h i j t hj',le_abs_self (P j-P i)]
  refine ⟨fun i => U (i+1)-U i,fun i => 2*(P i-U i)+b,?_,?_,?_⟩
  · intro i
    linarith only [hp i]
  · intro i _
    have u := lip (i+1) i
    have v := lip i (i+1)
    rw [abs_sub_comm (i:ℤ) ↑(i+1)] at u
    push_cast at u v
    rw [add_sub_cancel_left,abs_one] at u v
    have t : |U (i+1)-U i| ≤ 1 := abs_le.mpr ⟨by omega,u⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) t 2
  · intro i w
    have a : P i ≤ U i := by simpa using lo i i w
    have g := hi i w
    have e : |2*(P i-U i)+b| ≤ b := abs_le.mpr ⟨by omega,by omega⟩
    have t := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs] at t
    exact t.trans hb

lemma row_decomposition (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D : (ℕ → ℤ) → (ℕ → ℤ)) (hd : ∀ x i, D x i=x (i+1)-x i)
    (n : ℕ) (x f w : ℕ → ℤ) (e : ∀ i, 2*x i=2*f i+(w (i+1)-w i)) :
    2*R n (D^[2] x) = 2*R n (D^[2] f) + R n (D^[3] w) := by
  rw [hr,hr,hr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  have t : 2*D^[2] x i = 2*D^[2] f i + D^[3] w i := by
    change 2*D (D x) i = 2*D (D f) i + D (D (D w)) i
    simp only [hd]
    linarith only [e i,e (i+1),e (i+1+1)]
  linarith only [congrArg (fun z => (n.choose i:ℤ)*z) t]

lemma smooth (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D : (ℕ → ℤ) → (ℕ → ℤ)) (hd : ∀ x i, D x i=x (i+1)-x i)
    (n : ℕ) (P x : ℕ → ℤ)
    (hp : ∀ i, P (i+1)=P i+x i) (b : ℤ) (hb : b^2 ≤ (n:ℤ)+3)
    (h : ∀ i j, i ≤ j → j ≤ n+3 → |P j-P i| ≤ (j:ℤ)-i+b) :
    ((n:ℤ)+1)*|R n (D^[2] x)| ≤ 4*2^(n+2) := by
  obtain ⟨f,w,e,t,u⟩ := decompose n P x hp b hb h
  have a := small n _ (2^(n+2)) (by positivity) (row_bound R hr D hd n 2 f 1 t)
  have c := large n _ (2^(n+3)) (by positivity) (row_bound R hr D hd n 3 w ((n:ℤ)+3) u)
  have sa := abs_add_le (2*R n (D^[2] f)) (R n (D^[3] w))
  rw [← row_decomposition R hr D hd n x f w e,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℤ)<2)] at sa
  rw [pow_succ _ (n+2)] at c
  linarith only [a,c,mul_le_mul_of_nonneg_left sa
    (show (0:ℤ) ≤ n+1 by positivity),show (0:ℤ) ≤ 2^(n+2) by positivity]

lemma reflect_d (n : ℕ) :
    d n = (-1:ℤ)^n * ∑ j ∈ range (n+1), (n.choose j:ℤ)*
      ((-1:ℤ)^j*Nat.nth Nat.Prime j) := by
  unfold d
  rw [← sum_range_reflect,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,Nat.choose_symm h]
  have hs : (-1:ℤ)^n * (-1:ℤ)^j = (-1:ℤ)^(n-j) := by
    calc
      _ = (-1:ℤ)^(n-j+j)*(-1:ℤ)^j := by rw [Nat.sub_add_cancel h]
      _ = (-1:ℤ)^(n-j)*((-1:ℤ)*(-1))^j := by rw [pow_add,mul_pow,mul_assoc]
      _ = _ := by simp
  rw [← hs]
  ring

lemma as_gaps (n : ℕ) :
    d (n+1) = (-1:ℤ)^n * ∑ j ∈ range (n+1), (n.choose j:ℤ)*
      ((-1:ℤ)^j*((Nat.nth Nat.Prime (j+1):ℤ)-Nat.nth Nat.Prime j)) := by
  rw [reflect_d,pull_row,pow_succ,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [pow_succ]; ring

lemma full_estimate (ho : H2) (k : ℕ) (hk : 1311021 < k) :
    ((k:ℤ)+1)*|4*d (k+1)+4*d (k+2)+d (k+3)| ≤ 4*2^(k+2) := by
  let x := fun j : ℕ => (-1:ℤ)^j*((Nat.nth Nat.Prime (j+1):ℤ)-Nat.nth Nat.Prime j)
  let P := fun j : ℕ => ∑ i ∈ range j,x i
  let R := fun (n : ℕ) (f : ℕ → ℤ) => ∑ j ∈ range (n+1),(n.choose j:ℤ)*f j
  let D := fun (f : ℕ → ℤ) i => f (i+1)-f i
  let U := fun (f : ℕ → ℤ) i => f i+f (i+1)
  have b : (Nat.sqrt (k+3):ℤ)^2 ≤ (k:ℤ)+3 := by
    rw [sq];exact_mod_cast Nat.sqrt_le (k+3)
  have h (i j : ℕ) (hi : i ≤ j) (hj : j ≤ k+3) :
      |P j-P i| ≤ (j:ℤ)-i+Nat.sqrt (k+3) := by
    apply (ho i j hi).trans
    exact add_le_add_right (Int.ofNat_le.mpr (Nat.sqrt_le_sqrt (by omega))) _
  have v := smooth R (fun _ _ => rfl) D (fun _ _ => rfl) k P x
    (fun i => sum_range_succ _ _) _ b h
  have g (n : ℕ) : d (n+1) = (-1:ℤ)^n * R n x := as_gaps n
  have u (n : ℕ) (f : ℕ → ℤ) : R (n+1) f=R n (U f) := pull_row n f
  have t : 4*d (k+1)+4*d (k+2)+d (k+3) = (-1:ℤ)^k*R k (D^[2] x) := by
    have e : 4*R k x-4*R k (U x)+R k (U (U x)) = R k (D^[2] x) := by
      change 4*R k x-4*R k (U x)+R k (U (U x)) = R k (D (D x))
      unfold R
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      dsimp only [D,U]
      ring
    rw [g k,g (k+1),g (k+2),u k,u (k+1),u k,← e,pow_succ _ (k+1),pow_succ _ k]
    ring
  rw [t,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact v

lemma inside_step (n i : ℕ) (hi : 4*i ≤ n) :
    3*(n+1).choose i ≤ 4*n.choose i := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-i by omega)
  rw [mul_assoc,← Nat.choose_mul_succ_eq,mul_assoc]
  rw [mul_left_comm 3,mul_left_comm 4]
  exact Nat.mul_le_mul_left _ (by omega)

lemma block_max (q n : ℕ) (hn : 4*q ≤ n) :
    n.choose q*2^(4*q) ≤ (4*q).choose q * 2^n := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [pow_succ 2 n,← mul_assoc]
    have hs : (n+1).choose q ≤ 2*n.choose q := by
      have := inside_step n q hn
      omega
    apply (Nat.mul_le_mul_right _ hs).trans
    rw [mul_assoc,mul_comm 2]
    exact Nat.mul_le_mul_right _ ih

lemma block_step (q : ℕ) :
    27*(4*(q+1)).choose (q+1) ≤ 256*(4*q).choose q := by
  have he : (4*(q+1)).choose (q+1) = 4*(4*q+3).choose q := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q+1 by omega)
    rw [show 4*(q+1) = 4*q+3+1 by omega,← Nat.add_one_mul_choose_eq]; ring
  rw [he]
  linarith only [inside_step (4*q) q le_rfl, inside_step (4*q+1) q (by omega),
    inside_step (4*q+2) q (by omega)]

lemma geometric (q : ℕ) (hq : 35 ≤ q) :
    2*(4*q+3)^4*(4*q).choose q ≤ 2^(4*q) := by
  induction q,hq using Nat.le_induction with
  | base => rw [Nat.choose_eq_fast_choose]; decide +kernel
  | succ q hq ih =>
    have he : 2*(4*(q+1)+3)^4*256 ≤ 2*(4*q+3)^4*16*27 := by
      have hh : 10*(4*(q+1)+3) ≤ 11*(4*q+3) := by omega
      have hs := Nat.pow_le_pow_left hh 4
      rw [mul_pow,mul_pow] at hs
      linarith only [hs, Nat.zero_le ((4*q+3)^4)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<27)
    calc
      _ = 2*(4*(q+1)+3)^4*(27*(4*(q+1)).choose (q+1)) := by ring
      _ ≤ 2*(4*(q+1)+3)^4*(256*(4*q).choose q) := Nat.mul_le_mul_left _ (block_step q)
      _ = (2*(4*(q+1)+3)^4*256)*(4*q).choose q := by ring
      _ ≤ (2*(4*q+3)^4*16*27)*(4*q).choose q := Nat.mul_le_mul_right _ he
      _ = (16*27)*(2*(4*q+3)^4*(4*q).choose q) := by ring
      _ ≤ (16*27)*2^(4*q) := Nat.mul_le_mul_left _ ih
      _ = 27*2^(4*(q+1)) := by rw [Nat.mul_succ 4 q,pow_add]; ring

lemma high_binom (n : ℕ) (hn : 140 ≤ n) : 2*n^4*n.choose (n/4) ≤ 2^n := by
  let q := n/4
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (4*q))
  rw [mul_assoc (2*n^4),mul_comm (2^n)]
  calc
    _ ≤ 2*(4*q+3)^4 * ((4*q).choose q*2^n) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold q; omega) _))
      (block_max q n (by unfold q; omega))
    _ ≤ 2^(4*q)*2^n := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (geometric q (by unfold q; omega))

lemma count_lb (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i a =>
      if 2 ≤ i ∧ Nat.gcd i (Nat.factorial (i-1)) = 1 then a+1 else a) n
      ≤ Nat.count Nat.Prime n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.count_succ]
    dsimp only
    split
    · rename_i hh
      have hp : Nat.Prime n := by
        have h₂ := hh.1
        by_contra h
        have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
        have hq := Nat.minFac_prime (by omega : n ≠ 1)
        have hu : n.minFac ≤ n-1 := by
          have := hq.two_le
          have : n.minFac < n := by nlinarith
          omega
        have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n)
          (Nat.dvd_factorial (Nat.minFac_pos n) hu)
        rw [hh.2] at hdiv
        exact hq.not_dvd_one hdiv
      rw [if_pos hp]; exact Nat.succ_le_succ ih
    · exact ih.trans (Nat.le_add_right _ _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma early_prime (n : ℕ) (hn : n < 140) :
    Nat.nth Nat.Prime n+Nat.nth Nat.Prime (n/4) ≤ if n < 108 then 730 else 1050 := by
  split
  · have h₁ : Nat.nth Nat.Prime n < 621 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le (show n < 108 by omega) (le_trans (by decide +kernel) (count_lb 621)))
    have h₂ : Nat.nth Nat.Prime (n/4) < 111 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le (show n/4 < 27 by omega) (le_trans (by decide +kernel) (count_lb 111)))
    omega
  · have h₁ : Nat.nth Nat.Prime n < 881 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le hn (le_trans (by decide +kernel) (count_lb 881)))
    have h₂ : Nat.nth Nat.Prime (n/4) < 171 := Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le (show n/4 < 35 by omega) (le_trans (by decide +kernel) (count_lb 171)))
    omega

lemma early_binom (n : ℕ) (hl : 102 ≤ n) (hu : n < 140) :
    n^2 * n.choose (n/4) * (Nat.nth Nat.Prime n+Nat.nth Nat.Prime (n/4)) ≤ 2^n := by
  have h : ∀ i : Fin 38, let t := i.val + 102; t^2 * Nat.fast_choose t (t/4) * (if t < 108 then 730 else 1050) ≤ 2^t := by
    decide +kernel
  have hh := h ⟨n-102, by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hl, ← Nat.choose_eq_fast_choose] at hh
  exact (Nat.mul_le_mul_left _ (early_prime n hu)).trans hh

lemma four_square_le_two_pow (n : ℕ) (h : 8 ≤ n) : 4 * n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- An explicit bound suffices here. Prime indices start at zero. -/
lemma prime_square (n : ℕ) (hn : 8 ≤ n) : Nat.nth Nat.Prime n ≤ n^2 := by
  have hn' : 0 < n := by omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (4 : ℝ) * (n : ℝ)^2 ≤ (2 : ℝ)^n := by
    exact_mod_cast four_square_le_two_pow n hn
  have hlog : Real.log ((n : ℝ)^2) ≤ ((n : ℝ)-2)*Real.log 2 := by
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Real.log_pow] at h
    norm_num at h
    rw [Real.log_pow]
    norm_num
    linarith
  have hsucc : Real.log ((n : ℝ)^2 + 1) ≤ (n : ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  by_contra! h
  have hc : Nat.primeCounting (n^2) ≤ n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact (Nat.monotone_primeCounting' h).trans_eq (Nat.primeCounting'_nth_eq n)
  have bound := (Chebyshev.psi_ge (n^2)).trans
    (Chebyshev.psi_le_primeCounting_mul_log (n^2))
  rw [Nat.cast_pow] at bound
  have hp : 0 ≤ Real.log ((n : ℝ)^2) := by
    apply Real.log_nonneg
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hc' : (Nat.primeCounting (n^2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc
  have hle := (bound.trans (mul_le_mul_of_nonneg_right hc' hp)).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n))
  have hpos : 0 < (n:ℝ)*Real.log 2 := by positivity
  linarith

lemma tail_weight (n : ℕ) (hn : 102 ≤ n) :
    n^2 * n.choose (n/4) * (Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n/4)) ≤ 2^n := by
  by_cases hm : n < 140
  · exact early_binom _ hn hm
  refine le_trans ?_ (high_binom n (by omega))
  have hp := prime_square n (by omega)
  have hq := (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.div_le_self n 4)).trans hp
  calc
    _ ≤ n^2 * n.choose (n/4) * (n^2+n^2) := Nat.mul_le_mul_left _ (Nat.add_le_add hp hq)
    _ = _ := by ring

/-- On the omitted indices each step towards the centre at least triples the weight. -/
lemma geometric_sum (n t : ℕ) (ht : 4*t ≤ n) :
    2*(∑ j ∈ range t, n.choose j) ≤ n.choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : 3*n.choose t ≤ n.choose (t+1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t+1 by omega)
      rw [Nat.choose_succ_right_eq,mul_right_comm,mul_comm _ (n.choose t)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [sum_range_succ,mul_add]
    have := ih (by omega)
    omega

lemma tail_sum (n : ℕ) (t : ℕ) (ht : t ≤ n) :
    (∑ i ∈ range (n+1), if i < t then (n.choose i : ℤ) else 0) =
      ∑ i ∈ range t, (n.choose i : ℤ) := by
  rw [← sum_filter]
  have he : (range (n+1)).filter (fun i => i < t) = range t := by
    ext i; simp; omega
  rw [he]

lemma tail_right (n : ℕ) (t : ℕ) (ht : t ≤ n) :
    (∑ i ∈ range (n+1), if n-i < t then (n.choose i : ℤ) else 0) =
      ∑ i ∈ range t, (n.choose i : ℤ) := by
  rw [← sum_range_reflect,← tail_sum n t ht]
  apply sum_congr rfl
  intro i hi
  have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,Nat.choose_symm h]

lemma sharpen (n : ℕ) (hn : 102 ≤ n) :
    let C := ∑ i ∈ range (n+1),
      if n/4 ≤ i ∧ n/4 ≤ n-i then
        (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
    2*(n:ℤ)^2 * |d n-C| ≤ 2^n := by
  intro C
  let t := n/4
  let p := fun j => (Nat.nth Nat.Prime j:ℤ)
  have ht : t ≤ n := Nat.div_le_self _ _
  have he : |d n-C| ≤ (∑ j ∈ range t, (n.choose j:ℤ))*(p n+p t) := by
    unfold d C
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_add]
    calc
      _ ≤ ∑ i ∈ range (n+1),
            ((if i < t then (n.choose i:ℤ) else 0)*p n +
             (if n-i < t then (n.choose i:ℤ) else 0)*p t) := by
        refine sum_le_sum (fun i hi => ?_)
        by_cases h : t ≤ i ∧ t ≤ n-i
        · rw [if_pos h,sub_self,abs_zero]; unfold p; split_ifs <;> positivity
        · rw [if_neg h,sub_zero,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
            Int.abs_natCast,Int.abs_natCast]
          change (n.choose i:ℤ)*p (n-i) ≤ _
          by_cases hl : i < t
          · rw [if_pos hl]
            refine le_add_of_le_of_nonneg ?_ (by unfold p; split <;> positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            unfold p
            exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le n i)
          · have hr : n-i < t := by omega
            rw [if_neg hl,zero_mul,zero_add,if_pos hr]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            unfold p
            exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime hr.le
      _ = _ := by
        rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,tail_right n t ht,tail_sum n t ht]
  have hs : 2*(∑ j ∈ range t, (n.choose j:ℤ)) ≤ n.choose t := by
    exact_mod_cast geometric_sum n t (by unfold t; omega)
  calc
    _ ≤ 2*(n:ℤ)^2*((∑ j ∈ range t, (n.choose j:ℤ))*(p n+p t)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (n:ℤ)^2*(2*∑ j ∈ range t, (n.choose j:ℤ))*(p n+p t) := by ring
    _ ≤ (n:ℤ)^2*(n.choose t:ℤ)*(p n+p t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by unfold p; positivity)
    _ ≤ 2^n := by unfold p t; exact_mod_cast tail_weight n hn

lemma spend (k : ℕ) (a b c : ℤ)
    (h₁ : 2*((k:ℤ)+1)^2*|d (k+1)-a| ≤ 2^(k+1))
    (h₂ : 2*((k:ℤ)+2)^2*|d (k+2)-b| ≤ 2^(k+2))
    (h₃ : 2*((k:ℤ)+3)^2*|d (k+3)-c| ≤ 2^(k+3))
    (h : ((k:ℤ)+1)*|4*d (k+1)+4*d (k+2)+d (k+3)| ≤ 4*2^(k+2)) :
    (k:ℤ)*|4*a+4*b+c| ≤ 2^(k+4) := by
  have hp (x y : ℤ) (hl : (k:ℤ)+1 ≤ y) :
      2*(k:ℤ)*(k+1)*|x| ≤ 2*y^2*|x| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  replace h₁ := (hp _ _ le_rfl).trans h₁
  replace h₂ := (hp _ _ (by omega)).trans h₂
  replace h₃ := (hp _ _ (by omega)).trans h₃
  have ha : |4*a+4*b+c| ≤ |4*d (k+1)+4*d (k+2)+d (k+3)| +
      (4*|d (k+1)-a|+4*|d (k+2)-b|+|d (k+3)-c|) := by
    rw [abs_le]
    have u := abs_le.mp (le_refl |d (k+1)-a|)
    have v := abs_le.mp (le_refl |d (k+2)-b|)
    have w := abs_le.mp (le_refl |d (k+3)-c|)
    have z := abs_le.mp (le_refl |4*d (k+1)+4*d (k+2)+d (k+3)|)
    constructor <;> linarith only [u,v,w,z]
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<k+1 by positivity)
  rw [pow_succ _ (k+3),pow_succ _ (k+2),pow_succ _ (k+1)]
  rw [pow_succ _ (k+2),pow_succ _ (k+1)] at h₃
  rw [pow_succ _ (k+1)] at h₂ h
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k),
    mul_le_mul_of_nonneg_left ha (show (0:ℤ) ≤ k*(k+1) by positivity)]

theorem main : H1 → H2 → OMA.R_mo_207565_R2_H2_R1.H1 := by
  intro hi ho k hk
  rcases le_or_gt k 1311021 with v|v
  · exact hi k hk v
  have h₁ := sharpen (k+1) (by omega)
  have h₂ := sharpen (k+2) (by omega)
  have h₃ := sharpen (k+3) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at h₁
  rw [Nat.cast_add,Nat.cast_ofNat] at h₂ h₃
  exact spend k _ _ _ h₁ h₂ h₃ (full_estimate ho k v)

end OMA.R_mo_207565_R2_H2_R1_H1_R2
