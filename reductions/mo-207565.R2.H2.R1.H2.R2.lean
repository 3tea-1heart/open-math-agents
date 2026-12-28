import OMAReductions.R_mo_207565_R2_H2_R1

-- Reduction mo-207565.R2.H2.R1.H2.R2 of step mo-207565.R2.H2.R1.H2
-- Credit: @V16-git

/-!
# Two adjacent averages of interpolation errors

Number the primes from zero. At each odd rank i predict p_i from
the ten even ranks at distance 1, 3, 5, 7 or 9 by degree-nine
interpolation. Use zero at negative ranks. The residual e i in H2 is
65536 times the error of this prediction. It vanishes at even ranks.
Z averages this one fixed sequence with nonnegative binomial weights,
without dividing by the row sum. Thus the infinite hypothesis asks
only for a lower bound on two squares. It has no tail correction.

The key identity is factor. The difference between this residual
sequence and 65536*(-1)^(i+1)*p_i is the negative tenth difference of a
positive combination of the even-rank primes. The coefficient bound
for this projection on row k+11 gives an error at most 1/(25*k)
after normalization. Adding two such errors and the cost of the
discarded tails still permits the strict conclusion by overlap.

The unbounded hypothesis and the finite interval are both explicit
premises. In particular this does not prove the prime lower bound.
-/

namespace OMA.R_mo_207565_R2_H2_R1_H2_R2
open Finset OMA.S_mo_207565

/-- The short initial range. -/
def H1 : Prop :=
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n / 4 ≤ i ∧ n / 4 ≤ n - i then
      (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  ∀ k : ℕ, 100 < k → k < 1024 →
    2^(k+4) < (k : ℤ) *
      (4 * (|C (k+1)| - 2 * E (k+1)) + 4 * (|C (k+2)| - 2 * E (k+2)) +
        (|C (k+3)| - 2 * E (k+3)))

/-- The energy of two successive binomial averages of odd-rank residuals. -/
def H2 : Prop :=
  let x := fun i : ℕ =>
    if 9 ≤ i ∧ Even (i-9) then (Nat.nth Nat.Prime (i-9):ℤ) else 0
  let e := fun i : ℕ =>
    (if Odd i then 65536*(Nat.nth Nat.Prime i:ℤ) else 0) -
      (35*x i - 405*x (i+2) + 2268*x (i+4) - 8820*x (i+6) + 39690*x (i+8)
       + 39690*x (i+10) - 8820*x (i+12) + 2268*x (i+14) - 405*x (i+16) + 35*x (i+18))
  let Z := fun n : ℕ => ∑ i ∈ range (n+1), (n.choose i:ℤ)*e i
  ∀ k : ℕ, 1024 ≤ k →
    441*(65536*2^(k+1))^2 ≤ 100*(k:ℤ)^2*(4*(Z (k+1))^2+(Z (k+2))^2)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384371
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

lemma row_bound (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D : (ℕ → ℤ) → (ℕ → ℤ)) (hd : ∀ x i, D x i=x (i+1)-x i)
    (n d : ℕ) (x : ℕ → ℤ) (M : ℤ) (h : ∀ i ≤ n+d, (x i)^2 ≤ M) :
    ((n+d).choose d:ℤ)*(R n (D^[d] x))^2 ≤ (2^(n+d))^2*M := by
  rw [sq (2^(n+d):ℤ),mul_assoc]
  exact (orthogonal R hr D hd _ n d x rfl).trans
    (mul_le_mul_of_nonneg_left (rows R hr _ x M h) (by positivity))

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

lemma geometric (q : ℕ) (hq : 64 ≤ q) :
    4096*(4*q+3)^4*(4*q).choose q ≤ 2^(4*q) := by
  induction q,hq using Nat.le_induction with
  | base => rw [Nat.choose_eq_fast_choose]; decide +kernel
  | succ q hq ih =>
    have he : 4096*(4*(q+1)+3)^4*256 ≤ 4096*(4*q+3)^4*16*27 := by
      have hh : 10*(4*(q+1)+3) ≤ 11*(4*q+3) := by omega
      have hs := Nat.pow_le_pow_left hh 4
      rw [mul_pow,mul_pow] at hs
      linarith only [hs, Nat.zero_le ((4*q+3)^4)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<27)
    calc
      _ = 4096*(4*(q+1)+3)^4*(27*(4*(q+1)).choose (q+1)) := by ring
      _ ≤ 4096*(4*(q+1)+3)^4*(256*(4*q).choose q) := Nat.mul_le_mul_left _ (block_step q)
      _ = (4096*(4*(q+1)+3)^4*256)*(4*q).choose q := by ring
      _ ≤ (4096*(4*q+3)^4*16*27)*(4*q).choose q := Nat.mul_le_mul_right _ he
      _ = (16*27)*(4096*(4*q+3)^4*(4*q).choose q) := by ring
      _ ≤ (16*27)*2^(4*q) := Nat.mul_le_mul_left _ ih
      _ = 27*2^(4*(q+1)) := by rw [Nat.mul_succ 4 q,pow_add]; ring

lemma high_binom (n : ℕ) (hn : 256 ≤ n) : 4096*n^4*n.choose (n/4) ≤ 2^n := by
  let q := n/4
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (4*q))
  rw [mul_assoc (4096*n^4),mul_comm (2^n)]
  calc
    _ ≤ 4096*(4*q+3)^4 * ((4*q).choose q*2^n) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold q; omega) _))
      (block_max q n (by unfold q; omega))
    _ ≤ 2^(4*q)*2^n := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (geometric q (by unfold q; omega))

lemma nth_from_count (m n a : ℕ) (hm : 0 < m) (ha : m ≤ 2^a)
    (hn : n*a+(a+1) < m) : Nat.nth Nat.Prime n ≤ m := by
  by_contra! h
  have hc : Nat.primeCounting m ≤ n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact (Nat.monotone_primeCounting' h).trans_eq (Nat.primeCounting'_nth_eq n)
  have log₁ : Real.log (m:ℝ) ≤ (a:ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast ha)
  have log₂ : Real.log ((m:ℝ)+1) ≤ ((a:ℝ)+1)*Real.log 2 := by
    have hb : m+1 ≤ 2^(a+1) := by rw [pow_succ]; omega
    rw [← Nat.cast_succ a, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hb)
  have lower := (Chebyshev.psi_ge m).trans (Chebyshev.psi_le_primeCounting_mul_log m)
  have hnl : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hu := (lower.trans
    (mul_le_mul_of_nonneg_right (show (Nat.primeCounting m:ℝ) ≤ n by exact_mod_cast hc) hnl)).trans
      (mul_le_mul_of_nonneg_left log₁ (Nat.cast_nonneg n))
  have hz : (n:ℝ)*a+(a+1) < m := by exact_mod_cast hn
  have hv := mul_lt_mul_of_pos_right hz (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  linarith only [hu, hv, log₂]

lemma height (a : ℕ) (ha : 16 ≤ a) : 128*(a+1)^2 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2]
    nlinarith

lemma height_cap (n : ℕ) (hn : 1024 ≤ n) : 24 * Nat.nth Nat.Prime (n+10) ≤ n^2 := by
  let a := n/64
  have ha : 16 ≤ a := by unfold a; omega
  have ht : n < 64*(a+1) := by unfold a; omega
  have hl : 64*a ≤ n := by unfold a; omega
  have hp := nth_from_count (128*(a+1)^2) (n+10) a (by positivity) (height a ha)
    (by nlinarith only [Nat.mul_le_mul_right a ht.le,ha,sq_nonneg a])
  have hc : 24 * Nat.nth Nat.Prime (n+10) ≤ n^2 := by
    nlinarith only [hp,ha,Nat.pow_le_pow_left hl 2,
      Nat.mul_le_mul_right a ha]
  exact hc

lemma fifth (D : (ℕ → ℤ) → (ℕ → ℤ))
    (hd : ∀ f i, D f i = f (i+1)-f i) (x : ℕ → ℤ) (i : ℕ) :
    D^[5] x i = - x i + 5*x (i+1)-10*x (i+2)+10*x (i+3)-5*x (i+4)+x (i+5) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,hd]
  ring

lemma tenth (D : (ℕ → ℤ) → (ℕ → ℤ))
    (hd : ∀ f i, D f i = f (i+1)-f i) (x : ℕ → ℤ) (i : ℕ) :
    D^[10] x i =
      x i - 10*x (i+1) + 45*x (i+2)
      - 120*x (i+3) + 210*x (i+4) - 252*x (i+5)
      + 210*x (i+6) - 120*x (i+7) + 45*x (i+8)
      - 10*x (i+9) + x (i+10) := by
  rw [show 10=5+5 by rfl,Function.iterate_add_apply]
  simp only [fifth D hd]
  ring

set_option maxHeartbeats 1200000 in
lemma factor (D : (ℕ → ℤ) → (ℕ → ℤ))
    (hd : ∀ f i, D f i = f (i+1)-f i)
    (x : ℕ → ℤ)
    (hx : ∀ i, x i = if 9 ≤ i ∧ Even (i-9) then (Nat.nth Nat.Prime (i-9):ℤ) else 0)
    (e : ℕ → ℤ)
    (he : ∀ i, e i =
      (if Odd i then 65536*(Nat.nth Nat.Prime i:ℤ) else 0) -
      (35*x i - 405*x (i+2) + 2268*x (i+4) - 8820*x (i+6) + 39690*x (i+8)
       + 39690*x (i+10) - 8820*x (i+12) + 2268*x (i+14) - 405*x (i+16) + 35*x (i+18)))
    (w : ℕ → ℤ)
    (hw : ∀ i, w i =
      35*x i + 350*x (i+1) + 1520*x (i+2) + 3650*x (i+3) + 5018*x (i+4) +
    3650*x (i+5) + 1520*x (i+6) + 350*x (i+7) + 35*x (i+8)) (i : ℕ) :
    D^[10] w i + e i = -65536*((-1:ℤ)^i*Nat.nth Nat.Prime i) := by
  have mid : x (i+9) = if Even i then (Nat.nth Nat.Prime i:ℤ) else 0 := by
    simp [hx]
  have a : D^[10] w i + e i =
      (if Odd i then 65536*(Nat.nth Nat.Prime i:ℤ) else 0) - 65536*x (i+9) := by
    rw [tenth D hd,he]
    simp only [hw]
    ring
  rw [a,mid]
  rcases Nat.even_or_odd i with h|h
  · rw [if_neg (Nat.not_odd_iff_even.mpr h),if_pos h,h.neg_one_pow]
    ring
  rw [if_pos h,if_neg (Nat.not_even_iff_odd.mpr h),h.neg_one_pow]
  ring

lemma wcap (x : ℕ → ℤ)
    (hx : ∀ i, x i = if 9 ≤ i ∧ Even (i-9) then (Nat.nth Nat.Prime (i-9):ℤ) else 0)
    (w : ℕ → ℤ)
    (hw : ∀ i, w i =
      35*x i + 350*x (i+1) + 1520*x (i+2) + 3650*x (i+3) + 5018*x (i+4) +
    3650*x (i+5) + 1520*x (i+6) + 350*x (i+7) + 35*x (i+8))
    (k i : ℕ) (hi : i ≤ k+11) :
    (w i)^2 ≤ (16128*(Nat.nth Nat.Prime (k+10):ℤ))^2 := by
  have a (j : ℕ) (hj : j ≤ 8) :
      0 ≤ x (i+j) ∧ x (i+j) ≤ (Nat.nth Nat.Prime (k+10):ℤ) := by
    rw [hx]
    split
    · refine ⟨by positivity,?_⟩
      exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : i+j-9 ≤ k+10)
    exact ⟨le_rfl,by positivity⟩
  have z := a 0 (by decide)
  rw [Nat.add_zero] at z
  rw [hw]
  apply pow_le_pow_left₀ _ _ 2
  all_goals
    linarith only [z.1,z.2,
      (a 1 (by decide)).1,(a 1 (by decide)).2,
      (a 2 (by decide)).1,(a 2 (by decide)).2,
      (a 3 (by decide)).1,(a 3 (by decide)).2,
      (a 4 (by decide)).1,(a 4 (by decide)).2,
      (a 5 (by decide)).1,(a 5 (by decide)).2,
      (a 6 (by decide)).1,(a 6 (by decide)).2,
      (a 7 (by decide)).1,(a 7 (by decide)).2,
      (a 8 (by decide)).1,(a 8 (by decide)).2]

lemma approx (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D : (ℕ → ℤ) → (ℕ → ℤ))
    (hd : ∀ f i, D f i = f (i+1)-f i)
    (x : ℕ → ℤ)
    (hx : ∀ i, x i = if 9 ≤ i ∧ Even (i-9) then (Nat.nth Nat.Prime (i-9):ℤ) else 0)
    (e : ℕ → ℤ)
    (he : ∀ i, e i =
      (if Odd i then 65536*(Nat.nth Nat.Prime i:ℤ) else 0) -
      (35*x i - 405*x (i+2) + 2268*x (i+4) - 8820*x (i+6) + 39690*x (i+8)
       + 39690*x (i+10) - 8820*x (i+12) + 2268*x (i+14) - 405*x (i+16) + 35*x (i+18)))
    (w : ℕ → ℤ)
    (hw : ∀ i, w i =
      35*x i + 350*x (i+1) + 1520*x (i+2) + 3650*x (i+3) + 5018*x (i+4) +
    3650*x (i+5) + 1520*x (i+6) + 350*x (i+7) + 35*x (i+8)) (n : ℕ) :
    |R n e| ≤ 65536*|d n| + |R n (D^[10] w)| := by
  have z : R n (D^[10] w) + R n e =
      -65536 * R n (fun i => (-1:ℤ)^i*Nat.nth Nat.Prime i) := by
    rw [hr,hr,hr,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,factor D hd x hx e he w hw]
    ring
  have az := congrArg (fun v : ℤ => |v|) z
  rw [abs_mul,abs_of_neg (by decide : (-65536:ℤ)<0),neg_neg] at az
  rw [reflect_d,← hr n (fun i => (-1:ℤ)^i*Nat.nth Nat.Prime i),abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,← az]
  simpa using abs_sub (R n (D^[10] w)+R n e) (R n (D^[10] w))

lemma tenth_lower (n : ℕ) : (n:ℤ)^10 ≤ 3628800*((n+11).choose 10:ℤ) := by
  have h : n^10 ≤ 3628800*(n+11).choose 10 := by
    calc
      _ ≤ (n+11+1-10)^10 := Nat.pow_le_pow_left (by omega) 10
      _ ≤ (n+11).descFactorial 10 := Nat.pow_sub_le_descFactorial _ _
      _ = (10:ℕ).factorial*(n+11).choose 10 :=
        Nat.descFactorial_eq_factorial_mul_choose _ _
      _ = _ := by rw [show (10:ℕ).factorial = 3628800 by decide]
  exact_mod_cast h

lemma spend (n p z u : ℤ) (hn : 1024 ≤ n) (hp : 0 ≤ p) (hb : 24*p ≤ n^2) (hu : 0 ≤ u)
    (h : n^10*z^2 ≤ 3628800*((u*2048)^2*(16128*p)^2)) :
    25*n*|z| ≤ 65536*u := by
  have v := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg u)
  have w := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) hn 4) (mul_nonneg (sq_nonneg (n^2)) (sq_nonneg u))
  have e : (25*n*|z|)^2 ≤ (65536*u)^2 := by
    apply le_of_mul_le_mul_left _ (show 0<n^8 by
      have : 0<n := by omega
      positivity)
    rw [mul_pow (25*n),sq_abs]
    linarith only [h,v,w,mul_nonneg (sq_nonneg (n^2)) (sq_nonneg u)]
  nlinarith only [e,hu]

lemma budget (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (D : (ℕ → ℤ) → (ℕ → ℤ))
    (hd : ∀ f i, D f i = f (i+1)-f i)
    (x : ℕ → ℤ)
    (hx : ∀ i, x i = if 9 ≤ i ∧ Even (i-9) then (Nat.nth Nat.Prime (i-9):ℤ) else 0)
    (e : ℕ → ℤ)
    (he : ∀ i, e i =
      (if Odd i then 65536*(Nat.nth Nat.Prime i:ℤ) else 0) -
      (35*x i - 405*x (i+2) + 2268*x (i+4) - 8820*x (i+6) + 39690*x (i+8)
       + 39690*x (i+10) - 8820*x (i+12) + 2268*x (i+14) - 405*x (i+16) + 35*x (i+18)))
    (k : ℕ) (hk : 1024 ≤ k) :
    25*(k:ℤ)*|R (k+1) e| ≤ 65536*(25*(k:ℤ)*|d (k+1)|+2^k) := by
  let w := fun i : ℕ =>
    35*x i + 350*x (i+1) + 1520*x (i+2) + 3650*x (i+3) + 5018*x (i+4) +
    3650*x (i+5) + 1520*x (i+6) + 350*x (i+7) + 35*x (i+8)
  have cap (i : ℕ) (hi : i ≤ k+1+10) :=
    wcap x hx w (fun _ => rfl) k i hi
  let z := R (k+1) (D^[10] w)
  have h : (k:ℤ)^10*z^2 ≤
      3628800*((2^k*2048:ℤ)^2*(16128*(Nat.nth Nat.Prime (k+10):ℤ))^2) := by
    have b := row_bound R hr D hd (k+1) 10 w _ cap
    rw [show k+1+10=k+11 by rfl,pow_add 2 k 11] at b
    apply (mul_le_mul_of_nonneg_right (tenth_lower k) (sq_nonneg z)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b (by decide)
  have q := spend k (Nat.nth Nat.Prime (k+10)) z (2^k) (by exact_mod_cast hk) (by positivity)
    (by exact_mod_cast height_cap k hk) (by positivity) h
  have u := mul_le_mul_of_nonneg_left
    (approx R hr D hd x hx e he w (fun _ => rfl) (k+1))
    (show (0:ℤ) ≤ 25*k by positivity)
  unfold z at q
  linarith only [q,u]

lemma tails (n : ℕ) (hn : 1024 ≤ n) :
    1200*(n:ℤ)*(((n+1:ℕ):ℤ)*((n.choose (n/4):ℤ)*(Nat.nth Nat.Prime n:ℤ))) ≤
      2^n := by
  have hp : Nat.nth Nat.Prime n ≤ n^2 :=
    (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right n 10)).trans
      (show Nat.nth Nat.Prime (n+10) ≤ n^2 by have := height_cap n hn; omega)
  have a : 1200*n*((n+1)*(n.choose (n/4)*Nat.nth Nat.Prime n)) ≤ 2^n := by
    calc
      _ ≤ 1200*n*((2*n)*(n.choose (n/4)*n^2)) := by gcongr; omega
      _ = 2400*n^4*n.choose (n/4) := by ring
      _ ≤ 4096*n^4*n.choose (n/4) := by gcongr; decide
      _ ≤ 2^n := high_binom n (by omega)
  exact_mod_cast a

lemma levels (k : ℕ) (x y : ℤ)
    (h : 441*(65536*2^(k+1):ℤ)^2 ≤ 100*(k:ℤ)^2*(4*x^2+y^2)) :
    21*(65536*2^(k+1):ℤ) ≤ 10*(k:ℤ)*(2*|x|+|y|) := by
  by_contra! q
  have s := pow_lt_pow_left₀ q (by positivity) (by decide : (2:ℕ)≠0)
  rw [mul_pow (10*(k:ℤ)),add_sq,mul_pow 2 |x|,sq_abs,sq_abs] at s
  linarith only [s,h,mul_nonneg (sq_nonneg (k:ℤ)) (mul_nonneg (abs_nonneg x) (abs_nonneg y))]

lemma near_pair (R : ℕ → (ℕ → ℤ) → ℤ)
    (hr : ∀ n x, R n x = ∑ j ∈ range (n+1),(n.choose j:ℤ)*x j)
    (x : ℕ → ℤ)
    (hx : ∀ i, x i = if 9 ≤ i ∧ Even (i-9) then (Nat.nth Nat.Prime (i-9):ℤ) else 0)
    (e : ℕ → ℤ)
    (he : ∀ i, e i =
      (if Odd i then 65536*(Nat.nth Nat.Prime i:ℤ) else 0) -
      (35*x i - 405*x (i+2) + 2268*x (i+4) - 8820*x (i+6) + 39690*x (i+8)
       + 39690*x (i+10) - 8820*x (i+12) + 2268*x (i+14) - 405*x (i+16) + 35*x (i+18))) (k : ℕ) (hk : 1024 ≤ k)
    (h : 441*(65536*2^(k+1))^2 ≤
        100*(k:ℤ)^2*(4*(R (k+1) e)^2+(R (k+2) e)^2)) :
    202*(2^(k+1):ℤ) ≤ 100*(k:ℤ)*(2*|d (k+1)|+|d (k+2)|) := by
  let D := fun (f : ℕ → ℤ) i => f (i+1)-f i
  have b := budget R hr D (fun _ _ => rfl) x hx e he
  have b' := b (k+1) (by omega)
  rw [Nat.cast_succ,pow_succ] at b'
  have a := levels k _ _ h
  rw [pow_succ] at a
  rw [pow_succ]
  have u : 25*(k:ℤ)*|R (k+2) e| ≤ 65536*(25*(k:ℤ)*|d (k+2)|+2^k*2) := by
    apply le_of_mul_le_mul_right _ (show 0<(k:ℤ)+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_left b' (Nat.cast_nonneg (α:=ℤ) k),
      show (0:ℤ) ≤ 2^k by positivity]
  linarith only [a,u,b k hk]

lemma deduct (k : ℕ) (hk : 1024 ≤ k) (a b x y : ℤ)
    (hm : 202*(2^(k+1):ℤ) ≤ 100*(k:ℤ)*(2*|d (k+1)|+|d (k+2)|))
    (hu : 1200*((k:ℤ)+1)*a ≤ 2^(k+1))
    (hv : 1200*((k:ℤ)+2)*b ≤ 2^(k+2))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |d (k+1)|-3*a ≤ x) (hy : |d (k+2)|-3*b ≤ y) :
    2^(k+2) ≤ ((k:ℤ)-1)*(2*x+y) := by
  rw [pow_succ 2 (k+1)] at hv ⊢
  have h : 201*(2^(k+1):ℤ) ≤ 100*(k:ℤ)*(2*x+y) := by
    linarith only [ha,hb,hu,hv,hm,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℤ) k),
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℤ) k)]
  apply le_of_mul_le_mul_left _ (show 0<(k:ℤ) by omega)
  linarith only [mul_le_mul_of_nonneg_right h (show 0≤(k:ℤ)-1 by omega),
    mul_nonneg (show 0≤(k:ℤ)-201 by omega) (show (0:ℤ)≤2^(k+1) by positivity)]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376536
lemma overlap (k : ℕ) (hk : 100 < k) (a b c : ℤ)
    (h₁ : 2^(k+2) ≤ ((k:ℤ)-1)*(2*a+b))
    (h₂ : 2^(k+3) ≤ (k:ℤ)*(2*b+c)) :
    2^(k+4) < (k:ℤ)*(4*a+4*b+c) := by
  have h : 0 < 2*a+b :=
    pos_of_mul_pos_right ((by positivity : (0:ℤ) < 2^(k+2)).trans_le h₁) (by omega)
  rw [pow_succ _ (k+2)] at h₂
  rw [pow_succ _ (k+3),pow_succ _ (k+2)]
  linarith only [h₁,h₂,h]

theorem main : H1 → H2 → OMA.R_mo_207565_R2_H2_R1.H2 := by
  intro base energy
  let x := fun i : ℕ =>
    if 9 ≤ i ∧ Even (i-9) then (Nat.nth Nat.Prime (i-9):ℤ) else 0
  let e := fun i : ℕ =>
    (if Odd i then 65536*(Nat.nth Nat.Prime i:ℤ) else 0) -
      (35*x i - 405*x (i+2) + 2268*x (i+4) - 8820*x (i+6) + 39690*x (i+8)
       + 39690*x (i+10) - 8820*x (i+12) + 2268*x (i+14) - 405*x (i+16) + 35*x (i+18))
  let R := fun (n : ℕ) (f : ℕ → ℤ) => ∑ j ∈ range (n+1), (n.choose j:ℤ)*f j
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n/4 ≤ i ∧ n/4 ≤ n-i then
      (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  have cut (n : ℕ) : |d n|-3*E n ≤ |C n|-2*E n := by
    have ht : |d n-C n| ≤ E n := OMA.R_mo_207565_R2_H2_R1.truncate_bound n
    linarith only [ht,abs_sub_abs_le_abs_sub (d n) (C n)]
  let y := fun n => |C n|-2*E n
  have strip (n : ℕ) (hn : 1024 ≤ n) : 1200*(n:ℤ)*E n ≤ 2^n := tails n hn
  have hy (k : ℕ) (hk : 1024 ≤ k) : 2^(k+2) ≤ ((k:ℤ)-1)*(2*y (k+1)+y (k+2)) := by
    have hm := near_pair R (fun _ _ => rfl) x (fun _ => rfl) e (fun _ => rfl)
      k hk (energy k hk)
    have hu := strip (k+1) (by omega)
    have hv := strip (k+2) (by omega)
    push_cast at hu hv
    exact deduct k hk (E (k+1)) (E (k+2)) _ _ hm hu hv (by unfold E; positivity)
      (by unfold E; positivity) (cut _) (cut _)
  intro k hk
  rcases lt_or_ge k 1024 with j|j
  · exact base k hk j
  refine overlap k hk (y (k+1)) (y (k+2)) (y (k+3)) (hy k j) ?_
  have h := hy (k+1) (by omega)
  rw [Nat.cast_succ,add_sub_cancel_right] at h
  exact h

end OMA.R_mo_207565_R2_H2_R1_H2_R2
