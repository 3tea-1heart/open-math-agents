import OMAReductions.R_mo_462058_R2_H2_R1_H2_R1_H2_R1

-- Step mo-462058.R2.H2.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction mo-462058.R2.H2.R1.H2.R1.H2.R1
-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396743

/-!
# Linear translation bounds for signed clusters

Use a symmetric moment representation and a binomial expansion.
The first nonzero moment fixes a sign on the leading homogeneous face.
Absolute bounds on higher degrees leave a positive fraction of this face.
A quadratic change of variable controls the moment order simultaneously
at both ends, independently of the separation of the two ends.
The underlying factorial pairing is due to @MonMothma1ABY.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380000
-/

namespace SignedBand
open Finset
noncomputable section

open Polynomial

def rise : ℕ → Polynomial ℚ
  | 0 => 1
  | n+1 => rise n * (X + C ((n:ℚ)+2))

def weight (k i : ℕ) := rise i * rise (k-i)

lemma rise_value (x i : ℕ) :
    ((x+1).factorial:ℚ) * (rise i).eval (x:ℚ) = (x+i+1).factorial := by
  induction i with
  | zero => simp [rise]
  | succ i ih =>
    rw [rise,eval_mul,← mul_assoc,ih,eval_add,eval_X,eval_C,Nat.factorial_succ (x+(i+1))]
    push_cast
    rw [show x+(i+1)=x+i+1 by omega]
    ring

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k n d : ℕ} {a b : ℕ → ℚ}

def moment (k : ℕ) (a : ℕ → ℚ) (n : ℕ) := ∑ i ∈ range (k+1), a i * (i:ℚ)^n

def skew (k : ℕ) (a : ℕ → ℚ) := ∀ i ≤ k, a (k-i) = -a i

structure Row (k : ℕ) (a : ℕ → ℚ) : Prop where
  flip : skew k a
  ne : ∃ i ≤ k, a i ≠ 0

lemma is_odd (ha : skew k a) (hn : moment k a n ≠ 0)
    (h : ∀ j < n, moment k a j = 0) : Odd n := by
  by_contra he
  have even := Nat.not_odd_iff_even.mp he
  have eq : ∑ i ∈ range (k+1), a i * ((-(i:ℚ))+(k:ℚ))^n = moment k a n := by
    simp only [add_pow,mul_sum,show ∀ i j : ℕ, (-(i:ℚ))^j=(-1:ℚ)^j*(i:ℚ)^j by intros;rw [neg_pow]]
    rw [sum_comm]
    have s (j : ℕ) :
        (∑ i ∈ range (k+1),
          a i * ((-1:ℚ)^j * (i:ℚ)^j * (k:ℚ)^(n-j) * n.choose j)) =
        moment k a j * ((-1:ℚ)^j * (k:ℚ)^(n-j) * n.choose j) := by
      rw [moment,sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simp_rw [s]
    rw [sum_eq_single n]
    · simp [even.neg_one_pow]
    · intro j hj ne
      rw [mem_range] at hj
      rw [h j (by omega),zero_mul]
    simp
  have rev : moment k a n = - moment k a n := by
    conv_lhs => rw [moment,← sum_flip]
    conv_rhs => rw [← eq,← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have t := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [ha i t,Nat.cast_sub t,neg_mul,sub_eq_neg_add]
  exact hn (by linarith)

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}

def box (k l : ℕ) (a b : ℕ → ℚ) (x y : ℕ) :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * (weight k i).eval (x:ℚ) * (weight l j).eval (y:ℚ) *
       (weight (k+l) (i+j)).eval ((x:ℚ)+y)

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}

def signed (k : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ i ≤ k, a i = 0 ∨ a i = 1 ∨ a i = -1

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D p B : ℕ}

def integral (k : ℕ) (a : ℕ → ℚ) := ∀ i ≤ k, ∃ d : ℤ, a i=d
def bounded (k : ℕ) (a : ℕ → ℚ) (B : ℕ) := ∀ i ≤ k, |a i| ≤ (B:ℚ)

lemma isum {f : ℕ → ℚ} (h : integral k f) :
    ∃ d : ℤ, ∑ i ∈ range (k+1), f i=d := by
  induction k with
  | zero => simpa using h 0 le_rfl
  | succ k ih =>
    obtain ⟨z,e⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨t,g⟩ := h (k+1) le_rfl
    exact ⟨z+t,by rw [sum_range_succ,e,g,Int.cast_add]⟩

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D p M x y z : ℕ}

lemma signed_info (ha : signed k a) : integral k a ∧ bounded k a 1 := by
  constructor
  · intro j hj
    rcases ha j hj with h|h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
  intro j hj
  rcases ha j hj with h|h|h <;> simp [h]

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {x y g i j h : ℕ}

def low (x h : ℕ) := (x+2).ascFactorial h
lemma low_pos (x h : ℕ) : 0 < low x h :=
  Nat.ascFactorial_pos (x+1) h

lemma low_eval (x i : ℕ) : (rise i).eval (x:ℚ) = (low x i:ℚ) := by
  apply mul_left_cancel₀ (by positivity : ((x+1).factorial:ℚ) ≠ 0)
  rw [rise_value,low,← Nat.cast_mul,Nat.factorial_mul_ascFactorial,show x+i+1=x+1+i by omega]

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D p M x y z r s h i : ℕ}

def hits (k : ℕ) (a : ℕ → ℚ) (d : ℕ) :=
  ∃ j ≤ 2*d+1, moment k a j ≠ 0

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
open Polynomial

def damp (q : ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => C 2 * (1-C q*X) * damp q (n+1) - damp q n + C 2

lemma damp_deg (q : ℚ) (n : ℕ) : (damp q n).natDegree ≤ n-1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [damp]
  | one => simp [damp]
  | more n hn hs =>
    have g : (C 2 * (1-C q*X)).natDegree ≤ 1 := by
      exact natDegree_mul_le.trans (by
        rw [natDegree_C,zero_add]
        exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp))))
    rw [damp]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans ?_) ?_)) (by simp)) <;> omega

lemma damp_zero (q : ℚ) (n : ℕ) : (damp q n).eval 0 = (n:ℚ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [damp]
  | one => simp [damp]
  | more n hn hs =>
    rw [damp,eval_add,eval_sub,eval_mul,hs,hn]
    simp
    ring

def wave (q t : ℚ) (n : ℕ) := 1 - q*t*(damp q n).eval t

lemma damp_next (q t : ℚ) (n : ℕ) :
    wave q t (n+2) = 2*(1-q*t)*wave q t (n+1) - wave q t n := by
  unfold wave
  rw [damp]
  simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  ring

lemma wave_inv (q t : ℚ) (n : ℕ) :
    (wave q t (n+1)-(1-q*t)*wave q t n)^2 +
      (1-(1-q*t)^2)*(wave q t n)^2 = 1-(1-q*t)^2 := by
  induction n with
  | zero => simp [wave,damp]
  | succ n ih =>
    rw [damp_next]
    linarith only [ih]

lemma damp_bound (q t : ℚ) (n : ℕ) (h : 0 < q*t) (u : q*t < 2) :
    (q*t)^2 * ((damp q n).eval t)^2 ≤ 4 := by
  have hp : 0 < 1-(1-q*t)^2 := by nlinarith [mul_pos h (sub_pos.mpr u)]
  have s := wave_inv q t n
  have v : (wave q t n)^2 ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [s, sq_nonneg (wave q t (n+1)-(1-q*t)*wave q t n)]
  have b : -1 ≤ wave q t n := by nlinarith
  unfold wave at v b
  nlinarith only [v,b]

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
open Polynomial

lemma inv_sq_sum (k : ℕ) : ∑ i ∈ range k, 1/((i:ℚ)+1)^2 ≤ 2 := by
  let f (i : ℕ) : ℚ := 2/((i:ℚ)+1)
  have e (i : ℕ) : 1/((i:ℚ)+1)^2 ≤ f i-f (i+1) := by
    unfold f
    push_cast
    field_simp
    linarith
  apply (sum_le_sum (fun i (_ : i ∈ range k) => e i)).trans
  rw [sum_range_sub']
  exact sub_le_self _ (by unfold f;positivity) |>.trans (by norm_num [f])

lemma no_early {d : ℕ} (p : ℚ[X]) (u : p.natDegree ≤ d)
    (low : ∀ i ≤ d, moment k a i = 0) :
    ∑ i ∈ range (k+1), a i * p.eval (i:ℚ) = 0 := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  rw [← mul_zero (p.coeff j),← low j (by omega),moment,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma square_tail (n k : ℕ) :
    ∑ i ∈ range k, ((damp (2/((k:ℚ)+1)) n).eval ((i:ℚ)+1))^2 ≤
      ((k:ℚ)+1)^2*2 := by
  let q : ℚ := 2/((k:ℚ)+1)
  apply le_trans _ (mul_le_mul_of_nonneg_left (inv_sq_sum k)
    (by positivity : 0 ≤ ((k:ℚ)+1)^2))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have t : (i:ℚ) < k := by exact_mod_cast mem_range.mp hi
  have v : q*((i:ℚ)+1) < 2 := by
    rw [show q=2/((k:ℚ)+1) by rfl,div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have u := damp_bound q ((i:ℚ)+1) n (by unfold q;positivity) v
  unfold q at u
  field_simp at u ⊢
  linarith

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
open Polynomial
variable {D : ℕ}

def depth (D : ℕ) := Nat.sqrt (2*(D+1))

lemma depth_amount (hk : k ≤ D) :
    ((k:ℚ)+1)^2 * 2 < (((depth D+1:ℕ):ℚ)^2)^2 := by
  have t : 2*((k:ℚ)+1) < ((depth D+1:ℕ):ℚ)^2 := by
    exact_mod_cast lt_of_le_of_lt (by omega : 2*(k+1) ≤ 2*(D+1)) (Nat.lt_succ_sqrt' _)
  nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 2*((k:ℚ)+1)) t]

/-- A nonzero leading entry at least as large as every other entry in
    absolute value forces a low-order nonvanishing power sum. -/
theorem peak_hits (hk : k ≤ D) (ne : a 0 ≠ 0) (g : ∀ i ≤ k, |a i| ≤ |a 0|) :
    hits k a (depth D) := by
  let q := 2/((k:ℚ)+1)
  let n := depth D+1
  let P := damp q n
  let F (i : ℕ) := a i * (P.eval (i:ℚ))^2
  have h : ∑ i ∈ range k, |F (i+1)| < |F 0| := by
    have e : |F 0| = |a 0| * (((n:ℚ)^2)^2) := by
      simp only [F,P,Nat.cast_zero,damp_zero,abs_mul,abs_of_nonneg (sq_nonneg ((n:ℚ)^2))]
    rw [e]
    have v := lt_of_le_of_lt (square_tail n k) (depth_amount hk)
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left v (abs_pos.mpr ne))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have t := g (i+1) (mem_range.mp hi)
    simp only [F,abs_mul,abs_of_nonneg (sq_nonneg (P.eval ((i:ℚ)+1))),Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right t (sq_nonneg _)
  by_contra miss
  unfold hits at miss
  push Not at miss
  have deg : (P^2).natDegree ≤ 2*depth D+1 := by
    rw [natDegree_pow]
    have z : P.natDegree ≤ depth D := damp_deg q n
    omega
  have t : ∑ i ∈ range (k+1), F i = 0 := by
    simpa only [F,eval_pow] using no_early (P^2) deg miss
  rw [sum_range_succ'] at t
  have w := abs_sum_le_sum_abs (fun i => F (i+1)) (range k)
  rw [eq_neg_of_add_eq_zero_left t, abs_neg] at w
  exact h.not_ge w

lemma signed_peak (ha : signed k a) (ne : a 0 ≠ 0) : |a 0| = 1 := by
  rcases ha 0 (Nat.zero_le _) with t|t|t
  · exact (ne t).elim
  · simp [t]
  · simp [t]

lemma signed_hits (hk : k ≤ D) (ha : signed k a) (ne : a 0 ≠ 0) :
    hits k a (depth D) := by
  apply peak_hits hk ne
  intro i hi
  rw [signed_peak ha ne]
  simpa using (signed_info ha).2 i hi

end
end SignedBand

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

/-- Normalized moments for the even density proportional to (1-s²)^(x+1).
    Only their elementary recurrence is used. -/
def mu (x : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | r+2 => mu x r * ((r:ℚ)+1) / (2*(x:ℚ)+5+r)

lemma mu_rec (x r : ℕ) :
    (2*(x:ℚ)+5+r)*mu x (r+2) = ((r:ℚ)+1)*mu x r := by
  rw [mu]
  field_simp

lemma mu_even (x r : ℕ) : 0 < mu x (2*r) := by
  induction r with
  | zero => norm_num [mu]
  | succ r ih =>
    rw [show 2*(r+1)=2*r+2 by omega,mu]
    positivity

lemma mu_odd (x r : ℕ) : mu x (2*r+1) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1)+1=(2*r+1)+2 by omega,mu,ih]
    simp

lemma mu_nn (x r : ℕ) : 0 ≤ mu x r := by
  rcases Nat.even_or_odd r with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [←two_mul]; exact (mu_even x i).le
  · rw [mu_odd]

lemma mu_flip (x r : ℕ) : mu x r = (-1:ℚ)^r * mu x r := by
  rcases Nat.even_or_odd r with h|⟨i,rfl⟩
  · rw [h.neg_one_pow,one_mul]
  · rw [mu_odd,mul_zero]

/-- Evaluation of (1-s)^a (1+s)^b s^r under the same functional. -/
def kernel (x : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, 0, r => mu x r
  | 0, b+1, r => kernel x 0 b r + kernel x 0 b (r+1)
  | a+1, b, r => kernel x a b r - kernel x a b (r+1)
termination_by a b _ => a+b

lemma rise (x a b r : ℕ) :
    kernel x a (b+1) r = kernel x a b r + kernel x a b (r+1) := by
  induction a generalizing r with
  | zero => rw [kernel]
  | succ a ih =>
    rw [kernel,kernel,kernel,ih,ih]
    ring

lemma fall (x a b r : ℕ) :
    kernel x (a+1) b r = kernel x a b r - kernel x a b (r+1) := by rw [kernel]

lemma mirror (x a b r : ℕ) : kernel x a b r = (-1:ℚ)^r * kernel x b a r := by
  induction a generalizing r with
  | zero =>
    induction b generalizing r with
    | zero => rw [kernel];exact mu_flip x r
    | succ b ih =>
      rw [rise,fall,ih r,ih (r+1),pow_succ]
      ring
  | succ a ih =>
    rw [fall,rise,ih r,ih (r+1),pow_succ]
    ring

lemma stein (x a b r : ℕ) :
    (2*(x:ℚ)+5+a+b+r)*kernel x a b (r+2) =
      ((r:ℚ)+1)*kernel x a b r + ((b:ℚ)-a)*kernel x a b (r+1) := by
  induction a generalizing r with
  | zero =>
    induction b generalizing r with
    | zero => simpa [kernel] using mu_rec x r
    | succ b ih =>
      rw [rise,rise,rise]
      push_cast
      have u := ih (r+1)
      push_cast at u
      linear_combination ih r + u
  | succ a ih =>
    rw [fall,fall,fall]
    push_cast
    have u := ih (r+1)
    push_cast at u
    linear_combination ih r - u

lemma mean (x a b : ℕ) :
    (2*(x:ℚ)+4+a+b)*kernel x a b 1 = ((b:ℚ)-a)*kernel x a b 0 := by
  induction a with
  | zero =>
    induction b with
    | zero => simp [kernel,mu]
    | succ b ih =>
      rw [rise,rise]
      push_cast
      linear_combination ih + stein x 0 b 0
  | succ a ih =>
    rw [fall,fall]
    push_cast
    linear_combination ih - stein x a b 0

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

def mass (x a : ℕ) : ℚ := low x a
def denom (x k : ℕ) := mass (2*x+2) k

lemma mass_step (x a : ℕ) : mass x (a+1) = ((x:ℚ)+2+a)*mass x a := by
  simp only [mass,low,Nat.ascFactorial_succ]
  push_cast
  ring

lemma denom_step (x k : ℕ) : denom x (k+1) = (2*(x:ℚ)+4+k)*denom x k := by
  rw [denom,denom,mass_step]
  push_cast
  ring

lemma denom_pos (x k : ℕ) : 0 < denom x k := by
  unfold denom mass
  exact_mod_cast low_pos _ _

lemma normalize (x a b : ℕ) : denom x (a+b)*kernel x a b 0 =
    2^(a+b)*mass x a*mass x b := by
  induction a with
  | zero =>
    induction b with
    | zero => simp [kernel,mu,denom,mass,low]
    | succ b ih =>
      rw [Nat.zero_add] at ih
      rw [Nat.zero_add,denom_step,rise,mass_step x b,pow_succ]
      have h := mean x 0 b
      push_cast at h
      linear_combination denom x b * h + 2*((x:ℚ)+2+b)*ih
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,denom_step,fall,mass_step x a,pow_succ]
    push_cast
    linear_combination (-denom x (a+b)) * mean x a b + 2*((x:ℚ)+2+a)*ih

def multiplier (x k : ℕ) := (2:ℚ)^k / denom x k

lemma kernel_weight (x : ℕ) (hi : i ≤ k) :
    kernel x i (k-i) 0 = multiplier x k * (weight k i).eval (x:ℚ) := by
  have t := normalize x i (k-i)
  rw [Nat.add_sub_of_le hi] at t
  rw [multiplier,weight,Polynomial.eval_mul,low_eval,low_eval]
  change _ = _ * (mass x i * mass x (k-i))
  field_simp [ne_of_gt (denom_pos x k)]
  linear_combination t

lemma binomial_step (n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range (n+1+1), ((n+1).choose i:ℚ)*f i) =
    (∑ i ∈ range (n+1), (n.choose i:ℚ)*f i) +
    ∑ i ∈ range (n+1), (n.choose i:ℚ)*f (i+1) := by
  rw [sum_range_succ',sum_range_succ' (n:=n) (f:=fun i => (n.choose i:ℚ)*f i)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  have z : (∑ i ∈ range (n+1), (n.choose (i+1):ℚ)*f (i+1)) =
      ∑ i ∈ range n, (n.choose (i+1):ℚ)*f (i+1) := by
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n < n+1)]
    simp
  rw [z]
  ring

lemma kernel_sum (x a b n h : ℕ) :
    kernel x a (b+n) h =
    ∑ i ∈ range (n+1), (n.choose i:ℚ)*kernel x a b (h+i) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,rise,ih,ih,binomial_step]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show h+1+i=h+(i+1) by omega]

lemma expand_suffix (x w a b h : ℕ) :
    kernel x (w+a) b h =
      ∑ i ∈ range (a+1), (a.choose i:ℚ) * ((-2:ℚ)^i * kernel x w (a+b-i) (h+i)) := by
  induction a generalizing b h with
  | zero => simp
  | succ a ih =>
    rw [←Nat.add_assoc,show kernel x (w+a+1) b h = kernel x (w+a) (b+1) h - 2*kernel x (w+a) b (h+1) by
      rw [fall,rise]; ring]
    rw [ih,ih,binomial_step,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [show a+(b+1)=a+1+b by omega,show a+1+b-(i+1)=a+b-i by omega,
      show h+1+i=h+(i+1) by omega,pow_succ]
    ring

lemma kernel_expand (x a b h : ℕ) :
    kernel x a b h =
      ∑ i ∈ range (a+1), (a.choose i:ℚ) * ((-2:ℚ)^i * kernel x 0 (a+b-i) (h+i)) := by
  simpa only [zero_add] using expand_suffix x 0 a b h

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

abbrev S (x n r : ℕ) := kernel x 0 n r

variable {q : ℚ}

structure Quiet (x L : ℕ) (q : ℚ) : Prop where
  pos : 0 < q
  scale : (L:ℚ)+1 ≤ q*(2*(x:ℚ)+5)

lemma Quiet.mono {L : ℕ} (u : Quiet x L q) (e : n ≤ L) : Quiet x n q :=
  ⟨u.pos,(by gcongr : (n:ℚ)+1 ≤ (L:ℚ)+1).trans u.scale⟩

lemma S_step (x n r : ℕ) : S x (n+1) r = S x n r + S x n (r+1) := rise _ _ _ _

lemma S_expand (x n r : ℕ) :
    S x n r = ∑ i ∈ range (n+1), (n.choose i:ℚ)*mu x (r+i) := by
  simpa only [zero_add,kernel] using kernel_sum x 0 0 n r

lemma S_nn (x n r : ℕ) : 0 ≤ S x n r := by
  rw [S_expand]
  exact sum_nonneg fun i _ => mul_nonneg (by positivity) (mu_nn _ _)

lemma S_mono (h : i ≤ j) (x r : ℕ) : S x i r ≤ S x j r := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [S_step]
    exact ih.trans (le_add_of_nonneg_right (S_nn _ _ _))

lemma S_pos (x r : ℕ) (hn : 0 < n) : 0 < S x n r := by
  apply lt_of_lt_of_le _ (S_mono hn x r)
  rw [S_step]
  simp only [S,kernel]
  rcases Nat.even_or_odd r with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [←two_mul,mu_odd,add_zero];exact mu_even _ _
  rw [mu_odd,zero_add,show 2*i+1+1=2*(i+1) by omega]
  exact mu_even _ _

lemma mu_small (u : Quiet x r q) : mu x (r+2) ≤ q*mu x r := by
  have p := u.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(x:ℚ)+5+r)
  rw [mu_rec]
  calc
    _ ≤ q*(2*(x:ℚ)+5+r)*mu x r :=
      mul_le_mul_of_nonneg_right (u.scale.trans
        (mul_le_mul_of_nonneg_left (by simp) p.le)) (mu_nn _ _)
    _ = _ := by ring

lemma S_small (u : Quiet x (n+r) q) : S x n (r+2) ≤ q*S x n r := by
  rw [S_expand,S_expand,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show r+2+i=r+i+2 by omega,mul_left_comm q]
  exact mul_le_mul_of_nonneg_left (mu_small (u.mono (by omega))) (by positivity)

lemma S_slope (h : i ≤ n) (x r : ℕ) :
    S x n r ≤ S x i r + ((n:ℚ)-i)*S x n (r+1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [S_step]
    push_cast
    have v := S_mono (Nat.le_succ n) x (r+1)
    have w : (0:ℚ) ≤ (n:ℚ)+1-i := by
      have u : (i:ℚ) ≤ n := by exact_mod_cast h
      linarith
    nlinarith [mul_le_mul_of_nonneg_left v w]

lemma S_first (hn : 0 < n) (x r : ℕ) :
    S x n r ≤ mu x r + (n:ℚ)*S x (n-1) (r+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [S_step,Nat.succ_sub_one]
  have h := S_slope (Nat.zero_le n) x r
  simp only [S,kernel, Nat.cast_zero,sub_zero] at h
  push_cast
  unfold S
  linarith

lemma S_reverse (h : i ≤ n) (x r : ℕ) :
    S x i r + ((n:ℚ)-i)*S x i (r+1) ≤ S x n r := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [S_step x n]
    push_cast
    linarith [S_mono h x (r+1)]

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {q : ℚ}

lemma S_long (u : Quiet x (n+r) q) (size : (N:ℚ)^2*q ≤ 1) (hn : N ≤ n) :
    (N:ℚ)*S x (n-1) (r+1) ≤ 2*S x n r := by
  by_cases z : N=0
  · rw [z,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (S_nn _ _ _)
  have f : (n:ℚ)-((n-N:ℕ):ℚ) = (N:ℚ) := by rw [Nat.cast_sub hn];ring
  have v := S_reverse (Nat.sub_le n N) x r
  rw [f] at v
  have h₁ : (N:ℚ)*S x (n-N) (r+1) ≤ S x n r :=
    (le_add_of_nonneg_left (S_nn _ _ _)).trans v
  have d : ((n-1:ℕ):ℚ)-((n-N:ℕ):ℚ) ≤ (N:ℚ) := by
    have le : ((n-1:ℕ):ℚ) ≤ (n:ℚ) := by exact_mod_cast Nat.sub_le n 1
    linarith
  have h₂ : S x (n-1) (r+1) ≤ S x (n-N) (r+1) + (N:ℚ)* (q*S x n r) := by
    apply (S_slope (show n-N ≤ n-1 by omega) x (r+1)).trans
    apply add_le_add_right
    exact mul_le_mul d ((S_mono (Nat.sub_le n 1) x (r+2)).trans (S_small u))
      (S_nn _ _ _) (by positivity)
  have h₃ : (N:ℚ)*((N:ℚ)*(q*S x n r)) ≤ S x n r := by
    nlinarith [mul_le_mul_of_nonneg_right size (S_nn x n r)]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℚ) N)]

lemma S_fast (u : Quiet x (n+r) q) (size : (N:ℚ)^2*q ≤ 1) (hn : 0 < n)
    (mode : N ≤ n ∨ Even r) :
    (N:ℚ)*S x (n-1) (r+1) ≤ 2*S x n r := by
  rcases le_or_gt N n with h|h
  · exact S_long u size h
  obtain ⟨j,hj⟩ := mode.resolve_left (by omega)
  have zz : mu x (r+1) = 0 := by rw [hj,←two_mul,mu_odd]
  have v := S_first hn x (r+1)
  rw [zz,zero_add] at v
  have t := (S_mono (Nat.sub_le n 1) x (r+2)).trans (S_small u)
  have b : S x (n-1) (r+1) ≤ (N:ℚ)*(q*S x n r) :=
    (S_mono (Nat.sub_le n 1) x _).trans (v.trans (mul_le_mul (by exact_mod_cast h.le) t
      (S_nn _ _ _) (by positivity)))
  have f : (N:ℚ)*(N*(q*S x n r)) ≤ S x n r := by
    nlinarith [mul_le_mul_of_nonneg_right size (S_nn x n r)]
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℚ) N), S_nn x n r]

def chunk (x k a h : ℕ) := (2:ℚ)^a * S x (k-a) (h+a)

lemma chunk_nn (x k a h : ℕ) : 0 ≤ chunk x k a h :=
  mul_nonneg (by positivity) (S_nn _ _ _)

lemma chunk_pos (x h : ℕ) (u : a < k) : 0 < chunk x k a h :=
  mul_pos (by positivity) (S_pos _ _ (by omega))

lemma chunk_tame (x h : ℕ) (u : a ≤ b) (v : b ≤ k) :
    chunk x k b h ≤ 2^(b-a)*chunk x k a h := by
  induction b, u using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show b+1-a=(b-a)+1 by omega,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
    unfold chunk
    rw [pow_succ',mul_assoc,←Nat.add_assoc,show k-b=k-(b+1)+1 by omega,S_step]
    gcongr
    exact le_add_of_nonneg_left (S_nn _ _ _)

lemma chunk_fast (u : Quiet x (k+h) q) (size : (N:ℚ)^2*q ≤ 1) (ha : a < k)
    (mode : N ≤ k-a ∨ Even (h+a)) :
    (N:ℚ)*chunk x k (a+1) h ≤ 4*chunk x k a h := by
  have r : Quiet x (k-a+(h+a)) q := u.mono (by omega)
  have t := S_fast r size (by omega) mode
  unfold chunk
  rw [pow_succ,←Nat.add_assoc,show k-(a+1)=k-a-1 by omega]
  linarith [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (2:ℚ)^(a+1)), 
    mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (2:ℚ)^a)]

lemma chunk_head (x : ℕ) (hk : 0 < k) (odd : Odd h) :
    chunk x k 0 h ≤ (k:ℚ)*chunk x k 1 h := by
  obtain ⟨j,hj⟩ := odd
  have t := S_first hk x h
  have zz : mu x h = 0 := by rw [hj,mu_odd]
  rw [zz,zero_add] at t
  simp only [chunk,Nat.sub_zero,pow_zero,one_mul,Nat.add_zero,pow_one]
  nlinarith [S_nn x k h]

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

def bin (n a : ℕ) : ℚ := (-1:ℚ)^a * n.choose a

def selector (n : ℕ) : ℚ := 1-(-1:ℚ)^n

lemma selected (h : Odd n) : selector n = 2 := by rw [selector,h.neg_one_pow];norm_num
lemma rejected (h : Even n) : selector n = 0 := by rw [selector,h.neg_one_pow,sub_self]

lemma select_nn (n : ℕ) : 0 ≤ selector n := by
  rcases Nat.even_or_odd n with e|e
  · rw [rejected e]
  rw [selected e];norm_num

lemma select_mu (x a b : ℕ) :
    selector a * mu x (a+b) = selector b * mu x (a+b) := by
  have t := mu_flip x (a+b)
  rw [pow_add] at t
  have c : (-1:ℚ)^b*(-1:ℚ)^b = 1 := by rw [←mul_pow];norm_num
  have d : (-1:ℚ)^b * mu x (a+b) = (-1:ℚ)^a * mu x (a+b) := by
    conv_lhs => rw [t]
    linear_combination (-1:ℚ)^a * mu x (a+b) * c
  unfold selector
  linarith

def pair (z k l b d : ℕ) : ℚ :=
  (2:ℚ)^b * ∑ r ∈ range (k-b+1), ((k-b).choose r:ℚ) * selector (b+r) *
    chunk z l d (b+r)

lemma pair_nn (z k l b d : ℕ) : 0 ≤ pair z k l b d := by
  unfold pair
  exact mul_nonneg (by positivity) (sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (by positivity) (select_nn _)) (chunk_nn _ _ _ _))

lemma pair_symm (z k l b d : ℕ) : pair z k l b d = pair z l k d b := by
  simp only [pair,chunk,S_expand,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [show b+r+d+s = (b+r)+(d+s) by omega,show d+s+b+r=(b+r)+(d+s) by omega]
  linear_combination (2:ℚ)^b * (2:ℚ)^d * ((k-b).choose r:ℚ) * ((l-d).choose s:ℚ) *
    select_mu z (b+r) (d+s)

lemma chunk_odd_pos (z : ℕ) (u : d < l ∨ Odd d) (h : Odd r) :
    0 < chunk z l d r := by
  rcases u with e|e
  · exact chunk_pos _ _ e
  have t : Even (r+d) := h.add_odd e
  obtain ⟨j,hj⟩ := t
  have p := S_mono (Nat.zero_le (l-d)) z (r+d)
  rw [hj,←two_mul] at p
  have u : 0 < S z 0 (2*j) := by rw [S,kernel]; exact mu_even _ _
  rw [chunk,hj,←two_mul]
  exact mul_pos (by positivity) (u.trans_le p)

lemma pair_pos (z : ℕ) (u : b < k ∨ Odd b) (v : d < l ∨ Odd d) :
    0 < pair z k l b d := by
  have ex : ∃ r, r ≤ k-b ∧ Odd (b+r) := by
    rcases Nat.even_or_odd b with h|h
    · have a := u.resolve_right (Nat.not_odd_iff_even.mpr h)
      exact ⟨1,by omega,h.add_odd odd_one⟩
    exact ⟨0,Nat.zero_le _,by simpa using h⟩
  obtain ⟨r,hr,odd⟩ := ex
  apply mul_pos (by positivity)
  refine sum_pos' (fun s _ =>
    mul_nonneg (mul_nonneg (by positivity) (select_nn _)) (chunk_nn _ _ _ _)) ?_
  exact ⟨r,mem_range.mpr (by omega),mul_pos
    (mul_pos (by exact_mod_cast Nat.choose_pos hr) (by rw [selected odd];norm_num))
    (chunk_odd_pos _ v odd)⟩

lemma kernel_basis (x h : ℕ) (hi : i ≤ k) (hm : i ≤ m) :
    kernel x i (k-i) h = ∑ a ∈ range (m+1), bin i a * chunk x k a h := by
  rw [kernel_expand,Nat.add_sub_of_le hi]
  have sub : range (i+1) ⊆ range (m+1) := range_mono (by omega)
  rw [←sum_subset sub (f:=fun a => bin i a * chunk x k a h)]
  · refine sum_congr rfl fun a _ => ?_
    rw [bin,chunk,neg_pow]
    unfold S
    ring
  intro a ha na
  rw [bin,Nat.choose_eq_zero_of_lt (by simp only [mem_range] at na;omega)]
  simp

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

def gap (z k l i j : ℕ) : ℚ :=
  kernel z (i+j) (k+l-(i+j)) 0 - kernel z (i+(l-j)) (k+l-(i+(l-j))) 0

def side (z k l b j : ℕ) : ℚ :=
  (2:ℚ)^b * (kernel z j (l-j+(k-b)) b - kernel z (l-j) (j+(k-b)) b)

lemma side_basis (z k b : ℕ) (hj : j ≤ l) (hn : j ≤ n) :
    side z k l b j = ∑ d ∈ range (n+1), bin j d * pair z k l b d := by
  rw [side,kernel_sum,kernel_sum,←sum_sub_distrib,mul_sum]
  simp only [pair,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mirror z (l-j) j,kernel_basis z (b+r) hj hn]
  simp only [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold selector
  ring

lemma gap_shift (z : ℕ) (hi : i ≤ k) (hj : j ≤ l) :
    kernel z (i+j) (k+l-(i+j)) 0 =
      ∑ b ∈ range (i+1), bin i b *
        ((2:ℚ)^b * kernel z j (l-j+(k-b)) b) := by
  rw [Nat.add_comm i j,expand_suffix]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  rw [show i+(k+l-(j+i))-b=l-j+(k-b) by omega,Nat.zero_add,bin,neg_pow]
  ring

lemma gap_basis (z : ℕ) (hi : i ≤ k) (hj : j ≤ l) (hm : i ≤ m) (hn : j ≤ n) :
    gap z k l i j = ∑ b ∈ range (m+1), ∑ d ∈ range (n+1), bin i b *
      (bin j d * pair z k l b d) := by
  rw [gap,gap_shift z hi hj,gap_shift z hi (Nat.sub_le l j),show l-(l-j)=j by omega,
    ←sum_sub_distrib]
  have sub : range (i+1) ⊆ range (m+1) := range_mono (by omega)
  rw [←sum_subset sub (f:=fun b => ∑ d ∈ range (n+1),
      bin i b * (bin j d * pair z k l b d))]
  · refine sum_congr rfl fun b _ => ?_
    rw [←mul_sum,←side_basis z k b hj hn,side]
    ring
  intro b _ nb
  rw [bin,Nat.choose_eq_zero_of_lt (by simp only [mem_range] at nb;omega)]
  simp

lemma kernel_flip (x : ℕ) (hi : i ≤ k) :
    kernel x (k-i) (k-(k-i)) 0 = kernel x i (k-i) 0 := by
  rw [show k-(k-i)=i by omega]
  simpa using mirror x (k-i) i 0

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

open Polynomial
variable {f g : ℕ → ℚ}

abbrev Place := ℕ × ℕ
def table (n : ℕ) := (range (n+1)) ×ˢ (range (n+1))
def grade (p : Place) := p.1 + p.2
def amplitude (n : ℕ) (f : ℕ → ℚ) (p : Place) : ℚ :=
  ∑ i ∈ range (n+1), f i * bin i p.1 * bin i p.2

lemma table_mem {p : Place} : p ∈ table n ↔ p.1 ≤ n ∧ p.2 ≤ n := by
  simp [table]

lemma first_moment (h : f 0 ≠ 0) (n : ℕ) :
    ∃ d ≤ n, moment n f d ≠ 0 ∧ ∀ j < d, moment n f j = 0 := by
  have t : ∃ d, d ≤ n ∧ moment n f d ≠ 0 := by
    by_contra! h₁
    have z := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f:=fun i : Fin (n+1) => (i.val:ℚ)) (v:=fun i => f i.val)
      (by intro i j e; exact Fin.ext (Nat.cast_injective (R:=ℚ) e))
      (fun i => by
        have m := h₁ i.val (Nat.le_of_lt_succ i.isLt)
        rw [moment,← Fin.sum_univ_eq_sum_range] at m
        exact m)
    exact h (congrFun z ⟨0,by omega⟩)
  obtain ⟨bd,ne⟩ := Nat.find_spec t
  refine ⟨_,bd,ne,fun j hj => ?_⟩
  by_contra bad
  exact Nat.find_min t hj ⟨by omega,bad⟩

lemma grade_identity (p : Place) (low : ∀ j < grade p, moment n f j = 0) :
    ((p.1.factorial:ℚ)*p.2.factorial) * amplitude n f p =
      (-1:ℚ)^(grade p) * moment n f (grade p) := by
  let P := descPochhammer ℚ p.1 * descPochhammer ℚ p.2
  have mon : P.Monic := (monic_descPochhammer ℚ _).mul (monic_descPochhammer ℚ _)
  have deg : P.natDegree = grade p := by
    unfold P
    rw [natDegree_mul (monic_descPochhammer ℚ _).ne_zero
      (monic_descPochhammer ℚ _).ne_zero,descPochhammer_natDegree,descPochhammer_natDegree]
    rfl
  have t : ∑ i ∈ range (n+1), f i * P.eval (i:ℚ) = moment n f (grade p) := by
    simp only [eval_eq_sum_range,mul_sum]
    rw [sum_comm]
    have eq (j : ℕ) :
        (∑ i ∈ range (n+1), f i * (P.coeff j*(i:ℚ)^j)) = P.coeff j * moment n f j := by
      rw [moment,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [eq]
    rw [deg,sum_range_succ,sum_eq_zero (fun j hj => by rw [low j (mem_range.mp hj),mul_zero]),
      ←deg,mon.coeff_natDegree,zero_add,one_mul]
  rw [←t,amplitude,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [P,eval_mul,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,bin,grade,pow_add]
  ring

lemma integral_amp (s : signed n f) (p : Place) : ∃ d : ℤ, amplitude n f p=d := by
  apply isum
  intro i hi
  have v : ∃ t : ℤ, f i = t := by
    rcases s i hi with a|a|a
    · exact ⟨0,by simp [a]⟩
    · exact ⟨1,by simp [a]⟩
    exact ⟨-1,by simp [a]⟩
  obtain ⟨t,ht⟩ := v
  refine ⟨t*((-1:ℤ)^p.1*i.choose p.1)*((-1:ℤ)^p.2*i.choose p.2),?_⟩
  simp [bin,ht]

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {f g : ℕ → ℚ} {σ : ℚ}

structure Profile (n : ℕ) (f : ℕ → ℚ) (d : ℕ) (σ : ℚ) : Prop where
  sign : σ=1 ∨ σ= -1
  letters : signed n f
  bd : d ≤ n
  leading : 0 < σ*((-1:ℚ)^d * moment n f d)
  under : ∀ j < d, moment n f j = 0

def major (n : ℕ) (f : ℕ → ℚ) (d : ℕ) (σ : ℚ) (p : Place) :=
  if grade p = d then σ*amplitude n f p else 0

def minor (n : ℕ) (f : ℕ → ℚ) (d : ℕ) (σ : ℚ) (p : Place) :=
  σ*amplitude n f p - major n f d σ p

lemma pick_profile (s : signed n f) (h : f 0 ≠ 0) :
    ∃ d σ, Profile n f d σ := by
  obtain ⟨j,b,t,v⟩ := first_moment h n
  rcases lt_or_gt_of_ne (mul_ne_zero (show (-1:ℚ)^j ≠ 0 by positivity) t) with u|u
  · exact ⟨j,-1,Or.inr rfl,s,b,by linarith,v⟩
  exact ⟨j,1,Or.inl rfl,s,b,by linarith,v⟩

namespace Profile
variable {p : Place}

lemma odd (a : Profile n f d σ) (s : skew n f) : Odd d := by
  apply is_odd s _ a.under
  intro e
  have t := a.leading
  rw [e,mul_zero,mul_zero] at t
  exact lt_irrefl _ t

lemma major_one (a : Profile n f d σ) (h : grade p = d) : 1 ≤ major n f d σ p := by
  subst d
  rw [major,if_pos rfl]
  have s : 0 < σ * amplitude n f p := by
    have t := a.leading
    rw [←grade_identity p a.under,←mul_assoc,mul_comm σ,mul_assoc] at t
    exact pos_of_mul_pos_right t (by positivity)
  have ex : ∃ t : ℤ, σ * amplitude n f p = t := by
    obtain ⟨z,e⟩ := integral_amp a.letters p
    rcases a.sign with u|u
    · exact ⟨z,by rw [u,e,one_mul]⟩
    exact ⟨-z,by rw [u,e,neg_one_mul,Int.cast_neg]⟩
  obtain ⟨z,hz⟩ := ex
  rw [hz] at s ⊢
  have : 0 < z := by exact_mod_cast s
  exact_mod_cast (show (1:ℤ) ≤ z by omega)

lemma major_nn (a : Profile n f d σ) (p : Place) : 0 ≤ major n f d σ p := by
  by_cases h : grade p = d
  · exact zero_le_one.trans (a.major_one h)
  simp [major,h]

lemma minor_zero (a : Profile n f d σ) (h : grade p ≤ d) : minor n f d σ p = 0 := by
  rcases h.eq_or_lt with e|e
  · simp [minor,major,e]
  have h₁ := grade_identity (n:=n) (f:=f) p (fun j u => a.under j (u.trans e))
  rw [a.under _ e,mul_zero] at h₁
  have z := (mul_eq_zero.mp h₁).resolve_left (by positivity)
  simp [minor,major,e.ne,z]

end Profile

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {q : ℚ}

def dot (k x z h : ℕ) (p : Place) :=
  chunk x k p.1 0 * chunk z k p.2 h

lemma dot_nn (k x z h : ℕ) (p : Place) : 0 ≤ dot k x z h p :=
  mul_nonneg (chunk_nn _ _ _ _) (chunk_nn _ _ _ _)

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {q : ℚ} {p s : Place}

variable {f : ℕ → ℚ} {σ : ℚ}

def dotLead (n k x z h d : ℕ) (f : ℕ → ℚ) (σ : ℚ) :=
  ∑ r ∈ table n, major n f d σ r * dot k x z h r

lemma dotLead_nn (a : Profile n f d σ) (k x z h : ℕ) :
    0 ≤ dotLead n k x z h d f σ := sum_nonneg fun _ _ =>
  mul_nonneg (a.major_nn _) (dot_nn _ _ _ _ _)

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {f g : ℕ → ℚ} {σ ρ q : ℚ} {p s : Place}

def joint (x y k l : ℕ) (p s : Place) :=
  chunk x k p.1 0 * chunk y l s.1 0 * pair (x+y) k l p.2 s.2

lemma joint_nn (x y k l : ℕ) (p s : Place) : 0 ≤ joint x y k l p s :=
  mul_nonneg (mul_nonneg (chunk_nn _ _ _ _) (chunk_nn _ _ _ _)) (pair_nn _ _ _ _ _)

lemma joint_symm (x y k l : ℕ) (p s : Place) : joint x y k l p s = joint y x l k s p := by
  rw [joint,joint,pair_symm,mul_comm (chunk x k p.1 0),Nat.add_comm x]

lemma joint_pos (x y : ℕ) (hk : 0 < k) (hl : 0 < l)
    (u : a < k ∨ Odd a) (v : b < l ∨ Odd b) : 0 < joint x y k l (0,a) (0,b) :=
  mul_pos (mul_pos (chunk_pos _ _ hk) (chunk_pos _ _ hl)) (pair_pos _ u v)

def link (_x y _k l : ℕ) (s : Place) (r : ℕ) :=
  chunk y l s.1 0 * 2^s.2 * ((l-s.2).choose r:ℚ) * selector (s.2+r)

lemma joint_expand (x y k l : ℕ) (p s : Place) :
    joint x y k l p s = ∑ r ∈ range (l-s.2+1),
      link x y k l s r * dot k x (x+y) (s.2+r) p := by
  rw [joint,pair_symm,pair]
  simp only [mul_sum]
  exact sum_congr rfl fun r _ => by rw [link,dot];ring

def mix (x y k l n m : ℕ) (F G : Place → ℚ) :=
  ∑ p ∈ table n, ∑ s ∈ table m, F p * G s * joint x y k l p s

lemma mix_symm (x y k l n m : ℕ) (F G : Place → ℚ) :
    mix x y k l n m F G = mix y x l k m n G F := by
  rw [mix,mix,sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun p _ => by
    rw [joint_symm,mul_comm (F p)]

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {f g : ℕ → ℚ} {σ ρ q : ℚ} {p s : Place} {e : ℕ}

lemma mix_abs (x y k l n m : ℕ) (F G : Place → ℚ) :
    |mix x y k l n m F G| ≤ mix x y k l n m (fun p => |F p|) (fun s => |G s|) := by
  unfold mix
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun s _ => by rw [abs_mul,abs_mul,abs_of_nonneg (joint_nn x y k l p s)]

lemma mix_split (x y k l n m : ℕ) (f g : ℕ → ℚ) (d e : ℕ) (σ ρ : ℚ) :
    σ*ρ*mix x y k l n m (amplitude n f) (amplitude m g) =
      mix x y k l n m (major n f d σ) (major m g e ρ) +
      mix x y k l n m (minor n f d σ) (major m g e ρ) +
      mix x y k l n m (major n f d σ) (minor m g e ρ) +
      mix x y k l n m (minor n f d σ) (minor m g e ρ) := by
  simp only [mix,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold minor
  ring

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {f g : ℕ → ℚ}

def marked (x k i : ℕ) := kernel x i (k-i) 0
def entryPair (x y k l i j : ℕ) :=
  marked x k i * marked y l j * gap (x+y) k l i j

def coefficient (i : ℕ) (p : Place) := bin i p.1 * bin i p.2

lemma entry_basis (x y : ℕ) (hi : i ≤ k) (hj : j ≤ l) (hn : i ≤ n) (hm : j ≤ m) :
    entryPair x y k l i j =
      ∑ p ∈ table n, ∑ s ∈ table m,
        coefficient i p * coefficient j s * joint x y k l p s := by
  rw [entryPair,marked,marked,kernel_basis x 0 hi hn,kernel_basis y 0 hj hm,
    gap_basis (x+y) hi hj hn hm]
  simp only [table,sum_product,sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [coefficient,joint]
  ring

lemma mix_basis (x y : ℕ) (hn : n ≤ k) (hm : m ≤ l) (f g : ℕ → ℚ) :
    mix x y k l n m (amplitude n f) (amplitude m g) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (m+1), f i * g j * entryPair x y k l i j := by
  simp only [mix,amplitude,sum_mul]
  simp only [mul_sum,sum_mul]
  simp_rw [sum_comm (s:=table m) (t:=range (n+1))]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [sum_comm (s:=table m) (t:=range (m+1))]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [entry_basis x y (by omega : i ≤ k) (by omega : j ≤ l) (by omega : i ≤ n) (by omega : j ≤ m)]
  simp only [mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun s _ => by unfold coefficient;ring

def fullPair (x y k l i j : ℕ) :=
  marked x k i * marked y l j * marked (x+y) (k+l) (i+j)

lemma normalized_box (x y k l : ℕ) (f g : ℕ → ℚ) :
    multiplier x k * multiplier y l * multiplier (x+y) (k+l) *
      box k l f g x y =
      ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), f i*g j*fullPair x y k l i j := by
  simp only [box,mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  simp only [fullPair,marked]
  rw [kernel_weight x (by omega : i ≤ k),kernel_weight y (by omega : j ≤ l),
      kernel_weight (x+y) (by omega : i+j ≤ k+l),Nat.cast_add]
  ring

lemma fold_both (x y : ℕ) (hi : i ≤ k) (hj : j ≤ l) :
    fullPair x y k l i j - fullPair x y k l (k-i) j -
    (fullPair x y k l i (l-j) - fullPair x y k l (k-i) (l-j)) =
       2 * entryPair x y k l i j := by
  have t (r : ℕ) (hr : r ≤ k+l) :
      marked (x+y) (k+l) (k+l-r) = marked (x+y) (k+l) r := kernel_flip _ hr
  have p : marked x k (k-i) = marked x k i := kernel_flip _ hi
  have q : marked y l (l-j) = marked y l j := kernel_flip _ hj
  simp only [fullPair,p,q]
  rw [show k-i+j=k+l-(i+(l-j)) by omega,t _ (by omega),
    show k-i+(l-j)=k+l-(i+j) by omega,t _ (by omega)]
  unfold entryPair gap marked
  ring

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N : ℕ}

variable {f g : ℕ → ℚ} {σ ρ : ℚ}

def narrow (M k : ℕ) (f : ℕ → ℚ) :=
  ∀ i ≤ k, f i ≠ 0 → i ≤ M ∨ k-i ≤ M

def stands (k n : ℕ) (f : ℕ → ℚ) (σ : ℚ) : Prop :=
  ∀ F : ℕ → ℚ, (∑ i ∈ range (k+1), f i * F i) =
    σ * ∑ i ∈ range (n+1), f i*(F i - F (k-i))

lemma stands_full (u : skew k f) : stands k k f (1/2) := by
  intro F
  simp only [mul_sub,sum_sub_distrib]
  have v : (∑ i ∈ range (k+1), f i * F (k-i)) =
      -(∑ i ∈ range (k+1), f i * F i) := by
    conv_lhs => rw [←sum_flip]
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have t := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [u i t,show k-(k-i)=i by omega,neg_mul]
  rw [v]
  ring

lemma stands_trim (u : skew k f) (s : narrow n k f) (w : 2*n < k) : stands k n f 1 := by
  intro F
  let G (i : ℕ) := if i ≤ n then f i else 0
  have v (i : ℕ) (hi : i ≤ k) : f i = G i - G (k-i) := by
    by_cases t : i ≤ n
    · simp [G,t,show ¬k-i ≤ n by omega]
    by_cases a : k-i ≤ n
    · simp [G,t,a,u i hi]
    have z : f i = 0 := by
      by_contra e
      exact a ((s i hi e).resolve_left t)
    simp [G,t,a,z]
  have r : (∑ i ∈ range (k+1), G (k-i)*F i) =
      ∑ i ∈ range (k+1), G i*F (k-i) := by
    conv_lhs => rw [←sum_flip]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show k-(k-i)=i by omega]
  calc
    _ = ∑ i ∈ range (k+1), (G i - G (k-i))*F i := by
      exact sum_congr rfl fun i hi => by rw [←v i (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = ∑ i ∈ range (k+1), G i*(F i-F (k-i)) := by
      simp only [sub_mul,mul_sub,sum_sub_distrib,r]
    _ = _ := by
      rw [one_mul,←sum_subset (show range (n+1) ⊆ range (k+1) from range_mono (by omega))]
      · refine sum_congr rfl fun i hi => ?_
        rw [show G i=f i from if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
      intro i _ ne
      simp only [mem_range] at ne
      simp [G,show ¬ i ≤ n by omega]

lemma to_mix (u : stands k n f σ) (v : stands l m g ρ) (hn : n ≤ k) (hm : m ≤ l)
    (x y : ℕ) :
    multiplier x k * multiplier y l * multiplier (x+y) (k+l) *
      box k l f g x y =
      σ * ρ * 2 * mix x y k l n m (amplitude n f) (amplitude m g) := by
  rw [normalized_box,mix_basis x y hn hm]
  have each (i : ℕ) :
      ∑ j ∈ range (l+1), f i*g j*fullPair x y k l i j =
      f i * ∑ j ∈ range (l+1), g j * fullPair x y k l i j := by
    simp only [mul_sum,mul_assoc]
  simp_rw [each]
  rw [u]
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [v,v,←mul_sub,←sum_sub_distrib]
  simp only [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  have t := fold_both x y (by omega : i ≤ k) (by omega : j ≤ l)
  linear_combination σ * f i * ρ * g j * t

end
end SignedBand.Symmetric

namespace SignedBand.Symmetric.Fine
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ}

variable {q : ℚ} {Y : ℕ}

def scaled (Y x k a h : ℕ) := (Y:ℚ)^a * chunk x k a h

lemma scaled_nn (Y x k a h : ℕ) : 0 ≤ scaled Y x k a h :=
  mul_nonneg (by positivity) (chunk_nn _ _ _ _)

lemma scaled_two (u : Quiet x (k+h) q) (size : (N:ℚ)^2*q ≤ 1) (s : 2*Y ≤ N)
    (v : a+2 ≤ k) : scaled Y x k (a+2) h ≤ scaled Y x k a h := by
  have v₁ : Quiet x (k-a+(h+a)) q := u.mono (by omega)
  have f := (S_mono (Nat.sub_le_sub_left (by omega : a ≤ a+2) k) x _).trans (S_small v₁)
  have hot : (2*(Y:ℚ))^2*q ≤ 1 := by
    have q₀ := u.1.le
    apply le_trans _ size
    gcongr
    exact_mod_cast s
  have w : (2*(Y:ℚ))^2*S x (k-(a+2)) (h+a+2) ≤ S x (k-a) (h+a) := by
    apply (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (2*(Y:ℚ))^2)).trans
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (S_nn _ _ _) hot
  unfold scaled chunk
  rw [←Nat.add_assoc,pow_add,pow_add]
  linear_combination (Y:ℚ)^a*2^a*w

lemma scaled_one (Y x h : ℕ) (v : a+1 ≤ k) :
    scaled Y x k (a+1) h ≤ 2*Y*scaled Y x k a h := by
  have f := chunk_tame x h (by omega : a ≤ a+1) v
  rw [Nat.add_sub_cancel_left,pow_one] at f
  unfold scaled
  rw [pow_succ]
  linear_combination (Y:ℚ)^a*Y*f

lemma scaled_slow {b : ℕ} (u : Quiet x (k+h) q) (size : (N:ℚ)^2*q ≤ 1) (s : 2*Y ≤ N)
    (py : 0 < Y) (t : a ≤ b) (v : b ≤ k) :
    scaled Y x k b h ≤ 2*Y*scaled Y x k a h := by
  by_cases e : b = a
  · rw [e]
    exact le_mul_of_one_le_left (scaled_nn _ _ _ _ _) (by exact_mod_cast (by omega : 1 ≤ 2*Y))
  by_cases f : b = a+1
  · subst b
    exact scaled_one Y x h v
  have r := scaled_two u size s (by omega : b-2+2 ≤ k)
  rw [show b-2+2=b by omega] at r
  exact r.trans (scaled_slow (b:=b-2) u size s py (by omega) (by omega))
termination_by b
decreasing_by omega

lemma scaled_fast (u : Quiet x (k+h) q) (size : (N:ℚ)^2*q ≤ 1) (s : 2*Y ≤ N)
    (py : 0 < Y) (md : N ≤ k-a ∨ Even (h+a)) (t : a < b) (v : b ≤ k) :
    (N:ℚ)*scaled Y x k b h ≤ 8*Y^2*scaled Y x k a h := by
  have f := chunk_fast u size (by omega : a < k) md
  have g := scaled_slow u size s py t v
  apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℚ) N)).trans
  unfold scaled
  rw [pow_succ]
  linear_combination 2*(Y:ℚ)^a*Y^2*f

end
end SignedBand.Symmetric.Fine

namespace SignedBand.Symmetric.Fine
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ}

def rate (n d : ℕ) := 64*(n+1)^(d+6)

lemma rate_pos (n d : ℕ) : 0 < rate n d := by unfold rate;positivity
lemma rate_mono (h : n ≤ m) (t : d ≤ D) : rate n d ≤ rate m D := by
  unfold rate
  gcongr
  omega
lemma rate_cost (n d : ℕ) : 2*(n+1) ≤ rate n d := by
  have t : n+1 ≤ (n+1)^(d+6) := Nat.le_self_pow (by omega) _
  unfold rate
  omega

def mode (n k d : ℕ) : Prop := n+rate n d ≤ k ∨ (k=n ∧ Odd d)

lemma mode.width (u : mode n k d) : n ≤ k := by unfold mode at u;omega

lemma mode.visible (u : mode n k d) (bd : d ≤ n) : d < k ∨ Odd d := by
  rcases u with h|h
  · have := rate_pos n d;left;omega
  exact Or.inr h.2

def canStep (n d k i : ℕ) (odd : Prop) : Prop :=
  rate n d ≤ k-i ∨ odd

def descent (n d k : ℕ) (p r : Place) : Prop :=
  (r.1 < p.1 ∧ canStep n d k r.1 (Even r.1) ∧
    (r.2 ≤ p.2 ∨ (r.2=1 ∧ p.2=0 ∧ k=n))) ∨
  (r.2 < p.2 ∧ canStep n d k r.2 (Odd r.2) ∧ r.1 ≤ p.1)

lemma ancestor (t : mode n k d) (bd : d ≤ n) (p : Place) (high : d < grade p) :
    ∃ r ∈ table n, grade r = d ∧ descent n d k p r := by
  obtain ⟨i,j⟩ := p
  simp only [grade] at high
  rcases t with h|⟨h,odd⟩
  · by_cases eq : d ≤ i
    · refine ⟨(d,0),table_mem.mpr ⟨bd,Nat.zero_le _⟩,by simp [grade],?_⟩
      simp only [descent,canStep]
      omega
    refine ⟨(i,d-i),table_mem.mpr ⟨by dsimp;omega,by dsimp;omega⟩,?_,?_⟩
    · simp only [grade];omega
    simp only [descent,canStep]
    omega
  obtain ⟨w,hw⟩ := odd
  let a := 2 * min (i/2) w
  have ea : Even a := ⟨min (i/2) w,by unfold a;omega⟩
  have fa : a ≤ i := by unfold a;omega
  have ad : a < d := by unfold a;omega
  have eb : Odd (d-a) := ⟨w-min (i/2) w,by unfold a;omega⟩
  refine ⟨(a,d-a),table_mem.mpr ⟨by dsimp;omega,by dsimp;omega⟩,by simp only [grade];omega,?_⟩
  simp only [descent,canStep,ea,eb,or_true,true_and]
  unfold a
  omega

variable {q : ℚ}

structure Scale (n d k x z h : ℕ) (q : ℚ) : Prop where
  near : Quiet x k q
  radial : Quiet z (k+h) q
  rate : (rate n d:ℚ)^2*q ≤ 1

variable {f : ℕ → ℚ} {σ : ℚ}

lemma amp_power (s : signed n f) (p : Place) :
    |amplitude n f p| ≤ ((n:ℚ)+1)*((n:ℚ)+1)^grade p := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (n+1), ((n:ℚ)+1)^grade p := by
      refine sum_le_sum fun i hi => ?_
      have t := Nat.le_of_lt_succ (mem_range.mp hi)
      have bound (j : ℕ) : |bin i j| ≤ ((n:ℚ)+1)^j := by
        simp only [bin,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
        exact_mod_cast (Nat.choose_le_pow i j).trans (Nat.pow_le_pow_left (by omega : i ≤ n+1) j)
      have h : |f i| ≤ 1 := by rcases s i t with a|a|a <;> norm_num [a]
      rw [abs_mul,abs_mul,grade,pow_add,←one_mul (((n:ℚ)+1)^p.1)]
      gcongr <;> apply bound
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];push_cast;rfl

lemma minor_power (a : Profile n f d σ) (p : Place) :
    |minor n f d σ p| ≤ ((n:ℚ)+1)*((n:ℚ)+1)^grade p := by
  by_cases h : grade p = d
  · rw [a.minor_zero h.le,abs_zero];positivity
  have t : |σ| = 1 := by rcases a.sign with e|e <;> norm_num [e]
  rw [minor,major,if_neg h,sub_zero,abs_mul,t,one_mul]
  exact amp_power a.letters p

end
end SignedBand.Symmetric.Fine

namespace SignedBand.Symmetric.Fine
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ}

variable {q : ℚ} {p s : Place}

lemma scaled_dot (n k x z h : ℕ) (p : Place) :
    ((n:ℚ)+1)^grade p * dot k x z h p =
    scaled (n+1) x k p.1 0 * scaled (n+1) z k p.2 h := by
  simp only [grade,pow_add,dot,scaled,Nat.cast_add,Nat.cast_one]
  ring

lemma dot_budget (t : Scale n d k x z h q) (w : n ≤ k) (odd : Odd h)
    (hp : p ∈ table n) (u : descent n d k p s) :
    (rate n d:ℚ)*(((n:ℚ)+1)^grade p * dot k x z h p) ≤
      16*((n:ℚ)+1)^3*(((n:ℚ)+1)^grade s * dot k x z h s) := by
  obtain ⟨i,j⟩ := table_mem.mp hp
  rw [scaled_dot,scaled_dot]
  have a := scaled_nn (n+1) x k s.1 0
  have b := scaled_nn (n+1) z k s.2 h
  have t₀ : Quiet x (k+0) q := t.near
  have c := rate_cost n d
  have p₀ : 0 < n+1 := Nat.succ_pos _
  rcases u with ⟨v,e,r⟩|⟨v,e,r⟩
  · have f := scaled_fast t₀ t.rate c p₀
      (by simpa [canStep] using e : rate n d ≤ k-s.1 ∨ Even (0+s.1)) v (i.trans w)
    have g : scaled (n+1) z k p.2 h ≤ 2*((n+1:ℕ):ℚ)*scaled (n+1) z k s.2 h := by
      rcases r with r|⟨h₁,h₂,h₃⟩
      · exact scaled_slow t.radial t.rate c p₀ r (j.trans w)
      rw [h₂,h₁]
      simp only [scaled,pow_zero,pow_one,one_mul]
      apply (chunk_head z (by omega : 0 < k) odd).trans
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by push_cast;rw [h₃];nlinarith) (chunk_nn _ _ _ _)
    rw [←mul_assoc]
    apply (mul_le_mul f g (scaled_nn _ _ _ _ _) (by positivity)).trans
    push_cast
    exact le_of_eq (by ring)
  have f := scaled_fast t.radial t.rate c p₀ (a:=s.2) (by
    rcases e with e|e
    · exact Or.inl e
    · exact Or.inr (odd.add_odd e)) v (j.trans w)
  have g := scaled_slow t₀ t.rate c p₀ r (i.trans w)
  rw [mul_left_comm]
  apply (mul_le_mul g f (mul_nonneg (by positivity) (scaled_nn _ _ _ _ _)) (by positivity)).trans
  push_cast
  exact le_of_eq (by ring)

variable {f : ℕ → ℚ} {σ : ℚ}

lemma dot_error (a : Profile n f d σ) (b : mode n k d) (t : Scale n d k x z h q)
    (odd : Odd h) (hp : p ∈ table n) :
    (rate n d:ℚ)*(|minor n f d σ p| * dot k x z h p) ≤
    (16*((n:ℚ)+1)^(d+4)) * dotLead n k x z h d f σ := by
  have nn := dotLead_nn a k x z h
  rcases le_or_gt (grade p) d with low|high
  · rw [a.minor_zero low,abs_zero,zero_mul,mul_zero]
    positivity
  obtain ⟨s,hs,g,v⟩ := ancestor b a.bd p high
  have u := dot_budget t b.width odd hp v
  have le : dot k x z h s ≤ dotLead n k x z h d f σ :=
    (le_mul_of_one_le_left (dot_nn _ _ _ _ _) (a.major_one g)).trans
      (single_le_sum (f:=fun r => major n f d σ r * dot k x z h r)
        (fun _ _ => mul_nonneg (a.major_nn _) (dot_nn _ _ _ _ _)) hs)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (minor_power a p)
    (dot_nn k x z h p)) (Nat.cast_nonneg (α:=ℚ) (rate n d))).trans
  rw [mul_assoc ((n:ℚ)+1),mul_left_comm]
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (n:ℚ)+1)).trans
  rw [g,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity))
  exact le_of_eq (by ring)

lemma row_error (a : Profile n f d σ) (b : mode n k d) (t : Scale n d k x z h q)
    (odd : Odd h) :
    4 * (∑ p ∈ table n, |minor n f d σ p| * dot k x z h p) ≤ dotLead n k x z h d f σ := by
  have v := sum_le_sum (fun p hp => dot_error a b t odd (p:=p) hp)
  rw [←mul_sum,sum_const,nsmul_eq_mul] at v
  simp only [table,card_product,card_range,rate,pow_add] at v
  push_cast at v
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*((n:ℚ)+1)^d*((n:ℚ)+1)^6)
  simp only [table]
  linear_combination v

end
end SignedBand.Symmetric.Fine

namespace SignedBand.Symmetric.Fine
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ}

variable {f g : ℕ → ℚ} {σ ρ q : ℚ} {p s : Place} {e : ℕ}

lemma joint_error (a : Profile n f d σ) (b : mode n k d) (t : Scale n d k x (x+y) l q)
    (hs : s.2 ≤ l) :
    4 * (∑ p ∈ table n, |minor n f d σ p| * joint x y k l p s) ≤
      ∑ p ∈ table n, major n f d σ p * joint x y k l p s := by
  simp only [joint_expand,mul_sum]
  rw [sum_comm,sum_comm (s:=table n)]
  refine sum_le_sum fun r hr => ?_
  rw [mem_range] at hr
  rcases Nat.even_or_odd (s.2+r) with e|e
  · simp [link,rejected e]
  have v : Scale n d k x (x+y) (s.2+r) q :=
    ⟨t.near,t.radial.mono (by omega),t.rate⟩
  have pos : 0 ≤ link x y k l s r := by
    unfold link
    exact mul_nonneg (mul_nonneg (mul_nonneg (chunk_nn _ _ _ _) (by positivity))
      (by positivity)) (select_nn _)
  have f₁ := mul_le_mul_of_nonneg_left (row_error a b v e) pos
  unfold dotLead at f₁
  apply le_trans _ (le_trans f₁ _)
  · simp only [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  · simp only [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)

lemma mix_error (a : Profile n f d σ) (b : mode n k d) (t : Scale n d k x (x+y) l q)
    (hm : m ≤ l) {G : Place → ℚ} (hg : ∀ s, 0 ≤ G s) :
    4*mix x y k l n m (fun p => |minor n f d σ p|) G ≤
      mix x y k l n m (major n f d σ) G := by
  rw [mix,mix,sum_comm,sum_comm (s:=table n),mul_sum]
  refine sum_le_sum fun s hs => ?_
  have h := mul_le_mul_of_nonneg_left
    (joint_error a b t ((table_mem.mp hs).2.trans hm)) (hg s)
  apply le_trans _ (le_trans h _)
  · simp only [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  · simp only [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)

lemma major_mix_pos (a : Profile n f d σ) (b : Profile m g e ρ)
    (u : mode n k d) (v : mode m l e) (hk : 0 < k) (hl : 0 < l) (x y : ℕ) :
    0 < mix x y k l n m (major n f d σ) (major m g e ρ) := by
  let p : Place := (0,d)
  let s : Place := (0,e)
  have f₁ (r t : Place) : 0 ≤ major n f d σ r * major m g e ρ t * joint x y k l r t :=
    mul_nonneg (mul_nonneg (a.major_nn _) (b.major_nn _)) (joint_nn _ _ _ _ _ _)
  have pp : 0 < major n f d σ p :=
    zero_lt_one.trans_le (a.major_one (by simp [grade,p]))
  have ps : 0 < major m g e ρ s :=
    zero_lt_one.trans_le (b.major_one (by simp [grade,s]))
  have j : 0 < joint x y k l p s := joint_pos x y hk hl (u.visible a.bd) (v.visible b.bd)
  exact sum_pos' (fun r _ => sum_nonneg fun t _ => f₁ r t)
    ⟨p,table_mem.mpr ⟨Nat.zero_le _,a.bd⟩,sum_pos' (fun t _ => f₁ p t)
      ⟨s,table_mem.mpr ⟨Nat.zero_le _,b.bd⟩,mul_pos (mul_pos pp ps) j⟩⟩

lemma mix_lower (a : Profile n f d σ) (u : mode n k d) (t : Scale n d k x (x+y) l q)
    (hm : m ≤ l) {G : Place → ℚ} (hg : ∀ s, 0 ≤ G s) :
    -(mix x y k l n m (major n f d σ) G) ≤ 4*mix x y k l n m (minor n f d σ) G := by
  have v := mix_abs x y k l n m (minor n f d σ) G
  simp only [abs_of_nonneg (hg _)] at v
  have e := mix_error a u t hm hg
  linarith [neg_le_abs (mix x y k l n m (minor n f d σ) G)]

theorem mix_nonzero (a : Profile n f d σ) (b : Profile m g e ρ)
    (u : mode n k d) (v : mode m l e) (hk : 0 < k) (hl : 0 < l)
    (t : Scale n d k x (x+y) l q) (w : Scale m e l y (y+x) k q) :
    mix x y k l n m (amplitude n f) (amplitude m g) ≠ 0 := by
  intro zero
  have pos := major_mix_pos a b u v hk hl x y
  have left := mix_lower a u t v.width b.major_nn
  have right := mix_lower b v w u.width a.major_nn
  rw [mix_symm,mix_symm (x:=y)] at right
  have small := mix_error a u t v.width (fun p => abs_nonneg (minor m g e ρ p))
  have small₂ := mix_error b v w u.width a.major_nn
  rw [mix_symm,mix_symm (x:=y)] at small₂
  have z := mix_abs x y k l n m (minor n f d σ) (minor m g e ρ)
  have eq := mix_split x y k l n m f g d e σ ρ
  rw [zero,mul_zero] at eq
  linarith [neg_le_abs (mix x y k l n m (minor n f d σ) (minor m g e ρ))]

end
end SignedBand.Symmetric.Fine

namespace SignedBand.Symmetric.Fine
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ}

variable {f : ℕ → ℚ} {σ : ℚ}
open Polynomial

lemma peak_estimate (k M n : ℕ) {t : ℚ} (ht : 0 < t) (u : t ≤ k)
    (side : t ≤ M ∨ (k:ℚ)-t ≤ M) :
    ((1-1/(k:ℚ)*t) *
      (damp (2/((M:ℚ)+1)) n).eval (t*(1-1/(k:ℚ)*t)))^2 ≤
        ((M:ℚ)+1)^2 * (1/t^2) := by
  have pk : (0:ℚ) < k := ht.trans_le u
  rcases u.eq_or_lt with e|e
  · rw [e,one_div,inv_mul_cancel₀ pk.ne',sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    positivity
  let c : ℚ := 1-1/(k:ℚ)*t
  have pc : 0 < c := by unfold c;field_simp;linarith
  have small : t*c ≤ M := by
    rcases side with s|s
    · exact (mul_le_of_le_one_right ht.le (sub_le_self _ (by positivity))).trans s
    have r : t*c ≤ (k:ℚ)-t := by
      unfold c
      field_simp
      nlinarith [sq_nonneg ((k:ℚ)-t)]
    exact r.trans s
  have v : 2/((M:ℚ)+1)*(t*c) < 2 := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have z := damp_bound (2/((M:ℚ)+1)) (t*c) n (by positivity) v
  change (c * (damp (2/((M:ℚ)+1)) n).eval (t*c))^2 ≤ _
  field_simp at z ⊢
  linarith only [z]

/-- A symmetric quadratic change of variable places both clusters in the
    same short interval. The extra linear factor kills the far endpoint. -/
theorem cluster_order (s : signed k f) (ne : f 0 ≠ 0)
    (u : narrow M k f) (a : Profile k f d σ) : d ≤ 4*depth M+2 := by
  let n := depth M + 1
  let q : ℚ := 2/((M:ℚ)+1)
  let A : ℚ[X] := 1 - C (1/(k:ℚ)) * X
  let P := A * (damp q n).comp (X * A)
  let F (i : ℕ) := f i * (P.eval (i:ℚ))^2
  have deg : (P^2).natDegree ≤ 4*depth M+2 := by
    have degA : A.natDegree ≤ 1 := by
      unfold A
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    have degB : (X*A).natDegree ≤ 2 := natDegree_mul_le.trans (by rw [natDegree_X];omega)
    have degC : ((damp q n).comp (X*A)).natDegree ≤ depth M*2 :=
      natDegree_comp_le.trans (Nat.mul_le_mul (damp_deg q n) degB)
    have dP : P.natDegree ≤ 1+depth M*2 := natDegree_mul_le.trans (Nat.add_le_add degA degC)
    rw [natDegree_pow]
    omega
  have h : ∑ i ∈ range k, |F (i+1)| < |F 0| := by
    have e : |F 0| = (((n:ℚ)^2)^2) := by
      simp only [F,P,A,Nat.cast_zero,eval_mul,eval_comp,eval_X,eval_sub,eval_C,eval_one,
        mul_zero,zero_mul,sub_zero,one_mul,damp_zero,abs_mul,signed_peak s ne,
        abs_of_nonneg (sq_nonneg ((n:ℚ)^2))]
    rw [e]
    have v := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (inv_sq_sum k)
      (by positivity : 0 ≤ ((M:ℚ)+1)^2)) (depth_amount (le_refl M))
    apply lt_of_le_of_lt _ v
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi₀ : i+1 ≤ k := mem_range.mp hi
    by_cases z : f (i+1) = 0
    · rw [show F (i+1) = 0 by simp [F,z],abs_zero]
      positivity
    have r : |f (i+1)| ≤ 1 := by rcases s (i+1) hi₀ with w|w|w <;> norm_num [w]
    have g : (i:ℚ)+1 ≤ M ∨ (k:ℚ)-((i:ℚ)+1) ≤ M := by
      rcases u _ hi₀ z with h|h
      · exact Or.inl (by exact_mod_cast h)
      exact Or.inr (sub_le_iff_le_add.mpr (by exact_mod_cast (by omega : k ≤ M+(i+1))))
    unfold F
    rw [abs_mul,abs_of_nonneg (sq_nonneg (P.eval ((i+1:ℕ):ℚ)))]
    apply (mul_le_of_le_one_left (sq_nonneg _) r).trans
    simp only [P,A,eval_mul,eval_comp,eval_X,eval_sub,eval_C,eval_one,Nat.cast_add,Nat.cast_one]
    exact peak_estimate k M n (by positivity) (by exact_mod_cast hi₀) g
  by_contra! miss
  have t : ∑ i ∈ range (k+1), F i = 0 := by
    simpa only [F,eval_pow] using no_early (P^2) deg (fun j hj => a.under j (hj.trans_lt miss))
  rw [sum_range_succ'] at t
  have w := abs_sum_le_sum_abs (fun i => F (i+1)) (range k)
  rw [eq_neg_of_add_eq_zero_left t, abs_neg] at w
  exact h.not_ge w

end
end SignedBand.Symmetric.Fine

namespace SignedBand.Symmetric.Fine
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ}

variable {f g : ℕ → ℚ}

def edgeMax (M : ℕ) := 2*depth M+1
def orderMax (M : ℕ) := 4*depth M+2
def spanLimit (M : ℕ) := M+rate M (edgeMax M)
def slope (M : ℕ) := rate (spanLimit M) (orderMax M) ^ 2

lemma slope_pos (M : ℕ) : 0 < slope M := pow_pos (rate_pos _ _) _

def cooling (M : ℕ) : ℚ := 1 / slope M

lemma cool (u : slope M * (k+1) ≤ x) : Quiet x k (cooling M) := by
  have pos : (0:ℚ) < slope M := by exact_mod_cast slope_pos M
  refine ⟨div_pos one_pos pos,?_⟩
  have h : (slope M:ℚ) * (k+1) ≤ x := by exact_mod_cast u
  rw [cooling,div_mul_eq_mul_div,one_mul,le_div_iff₀ pos]
  linarith

lemma scale_ok (hn : n ≤ spanLimit M) (hd : d ≤ orderMax M) (u : slope M * (k+1) ≤ x)
    (v : slope M * (l+1) ≤ y) : Scale n d k x (x+y) l (cooling M) := by
  have w : slope M * (k+l+1) ≤ x+y :=
    (Nat.mul_le_mul_left (slope M) (by omega : k+l+1 ≤ k+1+(l+1))).trans
      (by rw [Nat.mul_add];exact Nat.add_le_add u v)
  refine ⟨cool u,cool w,?_⟩
  have pos : (0:ℚ) < slope M := by exact_mod_cast slope_pos M
  rw [cooling,←div_eq_mul_one_div,div_le_iff₀ pos,one_mul]
  exact_mod_cast (Nat.pow_le_pow_left (rate_mono hn hd) 2 : rate n d ^ 2 ≤ slope M)

lemma prepare (hf : Row k f) (s : signed k f) (c : f 0 ≠ 0) (u : narrow M k f) :
    ∃ (n d : ℕ) (σ ρ : ℚ), n ≤ spanLimit M ∧ d ≤ orderMax M ∧
      mode n k d ∧ Profile n f d σ ∧ ρ ≠ 0 ∧ stands k n f ρ := by
  rcases le_or_gt (spanLimit M) k with h|h
  · have width : M ≤ k := by unfold spanLimit at h;omega
    have e : signed M f := fun i hi => s i (hi.trans width)
    obtain ⟨d,σ,t⟩ := pick_profile e c
    obtain ⟨j,hj,jn⟩ := signed_hits (le_refl M) e c
    have low : d ≤ j := le_of_not_gt fun h => jn (t.under j h)
    have de : d ≤ edgeMax M := low.trans hj
    have w : 2*M < k := by
      have := rate_cost M (edgeMax M)
      unfold spanLimit at h
      omega
    have m : mode M k d :=
      Or.inl ((Nat.add_le_add_left (rate_mono (le_refl _) de) M).trans h)
    exact ⟨M,d,σ,1,by unfold spanLimit;omega,by unfold orderMax;omega,
      m,t,one_ne_zero,stands_trim hf.flip u w⟩
  obtain ⟨d,σ,t⟩ := pick_profile s c
  exact ⟨k,d,σ,1/2,h.le,cluster_order s c u t,Or.inr ⟨rfl,t.odd hf.flip⟩,t,
    by norm_num,stands_full hf.flip⟩

/-- At every width only an initial cluster of M+1 sites and its reflection
    can be nonzero. Sufficient translation depends linearly on each width. -/
theorem linear_box (hf : Row k f) (hg : Row l g)
    (sf : signed k f) (sg : signed l g) (cf : f 0 ≠ 0) (cg : g 0 ≠ 0)
    (uf : narrow M k f) (ug : narrow M l g)
    (fx : slope M * (k+1) ≤ x) (fy : slope M * (l+1) ≤ y) :
    box k l f g x y ≠ 0 := by
  obtain ⟨n,d,σ,α,hn,hd,u,a,na,t⟩ := prepare hf sf cf uf
  obtain ⟨m,e,ρ,β,hm,he,v,b,nb,w⟩ := prepare hg sg cg ug
  have pk : 0 < k := by
    by_contra! h
    have q := hf.flip 0 (Nat.zero_le _)
    rw [show k-0=0 by omega] at q
    exact cf (by linarith)
  have pl : 0 < l := by
    by_contra! h
    have q := hg.flip 0 (Nat.zero_le _)
    rw [show l-0=0 by omega] at q
    exact cg (by linarith)
  have e₁ := mix_nonzero a b u v pk pl (scale_ok hn hd fx fy) (scale_ok hm he fy fx)
  intro z
  have eq := to_mix t w u.width v.width x y
  rw [z,mul_zero] at eq
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero na nb) (by norm_num)) e₁) eq.symm

end
end SignedBand.Symmetric.Fine

namespace TestProjection
open Finset SignedBand OMA.R_mo_462058_R2_H2_R1_H2_R1_H2_R1
noncomputable section

lemma as_box (k l x y : ℕ) (a b : ℕ → ℚ) :
  let F := fun (n t i : ℕ) =>
    ((t+2).ascFactorial i:ℚ) * (t+2).ascFactorial (n-i)
  (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * F k x i * F l y j * F (k+l) (x+y) (i+j)) = box k l a b x y := by
  intro F
  simp only [SignedBand.box,SignedBand.weight,Polynomial.eval_mul,← Nat.cast_add,low_eval,low,F]

theorem thin : H3 := by
  intro k l x y a b sa sb ha hb na nb F eq M _ u v t R K V
  have ra : Row k a := ⟨ha,0,Nat.zero_le _,na⟩
  have rb : Row l b := ⟨hb,0,Nat.zero_le _,nb⟩
  by_contra! h
  exact Symmetric.Fine.linear_box ra rb sa sb na nb (M:=M) u v h.1 h.2
    ((as_box k l x y a b).symm.trans eq)

end
end TestProjection

theorem OMA.solution : OMA.R_mo_462058_R2_H2_R1_H2_R1_H2_R1.H3 := TestProjection.thin
