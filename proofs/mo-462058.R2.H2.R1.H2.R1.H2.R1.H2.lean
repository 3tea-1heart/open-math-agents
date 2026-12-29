import OMAReductions.R_mo_462058_R2_H2_R1_H2_R1_H2_R1

-- Step mo-462058.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction mo-462058.R2.H2.R1.H2.R1.H2.R1
-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396743

/-!
# First sixth exclusion and angular obstruction

Use the surplus of the first column and bound the tail of the other
row to exclude zeros when the farther row starts in the closed first sixth.
Then replace both normalized weights
by geometric progressions with explicit uniform errors. The resulting
product of sign polynomials must be small whenever the pairing vanishes.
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

def skew (k : ℕ) (a : ℕ → ℚ) := ∀ i ≤ k, a (k-i) = -a i

structure Row (k : ℕ) (a : ℕ → ℚ) : Prop where
  flip : skew k a
  ne : ∃ i ≤ k, a i ≠ 0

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

lemma swap (k l : ℕ) (a b : ℕ → ℚ) (x y : ℕ) :
    box k l a b x y = box l k b a y x := by
  rw [box,box,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm k l,Nat.add_comm i j,add_comm (x:ℚ)]
  ring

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
variable {x y g i j : ℕ}

def left (k : ℕ) (a : ℕ → ℚ) (i : ℕ) := if 2*i<k then a i else 0

lemma reflect_left (ha : Row k a) (hi : i ≤ k) :
    a i = left k a i - left k a (k-i) := by
  unfold left
  rw [ha.flip i hi]
  rcases Nat.lt_trichotomy (2*i) k with h|h|h
  · rw [if_pos h,if_neg (by omega),sub_zero]
  · have t := ha.flip i hi
    rw [show k-i=i by omega] at t
    rw [if_neg (by omega),if_neg (by omega)]
    linarith
  rw [if_neg (by omega),if_pos (by omega),zero_sub,neg_neg]

lemma weight_flip (hi : i ≤ k) (x : ℕ) :
    (weight k (k-i)).eval (x:ℚ) = (weight k i).eval (x:ℚ) := by
  rw [weight,weight,Nat.sub_sub_self hi,mul_comm]

lemma fold_left (ha : Row k a) (hb : Row l b) (x y : ℕ) :
    box k l a b x y = 2 * box k l (left k a) b x y := by
  let f (i j : ℕ) :=
    left k a i * b j * (weight k i).eval (x:ℚ) * (weight l j).eval (y:ℚ) *
      (weight (k+l) (i+j)).eval ((x:ℚ)+y)
  have e : (∑ i ∈ range (k+1), ∑ j ∈ range (l+1), f (k-i) (l-j)) =
      box k l (left k a) b x y := by
    simp only [sum_flip]
    conv_rhs => rw [box,←sum_flip]
  rw [two_mul]
  nth_rw 2 [← e]
  unfold box
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  have t := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold f
  rw [reflect_left ha h,hb.flip j t,weight_flip h,weight_flip t,
    show k-i+(l-j)=k+l-(i+j) by omega,← Nat.cast_add,weight_flip (Nat.add_le_add h t)]
  ring

lemma off_center (hb : Row l b) (hj : j ≤ l) (bn : b j ≠ 0) :
    l/2+1 ≤ max j (l-j) := by
  by_contra! h
  have t := hb.flip j hj
  rw [show l-j=j by omega] at t
  exact bn (by linarith)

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
variable {x y g i j h : ℕ}

lemma pos_k (ha : Row k a) : 0 < k := by
  obtain ⟨i,hi,an⟩ := ha.ne
  have t := off_center ha hi an
  omega

end
end SignedBand

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

open Polynomial

def axis (x k i : ℕ) := (weight k i).eval (x:ℚ) / (weight k 0).eval (x:ℚ)
def slope (x k : ℕ) := (x:ℚ)/(x+k)

structure Limit (x k : ℕ) (H : ℚ) : Prop where
  size : 0 < k
  one : 1 ≤ H
  cost : (x:ℚ)+2 ≤ (H-1)*k

lemma Limit.pos (t : Limit x k H) : 0 < H := zero_lt_one.trans_le t.one

lemma Limit.join (t : Limit x k H) (r : Limit y l H) : Limit (x+y) (k+l) H := by
  refine ⟨Nat.add_pos_left t.size _,t.one,?_⟩
  push_cast
  linarith [t.cost,r.cost]

lemma slope_nn (x k : ℕ) : 0 ≤ slope x k := by unfold slope;positivity

lemma Limit.tilt (t : Limit x k H) : H*slope x k ≤ H-1 := by
  have v := t.size
  rw [slope,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [t.cost]

lemma value_pos (x k i : ℕ) : 0 < (weight k i).eval (x:ℚ) := by
  rw [weight,eval_mul,low_eval,low_eval]
  exact mul_pos (by exact_mod_cast low_pos _ _) (by exact_mod_cast low_pos _ _)

lemma axis_pos (x k i : ℕ) : 0 < axis x k i := div_pos (value_pos _ _ _) (value_pos _ _ _)

lemma axis_zero (x k : ℕ) : axis x k 0 = 1 := div_self (value_pos _ _ _).ne'

lemma axis_flip (x : ℕ) (t : i ≤ k) : axis x k (k-i) = axis x k i := by
  unfold axis
  rw [weight_flip t]

lemma axis_next (x : ℕ) (t : i < k) :
    ((x:ℚ)+k+1-i)*axis x k (i+1) = ((x:ℚ)+2+i)*axis x k i := by
  unfold axis
  rw [←mul_div_assoc,←mul_div_assoc]
  congr 1
  simp only [weight,eval_mul]
  rw [show k-i=k-(i+1)+1 by omega,rise,rise]
  simp only [eval_mul,eval_add,eval_X,eval_C]
  rw [Nat.cast_sub t]
  push_cast
  ring

lemma axis_down (x : ℕ) (t : 2*i < k) : axis x k (i+1) ≤ axis x k i := by
  have h : (2:ℚ)*i+1 ≤ k := by exact_mod_cast (show 2*i+1 ≤ k from t)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (x:ℚ)+k+1-i)
  rw [axis_next x (by omega : i < k)]
  exact mul_le_mul_of_nonneg_right (by linarith) (axis_pos _ _ _).le

lemma decreasing (x : ℕ) (u : i ≤ j) (v : 2*j ≤ k) : axis x k j ≤ axis x k i := by
  induction j, u using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (axis_down x (by omega)).trans (ih (by omega))

def mass (x k n : ℕ) := ∑ i ∈ range (n+1), axis x k i
def flux (x k i : ℕ) := ((x:ℚ)+k+2-i)*axis x k i

lemma flux_step (x : ℕ) (t : i < k) :
    flux x k i - flux x k (i+1) = ((k:ℚ)-2*i)*axis x k i := by
  unfold flux
  push_cast
  linear_combination -axis_next x t

lemma head_bound (x : ℕ) (u : 2*n ≤ k) :
    ((n:ℚ)+1)*axis x k n ≤ mass x k n := by
  have s := sum_le_sum (s:=range (n+1))
    (fun i hi => decreasing x (Nat.le_of_lt_succ (mem_range.mp hi)) u)
  rw [sum_const,card_range,nsmul_eq_mul] at s
  push_cast at s
  exact s

lemma budget (x : ℕ) (pk : 0 < k) (u : 2*n ≤ k) :
    ((k:ℚ)-n)*mass x k n + flux x k (n+1) ≤ (x:ℚ)+k+2 := by
  induction n with
  | zero =>
    simp only [mass,zero_add,sum_range_one,axis_zero,Nat.cast_zero,sub_zero,mul_one,flux,
      Nat.cast_one]
    have v := axis_next x (show 0<k by omega)
    rw [axis_zero] at v
    push_cast at v
    linarith
  | succ n ih =>
    have e : mass x k (n+1) = mass x k n+axis x k (n+1) := sum_range_succ _ _
    have c := head_bound x u
    rw [e] at c ⊢
    have r := flux_step x (show n+1<k by omega)
    push_cast at c r ⊢
    linear_combination ih (by omega) + c - r

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

lemma mass_nn (x k n : ℕ) : 0 ≤ mass x k n := sum_nonneg fun _ _ => (axis_pos _ _ _).le

lemma mass_bound (t : Limit x k H) (u : 2*n ≤ k) : mass x k n ≤ 2*H := by
  have v := budget x t.size u
  have h : (2:ℚ)*n ≤ k := by exact_mod_cast u
  have a : 0 ≤ flux x k (n+1) := by
    exact mul_nonneg (by push_cast;linarith) (axis_pos _ _ _).le
  have pk : (0:ℚ) < k := by exact_mod_cast t.size
  apply le_of_mul_le_mul_left _ pk
  linarith [t.cost,mul_le_mul_of_nonneg_right h (mass_nn x k n)]

lemma each_bound (t : Limit x k H) (u : 2*i ≤ k) :
    ((i:ℚ)+1)*axis x k i ≤ 2*H := (head_bound x u).trans (mass_bound t u)

lemma step_slack {x k i : ℚ} (px : 0 ≤ x) (pk : 0 < k) (pi : 0 ≤ i)
    (hi : 2*i ≤ k) :
    0 ≤ (x+2+i)/(x+k+1-i)-x/(x+k) ∧
    k*((x+2+i)/(x+k+1-i)-x/(x+k)) ≤ 2*(i+1) := by
  have v : 0 < x+k+1-i := by linarith
  have w : 0 < x+k := by linarith
  constructor
  · rw [sub_nonneg,div_le_div_iff₀ w v]
    nlinarith
  rw [div_sub_div _ _ v.ne' w.ne',←mul_div_assoc,div_le_iff₀ (mul_pos v w)]
  have g : 0 ≤ k-2*i := sub_nonneg.mpr hi
  have h : 0 ≤ 2*(i+1)*x^2 + x*(i*(k-2*i)+(i+3)*k+2)+k*(i*(k-2*i)+2) := by
    positivity
  linarith only [h]

lemma axis_step (t : Limit x k H) (u : 2*i < k) :
    0 ≤ axis x k (i+1) - slope x k * axis x k i ∧
    (k:ℚ) * (axis x k (i+1) - slope x k * axis x k i) ≤ 4*H := by
  have h : (2:ℚ)*i < k := by exact_mod_cast u
  have pk : (0:ℚ) < k := by exact_mod_cast t.size
  have d : 0 < (x:ℚ)+k+1-i := by linarith
  have eq : axis x k (i+1) = ((x:ℚ)+2+i)/(x+k+1-i) * axis x k i := by
    rw [div_mul_eq_mul_div,eq_div_iff d.ne',mul_comm]
    exact axis_next x (by omega)
  rw [eq,←sub_mul,slope]
  obtain ⟨a,b⟩ := step_slack (Nat.cast_nonneg x) pk (Nat.cast_nonneg i) h.le
  refine ⟨mul_nonneg a (axis_pos _ _ _).le,?_⟩
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right b (axis_pos x k i).le).trans
  linarith [each_bound t u.le]

/-- At every index in the first half, the normalized factorial weight
    differs from the geometric progression by at most 4 H² / k. -/
theorem geometric (t : Limit x k H) (u : 2*i ≤ k) :
    0 ≤ axis x k i - slope x k ^ i ∧
    (k:ℚ)*(axis x k i - slope x k ^ i) ≤ 4*H^2 := by
  induction i with
  | zero =>
    rw [axis_zero,pow_zero,sub_self,mul_zero]
    exact ⟨le_rfl,by positivity⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨f,g⟩ := axis_step t (show 2*i < k by omega)
    have p := slope_nn x k
    rw [pow_succ']
    constructor
    · linarith [mul_nonneg p a]
    have w := mul_le_mul_of_nonneg_left t.tilt (by linarith [t.pos] : 0 ≤ 4*H)
    linarith [mul_le_mul_of_nonneg_left b p]

lemma scaled_gap (t : Limit x k H) (u : 2*i ≤ k) (b : m ≤ k) :
    (m:ℚ)*|axis x k i - slope x k ^ i| ≤ 4*H^2 := by
  obtain ⟨p,h⟩ := geometric t u
  rw [abs_of_nonneg p]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast b : (m:ℚ) ≤ k) p).trans h

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {a b f g : ℕ → ℚ}

lemma front_sum (f : ℕ → ℚ) (k : ℕ) :
    (∑ i ∈ range (k+1), if 2*i<k then f i else 0) = ∑ i ∈ range ((k+1)/2), f i := by
  rw [← sum_filter]
  have e : (range (k+1)).filter (fun i => 2*i<k) = range ((k+1)/2) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]

lemma fold_skew (h : ∀ i ≤ k, a (k-i)= -a i) (f : ℕ → ℚ) :
    (∑ i ∈ range (k+1), a i * f i) =
    ∑ i ∈ range ((k+1)/2), a i * (f i-f (k-i)) := by
  let t (i : ℕ) := if 2*i<k then a i*f (k-i) else 0
  have e : (∑ i ∈ range (k+1), a i*f i) =
      (∑ i ∈ range (k+1), if 2*i<k then a i*f i else 0) -
      (∑ i ∈ range (k+1), t i) := by
    rw [← sum_flip t,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have u := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show t (k-i) = (if 2*(k-i)<k then a (k-i)*f (k-(k-i)) else 0) from rfl,
        Nat.sub_sub_self u,h i u]
    rcases Nat.lt_trichotomy (2*i) k with l|l|l
    · rw [if_pos l,if_neg (by omega),sub_zero]
    · have r := h i u
      rw [show k-i=i by omega] at r
      rw [if_neg (by omega),if_neg (by omega),show a i=0 by linarith,zero_mul,sub_zero]
    rw [if_neg (by omega),if_pos (by omega),zero_sub,neg_mul,neg_neg]
  rw [e]
  unfold t
  rw [front_sum,front_sum,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm

def piece (x k : ℕ) (f : ℕ → ℚ) (i : ℕ) := f i * axis x k i

def gap (z k l i j : ℕ) := axis z (k+l) (i+j) - axis z (k+l) (i+(l-j))

def form (x y k l : ℕ) (f g : ℕ → ℚ) :=
  ∑ i ∈ range ((k+1)/2), ∑ j ∈ range ((l+1)/2),
    piece x k f i * piece y l g j * gap (x+y) k l i j

lemma unscale (hf : Row k f) (hg : Row l g) (zero : box k l f g x y = 0) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     piece x k (left k f) i * piece y l g j * axis (x+y) (k+l) (i+j)) = 0 := by
  rw [fold_left hf hg] at zero
  have t := (mul_eq_zero.mp zero).resolve_left (by norm_num)
  let c := (weight k 0).eval (x:ℚ)*(weight l 0).eval (y:ℚ)*
     (weight (k+l) 0).eval ((x+y:ℕ):ℚ)
  apply Eq.trans _ (show box k l (left k f) g x y / c = 0 by rw [t,zero_div])
  simp only [box,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold piece axis c
  rw [Nat.cast_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma folded_zero (hf : Row k f) (hg : Row l g) (zero : box k l f g x y = 0) :
    form x y k l f g = 0 := by
  apply Eq.trans _ (unscale hf hg zero)
  let B (i : ℕ) := ∑ j ∈ range (l+1), piece x k f i * piece y l g j * axis (x+y) (k+l) (i+j)
  have e (i : ℕ) :
      (∑ j ∈ range (l+1), piece x k (left k f) i * piece y l g j * axis (x+y) (k+l) (i+j)) =
      (if 2*i<k then B i else 0) := by
    by_cases h : 2*i<k <;> simp [h,B,piece,left]
  simp_rw [e]
  rw [front_sum]
  refine sum_congr rfl fun i _ => ?_
  let F (j : ℕ) := piece x k f i*axis y l j*axis (x+y) (k+l) (i+j)
  have v : B i = ∑ j ∈ range (l+1), g j * F j := by
    refine sum_congr rfl fun j _ => ?_
    unfold F piece
    ring
  rw [v,fold_skew hg.flip]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  unfold F gap
  rw [axis_flip y (by omega : j ≤ l)]
  unfold piece
  ring

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {f g : ℕ → ℚ} {q : ℚ}

lemma abs_letter (s : signed k f) (h : i ≤ k) : |f i| ≤ 1 := by
  rcases s i h with t|t|t <;> norm_num [t]

lemma sum_piece (t : Limit x k H) (s : signed k f) :
    ∑ i ∈ range ((k+1)/2), |piece x k f i| ≤ 2*H := by
  have v := t.size
  rw [show (k+1)/2=(k-1)/2+1 by omega]
  apply le_trans _ (mass_bound t (show 2*((k-1)/2) ≤ k by omega))
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  rw [piece,abs_mul,abs_of_pos (axis_pos _ _ _)]
  exact mul_le_of_le_one_left (axis_pos _ _ _).le (abs_letter s (by omega))

lemma sum_powers (n : ℕ) (u : 0 ≤ q) (w : 1 ≤ H) (v : H*q ≤ H-1) :
    ∑ i ∈ range n, q^i ≤ H := by
  induction n with
  | zero => simp;linarith
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,←sum_mul,pow_zero]
    linarith [mul_le_mul_of_nonneg_right ih u]

def test (k : ℕ) (f : ℕ → ℚ) (q : ℚ) :=
  ∑ i ∈ range ((k+1)/2), f i * q^i

def tilt (x k : ℕ) (f : ℕ → ℚ) (q : ℚ) :=
  ∑ i ∈ range ((k+1)/2), piece x k f i * q^i

lemma abs_test (s : signed k f) (u : 0 ≤ q) (w : 1 ≤ H) (v : H*q ≤ H-1) :
    |test k f q| ≤ H := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_powers ((k+1)/2) u w v)
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  rw [abs_mul,abs_of_nonneg (pow_nonneg u i)]
  exact mul_le_of_le_one_left (by positivity) (abs_letter s (by omega))

lemma abs_tilt (t : Limit x k H) (s : signed k f) (u : 0 ≤ q) (v : q ≤ 1) :
    |tilt x k f q| ≤ 2*H := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_piece t s)
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (pow_nonneg u i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ u v)

lemma tilt_test (t : Limit x k H) (s : signed k f) (u : 0 ≤ q) (v : H*q ≤ H-1)
    (b : m ≤ k) :
    (m:ℚ)*|tilt x k f q - test k f (slope x k * q)| ≤ 4*H^3 := by
  rw [tilt,test,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ (m:ℚ))).trans
  rw [mul_sum]
  have z : 4*H^2*H=4*H^3 := by ring
  apply le_trans _ ((mul_le_mul_of_nonneg_left (sum_powers ((k+1)/2) u t.one v)
    (by positivity : 0 ≤ 4*H^2)).trans z.le)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have a : piece x k f i * q^i - f i*(slope x k*q)^i =
      f i * (axis x k i - slope x k ^ i) * q^i := by rw [piece,mul_pow]; ring
  rw [a,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg u i),←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_left_comm]
  exact (mul_le_of_le_one_left (by positivity) (abs_letter s (by omega))).trans
    (scaled_gap t (by omega) b)

lemma Limit.small (t : Limit x k H) : slope x k ≤ 1 := by
  apply le_of_mul_le_mul_left _ t.pos
  linarith [t.tilt]

lemma test_le (s : signed k f) (t : Limit x k H) (u : 0 ≤ q) (v : q ≤ 1) :
    |test k f (slope x k*q)| ≤ H := by
  have p := slope_nn x k
  apply abs_test s (mul_nonneg p u) t.one
  have h := t.tilt
  rw [←mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg t.pos.le p) v).trans h

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {f g : ℕ → ℚ}

lemma inside (s : Limit z k H) (u : m ≤ 2*i) (v : m+2*i ≤ 2*k) :
    (m:ℚ)*axis z k i ≤ 4*H := by
  have b (j : ℕ) (h : 2*j ≤ k) (p : m ≤ 2*j) : (m:ℚ)*axis z k j ≤ 4*H := by
    have e : (m:ℚ) ≤ 2*j := by exact_mod_cast p
    have x := axis_pos z k j
    linarith [each_bound s h,mul_le_mul_of_nonneg_right e x.le]
  rcases le_or_gt (2*i) k with h|h
  · exact b i h u
  rw [←axis_flip z (by omega : i ≤ k)]
  exact b _ (by omega) (by omega)

lemma gap_cost (s : Limit z (k+l) H) (a : 2*i < k) (b : 2*j < l)
    (u : m ≤ k) (v : m ≤ l) :
    (m:ℚ)*|gap z k l i j - slope z (k+l) ^ (i+j)| ≤ 2*H^2+4*H := by
  rw [gap,sub_right_comm]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ (m:ℚ))).trans
  rw [mul_add,abs_of_pos (axis_pos z (k+l) (i+(l-j)))]
  apply add_le_add _ (inside s (by omega) (by omega))
  have e := scaled_gap s (by omega : 2*(i+j) ≤ k+l) (by omega : 2*m ≤ k+l)
  push_cast at e
  linarith

lemma total_error (f g : ℕ → ℚ) (u : Limit x k H) (v : Limit y l H)
    (s : signed k f) (t : signed l g) (a : m ≤ k) (b : m ≤ l) :
    let q := slope (x+y) (k+l)
    (m:ℚ)*|form x y k l f g - tilt x k f q * tilt y l g q| ≤
      (2*H^2+4*H)*(2*H)*(2*H) := by
  intro q
  let I := range ((k+1)/2)
  let J := range ((l+1)/2)
  let R (i j : ℕ) := piece x k f i * piece y l g j * (gap (x+y) k l i j - q^(i+j))
  have eq : form x y k l f g - tilt x k f q * tilt y l g q = ∑ i ∈ I, ∑ j ∈ J, R i j := by
    unfold form tilt
    rw [sum_mul,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold R;rw [pow_add];ring
  have hp := u.pos
  have w : 0 ≤ ∑ j ∈ J, |piece y l g j| := sum_nonneg fun _ _ => abs_nonneg _
  rw [eq]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left (sum_piece u s)
    (by positivity : 0 ≤ 2*H^2+4*H)) (sum_piece v t) w (by positivity))
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ (m:ℚ))).trans
  rw [mul_sum,mul_sum _ _ (2*H^2+4*H),sum_mul]
  refine sum_le_sum fun i hi => ?_
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ (m:ℚ))).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  simp only [I,J,mem_range] at hi hj
  have h := gap_cost (u.join v) (by omega : 2*i < k) (by omega : 2*j < l) a b
  simp only [R,q,abs_mul]
  linear_combination |piece x k f i| * |piece y l g j| * h

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {f g : ℕ → ℚ}

lemma product_bound {F G X Y B : ℚ} (p : 0 < H)
    (u : |G| ≤ H) (v : |X| ≤ 2*H)
    (a : (m:ℚ)*|X-F| ≤ 4*H^3) (b : (m:ℚ)*|Y-G| ≤ 4*H^3)
    (c : (m:ℚ)*|X*Y| ≤ B) :
    (m:ℚ)*|F*G| ≤ B+12*H^4 := by
  have t : |F*G| ≤ |X*Y| + |X-F| * |G| + |Y-G| * |X| := by
    calc
      _ = |X*Y - (X-F)*G - (Y-G)*X| := congrArg abs (by ring)
      _ ≤ |X*Y - (X-F)*G| + |(Y-G)*X| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul]
        apply add_le_add_left
        rw [←abs_mul (X-F) G]
        apply abs_sub
  have l := mul_le_mul a u (abs_nonneg _) (by positivity)
  have r := mul_le_mul b v (abs_nonneg _) (by positivity)
  linarith only [c,l,r,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℚ) m)]

/-- Any exact zero forces a quantitative near-zero of the product of two
    signed polynomials. The bound is uniform over all choices of signs. -/
theorem resonance (hf : Row k f) (hg : Row l g) (sf : signed k f) (sg : signed l g)
    (u : Limit x k H) (v : Limit y l H) (a : m ≤ k) (b : m ≤ l)
    (zero : box k l f g x y = 0) :
    let q := slope (x+y) (k+l)
    (m:ℚ)*|test k f (slope x k*q) * test l g (slope y l*q)| ≤ 20*H^4+16*H^3 := by
  intro q
  have e := total_error f g u v sf sg a b
  dsimp only at e
  rw [folded_zero hf hg zero,zero_sub,abs_neg] at e
  have w := u.join v
  have t := slope_nn (x+y) (k+l)
  have p := product_bound u.pos (test_le sg v t w.small) (abs_tilt u sf t w.small)
    (tilt_test u sf t w.tilt a) (tilt_test v sg t w.tilt b) e
  exact p.trans (le_of_eq (by ring))

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

def ratio (x k i : ℕ) := ((x:ℚ)+2+i)/(x+k+1-i)

lemma denom_pos (x : ℕ) (s : i ≤ k) : 0 < (x:ℚ)+k+1-i := by
  have t : (i:ℚ) ≤ k := by exact_mod_cast s
  linarith [Nat.cast_nonneg (α:=ℚ) x]

lemma advance (x : ℕ) (s : i < k) : axis x k (i+1) = axis x k i * ratio x k i := by
  rw [ratio,←mul_div_assoc,eq_div_iff (denom_pos x s.le).ne',mul_comm,axis_next x s,mul_comm]

lemma ratio_pos (x : ℕ) (s : i ≤ k) : 0 < ratio x k i :=
  div_pos (by positivity) (denom_pos x s)

lemma ratio_mono (x : ℕ) (h : i ≤ j) (s : j ≤ k) : ratio x k i ≤ ratio x k j := by
  have p : (i:ℚ) ≤ j := by exact_mod_cast h
  unfold ratio
  exact div_le_div₀ (by positivity) (by linarith) (denom_pos x s) (by linarith)

/-- Log convexity gives increasing products of consecutive quotients. -/
lemma move_right (x : ℕ) (h : a ≤ b) (t : b+n ≤ k) :
    axis x k (a+n) * axis x k b ≤ axis x k a * axis x k (b+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,advance x (by omega : a+n < k),
      advance x (by omega : b+n < k)]
    rw [mul_right_comm,←mul_assoc (axis x k a)]
    exact mul_le_mul (ih (by omega))
      (ratio_mono x (by omega) (by omega)) (ratio_pos x (by omega)).le
      (mul_pos (axis_pos _ _ _) (axis_pos _ _ _)).le

lemma sub_product (x : ℕ) (t : a+b ≤ k) :
    axis x k a * axis x k b ≤ axis x k (a+b) := by
  simpa only [zero_add,axis_zero,one_mul,mul_comm (axis x k b) (axis x k a)]
    using move_right x (Nat.zero_le a) t

lemma mirror_ratio (z : ℕ) (a : 2*i < k) (b : 2*j < l) :
    axis z (k+l) (i+j)*axis z (k+l) l ≤ axis z (k+l) (i+(l-j)) := by
  have r := sub_product z (show k+j ≤ k+l by omega)
  rw [←axis_flip z (show k ≤ k+l by omega),show k+l-k=l by omega,
      ←axis_flip z (show k+j ≤ k+l by omega),show k+l-(k+j)=l-j by omega] at r
  have u := move_right z (show j ≤ l-j by omega) (show l-j+i ≤ k+l by omega)
  rw [Nat.add_comm j i,Nat.add_comm (l-j) i] at u
  apply le_of_mul_le_mul_left _ (axis_pos z (k+l) j)
  exact le_trans (le_of_eq (by ring :
    axis z (k+l) j * (axis z (k+l) (i+j)*axis z (k+l) l) =
    axis z (k+l) (i+j) * (axis z (k+l) l*axis z (k+l) j)))
    ((mul_le_mul_of_nonneg_left r (axis_pos _ _ _).le).trans u)

lemma gap_nn (z : ℕ) (a : 2*i < k) (b : 2*j < l) : 0 ≤ gap z k l i j := by
  rw [gap,sub_nonneg]
  rcases le_or_gt (2*(i+(l-j))) (k+l) with h|h
  · exact decreasing z (by omega) h
  rw [←axis_flip z (show i+(l-j) ≤ k+l by omega)]
  exact decreasing z (by omega) (by omega)

lemma cap_gap (z : ℕ) (a : 2*i < k) (b : 2*j < l) :
    gap z k l i j ≤ axis z (k+l) j * gap z k l 0 0 := by
  have t := gap_nn z (by omega : 2*0 < k) (by omega : 2*0 < l)
  have s := mul_le_mul_of_nonneg_right
    (decreasing z (show j ≤ i+j by omega) (by omega : 2*(i+j) ≤ k+l)) t
  apply le_trans _ s
  simp only [gap,zero_add,Nat.sub_zero,axis_zero]
  linarith only [mirror_ratio z a b]

lemma gap_positive (z : ℕ) (a : 0 < k) (b : 0 < l) : 0 < gap z k l 0 0 := by
  have u : axis z (k+l) 1 < 1 := by
    rw [advance z (by omega : 0 < k+l),axis_zero,one_mul,ratio,div_lt_one (denom_pos _ (by omega))]
    have h : (2:ℚ) ≤ ((k+l:ℕ):ℚ) := by exact_mod_cast (show 2 ≤ k+l by omega)
    simp only [Nat.cast_zero]
    linarith
  simp only [gap,zero_add,Nat.sub_zero,axis_zero,sub_pos]
  rcases le_or_gt l k with e|e
  · exact (decreasing z b (by omega)).trans_lt u
  rw [←axis_flip z (by omega : l ≤ k+l),Nat.add_sub_cancel]
  exact (decreasing z a (by omega)).trans_lt u
end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {q : ℚ}

lemma pull_axis (x : ℕ) (u : i ≤ k) :
    axis x (k+2) (i+1) = ((x:ℚ)+2)/(x+k+3)*axis (x+1) k i := by
  induction i with
  | zero =>
    rw [axis_zero,mul_one,advance x (by omega : 0 < k+2),axis_zero,one_mul,ratio]
    push_cast
    ring
  | succ i ih =>
    rw [advance x (show i+1 < k+2 by omega),ih (by omega),advance (x+1) (show i < k by omega)]
    have r : ratio x (k+2) (i+1) = ratio (x+1) k i := by
      unfold ratio
      push_cast
      congr 1 <;> ring
    rw [r,mul_assoc]

lemma pull_mass (x : ℕ) (u : 2*n ≤ k) :
    mass x (k+2) (n+1) = 1+((x:ℚ)+2)/(x+k+3)*mass (x+1) k n := by
  rw [mass,mass,sum_range_succ',axis_zero,add_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  exact pull_axis _ (by omega)

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

lemma bill (x : ℕ) (p : 0 < k) (v : 2*n ≤ k) :
    ((k:ℚ)-n)*mass x k n ≤ (x:ℚ)+k+2 := by
  have b := budget x p v
  have c : (2:ℚ)*n ≤ k := by exact_mod_cast v
  have t : 0 ≤ flux x k (n+1) := by
    exact mul_nonneg (by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) x,Nat.cast_nonneg (α:=ℚ) n])
      (axis_pos _ _ _).le
  linarith only [t,b]

lemma joint_charge {q : ℚ} (p : 2 < k) (v : 2*n ≤ k)
    (t : (x:ℚ)+2 ≤ q*((k:ℚ)-n-1)) (e : 0 ≤ q) :
    mass x k n ≤ 1+q := by
  cases n with
  | zero => simp [mass,axis_zero];linarith
  | succ n =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' p.le
    have h : 2*n ≤ m := by omega
    rw [pull_mass x h,add_le_add_iff_left,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    push_cast at t
    have u : (n:ℚ) < m := by exact_mod_cast (show n < m by omega)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr u)
    have r := bill (x+1) (show 0 < m by omega) h
    push_cast at r
    linarith only [mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (x:ℚ)+2),
      mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (x:ℚ)+m+3)]

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

lemma axis_shift (x : ℕ) (u : 2*i+n ≤ k) :
    axis x k (i+n) = axis x k i * axis (x+i) (k-2*i) n := by
  induction n with
  | zero => simp [axis_zero]
  | succ n ih =>
    rw [←Nat.add_assoc,advance x (by omega : i+n<k),ih (by omega),
      advance (x+i) (by omega : n < k-2*i)]
    have r : ratio x k (i+n) = ratio (x+i) (k-2*i) n := by
      unfold ratio
      rw [Nat.cast_sub (show 2*i ≤ k by omega)]
      push_cast
      congr 1 <;> ring
    rw [r,mul_assoc]

lemma gap_exchange (z : ℕ) (a : 2*i < k) (b : 2*j < l) :
    gap z k l i j = gap z l k j i := by
  unfold gap
  rw [Nat.add_comm l k,Nat.add_comm j i,
    ← axis_flip z (show j+(k-i) ≤ k+l by omega),
    show k+l-(j+(k-i))=i+(l-j) by omega]

lemma gap_drift (z : ℕ) (a : 2*i < k) (b : 2*j < l) :
    gap z k l i j ≤ axis (z+i) (k+l-2*i) j * gap z k l i 0 := by
  have t := move_right z (show i ≤ k-i by omega) (by omega : k-i+j ≤ k+l)
  rw [←axis_flip z (by omega : k-i+j ≤ k+l),show k+l-(k-i+j)=i+(l-j) by omega,
      ←axis_flip z (by omega : k-i ≤ k+l),show k+l-(k-i)=i+l by omega] at t
  rw [axis_shift z (by omega : 2*i+j ≤ k+l),mul_assoc] at t
  have h := le_of_mul_le_mul_left t (axis_pos z (k+l) i)
  simp only [gap,Nat.sub_zero,add_zero]
  rw [axis_shift z (by omega : 2*i+j ≤ k+l)]
  linarith only [h]

lemma gap_shrink (z : ℕ) (a : 2*i < k) (b : 2*j < l) :
    gap z k l i j ≤ gap z k l 0 j := by
  rw [gap_exchange z a b,gap_exchange z (by omega : 2*0 < k) b]
  apply (gap_drift z b a).trans
  apply mul_le_of_le_one_left (gap_nn _ b (by omega))
  exact (decreasing (z+j) (Nat.zero_le i) (by omega)).trans (axis_zero _ _).le

lemma next_ratio (x : ℕ) (p : 0 < m) (t : (m-1)*x+(m+1)*i+2*m ≤ k+1) :
    ratio x k i ≤ 1/(m:ℚ) := by
  have b : ((m:ℚ)-1)*x+(m+1)*i+2*m ≤ k+1 := by
    have r : (((m-1:ℕ):ℚ))*x+((m:ℚ)+1)*i+2*m ≤ k+1 := by exact_mod_cast t
    rwa [Nat.cast_sub p,Nat.cast_one] at r
  have c : i ≤ k := by
    have := Nat.mul_le_mul_right i (show 1 ≤ m+1 by omega)
    omega
  rw [ratio,div_le_div_iff₀ (denom_pos _ c) (by positivity)]
  linarith only [b]

lemma axis_power (x : ℕ) (p : 0 < m) (c : n ≤ k)
    (t : (m-1)*x+(m+1)*n+(m-1) ≤ k) :
    axis x k n ≤ (1/(m:ℚ))^n := by
  induction n with
  | zero => simp [axis_zero]
  | succ n ih =>
    rw [Nat.mul_succ] at t
    rw [advance x c,pow_succ]
    exact mul_le_mul (ih (by omega) (by omega)) (next_ratio x p (by omega))
      (ratio_pos x (by omega)).le (by positivity)

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

def smallLetters (n : ℕ) (v₁ : ℕ → ℚ) := ∀ j < n, |v₁ (j+1)| ≤ 1

def score (z k l n : ℕ) (v₁ : ℕ → ℚ) (i : ℕ) :=
  gap z k l i 0 + ∑ j ∈ range n, v₁ (j+1) * gap z k l i (j+1)

def rest (z K n : ℕ) := ∑ j ∈ range n, axis z K (j+1)

lemma rest_mass (z k n : ℕ) : rest z k n = mass z k n - 1 := by
  rw [mass,sum_range_succ',axis_zero,add_sub_cancel_right]
  rfl

lemma head_cost (z : ℕ) (h : 0 < k) (b : 2*n < l) :
    ∑ j ∈ range n, gap z k l 0 (j+1) ≤ rest z (k+l) n * gap z k l 0 0 := by
  rw [rest,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  exact cap_gap _ (by omega) (by omega)

lemma score_low (s : smallLetters n v₁) (a : 2*i < k) (b : 2*n < l) (z : ℕ) :
    gap z k l i 0 - ∑ j ∈ range n, gap z k l i (j+1) ≤ score z k l n v₁ i := by
  rw [score,sub_eq_add_neg,←sum_neg_distrib]
  apply add_le_add_right
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  have u := gap_nn z a (by omega : 2*(j+1) < l)
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (s j hj)).1 u]

lemma at_zero (s : smallLetters n v₁) (h : 0 < k) (b : 2*n < l)
    (u : rest z (k+l) n ≤ q) :
    (1-q)*gap z k l 0 0 ≤ score z k l n v₁ 0 := by
  have r := gap_positive z h (show 0<l by omega)
  apply le_trans _ (score_low s (by omega : 2*0 < k) b z)
  linarith only [mul_le_mul_of_nonneg_right u r.le,head_cost z h b]

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma above_total (s : smallLetters n v₁) (a : 2*i < k) (b : 2*n < l)
    (room : 2*i+l ≤ k)
    (budget₀ : rest z (k+l) n ≤ 1-axis z (k+l) l) :
    score z k l n v₁ i ≤ score z k l n v₁ 0 := by
  let C := axis z (k+l)
  have f : 0 ≤ 1-C i := by
    rw [sub_nonneg]
    exact (decreasing z (Nat.zero_le i) (by omega : 2*i ≤ k+l)).trans (axis_zero _ _).le
  have t := sum_le_sum (s:=range n) (fun j hj => show
      v₁ (j+1) * gap z k l i (j+1) - v₁ (j+1) * gap z k l 0 (j+1) ≤
        (1-C i) * C (j+1) by
    rw [mem_range] at hj
    have d := sub_nonneg.mpr (gap_shrink z a (by omega : 2*(j+1) < l))
    have r := (abs_le.mp (s j hj)).1
    have h := mul_le_mul_of_nonneg_right r d
    have p := sub_product z (show i+(j+1) ≤ k+l by omega)
    have q := decreasing z (show l-(j+1) ≤ i+(l-(j+1)) by omega)
      (by omega : 2*(i+(l-(j+1))) ≤ k+l)
    simp only [gap,zero_add] at h ⊢
    unfold C
    linarith only [h,p,q])
  rw [sum_sub_distrib,←mul_sum] at t
  have e : (1-C i) * (∑ j ∈ range n, C (j+1)) ≤ (1-C i) * (1-C l) :=
    mul_le_mul_of_nonneg_left budget₀ f
  have w : gap z k l i 0 - gap z k l 0 0 ≤ -(1-C i)*(1-C l) := by
    simp only [gap,zero_add,Nat.sub_zero,add_zero,axis_zero,C]
    linarith only [sub_product z (by omega : i+l ≤ k+l)]
  unfold score
  linarith only [t,e,w]

lemma early_low (s : smallLetters n v₁) (a : 2*i < k) (b : 2*n < l)
    (room : z+3*i+n+3 ≤ k+l) :
    0 ≤ score z k l n v₁ i := by
  have q : rest (z+i) (k+l-2*i) n ≤ 1 := by
    rw [rest_mass]
    have h := joint_charge (x:=z+i) (q:=1) (show 2 < k+l-2*i by omega)
      (show 2*n ≤ k+l-2*i by omega) (by
        have v : z+i+2+n+1 ≤ k+l-2*i := by omega
        have w : ((z+i:ℕ):ℚ)+2+n+1 ≤ ((k+l-2*i:ℕ):ℚ) := by exact_mod_cast v
        linarith only [w]) (by norm_num)
    linarith
  apply le_trans _ (score_low s a b z)
  rw [sub_nonneg]
  have r := gap_nn z a (show 2*0 < l by omega)
  apply le_trans _ ((mul_le_mul_of_nonneg_right q r).trans (one_mul _).le)
  rw [rest,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  exact gap_drift _ a (by omega)

lemma half_growth (v : z+3*n+1 ≤ k) :
    rest z k n ≤ 1-(1/2:ℚ)^n := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    rw [rest,sum_range_succ,pow_succ]
    have r := ih (by omega)
    unfold rest at r
    have t : axis z k (n+1) ≤ (1/2:ℚ)^(n+1) := by
      simpa using axis_power z (by decide : 0<2)
        (by omega : n+1 ≤ k) (by omega)
    rw [pow_succ] at t
    linarith only [r,t]

lemma initial_plateau (s : smallLetters n v₁) (a : 2*i < k) (b : 2*n < l)
    (short : 2*i+l ≤ k)
    (room : z+3*i+n+3 ≤ k+l) (cheap : z+3*n+1 ≤ k+l) :
    |score z k l n v₁ i| ≤ score z k l n v₁ 0 := by
  rw [abs_of_nonneg (early_low s a b room)]
  apply above_total s a b short
  have r : axis z (k+l) n ≤ (1/2:ℚ)^n := by
    simpa using axis_power z (by decide : 0<2) (by omega : n ≤ k+l) (by omega)
  exact (half_growth cheap).trans (sub_le_sub_left
    ((decreasing z (show n ≤ l by omega) (by omega)).trans r) 1)

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

def billSum (x k : ℕ) (u : ℕ → ℚ) :=
  ∑ i ∈ range ((k-1)/2), axis x k (i+1) * |u (i+1)|

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma signed_one (h : signed k f) (n : f 0 ≠ 0) : |f 0|=1 := by
  rcases (h 0 (Nat.zero_le _)).resolve_left n with t|t <;> norm_num [t]

lemma scored_form (x y k : ℕ) (s : signed l g) (e : g 0 ≠ 0) (u : 0 < l) (f : ℕ → ℚ) :
    g 0 * form x y k l f g =
      ∑ i ∈ range ((k+1)/2), piece x k f i *
        score (x+y) k l ((l-1)/2) (fun j => g 0 * piece y l g j) i := by
  have v : g 0*g 0=1 := by
    rcases (s 0 (Nat.zero_le _)).resolve_left e with t|t <;> norm_num [t]
  have z : g 0*piece y l g 0=1 := by rw [piece,axis_zero,mul_one,v]
  rw [form,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (l+1)/2=(l-1)/2+1 by omega,sum_range_succ',score,add_comm,mul_add,mul_add,
    mul_sum,mul_sum]
  congr 1
  · rw [show g 0*(piece x k f i * piece y l g 0 * gap (x+y) k l i 0) =
      piece x k f i * (g 0*piece y l g 0)*gap (x+y) k l i 0 by ring,z,mul_one]
  exact sum_congr rfl fun j _ => by ring

lemma score_payment {u : ℕ → ℚ} (a : 0 < k) (s : signed k f) (e : f 0 ≠ 0)
    (t : ∑ i ∈ range ((k+1)/2), piece x k f i*u i = 0) :
    u 0 ≤ billSum x k u := by
  rw [show (k+1)/2=(k-1)/2+1 by omega,sum_range_succ'] at t
  have eq : ∑ i ∈ range ((k-1)/2), piece x k f (i+1)*u (i+1) = -(piece x k f 0*u 0) :=
    eq_neg_of_add_eq_zero_left t
  have h := abs_sum_le_sum_abs (fun i => piece x k f (i+1)*u (i+1)) (range ((k-1)/2))
  rw [eq,abs_neg,abs_mul,piece,abs_mul,signed_one s e,axis_zero,abs_one,one_mul,one_mul] at h
  apply ((le_abs_self _).trans h).trans
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [abs_mul,piece,abs_mul,abs_of_pos (axis_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (axis_pos _ _ _).le (abs_letter s (by omega))) (abs_nonneg _)

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

def smallSum (x k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => smallSum x k n + low x (n+1)*low x (k-(n+1))

def num (k : ℕ) := if k≤11 then 3 else if k≤27 then 3 else 2
def den (k : ℕ) := if k≤11 then 4 else 5

def table : ℕ → Bool
  | 0 => true
  | k+1 =>
    let x := (k+1)/4
    decide (den (k+1)*smallSum x (k+1) (k/2) ≤ num (k+1)*low x (k+1)) && table k

set_option maxHeartbeats 3000000 in
theorem table_ok : table 63 = true := by decide +kernel

lemma sample (p : k ≤ n) (t : table n = true) :
    den k*smallSum (k/4) k ((k-1)/2) ≤ num k*low (k/4) k := by
  induction n with
  | zero => have : k=0 := by omega
            simp [this,smallSum]
  | succ n ih =>
    rw [table,Bool.and_eq_true,decide_eq_true_eq] at t
    rcases Nat.eq_or_lt_of_le p with e|e
    · subst k
      exact t.1
    exact ih (by omega) t.2

lemma sum_formula (x k n : ℕ) :
    rest x k n = (smallSum x k n:ℚ)/low x k := by
  induction n with
  | zero => simp [rest,smallSum]
  | succ n ih =>
    rw [rest,sum_range_succ,←rest,ih,smallSum,Nat.cast_add,add_div]
    congr 1
    simp only [axis,weight,Polynomial.eval_mul,low_eval,Nat.sub_zero,Nat.cast_mul]
    simp [low]

lemma axis_raise (u : x ≤ y) (t : 2*i ≤ k) : axis x k i ≤ axis y k i := by
  induction i with
  | zero => simp only [axis_zero,le_refl]
  | succ i ih =>
    have h : i < k := by omega
    rw [advance x h,advance y h]
    apply mul_le_mul (ih (by omega)) _ (ratio_pos x h.le).le (axis_pos _ _ _).le
    rw [ratio,ratio,div_le_div_iff₀ (denom_pos _ h.le) (denom_pos _ h.le)]
    have r : 2*(i:ℚ)+2 ≤ k := by exact_mod_cast (show 2*i+2 ≤ k by omega)
    have v : (x:ℚ) ≤ y := by exact_mod_cast u
    linarith only [mul_nonneg (sub_nonneg.mpr v)
      (by linarith only [r] : 0 ≤ (k:ℚ)-2*i-1)]

theorem rest_small (a : 4*x ≤ k) (p : k ≤ 63) :
    rest x k ((k-1)/2) ≤ (num k:ℚ)/den k := by
  have v : rest x k ((k-1)/2) ≤ rest (k/4) k ((k-1)/2) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    exact axis_raise (by omega) (by omega)
  apply v.trans
  rw [sum_formula,div_le_div_iff₀ (by exact_mod_cast low_pos _ _)
    (by unfold den;split <;> norm_num),mul_comm]
  exact_mod_cast sample p table_ok

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

def share (k : ℕ) := ((k:ℚ)+1)/(2*k+1)
def tiltOne (y l : ℕ) := ((y:ℚ)+2)/(y+l+1)
def load₂ (y z k l n : ℕ) := tiltOne y l * rest z (k+l) n

lemma share_pos (k : ℕ) : 0 < share k := by unfold share;positivity
lemma tilt_pos (y l : ℕ) : 0 < tiltOne y l := by unfold tiltOne;positivity

lemma tilt_first (v : 0 < l) : axis y l 1 = tiltOne y l := by
  rw [advance y (show 0<l from v),axis_zero,one_mul,ratio,tiltOne]
  simp

lemma tilt_le (y : ℕ) (u : 0 < l) : tiltOne y l ≤ 1 := by
  have t : (1:ℚ) ≤ l := by exact_mod_cast u
  rw [tiltOne,div_le_one (by positivity)]
  linarith

lemma rest_nonneg (z k n : ℕ) : 0 ≤ rest z k n :=
  sum_nonneg fun _ _ => (axis_pos _ _ _).le

lemma ration (p : 0 < i) (a : 2*i < k) (b : 2*j < l)
    (t : 2*z+l ≤ 2*k) :
    gap z k l i j ≤ share k * gap z k l 0 j := by
  rw [gap_exchange z a b,gap_exchange z (by omega : 2*0 < k) b]
  apply (gap_drift z b a).trans
  apply mul_le_mul_of_nonneg_right _ (gap_nn _ b (by omega))
  apply (decreasing (z+j) p (by omega : 2*i ≤ l+k-2*j)).trans
  rw [tilt_first (by omega : 0<l+k-2*j),tiltOne,share,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [Nat.cast_sub (by omega : 2*j ≤ l+k)]
  push_cast
  have s : 2*(j:ℚ)+1 ≤ l := by exact_mod_cast (show 2*j+1 ≤ l by omega)
  have f : (z:ℚ)+j+1 ≤ k := by exact_mod_cast (show z+j+1 ≤ k by omega)
  have w := Nat.cast_nonneg (α:=ℚ) k
  linarith only [s, mul_le_mul_of_nonneg_left f w,mul_le_mul_of_nonneg_left s w]

def controlled (y l n : ℕ) (v₁ : ℕ → ℚ) := ∀ j < n, |v₁ (j+1)| ≤ tiltOne y l

lemma restricted (y : ℕ) (sg : signed l g) (ng : g 0 ≠ 0) (b : 2*n < l) :
    controlled y l n (fun j => g 0 * piece y l g j) := by
  intro j hj
  rw [abs_mul,signed_one sg ng,one_mul,piece,abs_mul,abs_of_pos (axis_pos _ _ _)]
  apply (mul_le_of_le_one_left (axis_pos _ _ _).le (abs_letter sg (by omega : j+1 ≤ l))).trans
  exact (decreasing y (show 1 ≤ j+1 by omega) (by omega : 2*(j+1) ≤ l)).trans
    (tilt_first (by omega)).le

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma head_allowance (b : 2*n < l) (pk : 0 < k) (s : controlled y l n v₁) (z : ℕ) :
    (1-load₂ y z k l n)*gap z k l 0 0 ≤ score z k l n v₁ 0 := by
  let B := tiltOne y l
  have p := mul_le_mul_of_nonneg_left (head_cost z pk b) (tilt_pos y l).le
  have v : ∑ j ∈ range n, -(v₁ (j+1) * gap z k l 0 (j+1)) ≤
      B * ∑ j ∈ range n, gap z k l 0 (j+1) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    rw [←neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (s j hj))
      (gap_nn _ (by omega) (by omega))
  rw [sum_neg_distrib] at v
  unfold B at v
  unfold score load₂
  linarith only [v,p]

lemma score_fraction (p : 0 < i) (a : 2*i < k) (b : 2*n < l)
    (t : 2*z+l ≤ 2*k) (s : controlled y l n v₁) :
    |score z k l n v₁ i| ≤ share k *
      (score z k l n v₁ 0 + load₂ y z k l n * gap z k l 0 0) := by
  let B := tiltOne y l
  let Q := share k
  let D (i j : ℕ) := gap z k l i j
  have h : 0 ≤ Q := (share_pos k).le
  have f : 0 ≤ B := (tilt_pos y l).le
  have r : 0 < k := by omega
  have w : ∑ j ∈ range n, Q*B*D 0 (j+1) ≤ Q*(load₂ y z k l n * D 0 0) := by
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (head_cost z r b) (mul_nonneg h f)).trans
      (le_of_eq (by unfold load₂ D B;ring))
  have g : 0 ≤ D i 0 := gap_nn z a (by omega)
  have c := ration p a (show 2*0<l by omega) t
  have low : (∑ j ∈ range n, -(v₁ (j+1)*D i (j+1))) ≤ ∑ j ∈ range n, Q*B*D 0 (j+1) := by
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have d := ration p a (show 2*(j+1) < l by omega) t
    rw [←neg_mul,mul_comm Q B,mul_assoc]
    exact mul_le_mul ((neg_le_abs _).trans (s j hj)) d (gap_nn _ a (by omega)) f
  have hi : ∑ j ∈ range n, (v₁ (j+1)*D i (j+1)-Q*(v₁ (j+1)*D 0 (j+1))) ≤
      ∑ j ∈ range n, Q*B*D 0 (j+1) := by
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have d : D i (j+1) ≤ Q * D 0 (j+1) := ration p a (by omega) t
    have e : -B ≤ v₁ (j+1) := (abs_le.mp (s j hj)).1
    have nn : 0 ≤ D i (j+1) := gap_nn z a (by omega)
    linarith only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr d),mul_nonneg f nn]
  rw [sum_sub_distrib,←mul_sum] at hi
  rw [sum_neg_distrib] at low
  have q₀ : 0 ≤ score z k l n v₁ 0 := by
    have z₁ : load₂ y z k l n ≤ 1 := by
      have dm := half_growth (by omega : z+3*n+1≤k+l)
      exact (mul_le_of_le_one_left (rest_nonneg _ _ _) (tilt_le _ (by omega))).trans
        (dm.trans (sub_le_self _ (by positivity)))
    exact (mul_nonneg (sub_nonneg.mpr z₁)
      (gap_nn _ (by omega) (by omega))).trans (head_allowance b r s z)
  unfold score at q₀ ⊢
  unfold D at g
  unfold D Q at hi low w
  unfold Q at h
  rw [abs_le]
  constructor <;> linarith only [hi,low,w,c,g,mul_nonneg h q₀]

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma fee_contra {A L D U Q : ℚ} (a : 0 ≤ A) (q : 0 ≤ Q) (d : 0 < D)
    (l : 0 ≤ L) (c : (1-L)*D ≤ U) (t : A*Q+L < 1) :
    A*(Q*(U+L*D)) < U := by
  have b : A*Q < 1-L := by linarith
  have w := (mul_nonneg a q).trans_lt b
  have p := (mul_pos w d).trans_le c
  rw [←mul_assoc]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right b (show 0 < U+L*D by positivity))
  linarith only [mul_le_mul_of_nonneg_left c l]

lemma by_fraction (pk : 0 < k) (b : 2*n < l) (t : 2*z+l ≤ 2*k)
    (s : controlled y l n v₁)
    (fee : rest x k ((k-1)/2) * share k + load₂ y z k l n < 1) :
    billSum x k (score z k l n v₁) < score z k l n v₁ 0 := by
  apply lt_of_le_of_lt _
    (fee_contra (rest_nonneg _ _ _) (share_pos k).le (gap_positive z pk (by omega))
      (mul_nonneg (tilt_pos _ _).le (rest_nonneg _ _ _)) (head_allowance b pk s z) fee)
  rw [billSum,rest,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  exact mul_le_mul_of_nonneg_left (score_fraction (by omega) (by omega) b t s)
    (axis_pos _ _ _).le

lemma bound_fee {u w : ℚ} (a : rest x k ((k-1)/2) ≤ u)
    (b : share k ≤ w) (c : load₂ y z k l n ≤ q) (e : u*w+q < 1) :
    rest x k ((k-1)/2) * share k + load₂ y z k l n < 1 :=
  (add_le_add (mul_le_mul a b (share_pos _).le ((rest_nonneg _ _ _).trans a)) c).trans_lt e

lemma cheap_geom (b : 2*n < l) (t : 2*z+l ≤ 2*k) (y : ℕ) :
    load₂ y z k l n ≤ 1 - (1/2:ℚ)^n :=
  (mul_le_of_le_one_left (rest_nonneg _ _ _) (tilt_le _ (by omega))).trans
    (half_growth (by omega))

lemma at_most_two (b : 2*n < l) (t : 2*z+l ≤ 2*k) (y : ℕ) (u : n ≤ 2) :
    load₂ y z k l n ≤ 3/4 := by
  apply (cheap_geom b t y).trans
  interval_cases n <;> norm_num

lemma at_most_one (b : 2*n < l) (t : 2*z+l ≤ 2*k) (y : ℕ) (u : n ≤ 1) :
    load₂ y z k l n ≤ 1/2 := by
  apply (cheap_geom b t y).trans
  interval_cases n <;> norm_num

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma load_geom {p : ℚ} (b : 2*n < l) (t : 2*z+l ≤ 2*k)
    (u : tiltOne y l ≤ p) : load₂ y z k l n ≤ p*(1-(1/2:ℚ)^n) :=
  mul_le_mul u (half_growth (by omega)) (rest_nonneg _ _ _) ((tilt_pos _ _).le.trans u)

lemma load_frac {p : ℚ} (b : 2*n < l) (h : 2 < k+l)
    (u : tiltOne y l ≤ p) (e : 0 ≤ q)
    (v : (z:ℚ)+2 ≤ q*(((k+l:ℕ):ℚ)-n-1)) : load₂ y z k l n ≤ p*q := by
  apply mul_le_mul u _ (rest_nonneg _ _ _) ((tilt_pos _ _).le.trans u)
  rw [rest_mass]
  linarith only [joint_charge h (show 2*n ≤ k+l by omega) v e]

lemma load11 (b : 2*n < l) (t : 2*z+l ≤ 2*k) (j : 4*y+2*l ≤ 3*k) (h : k≤11) :
    load₂ y z k l n ≤ 13/25 := by
  rcases le_or_gt n 1 with s|s
  · exact (at_most_one b t y s).trans (by norm_num)
  have f : tiltOne y l ≤ 31/47 := by
    rw [tiltOne,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (y+2)*47 ≤ 31*(y+l+1) by omega)
  apply (load_frac b (by omega : 2 < k+l) f (by norm_num : (0:ℚ) ≤ 10/13) _).trans
  · norm_num
  have v : 13*(z+2)+10*(n+1) ≤ 10*(k+l) := by omega
  have r : 13*((z:ℚ)+2)+10*(n+1) ≤ 10*((k+l:ℕ):ℚ) := by exact_mod_cast v
  linarith only [r]

lemma load27 (b : 2*n < l) (t : 2*z+l ≤ 2*k) (j : 4*y+2*l ≤ 3*k) (h : k≤27) :
    load₂ y z k l n ≤ 127/200 := by
  rcases le_or_gt n 1 with s|s
  · exact (at_most_one b t y s).trans (by norm_num)
  by_cases e : n=2
  · have f : tiltOne y l ≤ 79/95 := by
      rw [tiltOne,div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (y+2)*95 ≤ 79*(y+l+1) by omega)
    exact (load_geom b t f).trans (by rw [e];norm_num)
  have f : tiltOne y l ≤ 75/99 := by
    rw [tiltOne,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (y+2)*99 ≤ 75*(y+l+1) by omega)
  apply (load_frac b (by omega : 2 < k+l) f (by norm_num : (0:ℚ) ≤ 25/30) _).trans
  · norm_num
  have v : 30*(z+2)+25*(n+1) ≤ 25*(k+l) := by omega
  have r : 30*((z:ℚ)+2)+25*(n+1) ≤ 25*((k+l:ℕ):ℚ) := by exact_mod_cast v
  linarith only [r]

lemma load63 (b : 2*n < l) (t : 2*z+l ≤ 2*k) (j : 4*y+2*l ≤ 3*k) (h : k≤63) :
    load₂ y z k l n ≤ 79/100 := by
  rcases le_or_gt n 2 with s|s
  · exact (at_most_two b t y s).trans (by norm_num)
  by_cases e : n=3
  · have f : tiltOne y l ≤ 183/207 := by
      rw [tiltOne,div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (y+2)*207 ≤ 183*(y+l+1) by omega)
    exact (load_geom b t f).trans (by rw [e];norm_num)
  have f : tiltOne y l ≤ 179/211 := by
    rw [tiltOne,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (y+2)*211 ≤ 179*(y+l+1) by omega)
  apply (load_frac b (by omega : 2 < k+l) f (by norm_num : (0:ℚ) ≤ 60/67) _).trans
  · norm_num
  have v : 67*(z+2)+60*(n+1) ≤ 60*(k+l) := by omega
  have r : 67*((z:ℚ)+2)+60*(n+1) ≤ 60*((k+l:ℕ):ℚ) := by exact_mod_cast v
  linarith only [r]

lemma share52 (h : 28 ≤ k) : share k ≤ 13/25 := by
  rw [share,div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show (k+1)*25 ≤ 13*(2*k+1) by omega)

theorem fee63 (a : 4*x ≤ k) (b : 2*n < l) (t : 2*z+l ≤ 2*k)
    (j : 4*y+2*l ≤ 3*k) (h : k≤63) :
    rest x k ((k-1)/2) * share k + load₂ y z k l n < 1 := by
  have p := rest_small a h
  by_cases e : k≤1
  · rw [show (k-1)/2=0 by omega,rest,sum_range_zero,zero_mul,zero_add]
    exact (load11 b t j (by omega)).trans_lt (by norm_num)
  have d : share k ≤ 3/5 := by
    rw [share,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (k+1)*5 ≤ 3*(2*k+1) by omega)
  rcases le_or_gt k 11 with i|i
  · simp only [num,den,if_pos i,Nat.cast_ofNat] at p
    exact bound_fee p d (load11 b t j i) (by norm_num)
  rcases le_or_gt k 27 with w|w
  · simp only [num,den,if_neg i.not_ge,if_pos w,Nat.cast_ofNat] at p
    exact bound_fee p d (load27 b t j w) (by norm_num)
  simp only [num,den,if_neg i.not_ge,if_neg w.not_ge,Nat.cast_ofNat] at p
  exact bound_fee p (share52 w) (load63 b t j h) (by norm_num)

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma shifted_budget (h : 64 ≤ k) (v : 4*x ≤ k) (p : 12*m ≤ k) (a : 2*r ≤ k-2*m) :
    mass (x+m) (k-2*m) r ≤ 2 := by
  have t : x+m+2+r+1 ≤ k-2*m := by omega
  have b : ((x+m:ℕ):ℚ)+2+r+1 ≤ ((k-2*m:ℕ):ℚ) := by exact_mod_cast t
  exact (joint_charge (x:=x+m) (q:=1) (by omega : 2 < k-2*m) a
    (by linarith only [b]) (by norm_num)).trans (by norm_num)

lemma begin_cost (h : 64 ≤ k) (v : 4*x ≤ k) :
    ratio x k 0 ≤ 2/9 ∧ ratio x k 1 ≤ 1/4 := by
  refine ⟨?_,next_ratio x (by decide : 0<4) (by norm_num;omega)⟩
  rw [ratio,div_le_div_iff₀ (denom_pos _ (by omega)) (by norm_num),Nat.cast_zero,add_zero,sub_zero]
  exact_mod_cast (show (x+2)*9 ≤ 2*(x+k+1) by omega)

lemma first_pair (h : 64 ≤ k) (v : 4*x ≤ k) :
    axis x k 1 ≤ 2/9 ∧ axis x k 2 ≤ 1/18 := by
  obtain ⟨c,d⟩ := begin_cost h v
  have p := ratio_pos x (show 1 ≤ k by omega)
  have f : axis x k 1 ≤ 2/9 := by rw [advance x (by omega : 0<k),axis_zero,one_mul];exact c
  rw [advance x (by omega : 1<k)]
  exact ⟨f,(mul_le_mul f d p.le (by norm_num)).trans (by norm_num)⟩

lemma tail_decomp (x : ℕ) (u : m ≤ r) (s : 2*r ≤ k) :
    ∑ j ∈ range (r+1-m), axis x k (m+j) =
      axis x k m * mass (x+m) (k-2*m) (r-m) := by
  rw [mass,mul_sum,show r+1-m=r-m+1 by omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  exact axis_shift x (by omega)

lemma third_rest (h : 64 ≤ k) (v : 4*x ≤ k) :
    rest x k ((k-1)/2) ≤ 1/3 := by
  have e := tail_decomp x (show 2 ≤ (k-1)/2 by omega) (by omega : 2*((k-1)/2) ≤ k)
  have f := first_pair h v
  have t := shifted_budget h v (show 12*2 ≤ k by omega)
    (show 2*((k-1)/2-2) ≤ k-2*2 by omega)
  have q := mul_le_mul f.2 t (mass_nn _ _ _) (by norm_num)
  rw [←e] at q
  have a : rest x k ((k-1)/2) = axis x k 1 +
      ∑ j ∈ range ((k-1)/2+1-2), axis x k (2+j) := by
    have e₀ : (k-1)/2 = (k-1)/2+1-2+1 := by omega
    rw [rest]
    conv_lhs => rw [e₀,sum_range_succ',add_comm]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show j+1+1=2+j by omega]
  rw [a]
  linarith only [q,f.1]

lemma half_from_two (h : 64 ≤ k) (v : 4*x ≤ k) (p : 12*m ≤ k) (u : 2 ≤ m) :
    axis x k m ≤ 1/4 * (1/2:ℚ)^m := by
  induction m, u using Nat.le_induction with
  | base => exact (first_pair h v).2.trans (by norm_num)
  | succ m hm ih =>
    rw [advance x (by omega : m < k),pow_succ,←mul_assoc]
    exact mul_le_mul (ih (by omega)) (next_ratio x (by decide : 0<2) (by norm_num;omega))
      (ratio_pos _ (by omega)).le (by positivity)

lemma tight_tail (h : 64 ≤ k) (v : 4*x ≤ k) (p : 12*m ≤ k) (u : 2 ≤ m) :
    (∑ j ∈ range ((k-1)/2+1-m), axis x k (m+j)) ≤ 1/2*(1/2:ℚ)^m := by
  rw [tail_decomp x (by omega : m ≤ (k-1)/2) (by omega : 2*((k-1)/2) ≤ k)]
  apply (mul_le_mul (half_from_two h v p u)
    (shifted_budget h v p (by omega : 2*((k-1)/2-m) ≤ k-2*m)) (mass_nn _ _ _) (by positivity)).trans
  exact (le_of_eq (by ring))

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma corner_gap (z : ℕ) (a : 2*i < k) (b : 2*j < l) :
    gap z k l i j ≤ axis z (k+l) (i+j)*gap z k l 0 0 := by
  simp only [gap,zero_add,Nat.sub_zero,axis_zero]
  linarith only [mirror_ratio z a b]

lemma row_slack (h : 64 ≤ k) (p : 12*m ≤ k) (t : 2*z+l ≤ 2*k)
    (b : 2*n < l) (d : 3*m ≤ 2*n+1) :
    rest (z+m) (k+l-2*m) n ≤ 11/10 := by
  rw [rest_mass]
  have r : 10*(z+m+2)+11*(n+1) ≤ 11*(k+l-2*m) := by omega
  have v : 10*(((z+m:ℕ):ℚ)+2)+11*(n+1) ≤ 11*((k+l-2*m:ℕ):ℚ) := by exact_mod_cast r
  have c := joint_charge (x:=z+m) (q:=11/10) (show 2 < k+l-2*m by omega)
    (show 2*n ≤ k+l-2*m by omega) (by linarith only [v]) (by norm_num)
  linarith only [c]

lemma late_cost (h : 64 ≤ k) (p : 12*m ≤ k) (t : 2*z+l ≤ 2*k)
    (b : 2*n < l) (d : 3*m ≤ 2*n+1) (a : 2*i < k) (e : m ≤ i) :
    ∑ j ∈ range n, gap z k l i (j+1) ≤ (1/2:ℚ)^m*(11/10)*gap z k l 0 0 := by
  have pm : axis z (k+l) m ≤ (1/2:ℚ)^m := by
    simpa using axis_power z (by decide : 0<2) (by omega : m ≤ k+l) (by omega)
  have f := mul_le_mul pm (row_slack h p t b d) (rest_nonneg _ _ _) (by positivity)
  have g := gap_nn z (show 2*0<k by omega) (show 2*0<l by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right f g)
  rw [rest,mul_sum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  apply (corner_gap z a (by omega : 2*(j+1)<l)).trans
  apply mul_le_mul_of_nonneg_right _ g
  rw [←axis_shift z (by omega : 2*m+(j+1) ≤ k+l)]
  exact decreasing z (by omega) (by omega)

lemma late_control (h : 64 ≤ k) (p : 12*m ≤ k) (t : 2*z+l ≤ 2*k)
    (b : 2*n < l) (d : 3*m ≤ 2*n+1) (a : 2*i < k) (e : m ≤ i)
    (s : smallLetters n v₁) (u : 4*l < k) :
    |score z k l n v₁ i| ≤ score z k l n v₁ 0 + (1/2:ℚ)^m*(11/10)*gap z k l 0 0 := by
  have cost := late_cost h p t b d a e
  have cheap : z+3*n+1 ≤ k+l := by omega
  have r := half_growth cheap
  have pk : 0 < k := by omega
  have D := gap_positive z pk (show 0<l by omega)
  have q : (1/2:ℚ)^n*gap z k l 0 0 ≤ score z k l n v₁ 0 := by
    have d₁ := at_zero s pk b r
    rw [sub_sub_cancel] at d₁
    exact d₁
  have p₀ := (mul_pos (by positivity : 0 < (1/2:ℚ)^n) D).trans_le q
  have r₀ : axis z (k+l) n ≤ (1/2:ℚ)^n := by
    simpa using axis_power z (by decide : 0<2) (by omega : n ≤ k+l) (by omega)
  rw [abs_le]
  constructor
  · have f := gap_nn z a (show 2*0<l by omega)
    linarith only [cost,p₀,f,score_low s a b z]
  rcases le_or_gt i n with v|v
  · have y := above_total s a b (by omega)
      (r.trans (sub_le_sub_left ((decreasing z (show n ≤ l by omega) (by omega)).trans r₀) 1))
    exact y.trans (le_add_of_nonneg_right (by positivity))
  have g := corner_gap z a (show 2*0<l by omega)
  rw [Nat.add_zero] at g
  rw [score]
  apply add_le_add (g.trans ((mul_le_mul_of_nonneg_right
    ((decreasing z v.le (by omega : 2*i ≤ k+l)).trans r₀) D.le).trans q))
  apply le_trans _ cost
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  exact mul_le_of_le_one_left (gap_nn _ a (by omega)) ((le_abs_self _).trans (s j hj))

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma fine_bill {u : ℕ → ℚ} {d : ℚ} (a : 4*x ≤ k) (s : 64 ≤ k)
    (j : 12*m ≤ k) (um : 2 ≤ m)
    (p : 0 ≤ q) (e : 0 ≤ d)
    (b : ∀ i, 2*i < k → m ≤ i → |u i| ≤ q+d)
    (c : ∀ i, 2*i < k → i < m → |u i| ≤ q) :
    billSum x k u ≤ 1/3*q + 1/2*(1/2:ℚ)^m * d := by
  let t := (k-1)/2
  have pm : 0 < m := by omega
  have h : m ≤ t := by unfold t;omega
  have e₀ : billSum x k u - rest x k t * q =
      ∑ i ∈ range t, axis x k (i+1) * (|u (i+1)| - q) := by
    simp only [billSum,rest,sum_mul,mul_sub,sum_sub_distrib,t]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right (third_rest s a) p)
    (mul_le_mul_of_nonneg_right (tight_tail s a j um) e))
  rw [add_comm,←sub_le_iff_le_add]
  rw [show (k-1)/2=t from rfl,e₀,
    show t=m-1+(t+1-m) by omega,sum_range_add]
  rw [show m-1+(t+1-m)+1-m=t+1-m by omega]
  have f : ∑ i ∈ range (m-1), axis x k (i+1) * (|u (i+1)| - q) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    rw [mem_range] at hi
    apply mul_nonpos_of_nonneg_of_nonpos (axis_pos _ _ _).le
    exact sub_nonpos.mpr (c (i+1) (by unfold t at h;omega) (by omega))
  apply (add_le_of_nonpos_left f).trans
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  rw [show m-1+j+1=m+j by omega]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
    (by rw [add_comm d q];exact b (m+j) (by unfold t at hj;omega) (by omega))) (axis_pos _ _ _).le

end
end SignedBand.Sector

namespace SignedBand.Sector
open Finset
noncomputable section

variable {x y z k l m n i j r u v w a b c d t h M N D : ℕ} {H : ℚ}

variable {A : ℕ} {f g : ℕ → ℚ}

variable {v₁ : ℕ → ℚ} {q : ℚ}

lemma wide_enough (h : 64 ≤ k) (t : 2*z+l ≤ 2*k) (j : 4*y+2*l ≤ 3*k)
    (b : 2*n < l) (w : k ≤ 4*l) : load₂ y z k l n ≤ 3/4 := by
  have f : tiltOne y l ≤ 3/4 := by
    rw [tiltOne,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (y+2)*4 ≤ 3*(y+l+1) by omega)
  exact (load_geom b t f).trans (mul_le_of_le_one_right (by norm_num)
    (sub_le_self _ (by positivity)))

theorem full_score (s : controlled y l n v₁) (a : 4*x ≤ k) (t : 2*z+l ≤ 2*k)
    (j : 4*y+2*l ≤ 3*k) (pk : 0 < k) (b : 2*n < l) :
    billSum x k (score z k l n v₁) < score z k l n v₁ 0 := by
  rcases le_or_gt k 63 with h|h
  · exact by_fraction pk b t s (fee63 a b t j h)
  have hk : 64 ≤ k := h
  have f : load₂ y z k l n ≤ 3/4 →
      billSum x k (score z k l n v₁) < score z k l n v₁ 0 :=
    fun r => by_fraction pk b t s (bound_fee (third_rest hk a) (share52 (by omega)) r (by norm_num))
  rcases le_or_gt n 2 with v|v
  · exact f (at_most_two b t y v)
  rcases le_or_gt k (4*l) with u|u
  · exact f (wide_enough hk t j b u)
  have small : smallLetters n v₁ := fun i hi => (s i hi).trans (tilt_le _ (by omega))
  let m := (2*n+1)/3
  have p₁ : 12*m ≤ k := by unfold m;omega
  have p₂ : 2 ≤ m := by unfold m;omega
  have p₃ : 3*m ≤ 2*n+1 := by unfold m;omega
  let D := gap z k l 0 0
  let U := score z k l n v₁
  have pd : 0 < D := gap_positive z pk (by omega)
  have cheap : z+3*n+1 ≤ k+l := by omega
  have d : (1/2:ℚ)^n*D ≤ U 0 := by
    have r := at_zero small pk b (half_growth cheap)
    rw [sub_sub_cancel] at r
    exact r
  have p := (mul_pos (by positivity : 0 < (1/2:ℚ)^n) pd).trans_le d
  have late : ∀ i, 2*i < k → m ≤ i → |U i| ≤ U 0 + (1/2:ℚ)^m*(11/10)*D :=
    fun _ hi hm => late_control hk p₁ t b p₃ hi hm small u
  have early : ∀ i, 2*i < k → i < m → |U i| ≤ U 0 :=
    fun _ hi hm => initial_plateau small hi b (by omega) (by omega) cheap
  apply (fine_bill a hk p₁ p₂ p.le (by positivity : 0 ≤ (1/2:ℚ)^m*(11/10)*D) late early).trans_lt
  have r := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2)
    (by norm_num) (show n ≤ m+m by unfold m;omega)
  rw [pow_add] at r
  change 1/3*U 0 + 1/2*(1/2:ℚ)^m*((1/2:ℚ)^m*(11/10)*D) < U 0
  linarith only [mul_le_mul_of_nonneg_right r pd.le,d,p]

/-- The farther row may start anywhere in the closed first sixth. -/
theorem full_box (hf : Row k f) (hg : Row l g) (sf : signed k f) (sg : signed l g)
    (nf : f 0 ≠ 0) (ng : g 0 ≠ 0) (pk : 0 < k) (b : 0 < l)
    (far : 2*y+l ≤ 2*x+k) (side : 4*x ≤ k) : box k l f g x y ≠ 0 := by
  intro zero
  have h := scored_form x y k sg ng b f
  rw [folded_zero hf hg zero,mul_zero] at h
  have n : 2*((l-1)/2) < l := by omega
  have t := full_score (restricted y sg ng n) side
    (show 2*(x+y)+l ≤ 2*k by omega) (by omega) pk n
  exact t.not_ge (score_payment (by omega) sf nf h.symm)

end
end SignedBand.Sector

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

theorem angle : H2 := by
  intro k l x y a b sa sb ha hb na nb F eq E q A B
  have ra : Row k a := ⟨ha,0,Nat.zero_le _,na⟩
  have rb : Row l b := ⟨hb,0,Nat.zero_le _,nb⟩
  have pk : (0:ℚ) < k := by exact_mod_cast pos_k ra
  have pl : (0:ℚ) < l := by exact_mod_cast pos_k rb
  have lo : 1 ≤ E := le_add_of_nonneg_right (by positivity)
  have ex : Sector.Limit x k E := by
    refine ⟨pos_k ra,lo,?_⟩
    rw [←div_le_iff₀ pk]
    unfold E
    linarith [le_max_left (((x:ℚ)+2)/k) (((y:ℚ)+2)/l)]
  have ey : Sector.Limit y l E := by
    refine ⟨pos_k rb,lo,?_⟩
    rw [←div_le_iff₀ pl]
    unfold E
    linarith [le_max_right (((x:ℚ)+2)/k) (((y:ℚ)+2)/l)]
  have t := (as_box k l x y a b).symm.trans eq
  refine ⟨?_,?_,?_⟩
  · intro order
    by_contra! no
    exact Sector.full_box ra rb sa sb na nb (pos_k ra) (pos_k rb) order no t
  · intro order
    by_contra! no
    rw [SignedBand.swap] at t
    exact Sector.full_box rb ra sb sa nb na (pos_k rb) (pos_k ra) order no t
  have h := Sector.resonance ra rb sa sb ex ey (min_le_left k l) (min_le_right k l) t
  simpa only [A,B,q,Sector.test,Sector.slope,Nat.cast_add,add_assoc] using h

end
end TestProjection

theorem OMA.solution : OMA.R_mo_462058_R2_H2_R1_H2_R1_H2_R1.H2 := TestProjection.angle
