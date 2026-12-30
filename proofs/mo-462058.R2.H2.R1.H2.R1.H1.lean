import OMAReductions.R_mo_462058_R2_H2_R1_H2_R1

-- Step mo-462058.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-462058.R2.H2.R1.H2.R1
-- Credit: @a458312

/-!
# Extracting the two outer rows from the mixed response

The underlying walk problem is due to GSofer (MO 462058), formalized
by @Brean0. The mixed recurrence and this target are from the
polarization reduction by @MonMothma1ABY. I reuse the kernel, corner
expansion and modular calculations from my folded multiplicity proof
and extend independence from degree two to arbitrary degree.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/365947
The half-binomial calculation by @eliayousf is credited below.

* For a source with zero value at the corner, the inhomogeneous
  recurrence gives the Green sum with one marked site. Reversibility
  makes the two cross responses equal, so each vanishes.
* Reflection in both boundary lines gives a finite decomposition
  of the Green kernel G(p,q) into corner series. Only the corner
  at p+q reaches the full radius.
* Clearing powers of X leaves three linear forms in A and D per pair.
  Algebraic independence (BinPeriod.independent_all) allows us to
  extract the constant coefficient in the D³ component. Only the
  two outer rows survive. Removing three common factorial denominators
  gives the desired finite sum. No sign constraints on nonzero weights
  and no noncancellation of this finite sum are assumed.
-/

namespace CornerSeries
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2

/-- Coefficient at length n of the unrestricted (all colors allowed)
walk kernel in the quadrant. -/
def K : ℕ → Vertex → Vertex → ℚ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y => ∑ z ∈ (neighbors x).toFinset, K n z y

def len (x y : Vertex) :=
  (x.1-y.1)+(y.1-x.1)+(x.2-y.2)+(y.2-x.2)

lemma origin_len (x : Vertex) : len x (0,0) = x.1+x.2 ∧ len (0,0) x = x.1+x.2 := by
  simp [len]

lemma len_step {x z : Vertex} (h : z ∈ neighbors x) (y : Vertex) :
    len z y + 1 = len x y ∨ len z y = len x y + 1 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := z
  have horz : (a+1=c ∨ c+1=a) ∧ b=d ∨ (b+1=d ∨ d+1=b) ∧ a=c := by
    simp only [neighbors] at h
    split_ifs at h <;> simp at h <;> omega
  rcases horz with ⟨le,rfl⟩|⟨le,rfl⟩
  · have he : c-y.1+(y.1-c)+1 = a-y.1+(y.1-a) ∨ c-y.1+(y.1-c) = a-y.1+(y.1-a)+1 := by omega
    simp only [len]
    omega
  · have he : d-y.2+(y.2-d)+1 = b-y.2+(y.2-b) ∨ d-y.2+(y.2-d) = b-y.2+(y.2-b)+1 := by omega
    simp only [len]
    omega

lemma K_support {n : ℕ} {x y : Vertex} (h : K n x y ≠ 0) :
    ∃ k : ℕ, n = len x y + 2*k := by
  induction n generalizing x with
  | zero =>
    have e : x = y := by by_contra hn;simp [K,hn] at h
    exact ⟨0,by simp [e,len]⟩
  | succ n ih =>
    rw [K] at h
    obtain ⟨z,hz,hk⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨k,he⟩ := ih hk
    rcases len_step (List.mem_toFinset.mp hz) y with hd|hd
    · exact ⟨k,by omega⟩
    exact ⟨k+1,by omega⟩

lemma K_expand (n a b : ℕ) (y : Vertex) :
    K (n+1) (a,b) y =
      K n (a+1,b) y + K n (a,b+1) y +
      (if a = 0 then 0 else K n (a-1,b) y) +
      (if b = 0 then 0 else K n (a,b-1) y) := by
  rw [K,List.sum_toFinset _ (once _)]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [neighbors,ha,hb,add_assoc]

lemma K_reflect (n : ℕ) (x y : Vertex) : K n x.swap y.swap = K n x y := by
  induction n generalizing x with
  | zero => simp [K]
  | succ n ih =>
    have he (a b : ℕ) : K n (b,a) y.swap = K n (a,b) y := ih (a,b)
    obtain ⟨a,b⟩ := x
    change K (n+1) (b,a) y.swap = _
    rw [K_expand,K_expand,he,he,he,he]
    ring

def wall (x : Vertex) := min x.1 x.2

end CornerSeries

namespace TwinWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries
noncomputable section

abbrev F := PowerSeries ℚ
abbrev cf (n : ℕ) := PowerSeries.coeff (R := ℚ) n

def G (x y : Vertex) : F := PowerSeries.mk fun n => K n x y

@[simp] lemma cfG (n : ℕ) (x y : Vertex) : cf n (G x y) = K n x y := by
  exact PowerSeries.coeff_mk _ _

lemma cfMul (n : ℕ) (a b : F) :
    cf n (a*b) = ∑ t ∈ range (n+1), cf t a * cf (n-t) b := by
  rw [cf, PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cf i a * cf j b) n

lemma K_last (n : ℕ) (x y : Vertex) :
    K (n+1) x y = ∑ z ∈ (neighbors y).toFinset, K n x z := by
  induction n generalizing x with
  | zero =>
    simp only [K, sum_ite_eq, sum_ite_eq', List.mem_toFinset, OMA.R_mo_462058_R2.flip y x]
  | succ n ih =>
    rw [K]
    simp_rw [ih]
    rw [sum_comm]
    rfl

lemma K_symm (n : ℕ) (x y : Vertex) : K n x y = K n y x := by
  induction n generalizing x with
  | zero => simp [K, eq_comm]
  | succ n ih =>
    rw [K, K_last]
    exact sum_congr rfl fun z _ => ih z

lemma symm (x y : Vertex) : G x y = G y x :=
  PowerSeries.ext fun n => by simpa only [G, PowerSeries.coeff_mk] using K_symm n x y

lemma reflect (x y : Vertex) : G x.swap y.swap = G x y :=
  PowerSeries.ext fun n => by simpa only [G, PowerSeries.coeff_mk] using K_reflect n x y

lemma expand (n : ℕ) (x y : Vertex) (b : F) :
    cf (n+1) (G x y * b) = (∑ z ∈ (neighbors x).toFinset, cf n (G z y * b)) +
        if x=y then cf (n+1) b else 0 := by
  simp only [cfMul, cfG]
  rw [sum_range_succ', sum_comm (s:=(neighbors x).toFinset)]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rw [K, sum_mul, Nat.succ_sub_succ_eq_sub]
  rw [Nat.sub_zero, K]
  split <;> simp

def U (p : Vertex) := G p (0,0)

def cross (p q : Vertex) := G p q * U p * U q

/-- The order bound is inclusive. This convention permits an upper layer
    with zero coefficient, which simplifies truncating two different radii. -/
def Starts (f : F) (n : ℕ) (a : ℚ) : Prop :=
  (∀ i < n, cf i f = 0) ∧ cf n f = a

variable {f g : F} {m n : ℕ} {a b : ℚ}

lemma Starts.sub (hf : Starts f m a) (hg : Starts g m b) :
    Starts (f-g) m (a-b) := by
  constructor
  · intro i hi
    rw [map_sub, hf.1 i hi,hg.1 i hi,sub_zero]
  · rw [map_sub,hf.2,hg.2]

lemma Starts.earlier (h : Starts f n a) (hm : m < n) :
    Starts f m 0 := ⟨fun i hi => h.1 i (hi.trans hm), h.1 _ hm⟩

def rad (p : Vertex) : ℕ := p.1 + p.2

end
end TwinWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

/-- One-dimensional walk count, with parity enforced. The choose
    convention handles displacements exceeding the length. -/
def steps (n d : ℕ) : ℚ :=
  if (n+d)%2=0 then (n.choose ((n+d)/2) : ℚ) else 0

lemma steps_pos (n m : ℕ) :
    steps (n+1) (m+1) = steps n m + steps n (m+2) := by
  by_cases h : (n+m)%2=0
  · rw [steps,steps,steps,if_pos (by omega),if_pos h,if_pos (by omega),
      show (n+1+(m+1))/2=(n+m)/2+1 by omega,show (n+(m+2))/2=(n+m)/2+1 by omega,
      Nat.choose_succ_succ',Nat.cast_add,add_comm]
  simp only [steps,if_neg h, if_neg (show (n+1+(m+1))%2 ≠ 0 by omega),
    if_neg (show (n+(m+2))%2 ≠ 0 by omega),add_zero]

lemma steps_mid (n : ℕ) : steps (n+1) 0 = steps n 1 + steps n 1 := by
  by_cases h : (n+1)%2=0
  · have l : (n+1)/2 = n/2 + 1 := by omega
    rw [steps, steps, Nat.add_zero, if_pos h, if_pos h,l,Nat.choose_succ_succ',Nat.cast_add]
    rw [Nat.choose_symm_of_eq_add (show n=n/2+(n/2+1) by omega)]
  simp [steps,h]

def line (n : ℕ) (u : ℤ) := steps n u.natAbs

lemma line_step (n : ℕ) (u : ℤ) :
    line (n+1) u = line n (u+1) + line n (u-1) := by
  unfold line
  rcases lt_trichotomy u 0 with h|rfl|h
  · rw [show u.natAbs=(u+1).natAbs+1 by omega,
      show (u-1).natAbs=(u+1).natAbs+2 by omega,steps_pos]
  · exact steps_mid n
  rw [show u.natAbs=(u-1).natAbs+1 by omega,
    show (u+1).natAbs=(u-1).natAbs+2 by omega,steps_pos,add_comm]

lemma line_zero (u : ℤ) : line 0 u = if u = 0 then 1 else 0 := by
  by_cases h : u=0
  · simp [h,line,steps]
  rw [if_neg h,line,steps]
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  · rfl

def plane (n : ℕ) (a b : ℤ) := line n (a+b) * line n (a-b)

lemma plane_zero (a b : ℤ) : plane 0 a b = if a=0 ∧ b=0 then 1 else 0 := by
  rw [plane,line_zero,line_zero]
  split_ifs <;> first | norm_num1;done | omega

lemma plane_step (n : ℕ) (a b : ℤ) :
    plane (n+1) a b = plane n (a+1) b + plane n a (b+1) +
      plane n (a-1) b + plane n a (b-1) := by
  simp only [plane,line_step]
  rw [show a+1+b=a+b+1 by ring, show a+1-b=a-b+1 by ring,
      show a+(b+1)=a+b+1 by ring,show a-(b+1)=a-b-1 by ring,
      show a-1+b=a+b-1 by ring,show a-1-b=a-b-1 by ring,
      show a+(b-1)=a+b-1 by ring,show a-(b-1)=a-b+1 by ring]
  ring

lemma plane_h (n : ℕ) (a b : ℤ) : plane n (-a) b = plane n a b := by
  simp only [plane,line,show -a+b=-(a-b) by ring,show -a-b=-(a+b) by ring,
    Int.natAbs_neg,mul_comm]

lemma plane_v (n : ℕ) (a b : ℤ) : plane n a (-b) = plane n a b := by
  rw [plane,plane,sub_neg_eq_add,← sub_eq_add_neg,mul_comm]

def quarter (n : ℕ) (a b : ℤ) :=
  plane n a b - plane n (a+2) b - plane n a (b+2) + plane n (a+2) (b+2)

lemma quarter_step (n : ℕ) (a b : ℤ) :
    quarter (n+1) a b = quarter n (a+1) b + quarter n a (b+1) +
      quarter n (a-1) b + quarter n a (b-1) := by
  simp only [quarter,plane_step]
  rw [show a+2+1=a+1+2 by ring,show a+2-1=a-1+2 by ring,
      show b+2+1=b+1+2 by ring,show b+2-1=b-1+2 by ring]
  ring

lemma end_h (n : ℕ) (b : ℤ) : quarter n (-1) b = 0 := by
  unfold quarter
  rw [plane_h, plane_h, show (-1:ℤ)+2=1 by decide]
  ring

lemma end_v (n : ℕ) (a : ℤ) : quarter n a (-1) = 0 := by
  unfold quarter
  rw [plane_v,plane_v,show (-1:ℤ)+2=1 by decide]
  ring

theorem images (n a b : ℕ) : K n (a,b) (0,0) = quarter n a b := by
  induction n generalizing a b with
  | zero =>
    simp only [K,quarter,plane_zero, Prod.mk.injEq]
    split_ifs <;> first | norm_num1; done | omega
  | succ n ih =>
    rw [K_expand,quarter_step,ih,ih]
    simp only [Nat.cast_add,Nat.cast_one]
    have h (u v : ℕ) : (if u=0 then 0 else K n (u-1,v) (0,0)) = quarter n (↑u-1) v := by
      cases u with
      | zero => simp [end_h]
      | succ u => simp [ih]
    have k (u v : ℕ) : (if v=0 then 0 else K n (u,v-1) (0,0)) = quarter n u (↑v-1) := by
      cases v with
      | zero => simp [end_v]
      | succ v => simp [ih]
    rw [h,k]

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

def bin (m k : ℕ) : ℚ := ((2*k).choose (k+m) : ℚ)
def V (m k : ℕ) := bin m k * bin 0 k
def W (m k : ℕ) := V m k / (k+1)

lemma line_even (n a : ℕ) : line (2*n) (2*(a:ℤ)) = bin a n := by
  have ha : (2*(a:ℤ)).natAbs = 2*a := by omega
  rw [line,ha,steps,if_pos (by omega),show (2*n + 2*a)/2 = n+a by omega]
  rfl

lemma line_even' (n : ℕ) : line (2*n) 0 = bin 0 n := by simpa using line_even n 0

lemma shift (m k : ℕ) : ((k:ℚ)+m+1) * bin (m+1) k = ((k:ℚ)-m) * bin m k := by
  unfold bin
  by_cases h : m ≤ k
  · have a := Nat.choose_succ_right_eq (2*k) (k+m)
    rw [show 2*k-(k+m)=k-m by omega] at a
    have e := congrArg (fun z : ℕ => (z:ℚ)) a
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at e
    rw [← Nat.add_assoc k m]
    linarith
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma twice (m n : ℕ) :
    bin (m+1) (n+1) = bin m n + 2*bin (m+1) n + bin (m+2) n := by
  unfold bin
  rw [show 2*(n+1)=2*n+1+1 by omega,show n+1+(m+1)=n+m+1+1 by omega,
    Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ']
  simp only [Nat.cast_add,← Nat.add_assoc]
  ring

lemma central (n : ℕ) : ((n:ℚ)+1) * bin 0 (n+1) = 2*(2*n+1)*bin 0 n := by
  simpa only [bin, Nat.add_zero, Nat.centralBinom, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z:ℚ))
      (Nat.succ_mul_centralBinom_succ n)

lemma first_shift (n : ℕ) : bin 0 n - bin 1 n = bin 0 n / ((n:ℚ)+1) := by
  have h := shift 0 n
  norm_num at h
  rw [eq_div_iff (by positivity)]
  linarith

lemma diagonal (a n : ℕ) :
    K (2*n) (a,a) (0,0) =
      V a n + V (a+2) n - 2*V (a+1) n + 2*W (a+1) n := by
  rw [images,quarter]
  simp only [plane,sub_self,line_even',show (a:ℤ)+a=2*(a:ℤ) by ring,
    show (a:ℤ)+2+a=2*(↑(a+1:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)+(a+2)=2*(↑(a+1:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)+2+(a+2)=2*(↑(a+2:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)+2-a=2*(↑(1:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)-(a+2)=-(2*(↑(1:ℕ):ℤ)) by push_cast;ring,
    show line (2*n) (-(2*(↑(1:ℕ):ℤ))) = bin 1 n by
      rw [line,Int.natAbs_neg]; exact line_even n 1, line_even]
  unfold W V
  rw [mul_div_assoc,← first_shift]
  ring

lemma V_rec (m n : ℕ) :
    ((m:ℚ)+1) * V (m+1) (n+1) = 2*(2*m+1)*V m n + 8*(m+1)*V (m+1) n +
      2*(2*m+3)*V (m+2) n := by
  apply mul_left_cancel₀ (show ((n:ℚ)+1) ≠ 0 by positivity)
  have a := shift m n
  have b := shift (m+1) n
  push_cast at b
  unfold V
  rw [twice]
  linear_combination
    ((m:ℚ)+1)*(bin m n + 2*bin (m+1) n + bin (m+2) n)*(central n)
    - 2*bin 0 n*a - 2*bin 0 n*b

lemma W_rec (m n : ℕ) :
    ((m:ℚ)+1) * W (m+2) n = V (m+1) n - V (m+2) n - (m+2)*W (m+1) n := by
  have a := shift (m+1) n
  push_cast at a
  unfold W V
  field_simp
  linear_combination bin 0 n*a

lemma V_one (n : ℕ) :
    V 1 n = V 0 n - (1:ℚ)/4 * ((n:ℚ)+1) * V 0 (n+1) + 4*n*V 0 n := by
  have a := shift 0 n
  norm_num at a
  apply mul_left_cancel₀ (show ((n:ℚ)+1) ≠ 0 by positivity)
  unfold V
  linear_combination bin 0 n * a + (1/4) *
    (((n:ℚ)+1)*bin 0 (n+1)+2*(2*n+1)*bin 0 n)*(central n)

lemma W_one (n : ℕ) :
    W 1 n = V 0 n + 3*V 1 n - (1:ℚ)/4 * V 0 (n+1) := by
  have a := shift 0 n
  norm_num at a
  unfold W V
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (show ((n:ℚ)+1) ≠ 0 by positivity)
  linear_combination (1-3*((n:ℚ)+1))*bin 0 n * a
    + (1/4)*(((n:ℚ)+1)*bin 0 (n+1)+2*(2*n+1)*bin 0 n)*(central n)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

def E (a : ℕ → ℚ) : F := mk fun n => if n%2=0 then a (n/2) else 0

lemma cfE (n : ℕ) (a : ℕ → ℚ) : coeff n (E a) = if n%2=0 then a (n/2) else 0 :=
  coeff_mk _ _

lemma cons (a : ℕ → ℚ) : E a = C (a 0) + X^2 * E (fun n => a (n+1)) := by
  apply PowerSeries.ext
  intro n
  rw [cfE,map_add,coeff_C,coeff_X_pow_mul',cfE]
  by_cases h : 2 ≤ n
  · rw [if_neg (show n ≠ 0 by omega), if_pos h, zero_add,
      show (n-2)/2+1=n/2 by omega, show (n-2)%2=n%2 by omega]
  interval_cases n <;> norm_num

def A := E (V 0)
def D := E (fun n => (n:ℚ)*V 0 n)

lemma series_diag (a : ℕ) : G (a,a) (0,0) =
    E (V a) + E (V (a+2)) - C (2:ℚ)*E (V (a+1)) + C (2:ℚ)*E (W (a+1)) := by
  apply PowerSeries.ext
  intro n
  change cf n _ = _
  rw [cfG]
  simp only [map_add,map_sub,coeff_C_mul,cfE]
  split
  · next h =>
      have e := diagonal a (n/2)
      rwa [show 2*(n/2)=n by omega] at e
  · next h =>
      have z : K n (a,a) (0,0) = 0 := by
        by_contra hn
        obtain ⟨k,hk⟩ := K_support hn
        simp only [len,Nat.sub_zero,Nat.zero_sub,add_zero] at hk
        omega
      simp [z]

lemma series_tail (m : ℕ) :
    C ((m:ℚ)+1)*E (V (m+1)) =
    X^2*(C (2*(2*m+1:ℚ))*E (V m) + C (8*(m+1:ℚ))*E (V (m+1)) +
      C (2*(2*m+3:ℚ))*E (V (m+2))) := by
  conv_lhs => rw [cons (V (m+1)), show V (m+1) 0 = 0 by simp [V,bin],map_zero,zero_add,mul_left_comm]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul,map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul]
  simp only [cfE]
  split
  · exact V_rec m _
  · ring

lemma series_tail_W (m : ℕ) :
    C ((m:ℚ)+1)*E (W (m+2)) =
    E (V (m+1)) - E (V (m+2)) - C (m+2:ℚ)*E (W (m+1)) := by
  apply PowerSeries.ext
  intro n
  simp only [map_sub,coeff_C_mul,cfE]
  split
  · exact W_rec m _
  · ring

lemma series_one :
    X^2*E (V 1) = X^2*A - C ((1:ℚ)/4)*D + C (4:ℚ)*(X^2*D) := by
  have r : E (V 1) = A - C ((1:ℚ)/4) * E (fun n => ((n:ℚ)+1)*V 0 (n+1)) +
      C (4:ℚ)*D := by
    apply PowerSeries.ext
    intro n
    simp only [map_add,map_sub,coeff_C_mul,A,D,cfE]
    split
    · simpa only [mul_assoc] using V_one (n/2)
    · ring
  have d : D = X^2 * E (fun n => ((n:ℚ)+1)*V 0 (n+1)) := by
    unfold D
    rw [cons]
    simp
  rw [r]
  conv_rhs => lhs; rhs; rhs;rw [d]
  ring

lemma series_one_W :
    X^2*E (W 1) = X^2*A + C (3:ℚ)*(X^2*E (V 1)) - C ((1:ℚ)/4)*(A-1) := by
  have r : E (W 1) = A + C (3:ℚ)*E (V 1) -
      C ((1:ℚ)/4) * E (fun n => V 0 (n+1)) := by
    apply PowerSeries.ext
    intro n
    simp only [map_add,map_sub,coeff_C_mul,A,cfE]
    split
    · exact W_one _
    · ring
  have a : A-1 = X^2*E (fun n => V 0 (n+1)) := by
    unfold A
    rw [cons,show V 0 0 = 1 by simp [V,bin], map_one]
    ring
  rw [r,a]
  ring

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries
abbrev P := Polynomial ℚ

/-- Polynomials in the walk length variable. In applications a power
    of X has already cleared the possible poles of each component.
    Track the entire rational part and the initial D coefficient. -/
def Rep (f : F) (l : P) (d : ℚ) : Prop :=
  ∃ m n : P, f = (l:F) + (m:F)*A + (n:F)*D ∧ Polynomial.constantCoeff n = d

variable {f g : F} {l k : P} {a b : ℚ}

lemma Rep.add (u : Rep f l a) (v : Rep g k b) :
    Rep (f+g) (l+k) (a+b) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  obtain ⟨r,s,rfl,rfl⟩ := v
  exact ⟨m+r,n+s,by simp only [Polynomial.coe_add];ring,map_add _ _ _⟩

lemma Rep.sub (u : Rep f l a) (v : Rep g k b) :
    Rep (f-g) (l-k) (a-b) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  obtain ⟨r,s,rfl,rfl⟩ := v
  exact ⟨m-r,n-s,by simp only [Polynomial.coe_sub];ring,map_sub _ _ _⟩

lemma Rep.mul (u : Rep f l a) (p : P) :
    Rep ((p:F)*f) (p*l) (Polynomial.constantCoeff p*a) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  exact ⟨p*m,p*n,by simp only [Polynomial.coe_mul];ring,map_mul _ _ _⟩

lemma Rep.scale (u : Rep f l a) (c : ℚ) :
    Rep (C c*f) (Polynomial.C c*l) (c*a) := by
  simpa only [Polynomial.coe_C, Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero] using u.mul (Polynomial.C c)

lemma Rep.up (u : Rep f l a) (n : ℕ) (hn : 0 < n) :
    Rep (X^n*f) (Polynomial.X^n*l) 0 := by
  simpa only [Polynomial.coe_pow,Polynomial.coe_X,map_pow,Polynomial.constantCoeff_apply,Polynomial.coeff_X_zero,
    zero_pow hn.ne',zero_mul] using u.mul (Polynomial.X^n)

lemma Rep.unscale (c : ℚ) (hc : c ≠ 0) (u : Rep (C c*f) (Polynomial.C c*l) (c*a)) :
    Rep f l a := by
  have v := u.scale (c⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one,map_one,one_mul,one_mul,one_mul] at v

lemma Rep.replace (u : Rep f l a) (e : g = f) (h : k = l) (d : b = a) : Rep g k b :=
  e.symm ▸ h.symm ▸ d.symm ▸ u

lemma repA : Rep A 0 0 := ⟨1,0,by simp,by simp⟩
lemma repD : Rep D 0 1 := ⟨0,1,by simp,by simp⟩
lemma repOne : Rep 1 1 0 := ⟨0,0,by simp,by simp⟩
lemma repZero : Rep 0 0 0 := ⟨0,0,by simp,by simp⟩

def va (m : ℕ) : F := X^(2*m)*E (V m)
def wa (m : ℕ) : F := X^(2*m)*E (W m)

lemma va_zero : Rep (va 0) 0 0 := by simpa [va,A] using repA

lemma va_one : Rep (va 1) 0 (-(1:ℚ)/4) := by
  unfold va
  rw [show 2*1=2 by rfl,series_one]
  refine Rep.replace (((repA.up 2 (by decide)).sub (repD.scale (1/4))).add
    ((repD.up 2 (by decide)).scale 4)) rfl (by ring) (by norm_num)

lemma wa_one : Rep (wa 1) (Polynomial.C ((1:ℚ)/4)) (-(3:ℚ)/4) := by
  unfold wa
  rw [show 2*1=2 by rfl,series_one_W]
  refine Rep.replace (((repA.up 2 (by decide)).add (va_one.scale 3)).sub
    ((repA.sub repOne).scale (1/4))) rfl ?_ (by norm_num)
  ring

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

def dval (m : ℕ) : ℚ := -((m.factorial:ℚ)^2) / (4 * (2*m+1).factorial)

lemma dval_next (m : ℕ) :
    2*(2*m+3:ℚ)*dval (m+1) = ((m:ℚ)+1)*dval m := by
  unfold dval
  rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega, Nat.factorial_succ (2*m+1+1),
    Nat.factorial_succ (2*m+1),Nat.factorial_succ m]
  push_cast
  have h : (0:ℚ) < (↑(2*m+1).factorial:ℚ) := by positivity
  field_simp
  ring

lemma va_next (m : ℕ) :
    C (2*(2*m+3:ℚ)) * va (m+2) =
      C ((m:ℚ)+1)*va (m+1) - C (2*(2*m+1:ℚ))*(X^4*va m) -
      C (8*(m+1:ℚ))*(X^2*va (m+1)) := by
  unfold va
  rw [show 2*(m+2)=2*m+4 by omega,show 2*(m+1)=2*m+2 by omega,
    pow_add, pow_add]
  linear_combination -(X^(2*m+2)) * (series_tail m)

lemma va_pair (m : ℕ) :
    (∃ d, Rep (va m) 0 d) ∧ Rep (va (m+1)) 0 (dval m) := by
  induction m with
  | zero => exact ⟨⟨0,va_zero⟩,by simpa [dval] using va_one⟩
  | succ m ih =>
    obtain ⟨⟨d,a⟩,b⟩ := ih
    refine ⟨⟨_,b⟩,?_⟩
    apply Rep.unscale (2*(2*m+3:ℚ)) (by positivity)
    refine Rep.replace (((b.scale (m+1:ℚ)).sub
      ((a.up 4 (by decide)).scale (2*(2*m+1:ℚ)))).sub
      ((b.up 2 (by decide)).scale (8*(m+1:ℚ)))) (va_next m) (by ring) ?_
    rw [dval_next]
    ring

def wval (m : ℕ) : ℚ := (-1:ℚ)^m*(m+1)/4

lemma wa_next (m : ℕ) :
    C ((m:ℚ)+1) * wa (m+2) =
      X^2*va (m+1) - va (m+2) - C ((m:ℚ)+2)*(X^2*wa (m+1)) := by
  unfold wa va
  rw [show 2*(m+2)=2*(m+1)+2 by omega, pow_add]
  linear_combination (X^(2*(m+1))*X^2) * series_tail_W m

lemma rep_wa (m : ℕ) :
    ∃ d, Rep (wa (m+1)) (Polynomial.C (wval m) * Polynomial.X^(2*m)) d := by
  induction m with
  | zero => exact ⟨_,by simpa [wval] using wa_one⟩
  | succ m ih =>
    obtain ⟨d,h⟩ := ih
    have e := ((((va_pair m).2.up 2 (by decide)).sub (va_pair (m+1)).2).sub
      ((h.up 2 (by decide)).scale (m+2:ℚ)))
    refine ⟨(0 - dval (m+1) - ((m:ℚ)+2)*0) / ((m:ℚ)+1),?_⟩
    apply Rep.unscale ((m:ℚ)+1) (by positivity)
    refine Rep.replace e (wa_next m) ?_ (by field_simp)
    have aux : ((m:ℚ)+1)*wval (m+1) = -((m:ℚ)+2)*wval m := by
      unfold wval
      rw [pow_succ]
      push_cast
      ring
    rw [show 2*(m+1)=2*m+2 by omega, pow_add, ← mul_assoc, ← mul_assoc, ← map_mul,aux]
    simp only [map_mul,map_neg]
    ring

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma times_C {f : F} {n : ℕ} {a : ℚ} (u : Starts f n a) (c : ℚ) :
    Starts (C c * f) n (c*a) := by
  constructor
  · intro i hi
    rw [cf,coeff_C_mul,u.1 _ hi,mul_zero]
  · rw [cf,coeff_C_mul,u.2]

lemma times_X {f : F} {m : ℕ} {a : ℚ} (u : Starts f m a) (n : ℕ) :
    Starts (X^n*f) (n+m) a := by
  constructor
  · intro i hi
    rw [cf,coeff_X_pow_mul']
    split
    · exact u.1 _ (by omega)
    rfl
  · rw [Nat.add_comm n m,cf,coeff_X_pow_mul,u.2]

def Seed (f : F) (d : ℚ) (i : ℕ) (a : ℚ) : Prop :=
  ∃ l : P, Rep f l d ∧ Starts (l:F) i a

variable {f g : F} {d e a b : ℚ} {i j : ℕ}

lemma Seed.sub (u : Seed f d i a) (v : Seed g e i b) : Seed (f-g) (d-e) i (a-b) := by
  obtain ⟨l,h,k⟩ := u
  obtain ⟨m,h',k'⟩ := v
  exact ⟨_,h.sub h',by rw [Polynomial.coe_sub];exact k.sub k'⟩

lemma Seed.scale (u : Seed f d i a) (c : ℚ) : Seed (C c*f) (c*d) i (c*a) := by
  obtain ⟨l,h,k⟩ := u
  exact ⟨_,h.scale c,by rw [Polynomial.coe_mul,Polynomial.coe_C];exact times_C k c⟩

lemma Seed.up (u : Seed f d i a) (n : ℕ) (hn : 0 < n) :
    Seed (X^n*f) 0 (n+i) a := by
  obtain ⟨l,h,k⟩ := u
  exact ⟨_,h.up n hn,by rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X];exact times_X k n⟩

lemma Seed.drop (u : Seed f d i a) (h : j < i) : Seed f d j 0 := by
  obtain ⟨l,t,v⟩ := u
  exact ⟨l,t,v.earlier h⟩

lemma Seed.relabel (u : Seed f d i a) (h : g=f) (s : e=d) (q : j=i) (l : b=a) :
    Seed g e j b := by rw [h,s,q,l];exact u

lemma seed_monomial (a : ℚ) (i : ℕ) : Seed (X^i*C a) 0 i a := by
  refine ⟨Polynomial.X^i*Polynomial.C a,?_,?_⟩
  · exact ⟨0,0,by simp; exact mul_comm _ _,by simp⟩
  rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_C]
  simpa only [add_zero] using times_X (f:=C a) (m:=0) (a:=a)
    ⟨by intro u hu;omega,by rw [cf,coeff_C,if_pos rfl]⟩ i

def J (a b : ℕ) := (X:F)^(a+b+4) * G (a,b) (0,0)

def top (a b : ℕ) : ℚ :=
  -((a+1).factorial:ℚ)*(b+1).factorial / (4*(a+b+3).factorial)

def headL (a b : ℕ) : ℚ :=
  (-1:ℚ)^b * ((a+1).choose b : ℚ) / 4

lemma top_symm (a b : ℕ) : top b a = top a b := by
  rw [top,top,add_comm b a]
  ring

lemma top_split (a b : ℕ) : top (a+1) b + top a (b+1) = top a b := by
  unfold top
  rw [show a+1+b+3=a+b+3+1 by omega,show a+(b+1)+3=a+b+3+1 by omega,
    Nat.factorial_succ (a+b+3), Nat.factorial_succ (a+1),Nat.factorial_succ (b+1)]
  push_cast
  have hp : (0:ℚ) < ((a+b+3).factorial:ℚ) := by positivity
  field_simp
  ring

lemma diag_J (a : ℕ) :
    J a a = X^4 * va a + va (a+2) - C (2:ℚ)*(X^2*va (a+1)) +
      C (2:ℚ)*(X^2*wa (a+1)) := by
  unfold J va wa
  rw [series_diag,show a+a+4=2*a+4 by omega,show 2*(a+2)=2*a+4 by omega,
    show 2*(a+1)=2*a+2 by omega,pow_add,pow_add]
  ring

theorem seed_diag (a : ℕ) : Seed (J a a) (top a a) (2*a+2) (2*wval a) := by
  obtain ⟨d,h⟩ := rep_wa a
  obtain ⟨⟨d',e⟩,j⟩ := va_pair a
  have t := ((((e.up 4 (by decide)).add (va_pair (a+1)).2).sub
    ((j.up 2 (by decide)).scale 2)).add ((h.up 2 (by decide)).scale 2))
  have te : top a a = dval (a+1) := by
    unfold top dval
    rw [show 2*(a+1)+1=a+a+3 by omega]
    ring
  have r : Rep (J a a) (Polynomial.X^(2*a+2)*Polynomial.C (2*wval a)) (top a a) := by
    refine Rep.replace t (diag_J a) ?_ ?_
    · rw [map_mul,pow_add]
      ring
    rw [te]
    ring
  refine ⟨_,r,?_⟩
  rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_C]
  simpa only [add_zero] using times_X (f:=C (2*wval a)) (m:=0) (a:=2*wval a)
    ⟨by intro u hu;omega,by rw [cf,coeff_C,if_pos rfl]⟩ (2*a+2)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma G_next (a b : ℕ) :
    G (a,b) (0,0) = (if a=0 ∧ b=0 then (1:F) else 0) +
      X * (G (a+1,b) (0,0) + G (a,b+1) (0,0) +
        (if a=0 then 0 else G (a-1,b) (0,0)) +
        (if b=0 then 0 else G (a,b-1) (0,0))) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [G,coeff_mk,K,Prod.mk.injEq,map_add,coeff_zero_eq_constantCoeff,
      map_mul,constantCoeff_X,zero_mul,add_zero]
    split <;> simp
  | succ n =>
    simp only [G,coeff_mk,map_add,coeff_succ_X_mul,K_expand]
    split_ifs <;> simp

lemma J_symm (a b : ℕ) : J a b = J b a := by
  unfold J
  rw [Nat.add_comm a b]
  exact congrArg _ (reflect (b,a) (0,0))

def back (a b : ℕ) : F := if b=0 then 0 else X^2 * J a (b-1)

lemma back_eq (a b : ℕ) :
    back a b = X^(a+b+4) * X * (if b=0 then 0 else G (a,b-1) (0,0)) := by
  unfold back J
  split
  · simp
  · next h =>
      rw [← mul_assoc,← pow_add,show 2+(a+(b-1)+4)=a+b+4+1 by omega,pow_succ]

lemma J_sum (a b : ℕ) :
    J a b = (if a=0 ∧ b=0 then X^4 else 0) + J (a+1) b + J a (b+1) +
      back b a + back a b := by
  have ba : back b a = X^(a+b+4) * X * (if a=0 then 0 else G (a-1,b) (0,0)) := by
    rw [back_eq,Nat.add_comm b a]
    split
    · rfl
    exact congrArg _ (reflect (a-1,b) (0,0))
  rw [ba,back_eq]
  unfold J
  rw [G_next a b,show a+1+b+4=a+b+4+1 by omega,
    show a+(b+1)+4=a+b+4+1 by omega,pow_succ _ (a+b+4)]
  by_cases h : a=0 ∧ b=0
  · rw [if_pos h,if_pos h,h.1,h.2]
    ring
  rw [if_neg h,if_neg h]
  ring

lemma J_side {a b : ℕ} (h : b < a) :
    J (a+1) b = J a b - J a (b+1) - back b a - back a b := by
  have e := J_sum a b
  rw [if_neg (by omega)] at e
  linear_combination -e

lemma J_center (a : ℕ) :
    C (2:ℚ)*J (a+1) a = J a a - (if a=0 then X^4 else 0) - C (2:ℚ)*back a a := by
  have e := J_sum a a
  simp only [J_symm a (a+1),and_self] at e
  rw [← one_add_one_eq_two,map_add,map_one]
  linear_combination -e

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma seed_null (n : ℕ) : Seed 0 0 n 0 :=
  ⟨0,repZero,by simp [Starts]⟩

lemma Seed.unscale {f : F} {a d : ℚ} {n : ℕ}
    (c : ℚ) (hc : c ≠ 0) (h : Seed (C c*f) (c*d) n (c*a)) :
    Seed f d n a := by
  have v := h.scale (c⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ← mul_assoc,← map_mul,
      inv_mul_cancel₀ hc,map_one,one_mul,one_mul,one_mul] at v

lemma head_step (a b : ℕ) : headL (a+1) (b+1) = headL a (b+1) - headL a b := by
  unfold headL
  rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ]
  ring

lemma head_diag (a : ℕ) : headL a a = wval a := by
  unfold headL wval
  rw [Nat.choose_succ_self_right]
  push_cast
  ring

def Entry (a b : ℕ) := Seed (J a b) (top a b) (2*b+2)
  (if a=b then 2*wval b else headL a b)

lemma on_diag (a : ℕ) : Entry a a := by
  simpa only [Entry,if_true] using seed_diag a

lemma back_low {a : ℕ} (ih : ∀ i j, i ≤ a → j ≤ i → Entry i j)
    (b : ℕ) (hb : b ≤ a) : Seed (back a b) 0 (2*b+2) (if b=0 then 0 else headL a (b-1)) := by
  cases b with
  | zero => simpa [back] using seed_null 2
  | succ b =>
    have e := ih a b le_rfl (by omega)
    rw [Entry,if_neg (show a ≠ b by omega)] at e
    unfold back
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact (e.up 2 (by decide)).relabel rfl rfl (by omega) rfl

lemma first_side (a : ℕ) (ih : ∀ i j, i ≤ a → j ≤ i → Entry i j) :
    Entry (a+1) a := by
  have unit : Seed (if a=0 then X^4 else 0) 0 (2*a+2) 0 := by
    split
    · next h =>
        subst a
        simpa using (seed_monomial 1 4).drop (show 2<4 by decide)
    exact seed_null _
  unfold Entry
  rw [if_neg (show a+1 ≠ a by omega)]
  apply Seed.unscale 2 (by norm_num)
  refine Seed.relabel (((seed_diag a).sub unit).sub ((back_low ih a le_rfl).scale 2))
    (J_center a) ?_ rfl ?_
  · have e := top_split a a
    rw [top_symm (a+1) a] at e
    linarith
  cases a with
  | zero => norm_num [headL,wval]
  | succ a =>
    rw [head_step (a+1) a,head_diag]
    simp [mul_sub]

lemma next_side (a b : ℕ) (h : b < a)
    (ih : ∀ i j, i ≤ a → j ≤ i → Entry i j) : Entry (a+1) b := by
  have e := ih a b le_rfl h.le
  rw [Entry,if_neg h.ne'] at e
  have v := ih a (b+1) le_rfl h
  unfold Entry at v
  have u := ih (a-1) b (by omega) (by omega)
  unfold Entry at u
  have k : Seed (back b a) 0 (2*b+2) 0 := by
    rw [back,if_neg (show a ≠ 0 by omega),J_symm b (a-1)]
    exact (u.up 2 (by decide)).drop (by omega)
  rw [Entry,if_neg (show a+1 ≠ b by omega)]
  refine Seed.relabel (((e.sub (v.drop (by omega : 2*b+2 < 2*(b+1)+2))).sub k).sub
    (back_low ih b h.le)) (J_side h) ?_ rfl ?_
  · linarith [top_split a b]
  cases b with
  | zero => simp [headL]
  | succ b => simp [head_step a b]

theorem entry (a b : ℕ) (h : b ≤ a) : Entry a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    rcases h.eq_or_lt with e|l
    · subst b; exact on_diag a
    cases a with
    | zero => omega
    | succ a =>
      have prev (i j : ℕ) (hi : i ≤ a) (hj : j ≤ i) := ih i (by omega) j hj
      rcases (show b ≤ a by omega).eq_or_lt with rfl|u
      · exact first_side _ prev
      exact next_side _ _ u prev

end
end OuterWalk

/-!
# Two algebraically independent lattice series

The series A = sum choose(2k,k)^2 t^(2k) and D = t A'/2
satisfy no nonzero polynomial relation with coefficients in Q[t].
This is the all-degrees version of the argument for the first two
moments in MathOverflow 462058. A binomial reduction due to
@eliayousf (via LTS Wiki) is credited at its use.

For each sufficiently large prime p, write u and v for the parts in
degrees less than p of A,D reduced modulo p. Lucas yields
A = u A^p and D = v A^p. The differential system gives coprimality
of u and v. Also u has degree p-1 and has a simple prime factor q.
If a relation in the powers of A has least degree n < p-1, the
Frobenius transform eliminates its top term. At a lower index i
with nonzero coefficient the multiplicity at q would then require
p-1 to divide n-i, a contradiction. This separates total degrees.
For each fixed total degree, reduction modulo u and coprimality
separate individual monomials if the degree in t is less than p-1.
An arbitrary rational relation can be cleared of denominators and
reduced at arbitrarily large primes (independent_all).
-/

namespace BinPeriod
open Finset PowerSeries
noncomputable section

def w (R : Type) [CommRing R] (i n : ℕ) : R :=
  if n%2=0 then (↑(n/2:ℕ) : R)^i * (n.choose (n/2) : R)^2 else 0

def H (R : Type) [CommRing R] (i : ℕ) : PowerSeries R := PowerSeries.mk (w R i)

@[simp] theorem term (R : Type) [CommRing R] (i n : ℕ) :
    coeff n (H R i) = w R i n := coeff_mk _ _

variable {p : ℕ} [Fact p.Prime]

lemma lucas (n k : ℕ) : (n.choose k : ZMod p) =
    ((n%p).choose (k%p) : ZMod p) * ((n/p).choose (k/p) : ZMod p) := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma digit_even (hp : 2 < p) (i k : ℕ) :
    w (ZMod p) i (2*k) =
    w (ZMod p) i (2*k%p) * w (ZMod p) 0 (2*k/p) := by
  have pp := (Fact.out : p.Prime)
  have he := pp.odd_of_ne_two hp.ne'
  have hm := Nat.mod_lt k pp.pos
  have eq : 2*k = 2*(k%p) + p*(2*(k/p)) := by
    linear_combination (norm := ring) 2 * (Nat.mod_add_div k p).symm
  have rem : 2*k%p = 2*(k%p)%p := by
    rw [eq,Nat.add_mul_mod_self_left]
  rw [w,if_pos (show (2*k)%2=0 by omega),show 2*k/2=k by omega,lucas]
  by_cases h : 2*(k%p) < p
  · have u : 2*k/p = 2*(k/p) := by
      rw [eq,Nat.add_mul_div_left _ _ pp.pos,Nat.div_eq_of_lt h,zero_add]
    rw [rem,Nat.mod_eq_of_lt h,u,w,w,if_pos (by omega),if_pos (by omega),
      show 2*(k%p)/2=k%p by omega,show 2*(k/p)/2=k/p by omega,ZMod.natCast_mod]
    ring
  have low : 2*k%p = 2*(k%p)-p := by
    rw [rem,Nat.mod_eq_sub_mod (show p ≤ 2*(k%p) by omega),Nat.mod_eq_of_lt (by omega)]
  have odd : (2*k%p)%2 ≠ 0 := by
    obtain ⟨j,hj⟩ := he
    omega
  rw [Nat.choose_eq_zero_of_lt (show 2*k%p < k%p by omega),w,if_neg odd]
  simp

lemma digit (hp : 2 < p) (i n : ℕ) :
    w (ZMod p) i n = w (ZMod p) i (n%p) * w (ZMod p) 0 (n/p) := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2, by omega⟩
    exact digit_even hp i k
  rw [w,if_neg h]
  by_cases u : (n%p)%2=0
  · have v : (n/p)%2 ≠ 0 := by
      intro q
      have g := congrArg (fun z : ℕ => z%2) (Nat.mod_add_div n p)
      rw [Nat.add_mod,Nat.mul_mod,u,q] at g
      simp at g
      exact h g.symm
    simp only [w,if_neg v,mul_zero]
  rw [w,if_neg u,zero_mul]

variable {R : Type} [CommRing R]

omit [Fact p.Prime] in
lemma box (u : Polynomial R) (f : PowerSeries R) (n : ℕ) (h : u.natDegree < p) (hp : p ≠ 0) :
    coeff n ((u:PowerSeries R)*expand p hp f) = u.coeff (n%p)*coeff (n/p) f := by
  rw [coeff_mul, sum_eq_single (n%p,p*(n/p))]
  · rw [Polynomial.coeff_coe,coeff_expand_mul]
  · rintro ⟨i,j⟩ hv ne
    have e : i+j=n := mem_antidiagonal.mp hv
    by_cases hi : i < p
    · by_cases hj : p ∣ j
      · obtain ⟨k,rfl⟩ := hj
        have a : n%p=i := by rw [← e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
        have b : n/p=k := by
          rw [← e,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hp), Nat.div_eq_of_lt hi,zero_add]
        exact (ne (by rw [a,b])).elim
      exact mul_eq_zero_of_right _ (coeff_expand_of_not_dvd p hp f hj)
    rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  · intro hn
    exact (hn (mem_antidiagonal.mpr (Nat.mod_add_div n p))).elim

def low (p i : ℕ) := trunc p (H (ZMod p) i)

lemma low_deg (i : ℕ) : (low p i).natDegree < p := by
  have pp : 0 < p := (Fact.out : p.Prime).pos
  unfold low
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pp.ne'
  exact natDegree_trunc_lt _ _

lemma factor (hp : 2 < p) (i : ℕ) (h : p ≠ 0) :
    H (ZMod p) i = (low p i:PowerSeries (ZMod p)) * expand p h (H (ZMod p) 0) := by
  apply PowerSeries.ext
  intro n
  rw [term,box _ _ _ (low_deg _) h,low,coeff_trunc,if_pos (Nat.mod_lt n (by omega)),term,term]
  exact digit hp i n

end
end BinPeriod

namespace BinPeriod
open Finset PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma small_cast {n : ℕ} (a : 0 < n) (b : n < p) : (n : ZMod p) ≠ 0 :=
  fun h => b.not_ge (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).mp h))

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

lemma cast_choose_step {p : ℕ} (a k : ℕ) :
    (a.choose (k+1) : ZMod p) * (↑(k+1:ℕ) : ZMod p) =
      (a.choose k : ZMod p) * (↑(a-k:ℕ) : ZMod p) := by
  rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq]

lemma cast_central_step {p : ℕ} (k : ℕ) :
    (↑(k+1:ℕ):ZMod p) * (Nat.centralBinom (k+1) : ZMod p) =
      2*(2*(k:ZMod p)+1)*(Nat.centralBinom k : ZMod p) := by
  rw [← Nat.cast_mul,Nat.succ_mul_centralBinom_succ]
  push_cast
  rfl

-- Credit: @eliayousf
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab2f37d1206daa8fafc81f8c2af5d9bc07463272/proofs/OeisA79727.conjecture4.lean#L898-L919 (via LTS Wiki)
theorem central_half_choose {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1) (k : ℕ)
    (hk : k ≤ p / 2) :
    (-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p) = Nat.centralBinom k := by
  induction k with
  | zero => simp [Nat.centralBinom_zero]
  | succ k ih =>
    have hkp : k + 1 < p := by omega
    have hmul : (↑(k + 1) : ZMod p) ≠ 0 := small_cast (by omega) hkp
    apply mul_right_cancel₀ hmul
    rw [mul_assoc, cast_choose_step, pow_succ, mul_comm (Nat.centralBinom (k + 1) : ZMod p),
      cast_central_step]
    have htwice : 2 * ((p / 2 : ℕ) : ZMod p) + 1 = 0 := by
      have hc : (↑(2 * (p / 2) + 1) : ZMod p) = 0 := by
        rw [show 2 * (p / 2) + 1 = p by omega, ZMod.natCast_self]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hc
    have hsub : (-4 : ZMod p) * (↑(p / 2 - k) : ZMod p) = 2 * (2 * (k : ZMod p) + 1) := by
      rw [Nat.cast_sub (by omega)]
      linear_combination -2 * htwice
    calc
      _ = ((-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p)) *
          ((-4 : ZMod p) * (↑(p / 2 - k) : ZMod p)) := by ring
      _ = _ := by rw [ih (by omega), hsub, mul_comm]
variable {p : ℕ} [Fact p.Prime]

lemma low_term (p i n : ℕ) : (low p i).coeff n =
    if n < p then w (ZMod p) i n else 0 := by
  rw [low, PowerSeries.coeff_trunc, term]

lemma odd_zero (p i n : ℕ) (h : n%2 ≠ 0) : (low p i).coeff n = 0 := by
  simp [low_term,w,h]

lemma low_even (p i k : ℕ) : (low p i).coeff (2*k) =
    if 2*k < p then (k:ZMod p)^i * (Nat.centralBinom k:ZMod p)^2 else 0 := by
  rw [low_term,w,if_pos (show 2*k%2=0 by omega),show 2*k/2=k by omega,Nat.centralBinom]

lemma first_ode (p : ℕ) : X * derivative (low p 0) = 2*low p 1 := by
  ext n
  cases n with
  | zero => simp [low_term,w]
  | succ n =>
    rw [coeff_X_mul, coeff_derivative,coeff_ofNat_mul]
    by_cases h : (n+1)%2=0
    · obtain ⟨k,hk⟩ : ∃ k, n+1=2*k := ⟨(n+1)/2,by omega⟩
      have eq : (n:ZMod p)+1 = (↑(2*k:ℕ) : ZMod p) := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun z : ℕ => (z:ZMod p)) hk
      rw [eq,hk,low_even,low_even]
      push_cast
      split <;> ring
    simp [odd_zero p _ _ h]

lemma even_step (hp : 96 < p) (k : ℕ) :
    ((k:ZMod p)+1)^2 * (low p 0).coeff (2*(k+1)) =
      4*(2*k+1:ZMod p)^2 * (low p 0).coeff (2*k) := by
  simp only [low_even,pow_zero,one_mul]
  by_cases a : 2*(k+1) < p
  · rw [if_pos a,if_pos (show 2*k < p by omega),← mul_pow,← Nat.cast_succ,cast_central_step]
    ring
  rw [if_neg a,mul_zero]
  split
  · next h =>
      have ho := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).choose_spec
      have eh : 2*k+1=p := by omega
      have z : 2*(k:ZMod p)+1 = 0 := by
        simpa using congrArg (fun n : ℕ => (n:ZMod p)) eh
      rw [z]
      ring
  · ring

lemma second_ode (hp : 96 < p) :
    (1-16*X^2)*X*derivative (low p 1) = X^2*(32*low p 1+8*low p 0) := by
  have a : X*derivative (low p 1) =
      X^2*(16*(X*derivative (low p 1)) + 32*low p 1 + 8*low p 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [coeff_X_pow_mul',coeff_X_mul,coeff_derivative,low_term,w]
      | succ n =>
        rw [coeff_X_pow_mul, coeff_add,coeff_add,coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul]
        have e (k : ℕ) :
            (X*derivative (low p 1)).coeff k = (k:ZMod p)*(low p 1).coeff k := by
          cases k with
          | zero => simp
          | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
        rw [e,e]
        by_cases hn : n%2=0
        · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2, by omega⟩
          have b (j : ℕ) : (low p 1).coeff (2*j) = (j:ZMod p) * (low p 0).coeff (2*j) := by
            rw [low_even,low_even]
            split <;> ring
          rw [show 2*k+1+1=2*(k+1) by omega,b,b]
          push_cast
          linear_combination 2 * even_step hp k
        simp [odd_zero p _ _ hn, odd_zero p _ _ (by omega : n.succ.succ%2 ≠ 0)]
  linear_combination a

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma high_central (hp : p%2 = 1) :
    ((2*(p/2)).choose (p/2) : ZMod p) ≠ 0 := by
  intro h
  have d := (ZMod.natCast_eq_zero_iff _ _).mp h
  have e : p ∣ (2*(p/2)).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show p/2 ≤ 2*(p/2) by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
  have := (Fact.out : p.Prime).dvd_factorial.mp e
  omega

lemma degree_low (hp : p%2 = 1) : (low p 0).natDegree = p-1 := by
  have := low_deg (p:=p) 0
  by_contra hn
  have e := coeff_eq_zero_of_natDegree_lt
    (show (low p 0).natDegree < 2*(p/2) by omega)
  rw [low_even,if_pos (by omega),pow_zero,one_mul] at e
  exact (pow_ne_zero 2 (high_central hp)) e

lemma central_poly (hp : p%2 = 1) :
    low p 0 = ∑ k ∈ range (p/2+1),
      C (((p/2).choose k : ZMod p)^2)*(16*X^2)^k := by
  ext n
  rw [finsetSum_coeff]
  have each (k : ℕ) (hk : k ∈ range (p/2+1)) :
      coeff (C (((p/2).choose k : ZMod p)^2)*(16*X^2)^k) n =
      if n=2*k then (Nat.centralBinom k : ZMod p)^2 else 0 := by
    have c := central_half_choose hp k (by have := mem_range.mp hk;omega)
    rw [mul_pow,← pow_mul,show (16:Polynomial (ZMod p))=C ((-4:ZMod p)^2) by norm_num [map_ofNat],
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,← c,mul_pow,
      show ((-4:ZMod p)^2)^k=((-4:ZMod p)^k)^2 by rw [← pow_mul,← pow_mul,mul_comm 2 k],
      mul_comm (_^2) (_^2)]
  rw [sum_congr rfl each]
  by_cases hn : n%2=0
  · obtain ⟨j,rfl⟩ : ∃ j,n=2*j := ⟨n/2, by omega⟩
    simp only [Nat.mul_right_inj (by decide : 2 ≠ 0), sum_ite_eq, mem_range, low_even, pow_zero,
      one_mul]
    split_ifs <;> first | rfl | omega
  rw [odd_zero p _ _ hn]
  exact (sum_eq_zero (fun k _ => if_neg (by omega))).symm

lemma away (hp : p%2 = 1) :
    1-16*X^2 ∣ low p 0 - C ((2*(p/2)).choose (p/2) : ZMod p) := by
  rw [central_poly hp,← Nat.sum_range_choose_sq,Nat.cast_sum,map_sum,← sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  rw [Nat.cast_pow,← mul_sub_one]
  exact dvd_mul_of_dvd_right (by
    rw [← neg_dvd,neg_sub]
    exact sub_one_dvd_pow_sub_one _ k) _

lemma cop_const {a b : Polynomial (ZMod p)} {c : ZMod p} (h : b ∣ a-C c) (hc : c ≠ 0) :
    IsCoprime a b := by
  obtain ⟨t,e⟩ := h
  refine ⟨C c⁻¹,-C c⁻¹*t,?_⟩
  have q : C c⁻¹ * C c = (1:Polynomial (ZMod p)) := by rw [← map_mul, inv_mul_cancel₀ hc,map_one]
  linear_combination C c⁻¹*e + q

lemma cop_edge (hp : p%2 = 1) :
    IsCoprime (low p 0) ((1-16*X^2)*X) := by
  refine (cop_const (away hp) (high_central hp)).mul_right ?_
  refine cop_const (c:=1) ?_ one_ne_zero
  rw [X_dvd_iff,coeff_sub,coeff_C_zero,low_term,if_pos (by omega)]
  simp [w]

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma unit_of_slope {g : Polynomial (ZMod p)} (e : g ≠ 0)
    (a : g.natDegree < p) (h : g ∣ derivative g) : IsUnit g := by
  apply isUnit_iff_degree_eq_zero.mpr
  rw [degree_eq_natDegree e]
  suffices g.natDegree = 0 by simp [this]
  by_contra ne
  have hn : derivative g ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ne
    have d := coeff_derivative g k
    rw [hz,coeff_zero,← Nat.cast_succ,← hk,← show g.natDegree = k+1 from hk,coeff_natDegree] at d
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr e)
      (small_cast (Nat.pos_of_ne_zero ne) a)) d.symm
  exact (natDegree_derivative_lt ne).not_ge (natDegree_le_of_dvd h hn)

lemma stable_coprime {a b u : Polynomial (ZMod p)} (h : IsCoprime a u)
    (f : a.natDegree < p) (z : a ≠ 0)
    (b₁ : EuclideanDomain.gcd a b ∣ u * derivative a)
    (b₂ : EuclideanDomain.gcd a b ∣ u * derivative b) : IsCoprime a b := by
  let g := EuclideanDomain.gcd a b
  have ha : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have hb : g ∣ b := EuclideanDomain.gcd_dvd_right _ _
  let s := EuclideanDomain.gcdA a b
  let t := EuclideanDomain.gcdB a b
  have e : g = a*s + b*t := EuclideanDomain.gcd_eq_gcd_ab a b
  have gn : g ≠ 0 := by intro eq;rw [eq,zero_dvd_iff] at ha;exact z ha
  have hd : g ∣ derivative g := by
    apply (h.of_isCoprime_of_dvd_left ha).dvd_of_dvd_mul_left
    have term {x y : Polynomial (ZMod p)} (hx : g ∣ x) (h' : g ∣ u*derivative x) :
        g ∣ u * derivative (x*y) := by
      rw [derivative_mul,mul_add,←mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_left h' _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hx _) _)
    conv_rhs => rw [e,map_add,mul_add]
    exact dvd_add (term ha b₁) (term hb b₂)
  have ug := unit_of_slope gn ((natDegree_le_of_dvd ha z).trans_lt f) hd
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp ug
  rw [e] at hy
  exact ⟨s*y,t*y,by linear_combination hy⟩

theorem cop_low (hp : 96 < p) : IsCoprime (low p 0) (low p 1) := by
  have ho : p%2 = 1 := by
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  have nz : low p 0 ≠ 0 := by
    intro h
    have u := degree_low ho
    rw [h,natDegree_zero] at u
    omega
  apply stable_coprime (cop_edge ho) (low_deg _) nz
  · rw [mul_assoc,first_ode]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _) _
  rw [second_ode hp]
  exact dvd_mul_of_dvd_right (dvd_add
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)) _

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {R : Type} [CommRing R]

lemma map_H {T : Type} [CommRing T] (j : R →+* T) (i : ℕ) :
    PowerSeries.map j (H R i) = H T i := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,term,term,w,w]
  split <;> simp

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

lemma lift_zero (u : Polynomial ℤ) (n : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → n < p → u.map (Int.castRingHom (ZMod p)) = 0) : u=0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (n+(u.coeff i).natAbs+1)
  have e := congrArg (fun a : Polynomial (ZMod p) => a.coeff i) (h p prime (by omega))
  simp only [coeff_map,Int.coe_castRingHom,coeff_zero] at e
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have u' := Int.natAbs_dvd_natAbs.mpr dv
  have pos : 0 < (u.coeff i).natAbs := by omega
  have g := Nat.le_of_dvd pos u'
  omega

lemma denom (u : Polynomial ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : Polynomial ℤ, v.map (Int.castRingHom ℚ) = C (d:ℚ) * u := by
  obtain ⟨d,h,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  refine ⟨d,mem_nonZeroDivisors_iff_ne_zero.mp h,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) u,?_⟩
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ by rfl, e]
  ext i
  simp [zsmul_eq_mul]

lemma clear_all (s : Finset (Polynomial ℚ)) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ u ∈ s, ∃ v : Polynomial ℤ,
      v.map (Int.castRingHom ℚ) = C (d:ℚ) * u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨m,hm,v,e⟩ := denom u
    refine ⟨d*m,mul_ne_zero hd hm,?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨C d*v,by rw [Polynomial.map_mul,map_C,e,Int.cast_mul,_root_.map_mul,mul_assoc]; rfl⟩
    obtain ⟨x,hx⟩ := h w hw
    refine ⟨C m*x,?_⟩
    rw [Polynomial.map_mul,map_C,hx,Int.cast_mul,_root_.map_mul]
    simp only [Int.coe_castRingHom]
    ring

end
end BinPeriod

namespace BinPeriod
open Finset PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma series_char (p : ℕ) [Fact p.Prime] : CharP (PowerSeries (ZMod p)) p := by
  constructor
  intro n
  rw [← ZMod.natCast_eq_zero_iff,← (PowerSeries.C_injective (R:=ZMod p)).eq_iff,
    map_natCast,map_zero]

lemma expand_poly (h : p ≠ 0) (f : Polynomial (ZMod p)) :
    expand p h (f:PowerSeries (ZMod p)) = (f:PowerSeries (ZMod p))^p := by
  let := series_char p
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.coe_add,map_add,hf,hg,add_pow_char]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,map_mul,expand_C,map_pow,expand_X,mul_pow,
      ← map_pow,ZMod.pow_card,← pow_mul,← pow_mul,Nat.mul_comm p n]

lemma expand_field (h : p ≠ 0) (f : PowerSeries (ZMod p)) : expand p h f = f^p := by
  let := series_char p
  apply PowerSeries.ext
  intro n
  let g := PowerSeries.mk (fun i => coeff (i+(n+1)) f)
  have e : f = X^(n+1)*g+(trunc (n+1) f:PowerSeries (ZMod p)) :=
    eq_X_pow_mul_shift_add_trunc _ _
  have l : ¬ (n+1)*p ≤ n := by
    have := Nat.le_mul_of_pos_right (n+1) (Nat.pos_of_ne_zero h)
    omega
  rw [e,map_add,map_mul,map_pow,expand_X,expand_poly,add_pow_char,mul_pow,
    ← pow_mul,← pow_mul,Nat.mul_comm p (n+1),map_add,map_add,coeff_X_pow_mul',
    coeff_X_pow_mul',if_neg l,if_neg l]

lemma factor_frob (hp : 2 < p) (i : ℕ) :
    H (ZMod p) i = (low p i:PowerSeries (ZMod p)) * (H (ZMod p) 0)^p := by
  exact (factor hp i (by omega)).trans (by rw [expand_field])

lemma h_ne_zero (p : ℕ) [Fact p.Prime] : H (ZMod p) 0 ≠ 0 := by
  intro h
  have t := congrArg (coeff 0) h
  simp [w] at t

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem simple_low (hp : 96 < p) :
    ∃ q : Polynomial (ZMod p), Prime q ∧ multiplicity q (low p 0) = 1 := by
  have ho : p%2 = 1 := by
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  obtain ⟨q,hq,b⟩ := exists_irreducible_of_natDegree_ne_zero
    (show (low p 0).natDegree ≠ 0 by rw [degree_low ho]; omega)
  refine ⟨q,hq.prime,multiplicity_eq_of_dvd_of_not_dvd (by simpa using b) ?_⟩
  intro s
  have l : q ∣ derivative (low p 0) := by
    obtain ⟨z,e⟩ := s
    rw [e,pow_succ,pow_one,derivative_mul,derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _) (dvd_mul_of_dvd_left
        (dvd_mul_right _ _) _)
  have m : q ∣ 2*low p 1 := by
    rw [← first_ode]
    exact dvd_mul_of_dvd_right l _
  apply hq.not_isUnit
  rcases hq.prime.dvd_or_dvd m with u|u
  · have c : (2:ZMod p) ≠ 0 := by
      simpa using small_cast (by decide : 0 < 2) (by omega : 2 < p)
    have t : IsUnit (2:Polynomial (ZMod p)) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr c).map (C : ZMod p →+* Polynomial (ZMod p))
    exact isUnit_of_dvd_unit u t
  exact (cop_low hp).isUnit_of_dvd' b u

variable {R : Type} [Field R] {q u a b : Polynomial R}

lemma mult_pow (hq : Prime q) (e : a ≠ 0) (n : ℕ) :
    multiplicity q (a^n) = n*multiplicity q a := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul,multiplicity_eq_zero]
    exact hq.not_dvd_one
  | succ n ih =>
    rw [pow_succ,multiplicity_mul hq (FiniteMultiplicity.of_not_isUnit hq.not_isUnit
      (mul_ne_zero (pow_ne_zero _ e) e)),ih,Nat.succ_mul]

lemma refuse_power (hq : Prime q) (hu : multiplicity q u = 1)
    (s : a ≠ 0) (t : b ≠ 0) {n m : ℕ} (hm : 0 < m) (l : m < n) :
    a^n*u^m ≠ b^n := by
  intro z
  have e : u ≠ 0 := by
    intro z'
    rw [z',zero_pow hm.ne',mul_zero] at z
    exact pow_ne_zero n t z.symm
  have w := congrArg (multiplicity q) z
  rw [multiplicity_mul hq (FiniteMultiplicity.of_not_isUnit hq.not_isUnit
    (mul_ne_zero (pow_ne_zero _ s) (pow_ne_zero _ e))),
    mult_pow hq s,mult_pow hq e,mult_pow hq t,hu,mul_one] at w
  exact Nat.not_dvd_of_pos_of_lt hm l ((Nat.dvd_add_right (dvd_mul_right n _)).mp
    (w.symm ▸ dvd_mul_right n _))

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {u : Polynomial (ZMod p)} {x : PowerSeries (ZMod p)}

lemma reduce_factor (a : (u:PowerSeries (ZMod p))*x^p = x) (i : ℕ) (b : i ≤ n)
    (v : Polynomial (ZMod p)) :
    ((u:PowerSeries (ZMod p))^n)*((v:PowerSeries (ZMod p))*(x^p)^i) =
      (↑(v*u^(n-i)):PowerSeries (ZMod p))*x^i := by
  rw [Polynomial.coe_mul,Polynomial.coe_pow]
  calc
    _ = (v:PowerSeries (ZMod p))*(u:PowerSeries (ZMod p))^(n-i) *
        (((u:PowerSeries (ZMod p))*x^p)^i) := by
      rw [mul_pow,← mul_assoc, mul_assoc (v:PowerSeries (ZMod p)),
        ← mul_assoc ((u:PowerSeries (ZMod p))^(n-i)),← pow_add,
        Nat.sub_add_cancel b]
      ring
    _ = _ := by rw [a]

lemma frob_relation (a : (u:PowerSeries (ZMod p))*x^p = x)
    (v : ℕ → Polynomial (ZMod p))
    (h : ∑ i ∈ range (n+1), (v i:PowerSeries (ZMod p))*x^i = 0) :
    ∑ i ∈ range (n+1), (↑(v i^p*u^(n-i)):PowerSeries (ZMod p))*x^i = 0 := by
  let := series_char p
  have b := congrArg (fun r : PowerSeries (ZMod p) => (u:PowerSeries (ZMod p))^n*r^p) h
  rw [sum_pow_char,zero_pow (Fact.out : p.Prime).ne_zero,mul_zero,mul_sum] at b
  refine Eq.trans (sum_congr rfl ?_) b
  intro i hi
  rw [← reduce_factor a i (Nat.lt_succ_iff.mp (mem_range.mp hi)),Polynomial.coe_pow,
    mul_pow,pow_right_comm]

lemma eliminate_factor (a : (u:PowerSeries (ZMod p))*x^p = x)
    (v : ℕ → Polynomial (ZMod p))
    (h : ∑ i ∈ range (n+1), (v i:PowerSeries (ZMod p))*x^i = 0) :
    ∑ i ∈ range n, (↑(v i^p*u^(n-i) - v i*v n^(p-1)):PowerSeries (ZMod p))*x^i = 0 := by
  have e := frob_relation a v h
  have hp := (Fact.out : p.Prime).pos
  have b : v n * v n^(p-1) = v n^p := by
    rw [← pow_succ',Nat.sub_add_cancel hp]
  have z : ∑ i ∈ range (n+1), (↑(v i^p*u^(n-i) - v i*v n^(p-1)):PowerSeries (ZMod p))*x^i = 0 := by
    simp only [Polynomial.coe_sub,sub_mul,sum_sub_distrib,e,zero_sub,neg_eq_zero]
    rw [← mul_zero (↑(v n^(p-1)):PowerSeries (ZMod p)),← h,mul_sum]
    exact sum_congr rfl fun i _ => by rw [Polynomial.coe_mul,mul_comm (v i:PowerSeries (ZMod p)),mul_assoc]
  simpa only [sum_range_succ (n:=n),Nat.sub_self,pow_zero,mul_one,b,sub_self,
    Polynomial.coe_zero,zero_mul,add_zero] using z

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {u q : Polynomial (ZMod p)} {x : PowerSeries (ZMod p)}

lemma isolate_power (a : (u:PowerSeries (ZMod p))*x^p = x)
    (hx : x ≠ 0) (hq : Prime q) (c : multiplicity q u = 1)
    (l : n < p-1) (v : ℕ → Polynomial (ZMod p))
    (h : ∑ i ∈ range (n+1), (v i:PowerSeries (ZMod p))*x^i = 0) :
    ∀ i ≤ n, v i = 0 := by
  induction n generalizing v with
  | zero =>
    simp only [zero_add,sum_range_one,pow_zero,mul_one] at h
    intro i hi
    rw [show i=0 by omega]
    exact Polynomial.coe_injective _ (h.trans Polynomial.coe_zero.symm)
  | succ n ih =>
    have w : v (n+1) = 0 := by
      by_contra hn
      have j := ih (by omega) _ (eliminate_factor a v h)
      have s : ∀ i ∈ range (n+1), (v i:PowerSeries (ZMod p))*x^i = 0 := by
        intro i hi
        have b : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have r := sub_eq_zero.mp (j i b)
        by_cases z : v i = 0
        · rw [z,Polynomial.coe_zero,zero_mul]
        have t : v i^p = v i * v i^(p-1) := by
          rw [← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos]
        rw [t,mul_assoc] at r
        exact (refuse_power hq c z hn (by omega : 0 < n+1-i)
          (by omega : n+1-i < p-1) (mul_left_cancel₀ z r)).elim
      rw [sum_range_succ,sum_eq_zero s,zero_add] at h
      exact hn (Polynomial.coe_injective _ (((mul_eq_zero.mp h).resolve_right
        (pow_ne_zero _ hx)).trans Polynomial.coe_zero.symm))
    rw [sum_range_succ,w,Polynomial.coe_zero,zero_mul,add_zero] at h
    intro i hi
    rcases hi.eq_or_lt with rfl|b
    · exact w
    exact ih (by omega) _ h i (by omega)

theorem power_free (hp : 96 < p) (l : n < p-1) (v : ℕ → Polynomial (ZMod p))
    (h : ∑ i ∈ range (n+1), (v i:PowerSeries (ZMod p))*(H (ZMod p) 0^p)^i = 0) :
    ∀ i ≤ n, v i = 0 := by
  obtain ⟨q,hq,c⟩ := simple_low hp
  have a := (factor_frob (p:=p) (by omega) 0).symm
  have r := congrArg (fun y : PowerSeries (ZMod p) => (low p 0:PowerSeries (ZMod p))^n*y) h
  rw [mul_zero,mul_sum] at r
  have g : ∑ i ∈ range (n+1), (↑(v i*(low p 0)^(n-i)):PowerSeries (ZMod p)) *
      H (ZMod p) 0^i = 0 := by
    refine Eq.trans (sum_congr rfl ?_) r
    intro i hi
    exact (reduce_factor a i (Nat.lt_succ_iff.mp (mem_range.mp hi)) _).symm
  have nu : low p 0 ≠ 0 := by
    intro t
    rw [t,Polynomial.coe_zero,zero_mul] at a
    exact h_ne_zero _ a.symm
  intro i hi
  exact (mul_eq_zero.mp (isolate_power a (h_ne_zero _) hq c l _ g i hi)).resolve_right
    (pow_ne_zero _ nu)

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {R : Type} [Field R] {u v : Polynomial R} {n : ℕ}

def homBlock (u v : Polynomial R) (n : ℕ) (b : ℕ → Polynomial R) :=
  ∑ j ∈ range (n+1), b j * u^(n-j) * v^j

lemma hom_step (u v : Polynomial R) (n : ℕ) (b : ℕ → Polynomial R) :
    homBlock u v (n+1) b = u * homBlock u v n b + b (n+1) * v^(n+1) := by
  rw [homBlock,homBlock,sum_range_succ,Nat.sub_self,pow_zero,mul_one,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have t := mem_range.mp hj
  rw [show n+1-j=n-j+1 by omega,pow_succ]
  ring

lemma hom_free (a : IsCoprime u v) (b : ℕ → Polynomial R)
    (e : ∀ i ≤ n, (b i).natDegree < u.natDegree) (h : homBlock u v n b = 0) :
    ∀ i ≤ n, b i = 0 := by
  induction n with
  | zero =>
    simp [homBlock] at h
    intro i hi
    rwa [show i=0 by omega]
  | succ n ih =>
    rw [hom_step] at h
    have d : u ∣ b (n+1)*v^(n+1) := ⟨-homBlock u v n b,by linear_combination h⟩
    have t : u ∣ b (n+1) := (a.pow_right (n:=n+1)).dvd_of_dvd_mul_right d
    have z : b (n+1) = 0 := by
      by_contra x
      exact (e _ le_rfl).not_ge (natDegree_le_of_dvd t x)
    have r : u ≠ 0 := fun l => by simpa [l] using e _ le_rfl
    rw [z,zero_mul,add_zero] at h
    intro i hi
    rcases hi.eq_or_lt with rfl|l
    · exact z
    exact ih (fun i a => e i (by omega)) ((mul_eq_zero.mp h).resolve_left r) i (by omega)

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] {n : ℕ}

def combination (n : ℕ) (b : ℕ → ℕ → Polynomial R) : PowerSeries R :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (i+1),
    (b i j:PowerSeries R) * H R 0^(i-j) * H R 1^j

lemma map_combination {T : Type} [CommRing T] (n : ℕ) (b : ℕ → ℕ → Polynomial R)
    (f : R →+* T) : PowerSeries.map f (combination n b) =
      combination n (fun i j => (b i j).map f) := by
  simp only [combination,_root_.map_sum,_root_.map_mul,_root_.map_pow,map_H,polynomial_map_coe]

lemma coe_fin {α : Type} (s : Finset α) (f : α → Polynomial R) :
    (↑(∑ i ∈ s, f i):PowerSeries R) = ∑ i ∈ s, (f i:PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,Polynomial.coe_zero]
  | insert x s a ih => rw [sum_insert a,sum_insert a,Polynomial.coe_add,ih]

lemma pack_hom (hp : 2 < p) (b : ℕ → ℕ → Polynomial (ZMod p)) :
    combination n b =
      ∑ i ∈ range (n+1),
        (homBlock (low p 0) (low p 1) i (b i):PowerSeries (ZMod p)) *
          (H (ZMod p) 0^p)^i := by
  rw [combination]
  refine sum_congr rfl fun i _ => ?_
  rw [homBlock,coe_fin,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  conv_lhs => rw [factor_frob hp 0,factor_frob hp 1]
  have z : i-j+j=i := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hj))
  simp only [Polynomial.coe_mul,Polynomial.coe_pow,mul_pow]
  generalize H (ZMod p) 0 ^ p = x
  calc
    _ = (b i j:PowerSeries (ZMod p)) * (low p 0:PowerSeries (ZMod p))^(i-j) *
        (low p 1:PowerSeries (ZMod p))^j * (x^(i-j)*x^j) := by ring
    _ = _ := by rw [← pow_add,z]

theorem mod_all (hp : 96 < p) (l : n < p-1) (b : ℕ → ℕ → Polynomial (ZMod p))
    (e : ∀ i ≤ n, ∀ j ≤ i, (b i j).natDegree < p-1)
    (h : combination n b = 0) : ∀ i ≤ n, ∀ j ≤ i, b i j = 0 := by
  have ho : p%2 = 1 := by
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  rw [pack_hom (by omega)] at h
  have r := power_free hp l _ h
  intro i hi
  refine hom_free (cop_low hp) _ ?_ (r i hi)
  rw [degree_low ho]
  exact e i hi

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

theorem integer_all (n : ℕ) (b : ℕ → ℕ → Polynomial ℤ) (h : combination n b = 0) :
    ∀ i ≤ n, ∀ j ≤ i, b i j = 0 := by
  let m := (range (n+1)).sup fun i => (range (i+1)).sup fun j => (b i j).natDegree
  intro i hi j hj
  apply lift_zero _ (97+n+m)
  intro p hp l
  let _ : Fact p.Prime := ⟨hp⟩
  have r := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) h
  rw [map_combination,map_zero] at r
  refine mod_all (by omega) (by omega) _ ?_ r i hi j hj
  intro a ha b' hb
  have g : (b a b').natDegree ≤ m :=
    le_trans (le_sup (s:=range (a+1)) (f:=fun j => (b a j).natDegree)
      (mem_range.mpr (by omega : b' < a+1)))
      (le_sup (s:=range (n+1)) (f:=fun i => (range (i+1)).sup fun j => (b i j).natDegree)
        (mem_range.mpr (by omega : a < n+1)))
  exact natDegree_map_le.trans_lt (by omega)

/-- There is no nontrivial polynomial identity of any finite degree
in the two series over Q[t]. The argument uses only Lucas and the
two first-order differential equations, all in finite characteristic. -/
theorem independent_all (n : ℕ) (b : ℕ → ℕ → Polynomial ℚ) (h : combination n b = 0) :
    ∀ i ≤ n, ∀ j ≤ i, b i j = 0 := by
  classical
  let s := ((range (n+1)) ×ˢ (range (n+1))).image (fun x => b x.1 x.2)
  obtain ⟨d,e,u⟩ := clear_all s
  have sel : ∀ i j : ℕ, ∃ v : Polynomial ℤ,
      i ≤ n → j ≤ i → v.map (Int.castRingHom ℚ) = C (d:ℚ)*b i j := by
    intro i j
    by_cases t : i ≤ n ∧ j ≤ i
    · obtain ⟨v,hv⟩ := u (b i j) (mem_image.mpr ⟨(i,j),mem_product.mpr
        ⟨mem_range.mpr (by simp;omega),mem_range.mpr (by simp;omega)⟩,rfl⟩)
      exact ⟨v,fun _ _ => hv⟩
    exact ⟨0,fun c k => (t ⟨c,k⟩).elim⟩
  choose v hv using sel
  have t : combination n v = 0 := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) (fun _ _ a => Int.cast_injective (α:=ℚ) a)
    rw [map_combination,map_zero,← mul_zero (PowerSeries.C (d:ℚ)),← h,combination,combination,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hv i j (Nat.lt_succ_iff.mp (mem_range.mp hi)) (Nat.lt_succ_iff.mp (mem_range.mp hj)),
      Polynomial.coe_mul,Polynomial.coe_C]
    simp only [mul_assoc]
  intro i hi j hj
  have k := hv i j hi hj
  rw [integer_all n v t i hi j hj,Polynomial.map_zero] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (by simp [e])

end
end BinPeriod

namespace BinPeriod
open Finset
noncomputable section
variable {R : Type} [CommRing R]

def sixTerm (a b c d e f : Polynomial R) : PowerSeries R :=
  (a:PowerSeries R) + (b:PowerSeries R)*H R 0 + (c:PowerSeries R)*H R 1 +
    (d:PowerSeries R)*H R 0 ^ 2 + (e:PowerSeries R)*H R 0*H R 1 + (f:PowerSeries R)*H R 1 ^ 2

def tenTerm (a b c d e f g h i j : Polynomial R) : PowerSeries R :=
  sixTerm a b c d e f + (g:PowerSeries R)*H R 0 ^ 3 +
    (h:PowerSeries R)*H R 0 ^ 2*H R 1 + (i:PowerSeries R)*H R 0*H R 1 ^ 2 +
    (j:PowerSeries R)*H R 1 ^ 3

/-- The one coefficient needed for extracting the outer rows. -/
lemma third_free {a b c d e f g h i j : Polynomial ℚ}
    (rel : tenTerm a b c d e f g h i j = 0) : j = 0 := by
  let u : ℕ → ℕ → Polynomial ℚ := fun m n => match m,n with
    | 0,0 => a
    | 1,0 => b
    | 1,1 => c
    | 2,0 => d
    | 2,1 => e
    | 2,2 => f
    | 3,0 => g
    | 3,1 => h
    | 3,2 => i
    | 3,3 => j
    | _,_ => 0
  have k : combination 3 u = 0 := by
    rw [← rel]
    simp [combination,u,Finset.sum_range_succ,tenTerm,sixTerm]
    ring
  exact independent_all 3 u k 3 le_rfl 3 le_rfl

end
end BinPeriod

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma series_H (i : ℕ) :
    E (fun k => (k:ℚ)^i * V 0 k) = BinPeriod.H ℚ i := by
  apply PowerSeries.ext
  intro n
  rw [cfE,BinPeriod.term,BinPeriod.w]
  split
  · next h =>
      have e : 2*(n/2)=n := by omega
      simp only [V,bin,e,Nat.add_zero,pow_two]
  rfl

lemma HA : BinPeriod.H ℚ 0 = A := by simpa [A] using (series_H 0).symm
lemma HD : BinPeriod.H ℚ 1 = D := by simpa [D] using (series_H 1).symm

def leadL (p : Vertex) :=
  if p.1=p.2 then 2*wval (wall p) else headL (max p.1 p.2) (wall p)
def leadN (p : Vertex) := top p.1 p.2

lemma seed_all (p : Vertex) :
    Seed ((X:F)^(rad p+4)*U p) (leadN p) (2*wall p+2) (leadL p) := by
  rcases p with ⟨a,b⟩
  rcases le_total b a with h|h
  · simpa only [rad,U,leadN,leadL,wall,min_eq_right h,max_eq_left h,J,Entry] using entry a b h
  have e := entry b a h
  rw [Entry,J_symm,top_symm] at e
  simpa only [rad,U,leadN,leadL,wall,min_eq_left h,max_eq_right h,J,eq_comm (a:=b) (b:=a)] using e

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

def crossPlane (n : ℕ) (a b c d : ℤ) :=
  plane n (a-c) (b-d) - plane n (a+c+2) (b-d) -
  plane n (a-c) (b+d+2) + plane n (a+c+2) (b+d+2)

lemma cross_step (n : ℕ) (a b c d : ℤ) :
    crossPlane (n+1) a b c d =
      crossPlane n (a+1) b c d + crossPlane n a (b+1) c d +
      crossPlane n (a-1) b c d + crossPlane n a (b-1) c d := by
  simp only [crossPlane,plane_step]
  rw [show a+1-c=a-c+1 by ring,show a+1+c+2=a+c+2+1 by ring,
      show a-1-c=a-c-1 by ring,show a-1+c+2=a+c+2-1 by ring,
      show b+1-d=b-d+1 by ring,show b+1+d+2=b+d+2+1 by ring,
      show b-1-d=b-d-1 by ring,show b-1+d+2=b+d+2-1 by ring]
  ring

lemma cross_end_h (n : ℕ) (b c d : ℤ) : crossPlane n (-1) b c d = 0 := by
  unfold crossPlane
  rw [show -1-c=-(-1+c+2) by ring,plane_h,plane_h]
  ring

lemma cross_end_v (n : ℕ) (a c d : ℤ) : crossPlane n a (-1) c d = 0 := by
  unfold crossPlane
  rw [show -1-d=-(-1+d+2) by ring,plane_v,plane_v]
  ring

lemma cross_images (n a b c d : ℕ) :
    K n (a,b) (c,d) = crossPlane n a b c d := by
  induction n generalizing a b with
  | zero =>
    simp only [K,crossPlane,plane_zero, Prod.mk.injEq]
    split_ifs <;> first | norm_num1; done | omega
  | succ n ih =>
    rw [K_expand,cross_step,ih,ih]
    simp only [Nat.cast_add,Nat.cast_one]
    have h (u v : ℕ) : (if u=0 then 0 else K n (u-1,v) (c,d)) =
        crossPlane n (↑u-1) v c d := by
      cases u with
      | zero => simp [cross_end_h]
      | succ u => simp [ih]
    have k (u v : ℕ) : (if v=0 then 0 else K n (u,v-1) (c,d)) =
        crossPlane n u (↑v-1) c d := by
      cases v with
      | zero => simp [cross_end_v]
      | succ v => simp [ih]
    rw [h,k]

lemma march (a c : ℕ) (f : ℤ → ℚ) (hf : ∀ i, f (-i) = f i) :
    ∑ i ∈ range (min a c + 1), (f (↑(a+c-2*i):ℤ) - f (↑(a+c-2*i)+2)) =
      f ((a:ℤ)-c) - f ((a:ℤ)+c+2) := by
  have eq (m : ℕ) (h : m ≤ min a c) :
      ∑ i ∈ range (m+1), (f (↑(a+c-2*i):ℤ) - f (↑(a+c-2*i)+2)) =
        f (↑(a+c-2*m):ℤ) - f ((a:ℤ)+c+2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih (by omega),
        show (↑(a+c-2*(m+1)):ℤ)+2 = ↑(a+c-2*m) by omega]
      ring
  rw [eq _ le_rfl]
  rcases le_total a c with h|h
  · rw [show (↑(a+c-2*min a c):ℤ) = -((a:ℤ)-c) by omega,hf]
  rw [show (↑(a+c-2*min a c):ℤ) = ((a:ℤ)-c) by omega]

lemma kernel_sum (n a b c d : ℕ) :
    K n (a,b) (c,d) = ∑ i ∈ range (min a c+1), ∑ j ∈ range (min b d+1),
      K n (a+c-2*i,b+d-2*j) (0,0) := by
  have step (i : ℕ) :
      ∑ j ∈ range (min b d+1), K n (a+c-2*i,b+d-2*j) (0,0) =
        (plane n (a+c-2*i:ℕ) ((b:ℤ)-d) - plane n (↑(a+c-2*i)+2) ((b:ℤ)-d)) -
        (plane n (a+c-2*i:ℕ) ((b:ℤ)+d+2) - plane n (↑(a+c-2*i)+2) ((b:ℤ)+d+2)) := by
    have e := march b d (fun x => plane n (a+c-2*i:ℕ) x - plane n (↑(a+c-2*i)+2) x)
      (fun x => by simp only [plane_v])
    refine Eq.trans ?_ e
    apply sum_congr rfl
    intro j _
    rw [images,quarter]
    ring
  simp_rw [step]
  rw [sum_sub_distrib,march a c (fun x => plane n x ((b:ℤ)-d)) (fun x => plane_h ..),
    march a c (fun x => plane n x ((b:ℤ)+d+2)) (fun x => plane_h ..), cross_images,crossPlane]
  ring

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

def linear (f : F) (a : ℚ) : Prop := ∃ l, Rep f l a

variable {f g : F} {a b : ℚ}

lemma linear.add (u : linear f a) (v : linear g b) : linear (f+g) (a+b) := by
  obtain ⟨_,h⟩ := u
  obtain ⟨_,k⟩ := v
  exact ⟨_,h.add k⟩

lemma linear_sum {ι : Type} {S : Finset ι} {u : ι → F} {v : ι → ℚ}
    (h : ∀ i ∈ S, linear (u i) (v i)) :
    linear (∑ i ∈ S, u i) (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact ⟨_,repZero⟩
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma linear_U {R : ℕ} (p : Vertex) (b : rad p ≤ R) :
    linear ((X:F)^(R+4)*U p) (if rad p=R then top p.1 p.2 else 0) := by
  obtain ⟨_,h,_⟩ := seed_all p
  rcases b.eq_or_lt with rfl|u
  · rw [if_pos rfl]
    exact ⟨_,h⟩
  rw [if_neg u.ne,show R+4=(R-rad p)+(rad p+4) by omega,pow_add,mul_assoc]
  exact ⟨_,h.up _ (by omega)⟩

def pile (p q : Vertex) (i j : ℕ) :=
  ((p.1+q.1-2*i,p.2+q.2-2*j):Vertex)

theorem green_sum (p q : Vertex) :
    G p q = ∑ i ∈ range (min p.1 q.1+1), ∑ j ∈ range (min p.2 q.2+1), U (pile p q i j) := by
  apply PowerSeries.ext
  intro n
  change cf n _ = cf n _
  simp only [map_sum,U,cfG,pile]
  exact kernel_sum n _ _ _ _

def both (p q : Vertex) := top (p.1+q.1) (p.2+q.2)

lemma linear_G {R : ℕ} (p q : Vertex) (b : rad p + rad q ≤ R) :
    linear ((X:F)^(R+4)*G p q) (if rad p + rad q=R then both p q else 0) := by
  let I := range (min p.1 q.1+1)
  let J := range (min p.2 q.2+1)
  have summand (i) (hi : i ∈ I) (j) (hj : j ∈ J) :
      linear ((X:F)^(R+4)*U (pile p q i j))
        (if j=0 then (if i=0 then (if rad p + rad q=R then both p q else 0) else 0) else 0) := by
    have xi := mem_range.mp hi
    have xj := mem_range.mp hj
    have l : rad (pile p q i j) + 2*i + 2*j = rad p + rad q := by
      unfold rad pile;dsimp;omega
    have k := linear_U (R:=R) (pile p q i j) (by omega)
    by_cases h : i=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := h
      rw [if_pos rfl,if_pos rfl]
      simp only [Nat.mul_zero,add_zero] at l
      rw [l] at k
      simpa only [pile,Nat.mul_zero,Nat.sub_zero,both] using k
    rw [if_neg (by omega : rad (pile p q i j) ≠ R)] at k
    split_ifs <;> first | exact k | omega
  have t := linear_sum (S:=I) fun i hi => linear_sum (S:=J) (summand i hi)
  rw [green_sum,mul_sum]
  simp only [mul_sum]
  simp only [I,J,sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true] at t
  exact t

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

/-- After clearing powers of the variable, track the constant
    coefficient of the D³ component. -/
def cube (z : F) (x : ℚ) : Prop :=
  ∃ a b c d e f₁ g₁ h i j : P,
    z = BinPeriod.tenTerm a b c d e f₁ g₁ h i j ∧ Polynomial.constantCoeff j = x

variable {f g k : F} {x y z : ℚ}

lemma cube_zero : cube 0 0 := by
  exact ⟨0,0,0,0,0,0,0,0,0,0,by simp [BinPeriod.tenTerm,BinPeriod.sixTerm],map_zero _⟩

lemma cube.add (p : cube f x) (q : cube g y) : cube (f+g) (x+y) := by
  obtain ⟨a,b,c,d,e,f₁,g₁,h,i,j,rfl,rfl⟩ := p
  obtain ⟨a',b',c',d',e',f₁',g₁',h',i',j',rfl,rfl⟩ := q
  refine ⟨a+a',b+b',c+c',d+d',e+e',f₁+f₁',g₁+g₁',h+h',i+i',j+j',?_,map_add _ _ _⟩
  simp only [BinPeriod.tenTerm,BinPeriod.sixTerm,Polynomial.coe_add]
  ring

lemma cube.scale (p : cube f x) (c : ℚ) : cube (C c*f) (c*x) := by
  obtain ⟨a,b,c₀,d,e,f₁,g₁,h,i,j,rfl,rfl⟩ := p
  refine ⟨Polynomial.C c*a,
    Polynomial.C c*b,
    Polynomial.C c*c₀,
    Polynomial.C c*d,
    Polynomial.C c*e,
    Polynomial.C c*f₁,
    Polynomial.C c*g₁,
    Polynomial.C c*h,
    Polynomial.C c*i,
    Polynomial.C c*j,?_,by rw [map_mul,Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero]⟩
  simp only [BinPeriod.tenTerm,BinPeriod.sixTerm,Polynomial.coe_mul,Polynomial.coe_C]
  ring

lemma cube.vanish (p : cube f x) (h : f = 0) : x = 0 := by
  obtain ⟨a,b,c,d,e,f₁,g₁,h₁,i,j,rfl,rfl⟩ := p
  have e := BinPeriod.third_free h
  rw [e,map_zero]

lemma cube_prod (a : linear f x) (b : linear g y) (c : linear k z) :
    cube (f*g*k) (x*y*z) := by
  obtain ⟨l,m,n,rfl,rfl⟩ := a
  obtain ⟨r,s,t,rfl,rfl⟩ := b
  obtain ⟨u,v,w,rfl,rfl⟩ := c
  refine ⟨l*r*u,
    l*r*v+l*s*u+m*r*u,
    l*r*w+l*t*u+n*r*u,
    l*s*v+m*r*v+m*s*u,
    l*s*w+l*t*v+m*r*w+m*t*u+n*r*v+n*s*u,
    l*t*w+n*r*w+n*t*u,
    m*s*v,
    m*s*w+m*t*v+n*s*v,
    m*t*w+n*s*w+n*t*v,
    n*t*w,?_,by rw [map_mul,map_mul]⟩
  simp only [BinPeriod.tenTerm,BinPeriod.sixTerm,Polynomial.coe_add,Polynomial.coe_mul,HA,HD]
  ring

lemma cube_sum {ι : Type} {S : Finset ι} {u : ι → F} {v : ι → ℚ}
    (h : ∀ i ∈ S, cube (u i) (v i)) :
    cube (∑ i ∈ S, u i) (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact cube_zero
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries
variable {S T : Finset Vertex} {x y : Vertex → ℚ} {r s : ℕ}

def middle (S T : Finset Vertex) (x y : Vertex → ℚ) : F :=
  ∑ p ∈ S, ∑ q ∈ T, C (x p*y q) * TwinWalk.cross p q

def endwt (p q : Vertex) := both p q * leadN p * leadN q

def liftPair (r s : ℕ) : F := X^(r+s+4)*X^(r+4)*X^(s+4)

lemma lift_pair (p q : Vertex) (u : rad p ≤ r) (v : rad q ≤ s) (c : ℚ) :
    cube (liftPair r s * (C c * TwinWalk.cross p q))
      (if rad p=r then (if rad q=s then c*endwt p q else 0) else 0) := by
  have t := (cube_prod (linear_G _ _ (Nat.add_le_add u v))
    (linear_U p u) (linear_U q v)).scale c
  rw [liftPair,TwinWalk.cross,show
    (X:F)^(r+s+4) * X^(r+4) * X^(s+4) * (C c * (G p q * U p * U q)) =
    C c * (X^(r+s+4)*G p q * (X^(r+4)*U p) * (X^(s+4)*U q)) by ring]
  unfold endwt leadN
  convert t using 1
  split_ifs <;> first | ring1 | omega

/-- A necessary obstruction supported on the two outer layers. -/
theorem outer_signal (hx : ∀ p ∈ S, rad p ≤ r) (hy : ∀ q ∈ T, rad q ≤ s)
    (e : middle S T x y = 0) :
    ∑ p ∈ S with rad p=r, ∑ q ∈ T with rad q=s, x p*y q*endwt p q = 0 := by
  have t := cube_sum (S:=S) fun p hp => cube_sum (S:=T) fun q hq =>
    lift_pair p q (hx p hp) (hy q hq) (x p*y q)
  have l : liftPair r s * middle S T x y = 0 := by rw [e,mul_zero]
  simp only [middle,mul_sum] at l
  have k := t.vanish l
  rw [sum_filter]
  refine Eq.trans ?_ k
  apply sum_congr rfl
  intro p _
  split
  · simp only [sum_filter]
  simp only [sum_const_zero]

end
end OuterWalk

namespace BoundarySum
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk OuterWalk
noncomputable section

open PowerSeries

variable {S T : Finset Vertex} {r s : ℕ} {a b : Vertex → ℚ} {u v w : ℕ → Vertex → ℚ}

def ball (r : ℕ) := (Iic ((r,r):Vertex)).filter fun p => rad p ≤ r

lemma ball_iff (p : Vertex) (r : ℕ) : p ∈ ball r ↔ rad p ≤ r := by
  rw [ball,mem_filter,mem_Iic]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  unfold rad at e
  exact ⟨by dsimp;omega,by dsimp;omega⟩

lemma way (h : ∀ p, u 0 p = if p=(0,0) then 1 else 0)
    (k : ∀ i p, u (i+1) p = ((neighbors p).map (u i)).sum) (n) (p) :
    u n p = K n p (0,0) := by
  induction n generalizing p with
  | zero => rw [h,K]
  | succ n ih =>
    rw [k,K,← List.sum_toFinset _ (once _)]
    exact sum_congr rfl fun q _ => ih q

def answer (v : ℕ → Vertex → ℚ) (p : Vertex) : F := mk fun i => v i p

lemma cf_answer (n : ℕ) (p : Vertex) : cf n (answer v p) = v n p := coeff_mk _ _

lemma skew0 (e : ∀ p : Vertex, a (p.2,p.1) = -a p) : a (0,0) = 0 := by
  have b := e (0,0)
  dsimp only at b
  linarith

lemma reply (ha : ∀ p, a p ≠ 0 → p ∈ S)
    (z : a (0,0)=0) (h : ∀ n p, u n p = K n p (0,0))
    (h₀ : ∀ p, v 0 p=0)
    (step : ∀ i p, v (i+1) p = ((neighbors p).map (v i)).sum + a p * u (i+1) p)
    (p : Vertex) :
    answer v p = ∑ q ∈ S, C (a q) * (G p q * U q) := by
  apply PowerSeries.ext
  intro n
  change cf n _ = cf n _
  simp only [cf_answer,map_sum,cf,coeff_C_mul]
  induction n generalizing p with
  | zero =>
    rw [h₀]
    symm
    refine sum_eq_zero fun q hq => ?_
    by_cases b : q=(0,0)
    · rw [b,z,zero_mul]
    change a q * cf 0 (G p q * U q) = 0
    rw [cfMul,sum_range_one]
    simp [U,cfG,K,b]
  | succ n ih =>
    change v (n+1) p = ∑ q ∈ S, a q * cf (n+1) (G p q * U q)
    rw [step,← List.sum_toFinset _ (once _),h]
    simp only [TwinWalk.expand,mul_add,mul_sum,mul_ite,mul_zero,
      sum_add_distrib,sum_ite_eq,U,cfG]
    rw [sum_comm (s:=S)]
    congr 1
    · exact sum_congr rfl fun q _ => ih q
    split
    · rfl
    next t =>
      rw [not_not.mp (mt (ha p) t),zero_mul]

end
end BoundarySum

namespace BoundarySum
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk OuterWalk
noncomputable section

open PowerSeries

variable {S T : Finset Vertex} {r s : ℕ} {a b : Vertex → ℚ} {u v w : ℕ → Vertex → ℚ}

def output (S : Finset Vertex) (a : Vertex → ℚ) (w : ℕ → Vertex → ℚ) : F :=
  ∑ p ∈ S, C (a p) * (U p * answer w p)

lemma response (S : Finset Vertex) (a : Vertex → ℚ)
    (e : ∀ p, answer w p = ∑ q ∈ T, C (b q) * (G p q * U q)) :
    output S a w = middle S T a b := by
  simp only [output,middle,e,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [map_mul,TwinWalk.cross]
  ring

lemma swapMiddle : middle T S b a = middle S T a b := by
  rw [middle,middle,sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [mul_comm (b q),TwinWalk.cross,TwinWalk.cross,TwinWalk.symm q p]
  ring

lemma coeff_output (ha : ∀ p, a p ≠ 0 → p ∈ S)
    (w : ℕ → Vertex → ℚ) (n : ℕ) :
    cf n (output S a w) = ∑ j ∈ range (n+1), ∑ p ∈ Iic ((n,n):Vertex),
        K j p (0,0) * (a p * w (n-j) p) := by
  unfold output
  rw [map_sum]
  have term (p : Vertex) :
      cf n (C (a p) * (U p * answer w p)) =
        ∑ j ∈ range (n+1), K j p (0,0) * (a p * w (n-j) p) := by
    change coeff n (C (a p) * _) = _
    rw [coeff_C_mul]
    change a p * cf n (U p * answer w p) = _
    simp only [cfMul,U,cfG,cf_answer,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [term]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  let V := Iic ((n,n):Vertex)
  let f (p : Vertex) := K j p (0,0) * (a p * w (n-j) p)
  change ∑ p ∈ S, f p = ∑ p ∈ V, f p
  trans ∑ p ∈ S ∪ V, f p
  · apply sum_subset subset_union_left
    intro p _ hp
    have e := not_not.mp (mt (ha p) hp)
    simp [f,e]
  symm
  apply sum_subset subset_union_right
  intro p _ hp
  apply mul_eq_zero_of_left
  by_contra hk
  obtain ⟨k,e⟩ := K_support hk
  rw [(origin_len _).1] at e
  apply hp
  rw [mem_range] at hj
  rw [mem_Iic]
  exact ⟨by dsimp;omega,by dsimp;omega⟩

end
end BoundarySum

namespace BoundarySum
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk OuterWalk
noncomputable section

open PowerSeries

variable {S T : Finset Vertex} {r s : ℕ} {a b : Vertex → ℚ} {u v w : ℕ → Vertex → ℚ}

lemma shell (r : ℕ) (f : Vertex → ℚ) :
    ∑ p ∈ ball r with rad p=r, f p = ∑ i ∈ range (r+1), f (i,r-i) := by
  symm
  refine sum_bij (fun i _ => (i,r-i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    have e : rad (i,r-i) = r := by unfold rad;dsimp;omega
    exact Finset.mem_filter.mpr ⟨(ball_iff _ _).mpr e.le,e⟩
  · intro i _ j _ h
    exact congrArg Prod.fst h
  · rintro ⟨i,j⟩ h
    have e : i+j=r := (Finset.mem_filter.mp h).2
    exact ⟨i,mem_range.mpr (by omega),Prod.ext rfl (by dsimp;omega)⟩

def W (r i : ℕ) : ℚ := ((i+1).factorial : ℚ) * (r-i+1).factorial
def denom (r : ℕ) : ℚ := -4*(r+3).factorial

lemma topWeight {i j r : ℕ} (h : i+j=r) :
    denom r * top i j = W r i := by
  subst r
  rw [denom,top,W,Nat.add_sub_cancel_left]
  field_simp

lemma extract (e : middle (ball r) (ball s) a b = 0) :
    ∑ i ∈ range (r+1), ∑ j ∈ range (s+1),
      a (i,r-i) * b (j,s-j) * W r i * W s j * W (r+s) (i+j) = 0 := by
  have t := outer_signal (r:=r) (s:=s)
    (fun p hp => (ball_iff p r).mp hp) (fun q hq => (ball_iff q s).mp hq) e
  simp_rw [shell] at t
  refine Eq.trans ?_ (show denom r * denom s * denom (r+s) *
    (∑ i ∈ range (r+1), ∑ j ∈ range (s+1),
      a (i,r-i) * b (j,s-j) * endwt (i,r-i) (j,s-j)) = 0 by rw [t,mul_zero])
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [← topWeight (show i + (r-i) = r by omega),
    ← topWeight (show j + (s-j) = s by omega),
    ← topWeight (show (i+j) + (r-i+(s-j)) = r+s by omega),endwt,both,leadN,leadN]
  dsimp only
  ring

end
end BoundarySum

namespace BoundarySum
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk OuterWalk
noncomputable section

open PowerSeries

/-- The two cross responses are equal by reversal of walks. -/
theorem extracted_layers :
  ∀ (r s : ℕ) (A B : Vertex → ℚ) (P R T : ℕ → Vertex → ℚ),
  (∀ v, A v ≠ 0 → v.1 + v.2 ≤ r) →
  (∀ v, B v ≠ 0 → v.1 + v.2 ≤ s) →
  (∀ v : Vertex, A (v.2,v.1) = -A v) →
  (∀ v : Vertex, B (v.2,v.1) = -B v) →
  (∀ v, P 0 v = if v = (0,0) then 1 else 0) →
  (∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum) →
  (∀ v, R 0 v = 0) → (∀ v, T 0 v = 0) →
  (∀ n v, R (n+1) v = ((neighbors v).map (R n)).sum + A v * P (n+1) v) →
  (∀ n v, T (n+1) v = ((neighbors v).map (T n)).sum + B v * P (n+1) v) →
  (∀ N : ℕ, (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex),
    P j v * (A v * T (N-j) v + B v * R (N-j) v)) = 0) →
  let a := fun i => A (i,r-i)
  let b := fun i => B (i,s-i)
  let W := fun m i : ℕ => ((i+1).factorial : ℚ) * (m-i+1).factorial
  (∑ i ∈ range (r+1), ∑ j ∈ range (s+1),
    a i * b j * W r i * W s j * W (r+s) (i+j)) = 0 := by
  intro r s a b u v w ha hb za zb hu ku hv hw kv kw mix
  have asupp : ∀ p, a p ≠ 0 → p ∈ ball r :=
    fun p hp => (ball_iff _ _).mpr (ha p hp)
  have bsupp : ∀ p, b p ≠ 0 → p ∈ ball s :=
    fun p hp => (ball_iff _ _).mpr (hb p hp)
  have left := response (ball r) a (reply bsupp (skew0 zb) (way hu ku) hw kw)
  have right := response (ball s) b (reply asupp (skew0 za) (way hu ku) hv kv)
  rw [swapMiddle] at right
  apply extract (a:=a) (b:=b) (r:=r) (s:=s)
  apply PowerSeries.ext
  intro n
  have h : cf n (output (ball r) a w) + cf n (output (ball s) b v) = 0 := by
    rw [coeff_output asupp,coeff_output bsupp]
    have m := mix n
    simp only [way hu ku,mul_add,sum_add_distrib] at m
    exact m
  rw [left,right] at h
  change cf n _ = cf n 0
  rw [map_zero]
  linarith

end
end BoundarySum

theorem OMA.solution : OMA.R_mo_462058_R2_H2_R1_H2_R1.H1 := BoundarySum.extracted_layers
