import OMAReductions.R_mo_462058_R2_H2_R1_H2_R1_H2_R1

-- Step mo-462058.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-462058.R2.H2.R1.H2.R1.H2.R1
-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396743

/-!
# Translation bounds for signed factorial rows

For the smaller translation, scale by (4D+1)(2D+1) and compare
the first nonzero homogeneous cells. For the larger translation
absorb the already bounded shift into the opposite row. A squared
Fejer kernel detects a moment below the square-root threshold.
The underlying factorial pairing is due to @MonMothma1ABY.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380000
-/

namespace SignedBand
open Finset
noncomputable section

/-- Polynomial values on the first k+1 integers, degree at most d,
    with coefficient c in degree d. -/
def Rep (k d : ℕ) (f : ℕ → ℚ) (c : ℚ) : Prop :=
  ∃ a : ℕ → ℚ, a d = c ∧ ∀ i ≤ k, f i = ∑ n ∈ range (d+1), a n * (i:ℚ)^n

variable {k d p : ℕ} {f g : ℕ → ℚ} {c e : ℚ}

lemma Rep.replace (h : Rep k d f c) (a : ∀ i ≤ k, f i = g i) (b : c=e) :
    Rep k d g e := by
  obtain ⟨z,u,v⟩ := h
  exact ⟨z,u.trans b,fun i hi => (a i hi).symm.trans (v i hi)⟩

lemma Rep.add (u : Rep k d f c) (v : Rep k d g e) :
    Rep k d (fun i => f i + g i) (c+e) := by
  obtain ⟨a,rfl,t⟩ := u
  obtain ⟨b,rfl,s⟩ := v
  refine ⟨fun n => a n+b n,rfl,fun i hi => ?_⟩
  simp only [t i hi,s i hi,add_mul,sum_add_distrib]

lemma Rep.scale (u : Rep k d f c) (q : ℚ) :
    Rep k d (fun i => q * f i) (q*c) := by
  obtain ⟨a,rfl,t⟩ := u
  refine ⟨fun n => q*a n,rfl,fun i hi => ?_⟩
  simp only [t i hi,mul_sum,mul_assoc]

lemma repr_sum {ι : Type} (s : Finset ι) {F : ι → ℕ → ℚ} {C : ι → ℚ}
    (h : ∀ i ∈ s, Rep k d (F i) (C i)) :
    Rep k d (fun n => ∑ i ∈ s, F i n) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

lemma pure (k : ℕ) (hp : p ≤ d) :
    Rep k d (fun i => (i:ℚ)^p) (if d=p then 1 else 0) := by
  refine ⟨fun n => if n=p then 1 else 0,rfl,fun i _ => ?_⟩
  simp [ite_mul,mem_range,hp]

lemma const (k : ℕ) (hd : 0 < d) (c : ℚ) :
    Rep k d (fun _ => c) 0 :=
  ((pure k hd.le).scale c).replace (by simp) (by simp [hd.ne'])

lemma powers (k : ℕ) (hp : p+1 ≤ d) :
    Rep k d (fun n => ∑ i ∈ range n, (i:ℚ)^p)
      (if d=p+1 then ((p:ℚ)+1)⁻¹ else 0) := by
  let b (i : ℕ) : ℚ := _root_.bernoulli i * (p+1).choose i / ((p:ℚ)+1)
  have e := repr_sum (range (p+1)) fun i _ =>
    (pure k (show p+1-i ≤ d by omega)).scale (b i)
  apply e.replace
  · intro n _
    rw [sum_range_pow]
    refine sum_congr rfl fun i _ => ?_
    unfold b
    ring
  · by_cases h : d=p+1
    · simp [h,show ∀ i : ℕ, (p+1=p+1-i) ↔ i=0 by intro i;omega,mul_ite,b]
    simp [show ∀ i : ℕ, d≠p+1-i by intro i;omega,h]

lemma integrate (h : Rep k d g c)
    (step : ∀ i ≤ k, f (i+1)-f i=(2*(i:ℚ)-k)*g i) :
    Rep (k+1) (d+2) f (c*(2/((d:ℚ)+2))) := by
  obtain ⟨a,rfl,t⟩ := h
  have v := repr_sum (range (d+1)) fun j hj =>
    (((powers (k+1) (show j+1+1 ≤ d+2 by rw [mem_range] at hj;omega)).scale 2).add
      ((powers (k+1) (show j+1 ≤ d+2 by rw [mem_range] at hj;omega)).scale (-(k:ℚ)))).scale (a j)
  apply ((const (k+1) (show 0<d+2 by omega) (f 0)).add v).replace
  · intro n hn
    have e : f n = f 0 + ∑ i ∈ range n, (f (i+1)-f i) := by
      rw [sum_range_sub]
      ring
    rw [e]
    congr 1
    simp only [mul_sum,← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have ik : i ≤ k := by rw [mem_range] at hi;omega
    rw [step i ik,t i ik,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ]
    ring
  · rw [zero_add,sum_eq_single d]
    · rw [if_pos (show d+2=d+1+1 by omega),if_neg (show d+2 ≠ d+1 by omega),Nat.cast_succ]
      ring
    · intro j hj ne
      rw [mem_range] at hj
      rw [if_neg (show d+2≠j+1+1 by omega),if_neg (show d+2≠j+1 by omega)]
      ring
    simp

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

open Polynomial

def rise : ℕ → Polynomial ℚ
  | 0 => 1
  | n+1 => rise n * (X + C ((n:ℚ)+2))

lemma monic_rise (n) : (rise n).Monic := by
  induction n with
  | zero => rw [rise];exact monic_one
  | succ n ih => rw [rise];exact ih.mul (monic_X_add_C _)

lemma deg_rise (n) : (rise n).natDegree = n := by
  induction n with
  | zero => rw [rise,natDegree_one]
  | succ n ih =>
    rw [rise,natDegree_mul (monic_rise n).ne_zero (monic_X_add_C _).ne_zero,
        ih,natDegree_X_add_C]

def weight (k i : ℕ) := rise i * rise (k-i)

lemma deg_weight {k i : ℕ} (h : i ≤ k) : (weight k i).natDegree = k := by
  rw [weight,natDegree_mul (monic_rise _).ne_zero (monic_rise _).ne_zero,
      deg_rise,deg_rise,Nat.add_sub_cancel' h]

def entry (k u : ℕ) (i : ℕ) : ℚ := (weight k i).coeff (k-u)

lemma first {k i : ℕ} (h : i ≤ k) : entry k 0 i = 1 := by
  have t : (weight k i).Monic := (monic_rise _).mul (monic_rise _)
  simpa only [entry,Nat.sub_zero,deg_weight h] using t.coeff_natDegree

lemma diff {i k : ℕ} (h : i ≤ k) :
    weight (k+1) (i+1) - weight (k+1) i = weight k i * C (2*(i:ℚ)-k) := by
  simp only [weight,Nat.succ_sub_succ_eq_sub,show k+1-i=k-i+1 by omega,
    rise,Nat.cast_sub h,map_add,map_sub,map_mul,map_ofNat]
  ring

lemma step {i k : ℕ} (h : i ≤ k) (u : ℕ) :
    entry (k+1) (u+1) (i+1) - entry (k+1) (u+1) i =
      (2*(i:ℚ)-k) * entry k u i := by
  rw [entry,entry,entry,← coeff_sub,diff h,coeff_mul_C,Nat.succ_sub_succ_eq_sub,mul_comm]

/-- At fixed width k, the coefficient k-u is a polynomial in the position,
    of degree 2u with strictly positive top coefficient. -/
lemma polynomial {k u : ℕ} (h : u ≤ k) :
    ∃ c : ℚ, 0<c ∧ Rep k (2*u) (entry k u) c := by
  induction u generalizing k with
  | zero =>
    exact ⟨1,by norm_num,⟨fun _ => 1,rfl,fun i hi => by simp [first hi]⟩⟩
  | succ u ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨c,hc,t⟩ := ih (Nat.le_of_succ_le_succ h)
      rw [Nat.mul_succ]
      exact ⟨_,mul_pos hc (by positivity : 0 < (2:ℚ) / ((↑(2*u:ℕ):ℚ)+2)),
        integrate t (fun _ hi => step hi u)⟩

lemma symmetry {k i : ℕ} (hi : i ≤ k) (n) : entry k n (k-i) = entry k n i := by
  simp only [entry,weight,Nat.sub_sub_self hi,mul_comm (rise (k-i))]

lemma expand {k i : ℕ} (hi : i ≤ k) (x : ℚ) :
    (weight k i).eval x = ∑ n ∈ range (k+1), entry k n i * x^(k-n) := by
  rw [eval_eq_sum_range,deg_weight hi,←sum_flip]
  simp only [entry]

lemma rise_value (x i : ℕ) :
    ((x+1).factorial:ℚ) * (rise i).eval (x:ℚ) = (x+i+1).factorial := by
  induction i with
  | zero => simp [rise]
  | succ i ih =>
    rw [rise,eval_mul,← mul_assoc,ih,eval_add,eval_X,eval_C,Nat.factorial_succ (x+(i+1))]
    push_cast
    rw [show x+(i+1)=x+i+1 by omega]
    ring

lemma value (k i x : ℕ) :
    ((x+1).factorial:ℚ)^2 * (weight k i).eval (x:ℚ) =
      ((x+i+1).factorial:ℚ) * (x+(k-i)+1).factorial := by
  rw [weight,eval_mul,pow_two,mul_mul_mul_comm,rise_value,rise_value]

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

lemma first_some (a0 : Row k a) : ∃ n ≤ k, moment k a n ≠ 0 := by
  by_contra! h
  have t := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f:=fun i : Fin (k+1) => (i.val:ℚ)) (v:=fun i => a i.val)
    (by intro i j e; exact Fin.ext (Nat.cast_injective (R:=ℚ) e))
    (fun i => by
      have m := h i.val (Nat.le_of_lt_succ i.isLt)
      rw [moment,← Fin.sum_univ_eq_sum_range] at m
      exact m)
  obtain ⟨i,hi,ne⟩ := a0.ne
  exact ne (congrFun t ⟨i,Nat.lt_succ_of_le hi⟩)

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

structure Lead (k : ℕ) (a : ℕ → ℚ) (d : ℕ) : Prop where
  flip : skew k a
  bd : 2*d+1 ≤ k
  low : ∀ j < 2*d+1, moment k a j = 0
  pos : 0 < moment k a (2*d+1)

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l d e u v w n : ℕ} {a b : ℕ → ℚ}

def raise (k : ℕ) (a : ℕ → ℚ) (u : ℕ) (i : ℕ) := a i * entry k u i

lemma skew_raise (h : skew k a) (u) : skew k (raise k a u) := by
  intro i hi
  rw [raise,raise,h i hi,symmetry hi,neg_mul]

lemma zero_moment (h : skew k a) : moment k a 0 = 0 := by
  have t : moment k a 0 = -moment k a 0 := by
    conv_lhs => rw [moment,←sum_flip]
    conv_rhs => rw [moment,←sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),pow_zero,pow_zero,neg_mul]
  linarith

lemma raise_form (a : ℕ → ℚ) (hu : u ≤ k) :
    ∃ c : ℕ → ℚ, 0 < c (2*u) ∧ ∀ j,
      moment k (raise k a u) j = ∑ n ∈ range (2*u+1), c n * moment k a (n+j) := by
  obtain ⟨_,pos,c,rfl,form⟩ := polynomial hu
  refine ⟨c,pos,fun j => ?_⟩
  simp only [moment,mul_sum]
  rw [sum_comm (s:=range (2*u+1))]
  refine sum_congr rfl fun i hi => ?_
  rw [raise,form i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_sum,sum_mul]
  exact sum_congr rfl fun p _ => by rw [pow_add];ring

lemma raise_low (h : Lead k a d) (hu : u ≤ k) :
    ∀ j < 2*(d-u)+1, moment k (raise k a u) j = 0 := by
  intro j hj
  by_cases e : d < u
  · rw [show j=0 by omega,zero_moment (skew_raise h.flip u)]
  obtain ⟨c,_,f⟩ := raise_form a hu
  rw [f]
  refine sum_eq_zero fun n hn => ?_
  rw [mem_range] at hn
  rw [h.low (n+j) (by omega),mul_zero]

lemma raise_pos (h : Lead k a d) (hu : u ≤ d) :
    0 < moment k (raise k a u) (2*(d-u)+1) := by
  have hd := h.bd
  obtain ⟨c,pos,f⟩ := raise_form a (show u ≤ k by omega)
  rw [f,sum_eq_single (2*u)]
  · rw [show 2*u+(2*(d-u)+1)=2*d+1 by omega]
    exact mul_pos pos h.pos
  · intro j hj ne
    rw [mem_range] at hj
    rw [h.low _ (by omega),mul_zero]
  simp

def joint (k l : ℕ) (a b : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), a i * b j * ((i+j:ℕ):ℚ)^n

lemma joint_form (k l : ℕ) (a b : ℕ → ℚ) (n) :
    joint k l a b n = ∑ t ∈ range (n+1),
      moment k a t * moment l b (n-t) * n.choose t := by
  simp only [joint,Nat.cast_add,add_pow,mul_sum]
  simp only [moment,sum_mul]
  simp only [mul_sum,sum_mul]
  conv_lhs => arg 2;ext i;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma joint_low (ha : ∀ t < d, moment k a t = 0)
    (hb : ∀ t < e, moment l b t = 0) (hn : n < d+e) :
    joint k l a b n = 0 := by
  rw [joint_form]
  refine sum_eq_zero fun t ht => ?_
  rw [mem_range] at ht
  rcases lt_or_ge t d with h|h
  · rw [ha t h,zero_mul,zero_mul]
  rw [hb (n-t) (by omega),mul_zero,zero_mul]

lemma joint_pos (ha : ∀ t < d, moment k a t = 0)
    (hb : ∀ t < e, moment l b t = 0)
    (pa : 0 < moment k a d) (pb : 0 < moment l b e) :
    0 < joint k l a b (d+e) := by
  rw [joint_form,sum_eq_single d]
  · rw [Nat.add_sub_cancel_left]
    exact mul_pos (mul_pos pa pb)
      (by exact_mod_cast Nat.choose_pos (show d ≤ d+e by omega))
  · intro t ht ne
    rw [mem_range] at ht
    rcases lt_or_ge t d with h|h
    · rw [ha t h,zero_mul,zero_mul]
    rw [hb _ (by omega),mul_zero,zero_mul]
  simp

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}

def cell (k l : ℕ) (a b : ℕ → ℚ) (u v w : ℕ) :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
      raise k a u i * raise l b v j * entry (k+l) w (i+j)

lemma cell_form (a b : ℕ → ℚ) (u v : ℕ) (hw : w ≤ k+l) :
    ∃ c : ℕ → ℚ, 0 < c (2*w) ∧ cell k l a b u v w =
      ∑ t ∈ range (2*w+1), c t * joint k l (raise k a u) (raise l b v) t := by
  obtain ⟨_,pos,c,rfl,form⟩ := polynomial hw
  refine ⟨c,pos,?_⟩
  simp only [cell,joint,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [form (i+j) (by omega),mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- All orders below the first possible one vanish, including w=0. -/
lemma below (ha : Lead k a m) (hb : Lead l b n)
    (hu : u ≤ k) (hv : v ≤ l) (hw : w ≤ k+l)
    (h : w < (m-u)+(n-v)+1) : cell k l a b u v w = 0 := by
  obtain ⟨c,_,f⟩ := cell_form a b u v hw
  rw [f]
  refine sum_eq_zero fun t ht => ?_
  rw [mem_range] at ht
  rw [joint_low (raise_low ha hu) (raise_low hb hv) (by omega : t < _),mul_zero]

/-- At the first possible order all contributing terms have the same sign. -/
lemma face (ha : Lead k a m) (hb : Lead l b n)
    (hu : u ≤ m) (hv : v ≤ n) (h : w=(m-u)+(n-v)+1) :
    0 < cell k l a b u v w := by
  have ha' := ha.bd
  have hb' := hb.bd
  have la := raise_low ha (show u ≤ k by omega)
  have lb := raise_low hb (show v ≤ l by omega)
  obtain ⟨c,pos,f⟩ := cell_form a b u v (show w ≤ k+l by omega)
  rw [f,sum_eq_single (2*w)]
  · refine mul_pos pos ?_
    rw [show 2*w=2*(m-u)+1+(2*(n-v)+1) by omega]
    exact joint_pos la lb (raise_pos ha hu) (raise_pos hb hv)
  · intro j hj ne
    rw [mem_range] at hj
    rw [joint_low la lb (by omega : j < _),mul_zero]
  simp

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w r : ℕ} {x y z R : ℚ}

def mass (k l t : ℕ) (x y z : ℚ) (u v w : ℕ) :=
  x^(k-u)*y^(l-v)*z^(t-w)

lemma slide (hx : 1 ≤ x) (hz : x ≤ z) (hu : u ≤ k) (hm : m ≤ k) :
    x^(k-u)*x^(u-m) ≤ x^(k-m)*z^(m-u) := by
  have hp := lt_of_lt_of_le zero_lt_one hx
  rw [←pow_add,show k-u+(u-m)=k-m+(m-u) by omega,pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hz _) (by positivity)

lemma grow (hx : R ≤ x) (hy : R ≤ y) (hz : R ≤ z) (hr : 1 ≤ R)
    (h : 0 < u ∨ 0 < v ∨ 0 < w) : R ≤ x^u*y^v*z^w := by
  have px := hr.trans hx
  have py := hr.trans hy
  have pz := hr.trans hz
  have a := one_le_pow₀ (n:=u) px
  have b := one_le_pow₀ (n:=v) py
  have c := one_le_pow₀ (n:=w) pz
  rcases h with h|h|h
  · have t : R ≤ x^u := hx.trans (le_self_pow₀ px h.ne')
    simpa using mul_le_mul (mul_le_mul t b zero_le_one (by linarith)) c
      zero_le_one (by have := one_le_mul_of_one_le_of_one_le a b;linarith)
  · have t : R ≤ y^v := hy.trans (le_self_pow₀ py h.ne')
    simpa using mul_le_mul (mul_le_mul a t (by linarith) (by linarith)) c
      zero_le_one (by have := one_le_mul_of_one_le_of_one_le a b;linarith)
  · have t : R ≤ z^w := hz.trans (le_self_pow₀ pz h.ne')
    simpa using mul_le_mul (one_le_mul_of_one_le_of_one_le a b) t (by linarith)
      (by have := one_le_mul_of_one_le_of_one_le a b;linarith)

lemma compare_mass {t : ℕ}
    (hr : 1 ≤ R) (hx : R ≤ x) (hy : R ≤ y) (hxz : x ≤ z) (hyz : y ≤ z)
    (hu : u ≤ k) (hm : m ≤ k) (hv : v ≤ l) (hn : n ≤ l) (hw : w ≤ t)
    (h : r+(m-u)+(n-v) ≤ w)
    (g : m < u ∨ n < v ∨ r+(m-u)+(n-v)<w) :
    R * mass k l t x y z u v w ≤ mass k l t x y z m n r := by
  have px := hr.trans hx
  have py := hr.trans hy
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  let e := w-(r+(m-u)+(n-v))
  have a := grow (u:=u-m) (v:=v-n) (w:=e) hx hy (hx.trans hxz) hr
    (by unfold e;omega)
  calc
    _ ≤ (x^(u-m)*y^(v-n)*z^e) * mass k l t x y z u v w :=
      mul_le_mul_of_nonneg_right a (by unfold mass;positivity)
    _ = (x^(k-u)*x^(u-m))*(y^(l-v)*y^(v-n))*(z^(t-w)*z^e) := by
      unfold mass
      ring
    _ ≤ (x^(k-m)*z^(m-u))*(y^(l-n)*z^(n-v))*(z^(t-w)*z^e) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (slide px hxz hu hm) (slide py hyz hv hn)
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [mass,show t-r=(m-u)+(n-v)+(t-w)+e by unfold e;omega,pow_add,pow_add,pow_add]
      ring

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {p : ℕ} {x y z R : ℚ}

def diagonal (n p : ℕ) := n - min n p + 1

lemma bill (ha : Lead k a m) (hb : Lead l b n) (hp : p ≤ l)
    (hr : 1 ≤ R) (hx : R ≤ x) (hy : R ≤ y) (hxz : x ≤ z) (hyz : y ≤ z)
    (hu : u ≤ k) (hv : v ≤ p) (hw : w ≤ k+l) :
    0 ≤ R*(cell k l a b u v w * mass k p (k+l) x y z u v w) +
      |cell k l a b u v w| * mass k p (k+l) x y z m (min n p) (diagonal n p) := by
  have hd := ha.bd
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have rp : 0 < R := by linarith
  rcases le_or_gt 0 (cell k l a b u v w) with pos|neg
  · unfold mass
    positivity
  have e : (m-u)+(n-v)+1 ≤ w := by
    by_contra! h
    exact neg.ne (below ha hb hu (hv.trans hp) hw h)
  have f : ¬(u ≤ m ∧ v ≤ n ∧ w=(m-u)+(n-v)+1) := by
    rintro ⟨a1,a2,a3⟩
    exact (face ha hb a1 a2 a3).not_ge neg.le
  have t := compare_mass (m:=m) (n:=min n p) (r:=diagonal n p)
    hr hx hy hxz hyz hu (by omega) hv (by omega) hw
    (by unfold diagonal;omega) (by unfold diagonal;omega)
  have a1 := mul_le_mul_of_nonneg_left t (abs_nonneg (cell k l a b u v w))
  rw [abs_of_neg neg] at a1 ⊢
  linarith only [a1]

def jet (k l p : ℕ) (a b : ℕ → ℚ) (x y z : ℚ) :=
  ∑ u ∈ range (k+1), ∑ v ∈ range (p+1), ∑ w ∈ range (k+l+1),
     cell k l a b u v w * mass k p (k+l) x y z u v w

lemma pick {t : ℕ} {f : ℕ → ℕ → ℕ → ℚ}
    (h : ∀ i ≤ k, ∀ j ≤ l, ∀ r ≤ t, 0 ≤ f i j r)
    (hu : u ≤ k) (hv : v ≤ l) (hw : w ≤ t) :
    f u v w ≤ ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), ∑ r ∈ range (t+1), f i j r := by
  have d (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ l) :
      0 ≤ ∑ r ∈ range (t+1), f i j r :=
    sum_nonneg fun r u => h i hi j hj r (Nat.le_of_lt_succ (mem_range.mp u))
  have g (i : ℕ) (hi : i ≤ k) :
      0 ≤ ∑ j ∈ range (l+1), ∑ r ∈ range (t+1), f i j r :=
    sum_nonneg fun j u => d i hi j (Nat.le_of_lt_succ (mem_range.mp u))
  exact le_trans
    (single_le_sum (f:=f u v) (fun r hr => h u hu v hv r
      (Nat.le_of_lt_succ (mem_range.mp hr))) (mem_range.mpr (Nat.lt_succ_of_le hw)))
    (le_trans (single_le_sum (fun j hj => d u hu j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (mem_range.mpr (Nat.lt_succ_of_le hv)))
      (single_le_sum (fun i hi => g i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (mem_range.mpr (Nat.lt_succ_of_le hu))))

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}

lemma commute (A B C D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℚ) :
    (∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ C, ∑ i ∈ D, f u v w i) =
    ∑ i ∈ D, ∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ C, f u v w i := by
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]

def slice (l p j : ℕ) (y : ℚ) := ∑ v ∈ range (p+1), entry l v j * y^(p-v)

lemma jet_eq (k l p : ℕ) (a b : ℕ → ℚ) (x y z : ℚ) :
    jet k l p a b x y z =
    ∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * (weight k i).eval x * slice l p j y * (weight (k+l) (i+j)).eval z := by
  simp only [jet,cell,sum_mul]
  rw [commute]
  refine sum_congr rfl fun i hi => ?_
  rw [commute]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [expand (show i ≤ k by omega),expand (show i+j ≤ k+l by omega),slice]
  conv_rhs => simp only [mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  unfold raise mass
  ring

def box (k l : ℕ) (a b : ℕ → ℚ) (x y : ℕ) :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
     a i * b j * (weight k i).eval (x:ℚ) * (weight l j).eval (y:ℚ) *
       (weight (k+l) (i+j)).eval ((x:ℚ)+y)

lemma full (k l : ℕ) (a b : ℕ → ℚ) (x y : ℕ) :
    box k l a b x y = jet k l l a b x y ((x:ℚ)+y) := by
  rw [box,jet_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [slice,← expand (Nat.le_of_lt_succ (mem_range.mp hj))]

def tilt (l : ℕ) (b : ℕ → ℚ) (y j : ℕ) := b j * (weight l j).eval (y:ℚ)

lemma row_tilt (h : Row l b) (y : ℕ) : Row l (tilt l b y) := by
  constructor
  · intro j hj
    rw [tilt,tilt,h.flip j hj,neg_mul]
    rw [weight,weight,Nat.sub_sub_self hj,mul_comm (rise (l-j))]
  obtain ⟨j,hj,hb⟩ := h.ne
  refine ⟨j,hj,mul_ne_zero hb ?_⟩
  intro hh
  have t := value l j y
  rw [hh,mul_zero] at t
  exact (by positivity : 0 < ((y+j+1).factorial:ℚ) * (y+(l-j)+1).factorial).ne t

lemma along (k l : ℕ) (a b : ℕ → ℚ) (x y : ℕ) :
    box k l a b x y = jet k l 0 a (tilt l b y) x x ((x:ℚ)+y) := by
  rw [box,jet_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [slice,tilt,sum_range_one,first (Nat.le_of_lt_succ (mem_range.mp hj)),Nat.sub_zero,pow_zero]
  ring

lemma swap (k l : ℕ) (a b : ℕ → ℚ) (x y : ℕ) :
    box k l a b x y = box l k b a y x := by
  rw [box,box,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm k l,Nat.add_comm i j,add_comm (x:ℚ)]
  ring

lemma jet_scale (k l p : ℕ) (a b : ℕ → ℚ) (d e x y z : ℚ) :
    jet k l p (fun i => d * a i) (fun j => e * b j) x y z =
    (d*e) * jet k l p a b x y z := by
  rw [jet_eq,jet_eq]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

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
variable {D i p : ℕ}

open Polynomial

def NN (p : Polynomial ℚ) : Prop := ∀ n : ℕ, ∃ d : ℕ, p.coeff n=d

lemma nn_one : NN 1 := by
  rintro (_|n)
  · exact ⟨1,by simp⟩
  exact ⟨0,by simp [coeff_one]⟩

lemma NN.next {f : Polynomial ℚ} (h : NN f) (s : ℕ) :
    NN (f*(X+C (s:ℚ))) := by
  intro n
  obtain ⟨d,e⟩ := h n
  rw [mul_add,coeff_add,coeff_mul_C,e]
  cases n with
  | zero => exact ⟨d*s,by simp⟩
  | succ n =>
    obtain ⟨c,t⟩ := h n
    exact ⟨c+d*s,by rw [coeff_mul_X,t];push_cast;rfl⟩

lemma NN.extend {f : Polynomial ℚ} (h : NN f) (j : ℕ) :
    NN (f * rise j) := by
  induction j with
  | zero => simpa [rise] using h
  | succ j ih =>
    rw [rise,←mul_assoc]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using ih.next (j+2)

lemma nn_weight (k i : ℕ) : NN (weight k i) := by
  have t : NN (rise i) := by simpa using nn_one.extend i
  exact t.extend (k-i)

lemma natural_entry (k u i : ℕ) : ∃ d : ℕ, entry k u i=d :=
  nn_weight k i (k-u)

lemma nonneg_entry (k u i : ℕ) : 0 ≤ entry k u i := by
  obtain ⟨d,e⟩ := natural_entry k u i
  rw [e]
  positivity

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

lemma icell (ca : integral k a) (cb : integral l b) (u v w : ℕ) :
    ∃ d : ℤ, cell k l a b u v w=d := by
  apply isum
  intro i hi
  apply isum
  intro j hj
  obtain ⟨d,h⟩ := ca i hi
  obtain ⟨e,g⟩ := cb j hj
  obtain ⟨f,r⟩ := natural_entry k u i
  obtain ⟨t,s⟩ := natural_entry l v j
  obtain ⟨z,m⟩ := natural_entry (k+l) w (i+j)
  refine ⟨d*f*(e*t)*z,?_⟩
  simp only [raise,h,g,r,s,m]
  push_cast
  rfl

lemma sum_bd {f : ℕ → ℚ} (h : k ≤ D) {x : ℚ} (hx : 0 ≤ x)
    (g : ∀ i ≤ k, f i ≤ x) :
    ∑ i ∈ range (k+1), f i ≤ ((D:ℚ)+1)*x := by
  apply le_trans (sum_le_sum (g:=fun _ => x)
    fun i hi => g i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h) hx

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D p M x y z : ℕ}

lemma unit_normal (ha : Row k a) :
    ∃ (d : ℕ) (z : ℚ), (z=1 ∨ z= -1) ∧ Lead k (fun i => z * a i) d := by
  have t : ∃ n, n ≤ k ∧ moment k a n ≠ 0 := first_some ha
  obtain ⟨bd,ne⟩ := Nat.find_spec t
  have low : ∀ j < Nat.find t, moment k a j = 0 := by
    intro j hj
    by_contra hh
    exact (Nat.find_min t hj) ⟨by omega,hh⟩
  obtain ⟨d,e⟩ := is_odd ha.flip ne low
  let z : ℚ := if 0 < moment k a (Nat.find t) then 1 else -1
  have hz : z=1 ∨ z= -1 := by unfold z;split <;> simp
  have m (i : ℕ) : moment k (fun j => z*a j) i = z * moment k a i := by
    simp only [moment,mul_sum,mul_assoc]
  refine ⟨d,z,hz,⟨?_,by omega,?_,?_⟩⟩
  · intro j hj
    simp only [ha.flip j hj,mul_neg]
  · intro j hj
    rw [m,low j (by omega),mul_zero]
  · rw [← e,m]
    unfold z
    split
    · simpa only [one_mul] using ‹0 < moment k a (Nat.find t)›
    · rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) ne)

lemma integral_scale (ha : integral k a) {d : ℚ} (h : d=1 ∨ d= -1) :
    integral k (fun i => d*a i) := by
  intro i hi
  obtain ⟨z,e⟩ := ha i hi
  rcases h with rfl|rfl
  · exact ⟨z,by simp [e]⟩
  · exact ⟨-z,by simp [e]⟩

lemma bounded_scale (ha : bounded k a M) {d : ℚ} (h : d=1 ∨ d= -1) :
    bounded k (fun i => d*a i) M := by
  intro i hi
  rcases h with rfl|rfl <;> simpa using ha i hi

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
variable {x y g i j : ℕ}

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
def high (x h n : ℕ) := (x+2+h).ascFactorial (n-h)

lemma low_pos (x h : ℕ) : 0 < low x h :=
  Nat.ascFactorial_pos (x+1) h

lemma low_split (x : ℕ) (h : i ≤ k) :
    low x i * high x i k = low x k := by
  rw [low,high,Nat.ascFactorial_mul_ascFactorial,Nat.add_sub_of_le h]
  rfl

lemma low_eval (x i : ℕ) : (rise i).eval (x:ℚ) = (low x i:ℚ) := by
  apply mul_left_cancel₀ (by positivity : ((x+1).factorial:ℚ) ≠ 0)
  rw [rise_value,low,← Nat.cast_mul,Nat.factorial_mul_ascFactorial,show x+i+1=x+1+i by omega]

lemma weight_corner (x : ℕ) (h : i ≤ k) :
    (weight k 0).eval (x:ℚ) = ((low x i * high x i k:ℕ):ℚ) := by
  rw [weight,Polynomial.eval_mul,low_eval,low_eval,low_split x h]
  simp [low]

lemma weight_split (x : ℕ) (hi : i ≤ k) (hm : g ≤ min i (k-i))
    (hM : h ≤ max i (k-i)) :
    ∃ n : ℕ, (weight k i).eval (x:ℚ) = ((low x h * low x g * n:ℕ):ℚ) := by
  rw [weight,Polynomial.eval_mul,low_eval,low_eval,← Nat.cast_mul]
  rcases Nat.le_total i (k-i) with e|e
  · refine ⟨high x h (k-i)*high x g i,?_⟩
    rw [mul_mul_mul_comm (low x h),low_split x (show h ≤ k-i by omega),
        low_split x (show g ≤ i by omega),Nat.mul_comm]
  refine ⟨high x h i*high x g (k-i),?_⟩
  rw [mul_mul_mul_comm (low x h),low_split x (show h ≤ i by omega),
      low_split x (show g ≤ k-i by omega)]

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

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D i p : ℕ} {H : ℚ}

def scaleAt (D : ℕ) := (4*D+1)*(2*D+1)

lemma scale_pos (D : ℕ) : 0 < (scaleAt D:ℚ) := by
  unfold scaleAt
  positivity

lemma soft_bernoulli {t : ℚ} (ht : 0 ≤ t) (u : t ≤ 1) (b : (k:ℚ)*t ≤ 1/2) :
    (1+t)^k ≤ 2 := by
  have v := one_add_mul_le_pow (show (-2:ℚ) ≤ -t by linarith) k
  have w : (1/2:ℚ) ≤ (1 + -t)^k := by linarith
  have a := mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (1+t)^k)
  rw [←mul_pow] at a
  have e : ((1 + -t)*(1+t))^k ≤ 1 := pow_le_one₀
    (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg t])
  linarith

lemma low_near (hk : k ≤ 2*D) :
    ((scaleAt D:ℚ) + (2*D+1:ℕ))^k ≤ 2 * (scaleAt D:ℚ)^k := by
  let L : ℚ := (2*D+1:ℕ)
  let d : ℚ := (4*D+1:ℕ)
  have pd : 0 < d := by unfold d;positivity
  have d1 : 1 ≤ d := by unfold d;push_cast;linarith
  have dd : 2*(k:ℚ) ≤ d := by
    unfold d
    exact_mod_cast (show 2*k ≤ 4*D+1 by omega)
  have e : (scaleAt D:ℚ) = d*L := by unfold d L scaleAt;push_cast;rfl
  have step : (scaleAt D:ℚ) + L = (1+1/d)*(scaleAt D:ℚ) := by
    rw [e,add_mul,one_mul,←mul_assoc,one_div,inv_mul_cancel₀ pd.ne',one_mul]
  change ((scaleAt D:ℚ)+L)^k ≤ _
  rw [step,mul_pow]
  exact mul_le_mul_of_nonneg_right (soft_bernoulli (by positivity)
    (div_le_one_of_le₀ d1 pd.le) (by rw [←mul_div_assoc];apply (div_le_iff₀ pd).mpr;linarith))
    (by positivity)

lemma rise_bound (hi : i ≤ 2*D) (h : 0 ≤ H) :
    0 ≤ (rise i).eval H ∧ (rise i).eval H ≤ (H + (2*D+1:ℕ))^i := by
  induction i with
  | zero => simp [rise]
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    rw [rise,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_C,pow_succ]
    have w : (i:ℚ)+2 ≤ (2*D+1:ℕ) := by exact_mod_cast (show i+2 ≤ 2*D+1 by omega)
    exact ⟨by positivity, mul_le_mul v (add_le_add_right w _) (by positivity) (by positivity)⟩

lemma weight_near (hi : i ≤ k) (hk : k ≤ 2*D) :
    0 ≤ (weight k i).eval (scaleAt D:ℚ) ∧
    (weight k i).eval (scaleAt D:ℚ) ≤ 2 * (scaleAt D:ℚ)^k := by
  obtain ⟨t,u⟩ := rise_bound (hi.trans hk) (scale_pos D).le
  obtain ⟨v,w⟩ := rise_bound ((Nat.sub_le k i).trans hk) (scale_pos D).le
  rw [weight,Polynomial.eval_mul]
  refine ⟨mul_nonneg t v,le_trans (mul_le_mul u w v (by positivity)) ?_⟩
  rw [←pow_add,Nat.add_sub_of_le hi]
  exact low_near hk

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D i p M : ℕ}

lemma slice_near (hi : i ≤ l) (hl : l ≤ 2*D) (hp : p=l ∨ p=0) :
    0 ≤ slice l p i (scaleAt D:ℚ) ∧
    slice l p i (scaleAt D:ℚ) ≤ 2 * (scaleAt D:ℚ)^p := by
  rcases hp with rfl|rfl
  · rw [slice,←expand hi]
    exact weight_near hi hl
  rw [slice,sum_range_one,first hi]
  norm_num

lemma cell_abs (k l u v w : ℕ) (a b : ℕ → ℚ) :
    |cell k l a b u v w| ≤ cell k l (fun i => |a i|) (fun j => |b j|) u v w := by
  unfold cell
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i _ => le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  simp only [raise,abs_mul,abs_of_nonneg (nonneg_entry _ _ _),le_refl]

def energy (k l p : ℕ) (a b : ℕ → ℚ) (H : ℚ) :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (p+1), ∑ h ∈ range (k+l+1),
     |cell k l a b i j h| * mass k p (k+l) H H H i j h

lemma energy_le (k l p : ℕ) (a b : ℕ → ℚ) {H : ℚ} (e : 0 ≤ H) :
    energy k l p a b H ≤ jet k l p (fun i => |a i|) (fun j => |b j|) H H H := by
  unfold energy jet
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
  exact mul_le_mul_of_nonneg_right (cell_abs _ _ _ _ _ _ _) (by unfold mass;positivity)

def countBound (D : ℕ) := 8*(D+1)^2

lemma energy_bound (hk : k ≤ D) (hl : l ≤ D) (hp : p=l ∨ p=0)
    (sa : bounded k a 1) (sb : bounded l b M) :
    energy k l p a b (scaleAt D:ℚ) ≤
      ((countBound D*M:ℕ):ℚ) * (scaleAt D:ℚ)^(k+p+(k+l)) := by
  let H := (scaleAt D:ℚ)
  have e : 0 < H := scale_pos D
  have eq : ((countBound D*M:ℕ):ℚ) * H^(k+p+(k+l)) =
      ((D:ℚ)+1)*(((D:ℚ)+1)*((1*(M:ℚ))*(2*H^k)*(2*H^p)*(2*H^(k+l)))) := by
    unfold countBound
    rw [pow_add,pow_add H k p]
    push_cast
    ring
  change energy k l p a b H ≤ _
  rw [eq]
  apply le_trans (energy_le _ _ _ _ _ e.le)
  rw [jet_eq]
  apply sum_bd hk (by positivity)
  intro i hi
  apply sum_bd hl (by positivity)
  intro j hj
  obtain ⟨px,tx⟩ := weight_near hi (by omega : k ≤ 2*D)
  obtain ⟨pyy,ty⟩ := slice_near hj (by omega : l ≤ 2*D) hp
  obtain ⟨pz,tz⟩ := weight_near (Nat.add_le_add hi hj) (by omega : k+l ≤ 2*D)
  have qa : |a i| ≤ 1 := by simpa using sa i hi
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul qa (sb j hj) (by positivity)
    (by positivity)) tx px (by positivity)) ty pyy (by positivity)) tz pz (by positivity)

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D p M : ℕ} {x y z R H : ℚ}

lemma product_mass (k p t i j h : ℕ) (H x y z : ℚ) :
    mass k p t (H*x) (H*y) (H*z) i j h =
      mass k p t H H H i j h * mass k p t x y z i j h := by
  simp only [mass,mul_pow]
  ring

lemma scaled_bill (ha : Lead k a m) (hb : Lead l b n) (hp : p ≤ l)
    (hH : 0 < H) (hr : 1 ≤ R) (hx : R ≤ x) (hy : R ≤ y) (hxz : x ≤ z) (hyz : y ≤ z)
    (hu : u ≤ k) (hv : v ≤ p) (hw : w ≤ k+l) :
    0 ≤ R*(cell k l a b u v w * mass k p (k+l) (H*x) (H*y) (H*z) u v w) +
      (|cell k l a b u v w| * mass k p (k+l) H H H u v w) *
        mass k p (k+l) x y z m (min n p) (diagonal n p) := by
  have t := mul_nonneg (show 0 ≤ mass k p (k+l) H H H u v w by unfold mass;positivity)
    (bill ha hb hp hr hx hy hxz hyz hu hv hw)
  rw [product_mass]
  linarith only [t]

lemma scaled_pos (ha : Lead k a m) (hb : Lead l b n) (hp : p ≤ l)
    (hH : 0 < H) (hr : 1 ≤ R) (hx : R ≤ x) (hy : R ≤ y) (hxz : x ≤ z) (hyz : y ≤ z)
    (short : energy k l p a b H <
      R*(cell k l a b m (min n p) (diagonal n p) *
        mass k p (k+l) H H H m (min n p) (diagonal n p))) :
    0 < jet k l p a b (H*x) (H*y) (H*z) := by
  have hm := ha.bd
  have hn := hb.bd
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have rp : 0 < R := by linarith
  let B := mass k p (k+l) x y z m (min n p) (diagonal n p)
  let A := mass k p (k+l) H H H m (min n p) (diagonal n p)
  let c := cell k l a b m (min n p) (diagonal n p)
  let L := energy k l p a b H
  have bp : 0 < B := by unfold B mass;positivity
  have ap : 0 < A := by unfold A mass;positivity
  have h := pick (k:=k) (l:=p) (t:=k+l)
    (f:=fun i j r => R*(cell k l a b i j r * mass k p (k+l) (H*x) (H*y) (H*z) i j r) +
      (|cell k l a b i j r| * mass k p (k+l) H H H i j r) * B)
    (fun _ hi _ hj _ ht => scaled_bill ha hb hp hH hr hx hy hxz hyz hi hj ht)
    (show m ≤ k by omega) (min_le_right n p)
    (show diagonal n p ≤ k+l by unfold diagonal;omega)
  simp only [sum_add_distrib,←mul_sum,←sum_mul] at h
  have t : L*B < R*(c*A)*B := mul_lt_mul_of_pos_right short bp
  have e : R*(c*(A*B)) ≤ R*jet k l p a b (H*x) (H*y) (H*z) + L*B := by
    rw [product_mass] at h
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ |c| * A * B)) h
  exact pos_of_mul_pos_right (by linarith only [t,e] :
    0 < R*jet k l p a b (H*x) (H*y) (H*z)) rp.le

lemma scale_power (hm : m ≤ k) (hn : n ≤ l) (hp : p ≤ l) (hk : 0 < k) (H : ℚ) :
    H^(k+p+(k+l)) =
      H^(m+n+1) * mass k p (k+l) H H H m (min n p) (diagonal n p) := by
  rw [mass,←pow_add,←pow_add,←pow_add]
  congr 1
  unfold diagonal
  omega

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D p M : ℕ} {x y z R H : ℚ}

def gate (D M m n : ℕ) := countBound D * M * scaleAt D^(m+n+2)

lemma sign_scaled (ha : Lead k a m) (hb : Lead l b n) (hp : p=l ∨ p=0)
    (ca : integral k a) (cb : integral l b)
    (hk : k ≤ D) (hl : l ≤ D)
    (sa : bounded k a 1) (sb : bounded l b M) (hM : 1 ≤ M)
    (hx : (gate D M m n : ℚ) < x) (hy : (gate D M m n : ℚ) < y)
    (hxz : x ≤ z) (hyz : y ≤ z) : 0 < jet k l p a b x y z := by
  let H := (scaleAt D:ℚ)
  let A := mass k p (k+l) H H H m (min n p) (diagonal n p)
  let c := cell k l a b m (min n p) (diagonal n p)
  let R := min (x/H) (y/H)
  have he : 0 < H := scale_pos D
  have ap : 0 < A := by unfold A mass;positivity
  have q : p ≤ l := by omega
  have hm := ha.bd
  have hn := hb.bd
  have cp : 0 < c := face ha hb le_rfl (min_le_left _ _) (by simp [diagonal])
  have one : 1 ≤ c := by
    obtain ⟨t,e⟩ := icell ca cb m (min n p) (diagonal n p)
    have h : c=t := e
    rw [h] at cp ⊢
    exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast cp : 0 < t)
  have e : (gate D M m n:ℚ) = ((countBound D*M:ℕ):ℚ)*H^(m+n+1)*H := by
    rw [gate,Nat.cast_mul,Nat.cast_pow,show m+n+2=m+n+1+1 by omega,pow_succ,mul_assoc]
  have hr : ((countBound D*M:ℕ):ℚ)*H^(m+n+1) < R := by
    apply lt_min
    · exact (lt_div_iff₀ he).mpr (e ▸ hx)
    · exact (lt_div_iff₀ he).mpr (e ▸ hy)
  have r1 : 1 ≤ R := by
    apply le_trans _ hr.le
    unfold H
    exact_mod_cast (show 0 < countBound D*M*scaleAt D^(m+n+1) by
      unfold countBound scaleAt;positivity)
  have short : energy k l p a b H < R*(c*A) := by
    apply lt_of_le_of_lt (energy_bound hk hl hp sa sb)
    rw [scale_power (m:=m) (n:=n) (by omega) (by omega) q (by omega),
      ←mul_assoc, ←mul_assoc R]
    exact mul_lt_mul_of_pos_right (hr.trans_le (le_mul_of_one_le_right
      (zero_le_one.trans r1) one)) ap
  have h := scaled_pos ha hb q he r1 (min_le_left _ _) (min_le_right _ _)
    (div_le_div_of_nonneg_right hxz he.le) (div_le_div_of_nonneg_right hyz he.le) short
  simpa only [mul_div_cancel₀ _ he.ne'] using h

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D p M x y z r s h i : ℕ}

def hits (k : ℕ) (a : ℕ → ℚ) (d : ℕ) :=
  ∃ j ≤ 2*d+1, moment k a j ≠ 0

lemma hits.max {e : ℚ} (t : hits k a h) (g : Lead k (fun i => e*a i) m)
    (ne : e=1 ∨ e= -1) : m ≤ h := by
  obtain ⟨j,hj,b⟩ := t
  by_contra! hh
  have v := g.low j (by omega)
  have he : e ≠ 0 := by rcases ne with rfl|rfl <;>norm_num
  apply mul_ne_zero he b
  simpa only [moment,mul_sum,mul_assoc] using v

lemma gate_le (a1 : m ≤ h) (a2 : n ≤ i) :
    gate D M m n ≤ gate D M h i := by
  have e : 1 ≤ scaleAt D := by unfold scaleAt;exact Nat.succ_le_of_lt (by positivity)
  unfold gate
  gcongr

lemma degree_bound (ha : Row k a) (hb : Row l b) (hp : p=l ∨ p=0)
    (ca : integral k a) (cb : integral l b)
    (hk : k ≤ D) (hl : l ≤ D)
    (sa : bounded k a 1) (sb : bounded l b M) (hM : 1 ≤ M)
    (ta : hits k a h) (tb : hits l b i)
    (hu : x ≤ z) (hv : y ≤ z) (zero : jet k l p a b x y z = 0) :
    min x y ≤ gate D M h i := by
  obtain ⟨m,d,ed,f⟩ := unit_normal ha
  obtain ⟨n,e,ee,g⟩ := unit_normal hb
  by_contra! hgt
  have gg := gate_le (D:=D) (M:=M) (ta.max f ed) (tb.max g ee)
  have t := sign_scaled f g hp (integral_scale ca ed) (integral_scale cb ee)
    hk hl (bounded_scale sa ed) (bounded_scale sb ee) hM
    (by exact_mod_cast (show gate D M m n < x by omega) : (gate D M m n:ℚ) < (x:ℚ))
    (by exact_mod_cast (show gate D M m n < y by omega) : (gate D M m n:ℚ) < (y:ℚ))
    (by exact_mod_cast hu : (x:ℚ) ≤ (z:ℚ)) (by exact_mod_cast hv)
  rw [jet_scale,zero,mul_zero] at t
  exact lt_irrefl _ t

theorem small_by_moments (hk : k ≤ D) (hl : l ≤ D)
    (ha : Row k a) (hb : Row l b) (sa : signed k a) (sb : signed l b)
    (ta : hits k a m) (tb : hits l b n)
    (h : box k l a b x y = 0) : min x y ≤ gate D 1 m n := by
  obtain ⟨ca,pa⟩ := signed_info sa
  obtain ⟨cb,pb⟩ := signed_info sb
  rw [full,← Nat.cast_add] at h
  exact degree_bound ha hb (Or.inl rfl) ca cb hk hl pa pb le_rfl ta tb
    (by omega : x ≤ x+y) (by omega : y ≤ x+y) h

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

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D x y i : ℕ}

lemma endpoint (y : ℕ) (hi : i ≤ k) :
    |(weight k i).eval (y:ℚ)| ≤ (low y k:ℚ) := by
  rw [weight,Polynomial.eval_mul,low_eval,low_eval,abs_of_nonneg (by positivity)]
  have t : low y (k-i) ≤ high y i k := Nat.ascFactorial_le _ (by omega)
  exact_mod_cast (Nat.mul_le_mul_left (low y i) t).trans_eq (low_split y hi)

def slim (l : ℕ) (b : ℕ → ℚ) (y j : ℕ) :=
  ((low y (l/2+1) : ℚ)⁻¹) * tilt l b y j

lemma slim_row (hb : Row l b) (y : ℕ) : Row l (slim l b y) := by
  have t := row_tilt hb y
  have u := low_pos y (l/2+1)
  constructor
  · intro j hj
    rw [slim,slim,t.flip j hj,mul_neg]
  obtain ⟨j,hj,bj⟩ := t.ne
  exact ⟨j,hj,mul_ne_zero (by positivity) bj⟩

lemma slim_int (hb : Row l b) (sb : signed l b) (y : ℕ) :
    integral l (slim l b y) := by
  intro j hj
  by_cases z : b j = 0
  · exact ⟨0,by simp [slim,tilt,z]⟩
  have v := off_center hb hj z
  have u := low_pos y (l/2+1)
  obtain ⟨c,e⟩ := weight_split y hj (Nat.zero_le _) v
  obtain ⟨d,f⟩ := (signed_info sb).1 j hj
  refine ⟨d*c,?_⟩
  rw [slim,tilt,e,f,show low y 0=1 by rfl]
  push_cast
  field_simp

lemma slim_max (hb : Row l b) (sb : signed l b) (nb : b 0 ≠ 0) (y : ℕ) :
    |slim l b y 0| = (high y (l/2+1) l:ℚ) := by
  have hl := pos_k hb
  have u := low_pos y (l/2+1)
  rw [slim,tilt,weight_corner y (by omega : l/2+1 ≤ l),
    abs_mul,abs_mul,signed_peak sb nb,one_mul,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]

lemma slim_bounded (hb : Row l b) (sb : signed l b) (y : ℕ) :
    bounded l (slim l b y) (high y (l/2+1) l) := by
  intro j hj
  have hl := pos_k hb
  have u := low_pos y (l/2+1)
  have f : |b j| ≤ 1 := by simpa using (signed_info sb).2 j hj
  have t := (mul_le_of_le_one_left (abs_nonneg _) f).trans (endpoint y hj)
  rw [← low_split y (by omega : l/2+1 ≤ l),Nat.cast_mul] at t
  rw [slim,tilt,abs_mul,abs_mul,abs_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity)).mpr t

lemma slim_hits (hl : l ≤ D) (hb : Row l b) (sb : signed l b) (nb : b 0 ≠ 0)
    (y : ℕ) : hits l (slim l b y) (depth D) := by
  have p := slim_max hb sb nb y
  apply peak_hits hl
  · apply abs_pos.mp
    rw [p]
    have t : 0 < high y (l/2+1) l := Nat.ascFactorial_pos (y+2+l/2) _
    positivity
  intro i hi
  rw [p]
  exact slim_bounded hb sb y i hi

end
end SignedBand

namespace SignedBand
open Finset
noncomputable section

variable {k l m n u v w : ℕ} {a b : ℕ → ℚ}
variable {D x y r s i : ℕ}

def threshold (D : ℕ) := gate D 1 (depth D) (depth D)

lemma scaled_line (x y k l : ℕ) (a b : ℕ → ℚ) (z : box k l a b x y = 0) :
    jet k l 0 a (slim l b y) x x ((x+y:ℕ):ℚ) = 0 := by
  rw [along] at z
  have t := jet_scale k l 0 a (tilt l b y) 1 ((low y (l/2+1) : ℚ)⁻¹) x x ((x:ℚ)+y)
  rw [z,mul_zero] at t
  unfold slim
  simpa only [one_mul,Nat.cast_add] using t

lemma one_power (hk : k ≤ D) (hl : l ≤ D)
    (ha : Row k a) (hb : Row l b) (sa : signed k a) (sb : signed l b)
    (na : a 0 ≠ 0) (nb : b 0 ≠ 0) (z : box k l a b x y = 0) :
    x ≤ threshold D * high y (l/2+1) l := by
  obtain ⟨ca,pa⟩ := signed_info sa
  have t : 1 ≤ high y (l/2+1) l := Nat.ascFactorial_pos (y+2+l/2) _
  have g := degree_bound ha (slim_row hb y) (Or.inr rfl) ca (slim_int hb sb y) hk hl
    pa (slim_bounded hb sb y) t (signed_hits hk sa na) (slim_hits hl hb sb nb y)
    (by omega : x ≤ x+y) (by omega : x ≤ x+y) (scaled_line x y k l a b z)
  rw [min_self] at g
  apply g.trans_eq
  unfold threshold gate
  ring

lemma high_bound (hl : l ≤ D) (y : ℕ) :
    high y (l/2+1) l ≤ (y+D+1)^(D/2) := by
  have hl' : l-(l/2+1) ≤ D/2 := by omega
  by_cases z : l = 0
  · rw [z,high,Nat.zero_sub,Nat.ascFactorial_zero]
    exact Nat.one_le_pow _ _ (by omega)
  apply le_trans (Nat.ascFactorial_le_pow_add (y+2+l/2) (l-(l/2+1)))
  exact (Nat.pow_le_pow_left (show y+2+l/2+(l-(l/2+1)) ≤ y+D+1 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hl')

/-- Polynomial scale to the power O(sqrt D) for the smaller shift. -/
theorem power_shifts (hk : k ≤ D) (hl : l ≤ D)
    (ha : Row k a) (hb : Row l b) (sa : signed k a) (sb : signed l b)
    (na : a 0 ≠ 0) (nb : b 0 ≠ 0) (z : box k l a b x y = 0) :
    min x y ≤ threshold D ∧ max x y ≤ threshold D * (min x y+D+1)^(D/2) := by
  refine ⟨small_by_moments hk hl ha hb sa sb (signed_hits hk sa na) (signed_hits hl sb nb) z,?_⟩
  rcases Nat.le_total x y with t|t
  · rw [min_eq_left t,max_eq_right t]
    rw [swap] at z
    exact (one_power hl hk hb ha sb sa nb na z).trans (Nat.mul_le_mul_left _ (high_bound hk _))
  rw [min_eq_right t,max_eq_left t]
  exact (one_power hk hl ha hb sa sb na nb z).trans (Nat.mul_le_mul_left _ (high_bound hl _))

end
end SignedBand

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

theorem bound : H1 := by
  intro k l x y a b sa sb ha hb na nb F D d C eq
  have t := (as_box k l x y a b).symm.trans eq
  simpa only [SignedBand.threshold,SignedBand.gate,SignedBand.countBound,
    SignedBand.scaleAt,SignedBand.depth,Nat.mul_one] using
    power_shifts (le_max_left k l) (le_max_right k l)
      ⟨ha,0,Nat.zero_le _,na⟩ ⟨hb,0,Nat.zero_le _,nb⟩ sa sb na nb t

end
end TestProjection

theorem OMA.solution : OMA.R_mo_462058_R2_H2_R1_H2_R1_H2_R1.H1 := TestProjection.bound
