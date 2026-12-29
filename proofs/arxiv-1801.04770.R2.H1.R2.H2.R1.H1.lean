import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H2_R1
import Mathlib

/-!
# A square first coordinate in the Pell equation of norm two

This is the first-coefficient-one case of Theorem 1.4 of P. Yuan
and Y. Li, Squares in Lehmer sequences and the Diophantine equation
Ax⁴ − By² = 2, Acta Arithmetica 139 (2009), 275–302.
https://doi.org/10.4064/aa139-3-6

The least positive solution parametrizes the orbit at odd indices.
On the associated quotients, quadratic reciprocity gives two sign
rules. Acting on a pair of indices yields a period for two affine
functions of one variable. We use periods 120 and 320 to check
the lifts at 3 and 5 in finite tables. A prime step cannot produce
a square. Thus every square coordinate is the least one.

The final lemma unique allows arbitrary odd d, including those with
square factors. We specialize it to the exact hypothesis of the
merged reduction.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382608
noncomputable section
namespace TwoLogs
open Set Real


/-! ## A periodicity lemma for pairs of odd indices

The sign rules are those of the real odd-index Lehmer sequence. The
proof uses the same reciprocity idea as Yuan and Li, Acta Arith. 139
(2009), 275–302, https://doi.org/10.4064/aa139-3-6.
-/
namespace OddIndex

abbrev Pair := ℤ → ℤ → ℤ

def eps (x : ℤ) : ℤ := if x%8=3 ∨ x%8=5 then -1 else 1
def swapSign (x y : ℤ) : ℤ := if eps x= -1 ∧ eps y= -1 then -1 else 1

structure Rules (J : Pair) : Prop where
  reflect : ∀ x y, x%2=1 → y%2=1 → J (-x) y=J x y
  reciprocal : ∀ x y, x%2=1 → y%2=1 → J x y=swapSign x y*J y x
  two : ∀ x y, x%2=1 → y%2=1 → J (x+2*y) y=eps y*J x y

lemma eps_same {x y : ℤ} (h : x%8=y%8) : eps x=eps y := by simp only [eps,h]
lemma eps_sq (x : ℤ) : eps x*eps x=1 := by unfold eps;split <;> norm_num
lemma eps_ne (x : ℤ) : eps x≠0 := by unfold eps;split <;> norm_num
lemma swap_same {x y u v : ℤ} (hx : x%8=u%8) (hy : y%8=v%8) :
    swapSign x y=swapSign u v := by simp only [swapSign,eps_same hx,eps_same hy]

lemma all_steps (f : ℤ → ℤ) (h : ∀ k, f (k+1)=f k) (k : ℤ) : f k=f 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h _).trans ih
  | pred n ih =>
    have hh := h (-(n:ℤ)-1)
    rw [sub_add_cancel] at hh
    exact hh.symm.trans ih

variable {J : Pair}

lemma Rules.period (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) (k : ℤ) :
    J (x+4*k*y) y=J x y := by
  let f := fun i : ℤ => J (x+4*i*y) y
  have ht (i) : f (i+1)=f i := by
    have hh : (x+4*i*y)%2=1 := by rw [mul_assoc];omega
    unfold f
    rw [show x+4*(i+1)*y=x+4*i*y+2*y+2*y by ring,h.two (x+4*i*y+2*y) y (by omega) hy,
      h.two _ _ hh hy,← mul_assoc,eps_sq,one_mul]
  simpa [f] using all_steps f ht k

lemma eight_steps (f k : ℤ → ℤ) (h : ∀ i, f (i+1)=k i*f i)
    (hs : ∀ i, k i*k i=1) (hp : ∀ i, k (i+4)=k i) (i : ℤ) :
    f (i+8)=f i := by
  let w (j : ℤ) := k (j+3)*k (j+2)*k (j+1)*k j
  have step (j : ℤ) : f (j+4)=w j*f j := by
    rw [show j+4=j+3+1 by ring,h,
      show j+3=j+2+1 by ring,h (j+2),
      show j+2=j+1+1 by ring,h (j+1),h j]
    unfold w
    ring
  have per : w (i+4)=w i := by
    unfold w
    rw [show i+4+3=i+3+4 by ring,show i+4+2=i+2+4 by ring,
        show i+4+1=i+1+4 by ring,hp,hp,hp,hp]
  have sqw : w i*w i=1 := by
    rw [← sq]
    simp only [w,mul_pow]
    simp only [sq,hs,one_mul]
  rw [show i+8=i+4+4 by ring,step,step,per,← mul_assoc,sqw,one_mul]

lemma Rules.diagonal (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) (k : ℤ) :
    J (x+8*k*(x-y)) (y+8*k*(x-y))=J x y := by
  let z (i : ℤ) := x+i*(x-y)
  have hi (i) : z i%2=1 := by
    obtain ⟨n,hn⟩ : (2:ℤ)∣x-y := by omega
    unfold z
    rw [hn,show i*(2*n)=2*(i*n) by ring]
    omega
  have hz (i) : z (i+1)= -z (i-1)+2*z i := by unfold z;ring
  have h8 (i) : z (i+4)%8=z i%8 := by
    unfold z
    rw [add_mul]
    omega
  let f (i : ℤ) := J (z i) (z (i-1))
  let v (i : ℤ) := eps (z i)*swapSign (z (i-1)) (z i)
  have step (i) : f (i+1)=v i*f i := by
    unfold f v
    rw [add_sub_cancel_right,hz,h.two (-z (i-1)) _ (by have := hi (i-1);omega) (hi i),
      h.reflect _ _ (hi (i-1)) (hi i),h.reciprocal _ _ (hi (i-1)) (hi i),mul_assoc]
  have sqv (i) : v i*v i=1 := by
    unfold v
    rw [mul_mul_mul_comm,eps_sq,one_mul]
    unfold swapSign
    split <;> norm_num
  have perp (i) : v (i+4)=v i := by
    unfold v
    rw [eps_same (h8 i),show i+4-1=i-1+4 by ring,swap_same (h8 (i-1)) (h8 i)]
  have ht := all_steps (fun j => f (8*j)) (fun j => by
    rw [show 8*(j+1)=8*j+8 by ring]
    exact eight_steps f v step sqv perp _) k
  dsimp only [f,z] at ht
  rw [show x+(8*k-1)*(x-y)=y+8*k*(x-y) by ring,mul_zero,
    show x+(0-1)*(x-y)=y by ring,zero_mul,add_zero] at ht
  exact ht

end OddIndex


namespace OddIndex

/-- Move along a fixed direction by eight times the determinant. -/
def Along (J : Pair) (a b : ℤ) : Prop :=
  ∀ x y k : ℤ, x%2=1 → y%2=1 →
  J (x+8*k*a*(x*b-y*a)) (y+8*k*b*(x*b-y*a))=J x y

variable {J : Pair} {a b : ℤ}

lemma increment (x k u d : ℤ) : (x+8*k*u*d)%8=x%8 := by
  simp only [mul_assoc]
  omega

lemma Along.exchange (h : Rules J) (H : Along J a b) : Along J b a := by
  intro x y k hx hy
  have h1 := increment x k b (x*a-y*b)
  have h2 := increment y k a (x*a-y*b)
  rw [h.reciprocal (x+8*k*b*(x*a-y*b)) (y+8*k*a*(x*a-y*b)) (by omega) (by omega),
    swap_same h1 h2,h.reciprocal _ _ hx hy]
  have ht := H y x (-k) hy hx
  rw [show y+8*(-k)*a*(y*b-x*a)=y+8*k*a*(x*a-y*b) by ring,
      show x+8*(-k)*b*(y*b-x*a)=x+8*k*b*(x*a-y*b) by ring] at ht
  rw [ht]

lemma Along.negate (h : Rules J) (H : Along J a b) : Along J (-a) b := by
  intro x y k hx hy
  have ht := H (-x) y (-k) (by omega) hy
  rw [show -x+8*(-k)*a*(-x*b-y*a)= -(x+8*k*(-a)*(x*b-y*(-a))) by ring,
    show y+8*(-k)*b*(-x*b-y*a)=y+8*k*b*(x*b-y*(-a)) by ring] at ht
  have h1 := increment x k (-a) (x*b-y*(-a))
  have h2 := increment y k b (x*b-y*(-a))
  rw [h.reflect (x+8*k*(-a)*(x*b-y*(-a))) (y+8*k*b*(x*b-y*(-a)))
    (by omega) (by omega),h.reflect _ _ hx hy] at ht
  exact ht

lemma Along.absolute (h : Rules J) (H : Along J (a.natAbs:ℤ) b) : Along J a b := by
  rw [Int.natCast_natAbs] at H
  rcases abs_choice a with he|he
  · rwa [he] at H
  rw [he] at H
  simpa only [neg_neg] using Along.negate h H

lemma Along.shear (h : Rules J) (H : Along J (a-2*b) b) : Along J a b := by
  intro x y k hx hy
  let u := x+8*k*a*(x*b-y*a)
  let v := y+8*k*b*(x*b-y*a)
  have h1 : u%8=x%8 := increment _ _ _ _
  have h2 : v%8=y%8 := increment _ _ _ _
  have ht := H (x-2*y) y k (by omega) hy
  rw [show x-2*y+8*k*(a-2*b)*((x-2*y)*b-y*(a-2*b))=u-2*v by unfold u v;ring,
    show y+8*k*b*((x-2*y)*b-y*(a-2*b))=v by unfold v;ring] at ht
  change J u v=J x y
  have hv := h.two (u-2*v) v (by omega) (by omega)
  have hy' := h.two (x-2*y) y (by omega) hy
  rw [sub_add_cancel,ht,eps_same h2] at hv
  rw [sub_add_cancel] at hy'
  exact hv.trans hy'.symm

lemma Rules.direction (h : Rules J) (c d : ℕ) : Along J (c:ℤ) (d:ℤ) := by
  suffices H : ∀ n : ℕ, ∀ a b : ℕ, a+b≤n → Along J (a:ℤ) (b:ℤ) from H (c+d) c d le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have descend (a b : ℕ) (h₀ : a+b≤n) (h₁ : b<a) : Along J (a:ℤ) (b:ℤ) := by
      by_cases hb : b=0
      · subst b
        intro x y k hx hy
        have ht := h.period hx hy (-2*k*a*a)
        rw [show x+4*(-2*k*a*a)*y=x+8*k*(a:ℤ)*(x*0-y*a) by ring] at ht
        simpa only [Nat.cast_zero,mul_zero,zero_mul,add_zero] using ht
      apply Along.shear h
      apply Along.absolute h
      have hh : ((a:ℤ)-2*b).natAbs+b<n := by omega
      exact ih _ hh _ _ le_rfl
    intro a b hn
    rcases lt_trichotomy a b with he|he|he
    · exact Along.exchange h (descend b a (by omega) he)
    · subst b
      intro x y k hx hy
      convert h.diagonal hx hy (k*a*a) using 2 <;> ring
    exact descend a b hn he

/-- For arguments ax+r and bx+s, the symbol has period 8(rb-sa). -/
theorem Rules.periodic_pair (h : Rules J) (a b : ℕ) (x y r s : ℤ)
    (hx : ((a:ℤ)*x+r)%2=1) (hy : ((b:ℤ)*x+s)%2=1)
    (he : 8*(r*b-s*a) ∣ y-x) :
    J ((a:ℤ)*y+r) ((b:ℤ)*y+s)=J ((a:ℤ)*x+r) ((b:ℤ)*x+s) := by
  obtain ⟨k,hk⟩ := he
  have hv : y=x+8*(r*b-s*a)*k := by linarith only [hk]
  rw [hv]
  have ht := h.direction a b _ _ k hx hy
  rw [show (a:ℤ)*x+r+8*k*a*(((a:ℤ)*x+r)*b-((b:ℤ)*x+s)*a)=
     (a:ℤ)*(x+8*(r*b-s*a)*k)+r by ring,
     show (b:ℤ)*x+s+8*k*b*(((a:ℤ)*x+r)*b-((b:ℤ)*x+s)*a)=
     (b:ℤ)*(x+8*(r*b-s*a)*k)+s by ring] at ht
  exact ht

end OddIndex


namespace OddIndex

def near (x y : ℤ) := (x+y)%(2*y)-y
def coefficient (x y : ℤ) := (x+y)/(2*y)
def nextSign (x y : ℤ) :=
  if coefficient x y%2=0 then (1:ℤ) else eps y

/-- Zero signals no certificate. Any nonzero return certifies the exact sign. -/
def readPair : ℕ → ℤ → ℤ → ℤ
  | 0,_,_ => 0
  | l+1,x,y =>
    if y=1 then 1 else
      let t := |near x y|
      nextSign x y * swapSign t y * readPair l y t

lemma near_decomp (x y : ℤ) : near x y+2*coefficient x y*y=x := by
  unfold near coefficient
  linear_combination Int.emod_add_mul_ediv (x+y) (2*y)

lemma near_odd {x : ℤ} (hx : x%2=1) (y : ℤ) : near x y%2=1 := by
  have hh := near_decomp x y
  rw [mul_assoc] at hh
  omega

variable {J : Pair}

lemma Rules.evaluate_step (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) :
    J x y=nextSign x y * swapSign |near x y| y * J y |near x y| := by
  have ht := near_odd hx y
  have ha : |near x y|%2=1 := by rcases abs_choice (near x y) with e|e <;> rw [e] <;> omega
  have hg : J (near x y) y=swapSign |near x y| y * J y |near x y| := by
    rw [← h.reciprocal _ _ ha hy]
    rcases abs_choice (near x y) with he|he
    · rw [he]
    rw [he,h.reflect _ _ ht hy]
  have hh := near_decomp x y
  rw [mul_assoc,← hg]
  unfold nextSign
  split
  · next he =>
      have heq : x=near x y+4*(coefficient x y/2)*y := by
        have hm : coefficient x y=2*(coefficient x y/2) := by omega
        rw [hm] at hh
        linarith only [hh]
      exact (congrArg (fun r => J r y) heq).trans ((h.period ht hy _).trans (one_mul _).symm)
  next he =>
    have heq : x=near x y+2*y+4*(coefficient x y/2)*y := by
      have hm : coefficient x y=2*(coefficient x y/2)+1 := by omega
      rw [hm] at hh
      linarith only [hh]
    have hh' := h.period (x:=near x y+2*y) (by omega) hy (coefficient x y/2)
    rw [← heq,h.two _ _ ht hy] at hh'
    exact hh'

lemma Rules.evaluate (h : Rules J) (h₁ : ∀ x : ℤ, x%2=1 → J x 1=1) (n : ℕ) (x y : ℤ)
    (hx : x%2=1) (hy : y%2=1) (hr : readPair n x y≠0) :
    J x y=readPair n x y := by
  induction n generalizing x y with
  | zero => exact (hr rfl).elim
  | succ n ih =>
    rw [readPair] at hr ⊢
    by_cases e : y=1
    · rw [if_pos e,e,h₁ x hx]
    rw [if_neg e] at hr ⊢
    have ht := near_odd hx y
    have ha : |near x y|%2=1 := by rcases abs_choice (near x y) with e|e <;> rw [e] <;> omega
    have hn : readPair n y |near x y|≠0 := right_ne_zero_of_mul hr
    exact (h.evaluate_step hx hy).trans
      (congrArg (fun v => nextSign x y*swapSign |near x y| y*v) (ih _ _ hy ha hn))

lemma Rules.replace_left (h : Rules J) {x y w : ℤ} (hw : w%2=1) (hy : y%2=1)
    (he : 4*y ∣ x-w) : J x y=J w y := by
  obtain ⟨k,hk⟩ := he
  rw [show x=w+4*k*y by linarith only [hk]]
  exact h.period hw hy k

end OddIndex



namespace OddIndex

structure Condition (J : Pair) (p : ℤ) (m : Bool) : Prop extends Rules J where
  unit : ∀ x : ℤ, x%2=1 → J x 1=1
  restriction : ∀ q : ℕ, q%2=1 → J p q ≠ 0 →
    J p q=if m then jacobiSym p q else 1

def startModuli : List ℕ := [3,5,7,9,15,21,35,45,63,105,315]

def agreesAt (m : Bool) (x q : ℕ) : Bool :=
  let c := readPair 324 x q
  decide (c=0 ∨ c=(if m then jacobiSym (x:ℤ) q else 1))

def route (m : Bool) (x : ℤ) : Prop :=
  (x%3=1 ∧ (x%5=1 ∨ (m=true ∧ x%5=3))) ∨
  (if m then x%315=8 else x%315=307)

lemma start_properties : ∀ q ∈ startModuli, q%2=1 ∧ (4*q:ℤ) ∣ 1260 := by
  unfold startModuli
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
lemma initial_table :
    (List.range 1260).all (fun x =>
      !(decide (x%4=1 ∧ x%3≠0 ∧ x%5≠0 ∧ (x%7≠0 ∨ x=1253))) ||
      [false,true].all fun m =>
        !(startModuli.all (agreesAt m x)) ||
        decide (((x:ℤ)%3=1 ∧ ((x:ℤ)%5=1 ∨ (m=true ∧ (x:ℤ)%5=3))) ∨
          (if m then (x:ℤ)%315=8 else (x:ℤ)%315=307)))=true := by
  decide +kernel

variable {J : Pair} {p : ℤ} {m : Bool}

lemma Condition.base (hc : Condition J p m) (hp : p%4=1) (h3 : p%3≠0)
    (h5 : p%5≠0) (h7 : p%7≠0 ∨ p= -7) : route m p := by
  let z := (p%1260).toNat
  have hz : (z:ℤ)=p%1260 := by unfold z;omega
  have he : (1260:ℤ) ∣ p-z := by omega
  have hs : (z:ℤ)%2=1 := by omega
  have hstart : startModuli.all (agreesAt m z)=true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨ho,hd⟩ := start_properties q hq
    have hq' : (q:ℤ)%2=1 := by omega
    have hj := hc.toRules.replace_left hs hq' (hd.trans he)
    have hn : jacobiSym p q=jacobiSym z q := by
      apply jacobiSym.mod_left'
      symm
      exact Int.modEq_iff_dvd.mpr ((dvd_mul_left (q:ℤ) 4).trans (hd.trans he))
    unfold agreesAt
    apply decide_eq_true
    by_cases hn' : readPair 324 z q=0
    · exact Or.inl hn'
    right
    have hv := hj.trans (hc.toRules.evaluate hc.unit 324 _ _ hs hq' hn')
    rw [← hv,hc.restriction q ho (by rw [hv];exact hn'),hn]
  have hi := List.all_eq_true.mp initial_table z (List.mem_range.mpr (by omega))
  have hh : z%4=1 ∧ z%3≠0 ∧ z%5≠0 ∧ (z%7≠0 ∨ z=1253) := by omega
  rw [decide_eq_true hh,Bool.not_true,Bool.false_or] at hi
  have ht := List.all_eq_true.mp hi m ((show ∀ x : Bool, x∈[false,true] by decide) m)
  simp only [hstart,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ht
  unfold route
  rw [show p%3=(z:ℤ)%3 by omega,show p%5=(z:ℤ)%5 by omega,show p%315=(z:ℤ)%315 by omega]
  exact ht

end OddIndex


namespace OddIndex

lemma endless {p l : ℤ} (hl : l.natAbs≠1) (h₀ : l ∣ p)
    (hs : ∀ (k : ℕ) (u : ℤ), p=l^(k+1)*u → l ∣ u) : p=0 := by
  by_contra hn
  have hm : ∀ k : ℕ, l^(k+1) ∣ p := by
    intro k
    induction k with
    | zero => simpa using h₀
    | succ k ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := hs k u hu
      exact ⟨v,by rw [hu,hv,← mul_assoc,← pow_succ]⟩
  obtain ⟨k,hk⟩ := FiniteMultiplicity.def.mp (Int.finiteMultiplicity_iff.mpr ⟨hl,hn⟩)
  exact hk (hm k)

def threeSet : List ℕ := [3,9,27,81]

lemma three_range (k : ℕ) : 3^(k+1)%120 ∈ threeSet := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod]
    exact (show ∀ u ∈ threeSet, u*(3%120)%120 ∈ threeSet by unfold threeSet;decide) _ ih

def good3 (m : Bool) (z t D : ℕ) : Bool :=
  let a := (t:ℤ)*z+1
  let v := readPair 1240 a (3*D*z)
  decide (v≠0 ∧ v≠(if m then jacobiSym a D else 1))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 50000 in
lemma three_table : ∀ z ∈ threeSet, ∀ t : Fin 60, ∀ m : Bool,
    (t.val*z+1)%4=1 →
    ((t.val*z+1)%5=1 ∨ (m=true ∧ (t.val*z+1)%5=3)) →
    t.val%3≠0 → ∃ D ∈ ([1,5] : List ℕ), good3 m z t.val D=true := by
  unfold threeSet
  decide +kernel

lemma three_symbol (p : ℤ) (hp : p%3=1) (k D : ℕ) (hd : 0<D) :
    jacobiSym p (3*D*3^(k+1))=jacobiSym p D := by
  have h : jacobiSym p 3=1 := by
    rw [jacobiSym.mod_left,show p%(↑(3:ℕ):ℤ)=1 from hp,jacobiSym.one_left]
  rw [jacobiSym.mul_right' _ (by positivity) (by positivity),jacobiSym.pow_right,
    jacobiSym.mul_right' _ (by decide) hd.ne',h,one_pow,mul_one,one_mul]

variable {J : Pair} {p : ℤ} {m : Bool}

set_option maxHeartbeats 1800000 in
lemma Condition.rise_three (hc : Condition J p m) (hp : p%4=1) (h3 : p%3=1)
    (h5 : p%5=1 ∨ (m=true ∧ p%5=3)) : p=1 := by
  apply sub_eq_zero.mp
  apply endless (l:=3) (by decide) (by omega)
  intro k u hu
  let X : ℕ := 3^(k+1)
  let z := X%120
  let t := (u%60).toNat
  have hr : z ∈ threeSet := three_range k
  have hx : (X:ℤ)%120=z := by unfold z;omega
  have ht : (t:ℤ)=u%60 := by unfold t;omega
  have hu' : p-1=(X:ℤ)*u := by unfold X;push_cast;exact hu
  obtain ⟨v,hv⟩ : (60:ℤ) ∣ u-t := by omega
  obtain ⟨w,hw⟩ : (120:ℤ) ∣ (X:ℤ)-z := by omega
  let A := (t:ℤ)*z+1
  have hA : (60:ℤ) ∣ p-A := by
    refine ⟨(X:ℤ)*v+2*t*w,?_⟩
    unfold A
    linear_combination hu'+(X:ℤ)*hv+(t:ℤ)*hw
  by_contra hno
  have hA' : (((t*z+1:ℕ):ℤ))=A := by simp [A]
  obtain ⟨D,hD,hd⟩ := three_table z hr ⟨t,by omega⟩ m
    (by change (t*z+1)%4=1;omega)
    (by
      change (t*z+1)%5=1 ∨ m=true ∧ (t*z+1)%5=3
      rcases h5 with e|⟨em,e⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨em,by omega⟩)
    (by change t%3≠0;omega)
  have hD0 : 0<D := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide
  have hn : ((3*D:ℕ):ℤ)*z%2=1 := by
    have hv : ∀ i ∈ threeSet, ∀ d ∈ ([1,5] : List ℕ), (3*d*i)%2=1 := by
      unfold threeSet;decide
    exact_mod_cast hv z hr D hD
  have hn' : 8*((1:ℤ)*(3*D:ℕ)-0*(t:ℤ)) ∣ (X:ℤ)-z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> norm_num <;> omega
  have hread : readPair 1240 A (↑(3*D:ℕ)*z)≠0 ∧
      readPair 1240 A (↑(3*D:ℕ)*z)≠(if m then jacobiSym A D else 1) := by
    simpa only [A,Nat.cast_mul,Nat.cast_ofNat] using of_decide_eq_true hd
  have he : J A (↑(3*D:ℕ)*z)=readPair 1240 A (↑(3*D:ℕ)*z) :=
    hc.toRules.evaluate hc.unit _ _ _ (by omega) hn hread.1
  have hp' : J ((t:ℤ)*X+1) (↑(3*D:ℕ)*X)=J A (↑(3*D:ℕ)*z) := by
    simpa only [add_zero,A] using hc.toRules.periodic_pair t (3*D) z X 1 0
      (by change A%2=1;omega) (by rw [add_zero];exact hn) hn'
  have hdiv : 4*((3*D:ℕ):ℤ)*(X:ℤ) ∣ p-((t:ℤ)*X+1) := by
    have hm : p-((t:ℤ)*X+1)=60*v*(X:ℤ) := by linear_combination hu'+(X:ℤ)*hv
    rw [hm]
    apply mul_dvd_mul_right
    apply dvd_mul_of_dvd_left
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide
  let q := 3*D*X
  have hq : q%2=1 := Nat.odd_iff.mp (Odd.mul (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide) (Odd.pow (by decide : Odd (3:ℕ))))
  have hq' : (q:ℤ)%2=1 := by omega
  have ht' : ((t:ℤ)*X+1)%2=1 := by
    rw [show (t:ℤ)*X+1=p-60*(v*X) by linear_combination -hu'-(X:ℤ)*hv]
    omega
  have ha : J p q=readPair 1240 A (↑(3*D:ℕ)*z) := by
    rw [hc.toRules.replace_left ht' hq' (by unfold q; rw [Nat.cast_mul,← mul_assoc];exact hdiv)]
    unfold q
    rw [Nat.cast_mul,hp',he]
  have hm : jacobiSym p q=jacobiSym A D := by
    rw [three_symbol p h3 k D hD0]
    apply jacobiSym.mod_left'
    symm
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
                        rcases hD with rfl|rfl <;> decide : (D:ℤ) ∣ 60) hA
  have ht₁ := hc.restriction q hq (by rw [ha];exact hread.1)
  rw [ha,hm] at ht₁
  exact hread.2 ht₁

end OddIndex


namespace OddIndex

def smallD : List ℕ := [1,3,7,9,21,63]

def good5 (z t D a : ℕ) : Bool :=
  let y := D*z%320
  decide ((a*D)%5=t ∧ (a*y)%4=1 ∧ readPair 1700 ((a:ℤ)*y+(-8)) (5*y)= -1)

lemma Dsmall : ∀ d∈smallD, 0<d ∧ d%2=1 ∧ d∣63 := by unfold smallD;decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12500000 in
lemma five_table : ∀ z : Fin 320, z.val%20=5 → ∀ t : Fin 5, t.val≠0 →
    ∃ D ∈ smallD, ∃ a ∈ List.range 20, good5 z.val t.val D a=true := by
  unfold smallD
  decide +kernel

lemma five_range (k : ℕ) : 5^(k+1)%20=5 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

lemma symbol_eight {q : ℕ} (hq : q%2=1) : jacobiSym 8 q=eps q := by
  have ho := Nat.odd_iff.mpr hq
  rw [show (8:ℤ)=4*2 by norm_num,jacobiSym.mul_left,jacobiSym.at_four ho,one_mul,
    jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
  unfold eps
  split_ifs <;> omega

lemma symbol_five {p : ℤ} (hp : p%315=8) (k D : ℕ) (hd : 0<D) (hd' : D∣63) :
    jacobiSym p (5*(D*5^(k+1)))=jacobiSym 8 (5*(D*5^(k+1))) := by
  have h5 : jacobiSym p 5=jacobiSym 8 5 := by
    apply jacobiSym.mod_left'
    omega
  have hD : jacobiSym p D=jacobiSym 8 D := by
    apply jacobiSym.mod_left'
    symm
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (by exact_mod_cast hd' : (D:ℤ)∣63) (by omega)
  simp only [jacobiSym.mul_right' _ (show (5:ℕ)≠0 by decide)
    (show D*5^(k+1)≠0 by positivity),jacobiSym.mul_right' _ hd.ne'
      (show (5:ℕ)^(k+1)≠0 by positivity),jacobiSym.pow_right,h5,hD]

def orient (p : ℤ) (m : Bool) := if m then -p else p
def translate (p : ℤ) (m : Bool) (q : ℕ) :=
  if m then orient p m+2*q else orient p m

variable {J : Pair} {p : ℤ} {m : Bool}

lemma Condition.shift_five (hc : Condition J p m) (hp : p%4=1)
    (he : if m then p%315=8 else p%315=307) (k D : ℕ) (hd : D∈smallD) :
    let q := 5*(D*5^(k+1))
    J (translate p m q) q≠ -1 := by
  let q := 5*(D*5^(k+1))
  obtain ⟨hD,hd2,hd3⟩ := Dsmall D hd
  have ho : q%2=1 := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).mul
    ((Nat.odd_iff.mpr hd2).mul (Odd.pow (by decide : Odd (5:ℕ)))))
  have ho' : (q:ℤ)%2=1 := by omega
  change J (translate p m q) q≠ -1
  cases m
  · simp only [translate,orient,Bool.false_eq_true,if_false]
    intro h
    have H := hc.restriction q ho (by omega)
    simp only [Bool.false_eq_true,if_false] at H
    omega
  simp only [translate,orient,if_true]
  rw [hc.two (-p) _ (by omega) ho',hc.reflect _ _ (by omega) ho']
  intro h
  have hn : J p q≠0 := by intro hz;rw [hz,mul_zero] at h;omega
  have hr := hc.restriction q ho hn
  simp only [if_true] at he hr
  rw [hr,show jacobiSym p q=jacobiSym 8 q from symbol_five he k D hD hd3,
    symbol_eight ho,eps_sq] at h
  omega

lemma modulus_five (k D a : ℕ) (t u : ℤ) (h : t+8=(5:ℤ)^(k+1)*u)
    (ht : t%315=307) (hd : D ∈ smallD) (ha : (a*D:ℤ)%5=u%5) :
    ((5*(D*5^(k+1)):ℕ):ℤ) ∣ t-((a:ℤ)*(D*5^(k+1):ℕ)+(-8)) := by
  obtain ⟨_,_,hg⟩ := Dsmall D hd
  have hv : (D:ℤ) ∣ 63 := by exact_mod_cast hg
  have hc : IsCoprime (D:ℤ) (5:ℤ) :=
    (show IsCoprime (63:ℤ) 5 from ⟨2,-25,by decide⟩).of_isCoprime_of_dvd_left hv
  have h₀ : (D:ℤ) ∣ u :=
    (show IsCoprime (D:ℤ) ((5:ℤ)^(k+1)) from hc.pow_right).dvd_of_dvd_mul_left
      (by rw [← h];exact hv.trans (by omega))
  have h₁ := hc.mul_dvd (dvd_sub h₀ (dvd_mul_left _ (a:ℤ)))
    (show (5:ℤ) ∣ u-a*D by omega)
  obtain ⟨w,hw⟩ := h₁
  refine ⟨w,?_⟩
  push_cast
  linear_combination h+(5:ℤ)^(k+1)*hw

end OddIndex


namespace OddIndex

variable {J : Pair} {p : ℤ} {m : Bool}

lemma coprime_four (q : ℕ) (hq : q%2=1) : IsCoprime (4:ℤ) (q:ℤ) := by
  obtain ⟨a,ha⟩ : (2:ℤ) ∣ (q:ℤ)-1 := by omega
  have h : IsCoprime (2:ℤ) (q:ℤ) := ⟨-a,1,by linarith only [ha]⟩
  rw [show (4:ℤ)=2^2 by norm_num]
  exact h.pow_left

set_option maxHeartbeats 1600000 in
lemma Condition.witness_five (hc : Condition J p m) {k D a : ℕ} (hD : D∈smallD)
    {t : ℕ} (ht : good5 (5^(k+1)%320) t D a=true) :
    let Y := D*5^(k+1)
    ((a:ℤ)*Y+(-8))%4=1 ∧ J ((a:ℤ)*Y+(-8)) (5*(Y:ℤ))= -1 := by
  let Y := D*5^(k+1)
  let y := Y%320
  have h₀ : D*(5^(k+1)%320)%320=y := by
    unfold y Y
    rw [Nat.mul_mod D (5^(k+1)),Nat.mul_mod D (_%320),Nat.mod_mod]
  unfold good5 at ht
  rw [h₀] at ht
  have hh := of_decide_eq_true ht
  have hd := (Dsmall D hD).2.1
  have hY : Y%2=1 := Nat.odd_iff.mp
    ((Nat.odd_iff.mpr hd).mul (Odd.pow (by decide : Odd (5:ℕ))))
  have hw : (320:ℤ) ∣ (Y:ℤ)-y := by unfold y;omega
  have hA : ((a:ℤ)*y+(-8))%4=1 := by
    have : (((a*y:ℕ):ℤ))%4=1 := by exact_mod_cast hh.2.1
    rw [Nat.cast_mul] at this
    omega
  have hB : (↑(5:ℕ)*(y:ℤ)+0)%2=1 := by norm_num;unfold y;omega
  have hZ : readPair 1700 ((a:ℤ)*y+(-8)) (5*(y:ℤ))= -1 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh.2.2
  have hu := hc.toRules.evaluate hc.unit 1700 ((a:ℤ)*y+(-8)) (5*y)
    (by omega) (by norm_num at hB;omega) (by rw [hZ];decide)
  have he := hc.toRules.periodic_pair a 5 y Y (-8) 0 (by omega) hB
    (by norm_num;omega)
  norm_num only [Nat.cast_ofNat,add_zero] at he
  refine ⟨?_,he.trans (hu.trans hZ)⟩
  obtain ⟨w,hw⟩ := hw
  have hh₀ : (4:ℤ) ∣ (a:ℤ)*Y-a*y := ⟨80*a*w,by linear_combination (a:ℤ)*hw⟩
  have hm : (a:ℤ)*y+(-8) ≡ (a:ℤ)*Y+(-8) [ZMOD 4] := by
    rw [Int.modEq_iff_dvd,add_sub_add_right_eq_sub]
    exact hh₀
  exact Eq.trans (show ((a:ℤ)*Y+(-8))%4=((a:ℤ)*y+(-8))%4 from hm.symm) hA

set_option maxHeartbeats 1800000 in
lemma Condition.rise_five (hc : Condition J p m) (hp : p%4=1)
    (he : if m then p%315=8 else p%315=307) : False := by
  let T := orient p m
  have ht : T%315=307 := by unfold T orient;cases m <;> simp at he ⊢ <;> omega
  have ht' : T%2=1 := by unfold T orient;split <;> omega
  suffices H : T+8=0 by omega
  apply endless (l:=5) (by decide) (by omega)
  intro k u hu
  by_contra hn
  let z := 5^(k+1)%320
  let t := (u%5).toNat
  have hz : z%20=5 := by have := five_range k;unfold z;omega
  have th : t < 5 ∧ t≠0 := by unfold t;omega
  obtain ⟨D,hD,a,_,hg⟩ := five_table ⟨z,Nat.mod_lt _ (by decide)⟩ hz ⟨t,th.1⟩ th.2
  let Y := D*5^(k+1)
  let q := 5*Y
  have hq : q%2=1 := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).mul
    ((Nat.odd_iff.mpr (Dsmall D hD).2.1).mul (Odd.pow (by decide : Odd (5:ℕ)))))
  have ha : (a:ℤ)*D%5=u%5 := by
    have ht₁ : a*D%5=t := (of_decide_eq_true hg).1
    have ht₂ : (((a*D:ℕ):ℤ))%5=t := by exact_mod_cast ht₁
    rw [Nat.cast_mul] at ht₂
    unfold t at ht₂
    omega
  obtain ⟨ha₄,hJ⟩ := hc.witness_five (k:=k) hD (a:=a) (t:=t) hg
  change ((a:ℤ)*Y+(-8))%4=1 at ha₄
  have hd : (q:ℤ) ∣ T-((a:ℤ)*Y+(-8)) := modulus_five k D a T u hu ht hD ha
  have hd₁ : (q:ℤ) ∣ translate p m q-((a:ℤ)*Y+(-8)) := by
    change (q:ℤ) ∣ (if m then T+2*q else T)-_
    split
    · rw [add_sub_right_comm]
      exact dvd_add hd (dvd_mul_left _ _)
    exact hd
  have hd₂ : (4:ℤ) ∣ translate p m q-((a:ℤ)*Y+(-8)) := by
    unfold translate orient
    cases m <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega
  have hr := hc.toRules.replace_left (by omega : ((a:ℤ)*Y+(-8))%2=1)
    (by omega : (q:ℤ)%2=1) ((coprime_four q hq).mul_dvd hd₂ hd₁)
  apply hc.shift_five hp he k D hD
  change J (translate p m q) (q:ℤ)= -1
  rw [hr,show (q:ℤ)=5*(Y:ℤ) by unfold q; norm_cast]
  exact hJ

theorem Condition.index_one (h : Condition J p m) (hp : p%4=1) (h3 : p%3≠0)
    (h5 : p%5≠0) (h7 : p%7≠0 ∨ p= -7) : p=1 := by
  rcases h.base hp h3 h5 h7 with ⟨e,t⟩|e
  · exact h.rise_three hp e t
  exact (h.rise_five hp e).elim

end OddIndex


/-! ## The odd indices for x² − d y² = 2 -/
namespace OddIndex
open Zsqrtd

abbrev RealOrder (d : ℕ) := Zsqrtd (d:ℤ)

structure Point (d : ℕ) where
  z : RealOrder d
  hd : Odd d
  pos : 0<z.re
  other : 0<z.im
  hn : z.norm=2

variable {d : ℕ} (A : Point d)

lemma Point.norm_eq : A.z.re^2-(d:ℤ)*A.z.im^2=2 := by
  have h := A.hn
  rw [norm_def] at h
  linarith only [h]

lemma Point.large : 1<A.z.re := by
  have hd : (0:ℤ)<d := by exact_mod_cast A.hd.pos
  have h : A.z.im^2>0 := sq_pos_of_ne_zero A.other.ne'
  have ht := mul_pos hd h
  nlinarith only [ht,A.norm_eq,A.pos]

lemma Point.mod_two : A.z.re%2=1 := by
  have h : (A.z.re:ZMod 4)^2-(d:ZMod 4)*(A.z.im:ZMod 4)^2=2 := by
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using
      congrArg (fun a : ℤ => (a:ZMod 4)) A.norm_eq
  have tab : ∀ a b c : ZMod 4, a^2-c*b^2=2 → c.val%2=1 → a.val%2=1 := by decide +kernel
  have ht := tab A.z.re A.z.im d h (by
    rw [ZMod.val_natCast]
    have := Nat.odd_iff.mp A.hd
    omega)
  have he := ZMod.val_intCast (n:=4) A.z.re
  omega

def Point.step (A : Point d) : RealOrder d :=
  ⟨A.z.re^2-1,A.z.re*A.z.im⟩

lemma Point.step_norm : A.step.norm=1 := by
  simp only [step,norm_def]
  linear_combination A.z.re^2*A.norm_eq

def Point.unit (A : Point d) : (RealOrder d)ˣ where
  val := A.step
  inv := star A.step
  val_inv := by rw [← norm_eq_mul_conj,A.step_norm,Int.cast_one]
  inv_val := by rw [mul_comm,← norm_eq_mul_conj,A.step_norm,Int.cast_one]

lemma Point.star_step : star A.step * A.z=star A.z := by
  ext
  · simp only [step,re_mul,re_star,im_star]
    linear_combination A.z.re*A.norm_eq
  simp only [step,im_mul,re_star,im_star]
  ring

def Point.rot (A : Point d) (i : ℤ) : RealOrder d := ↑(A.unit^i)
def Point.walk (A : Point d) (i : ℤ) : RealOrder d := A.rot i*A.z

lemma Point.rot_add (i j : ℤ) : A.rot (i+j)=A.rot i*A.rot j := by
  rw [rot,zpow_add,Units.val_mul]
  rfl

lemma Point.rot_star (i : ℤ) : star (A.rot i)=A.rot (-i) := by
  let g := Units.map (starRingEnd (RealOrder d)).toMonoidHom
  have hu : g A.unit=A.unit⁻¹ := Units.ext rfl
  have hh := map_zpow g A.unit i
  rw [hu,inv_zpow,← zpow_neg] at hh
  exact congrArg Units.val hh

lemma Point.walk_zero : A.walk 0=A.z := by simp [walk,rot]

lemma Point.walk_add (i j : ℤ) : A.walk (i+j)=A.rot i*A.walk j := by
  rw [walk,rot_add,mul_assoc,walk]

lemma Point.rot_one : A.rot 1=A.step := by rw [rot,zpow_one]; rfl

lemma Point.walk_star (i : ℤ) : A.walk (-i-1)=star (A.walk i) := by
  rw [sub_eq_add_neg,walk_add,walk,← A.rot_star 1,A.rot_one,A.star_step,
    walk,star_mul,A.rot_star,mul_comm]

lemma Point.walk_norm (i : ℤ) : (A.walk i).norm=2 := by
  have hmul : A.walk i*star (A.walk i)=A.z*star A.z := by
    rw [walk,star_mul,rot_star]
    calc
      _ = (A.rot i*A.rot (-i))*(A.z*star A.z) := by ring
      _ = _ := by rw [← rot_add,add_neg_cancel];simp [rot]
  have he := congrArg Zsqrtd.re hmul
  rw [← norm_eq_mul_conj,← norm_eq_mul_conj,re_intCast,re_intCast,A.hn] at he
  exact he

lemma Point.walk_pos_nat (i : ℕ) :
    0<(A.walk i).re ∧ 0<(A.walk i).im ∧ A.z.re ∣ (A.walk i).re := by
  induction i with
  | zero => rw [Nat.cast_zero,walk_zero];exact ⟨A.pos,A.other,dvd_refl _⟩
  | succ i ih =>
    have hd : (0:ℤ)<d := by exact_mod_cast A.hd.pos
    have hu := A.pos
    have hv := A.other
    have ht : 0<A.z.re^2-1 := by nlinarith only [A.large]
    obtain ⟨ha,hb,hc⟩ := ih
    rw [Nat.cast_succ,add_comm,walk_add,rot_one]
    simp only [re_mul,im_mul,step]
    refine ⟨by positivity,by positivity,?_⟩
    exact dvd_add (dvd_mul_of_dvd_right hc _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)

lemma Point.walk_pos (i : ℤ) : 0<(A.walk i).re ∧ A.z.re ∣ (A.walk i).re := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (A.walk i).re=(A.walk k).re := by
    rcases le_or_gt 0 i with h|h
    · exact ⟨i.toNat,by rw [Int.toNat_of_nonneg h]⟩
    exact ⟨(-i-1).toNat,by rw [Int.toNat_of_nonneg (show 0 ≤ -i-1 by omega),
      walk_star,re_star]⟩
  rw [hk]
  exact ⟨(A.walk_pos_nat k).1,(A.walk_pos_nat k).2.2⟩

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A : Point d)

def half (n : ℤ) := (n-1)/2
def Point.F (A : Point d) (n : ℤ) :=
  ((A.walk (half n)).re/A.z.re).toNat

lemma Point.first (n : ℤ) : A.z.re*(A.F n:ℤ)=(A.walk (half n)).re := by
  obtain ⟨ht,h⟩ := A.walk_pos (half n)
  rw [F,Int.toNat_of_nonneg (Int.ediv_nonneg ht.le A.pos.le),Int.mul_ediv_cancel' h]

lemma Point.one : A.F 1=1 := by
  have h := A.first 1
  rw [show half 1=0 by decide,walk_zero] at h
  exact_mod_cast mul_left_cancel₀ A.pos.ne' (h.trans (mul_one _).symm)

lemma Point.neg {n : ℤ} (h : n%2=1) : A.F (-n)=A.F n := by
  have he := A.first (-n)
  rw [show half (-n)= -half n-1 by unfold half;omega,walk_star,re_star,
    ← A.first n] at he
  exact_mod_cast mul_left_cancel₀ A.pos.ne' he

lemma Point.shift {n m : ℤ} (hn : n%2=1) (hm : m%2=1) :
    (A.F m:ℤ) ∣ (A.F (n+2*m):ℤ)+A.F n := by
  let i := half n
  let j := half m
  let k := i+j+1
  have h₁ : half (n+2*m)=k+j := by unfold k i j half;omega
  have h₂ : -half n-1= -k+j := by unfold k i j;ring
  refine ⟨2*(A.rot k).re,?_⟩
  apply mul_left_cancel₀ A.pos.ne'
  rw [mul_add,A.first,A.first,← mul_assoc,A.first,h₁,← re_star (A.walk (half n)),
    ← walk_star,h₂,walk_add,walk_add (i:= -k),← A.rot_star]
  simp only [re_mul,re_star,im_star]
  unfold j
  ring

lemma Point.recur (n : ℤ) :
    (A.F (n+4):ℤ)+A.F n=2*(A.z.re^2-1)*(A.F (n+2):ℤ) := by
  let i := half (n+2)
  have h₁ : half (n+4)=1+i := by unfold i half;omega
  have h₂ : half n= -1+i := by unfold i half;omega
  apply mul_left_cancel₀ A.pos.ne'
  rw [mul_add,A.first,A.first,mul_left_comm,A.first,h₁,h₂,walk_add,walk_add (i:= -1),
    ← A.rot_star,A.rot_one]
  simp only [re_mul,re_star,im_star,step]
  unfold i
  ring

lemma Point.three : (A.F 3:ℤ)=2*A.z.re^2-3 := by
  have h := A.recur (-1)
  rw [show (-1:ℤ)+4=3 by decide,show (-1:ℤ)+2=1 by decide,A.neg (n:=1) (by decide),
    A.one,Nat.cast_one] at h
  linarith only [h]

lemma Point.mod_eight : (8:ℤ) ∣ A.z.re^2-1 := by
  obtain ⟨a,ha⟩ : (2:ℤ)∣A.z.re-1 := by have := A.mod_two;omega
  have he : A.z.re=2*a+1 := by omega
  obtain ⟨b,hb⟩ : (2:ℤ)∣a*(a+1) := by
    rcases (show 2∣a ∨ 2∣a+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  exact ⟨b,by rw [he];linear_combination 4*hb⟩

lemma epsilon_step (n : ℤ) (hn : n%2=1) : eps (n+4)= -eps n := by
  unfold eps
  split_ifs <;> omega

lemma Point.sign_nat (i : ℕ) :
    (A.F (2*(i:ℤ)+1):ℤ)%8=eps (2*i+1)%8 := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [A.one,eps]
  | one =>
    have h := A.mod_eight
    norm_num [A.three,eps]
    omega
  | more i hi _ =>
    have h := A.recur (2*i+1)
    obtain ⟨z,hz⟩ := A.mod_eight
    rw [hz,show 2*(8*z)*(A.F (2*(i:ℤ)+1+2):ℤ)=
      16*(z*A.F (2*i+1+2)) by ring] at h
    rw [show 2*((↑(i+2:ℕ)):ℤ)+1=2*i+1+4 by push_cast;ring,epsilon_step _ (by omega)]
    omega

lemma Point.sign {n : ℤ} (hn : n%2=1) : (A.F n:ℤ)%8=eps n%8 := by
  have hpar : |n|%2=1 := by rcases abs_choice n with h|h <;> rw [h] <;> omega
  have hgt := abs_nonneg n
  obtain ⟨i,hi⟩ : ∃ i : ℕ, |n|=2*(i:ℤ)+1 := ⟨(half |n|).toNat,by unfold half;omega⟩
  have ht := A.sign_nat i
  rw [← hi] at ht
  rcases abs_choice n with h|h
  · rwa [h] at ht
  rwa [h,A.neg hn,show eps (-n)=eps n by unfold eps;split_ifs <;> omega] at ht

end OddIndex


namespace OddIndex

variable {d : ℕ} (A : Point d)

lemma Point.mod_seed (i : ℕ) :
    A.z.re ∣ (A.F (2*(i:ℤ)+1):ℤ)-(-1)^i*(2*i+1) := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [A.one]
  | one =>
    norm_num [A.three]
    exact ⟨2*A.z.re,by ring⟩
  | more i h₀ h₁ =>
    let n := 2*(i:ℤ)+1
    obtain ⟨u,hu⟩ := h₀
    obtain ⟨v,hv⟩ := h₁
    rw [show 2*((↑(i+1:ℕ)):ℤ)+1=n+2 by unfold n;push_cast;ring,pow_succ] at hv
    rw [show 2*((↑(i+2:ℕ)):ℤ)+1=n+4 by unfold n;push_cast;ring,pow_add]
    change (A.F n:ℤ)-(-1)^i*n=A.z.re*u at hu
    refine ⟨2*A.z.re*A.F (n+2)-u-2*v,?_⟩
    linear_combination A.recur n-hu-2*hv

lemma Point.odd_val {n : ℤ} (hn : n%2=1) : Odd (A.F n) := by
  have hh := A.sign hn
  unfold eps at hh
  rw [Nat.odd_iff]
  split at hh <;> omega

lemma Point.three_iff {n : ℤ} (hn : n%2=1) : (A.F n)%4=3 ↔ eps n= -1 := by
  have hh := A.sign hn
  have hs : eps n= -1 ∨ eps n=1 := by unfold eps;split <;> simp
  rcases hs with h|h <;> rw [h] at hh ⊢
  · exact iff_of_true (by omega) rfl
  exact iff_of_false (by omega) (by decide)

lemma Point.minus {n : ℤ} (hn : n%2=1) : ZMod.χ₄ (A.F n)=eps n := by
  have hh := A.sign hn
  unfold eps at *
  split_ifs at *
  · exact ZMod.χ₄_nat_three_mod_four (by omega)
  exact ZMod.χ₄_nat_one_mod_four (by omega)

def Point.symbol (A : Point d) : Pair := fun x y => jacobiSym (A.F x) (A.F y)

lemma Point.rules : Rules A.symbol := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx _
    simp only [symbol,A.neg hx]
  · intro x y hx hy
    have h := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (A.odd_val hx))
      (Nat.odd_iff.mp (A.odd_val hy))).symm
    unfold symbol swapSign
    rw [h]
    simp only [A.three_iff hx,A.three_iff hy]
    split <;> simp
  intro x y hx hy
  have he : -(A.F x:ℤ) ≡ (A.F (x+2*y):ℤ) [ZMOD (A.F y:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact A.shift hx hy
  unfold symbol
  rw [← jacobiSym.mod_left' he,jacobiSym.neg _ (A.odd_val hy),A.minus hy]

lemma Point.at_one (x : ℤ) (_ : x%2=1) : A.symbol x 1=1 := by
  rw [symbol,A.one,jacobiSym.one_right]

lemma plain_factor {w : ℕ} {a : ℤ} (hn : jacobiSym (a^2) w≠0) :
    jacobiSym (a^2) w=1 := by
  rcases eq_or_ne w 0 with e|e
  · rw [e,jacobiSym.zero_right]
  haveI : NeZero w := ⟨e⟩
  apply jacobiSym.sq_one'
  by_contra h
  have hh := jacobiSym.eq_zero_iff_not_coprime.mpr h
  rw [jacobiSym.pow_left,hh] at hn
  simp at hn

lemma Point.square_condition {p t : ℕ} (hp : (A.F p:ℕ)=t^2)
    {r : ℤ} (hr : r=p ∨ r= -(p:ℤ)) (ho : p%2=1) : Condition A.symbol r false := by
  refine ⟨A.rules,A.at_one,?_⟩
  intro q _ hn
  have he : A.F r=t^2 := by
    rcases hr with rfl|rfl
    · exact hp
    rw [A.neg (by omega : (p:ℤ)%2=1),hp]
  simp only [symbol,he,Nat.cast_pow,Bool.false_eq_true,if_false] at hn ⊢
  exact plain_factor hn

lemma Point.prime_flip {p : ℕ} (hp : p%4=1) (hps : (p:ℤ) ∣ A.z.re)
    {q : ℕ} (hq : q%2=1) : jacobiSym (p:ℤ) (A.F q)=jacobiSym p q := by
  have hq' : (q:ℤ)%2=1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hp (A.odd_val hq'),
    jacobiSym.quadratic_reciprocity_one_mod_four hp (Nat.odd_iff.mpr hq)]
  obtain ⟨i,rfl⟩ := Nat.odd_iff.mpr hq
  have had := hps.trans (A.mod_seed i)
  have hh : (-1:ℤ)^i*(2*i+1) ≡ (A.F (2*(i:ℤ)+1):ℤ) [ZMOD (p:ℤ)] :=
    Int.modEq_iff_dvd.mpr had
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← jacobiSym.mod_left' hh,
    jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four hp,one_pow,one_mul]

lemma Point.twisted_condition {p t : ℕ} (he : A.F p=p*t^2) (hps : (p:ℤ) ∣ A.z.re)
    (hp : p%4=1) : Condition A.symbol (p:ℤ) true := by
  refine ⟨A.rules,A.at_one,?_⟩
  intro q hq hn
  simp only [symbol,he,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,if_true] at hn ⊢
  rw [plain_factor (right_ne_zero_of_mul hn),mul_one,A.prime_flip hp hps hq]

end OddIndex


namespace OddIndex

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26547
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/arxiv-1801.04770.R1.H2.R1.H3.R1.lean#L25-L37 (via LTS Wiki)
-- Credit: @yuka30240
lemma common_twist {A B x : ℕ} (ha : 0 < A) (h : A * B = x ^ 2) :
    ∃ d u v : ℕ, Squarefree d ∧ d * u ^ 2 = A ∧ d * v ^ 2 = B := by
  obtain ⟨d, u, hd, hu, hA, hfree⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hux : u ^ 2 ∣ x ^ 2 := ⟨d * B, by rw [← h, ← hA]; ring⟩
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hux
  rw [← hA, hw, mul_pow, mul_assoc] at h
  have hB := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) h
  obtain ⟨v, hv⟩ := (hfree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show d ∣ w ^ 2 from ⟨B, hB.symm⟩)
  refine ⟨d, u, v, hfree, by simpa [mul_comm] using hA, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [hB, hv]
  ring


lemma square_mod (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_mod]
  exact (show ∀ y : Fin 8, y.val^2%8=0 ∨ y.val^2%8=1 ∨ y.val^2%8=4 by decide)
    ⟨x%8,Nat.mod_lt _ (by decide)⟩

lemma prime_test {p : ℕ} (hp : p.Prime) (ho : p%2=1) (hs : p%8=1 ∨ p%8=7)
    {J : Pair} {m : Bool} (h : ∀ r : ℤ, (r=p ∨ r= -(p:ℤ)) → r%4=1 → Condition J r m) : False := by
  have h3 : p%3≠0 := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have h5 : p%5≠0 := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero he)
    omega
  have h7 : p%7≠0 ∨ p=7 := by
    by_cases he : p%7=0
    · exact .inr ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
       (Nat.dvd_of_mod_eq_zero he)).symm
    exact .inl he
  obtain ⟨r,hr,he⟩ : ∃ r : ℤ, (r=p ∨ r= -(p:ℤ)) ∧ r%4=1 := by
    rcases hs with ht|ht
    · exact ⟨p,.inl rfl,by omega⟩
    exact ⟨-(p:ℤ),.inr rfl,by omega⟩
  have h₁ := (h r hr he).index_one he (by omega) (by omega) (by omega)
  have := hp.one_lt
  omega

variable {d : ℕ} (A : Point d)

lemma Point.no_square {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (h : A.F p=x^2) : False := by
  have hh := A.sign (by omega : (p:ℤ)%2=1)
  rw [h] at hh
  have := square_mod x
  have hs : p%8=1 ∨ p%8=7 := by
    unfold eps at hh
    split at hh <;> omega
  exact prime_test hp ho hs (m:=false) (J:=A.symbol) fun _ hr _ =>
    A.square_condition h hr ho

lemma Point.no_multiple {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hd : (p:ℤ) ∣ A.z.re) (h : A.F p=p*x^2) : False := by
  have hh := A.sign (by omega : (p:ℤ)%2=1)
  rw [h] at hh
  have he : (p%8)*(x^2%8)%8=p*x^2%8 := (Nat.mul_mod _ _ _).symm
  have hs : p%8=1 := by
    rcases square_mod x with ht|ht|ht <;> rw [ht] at he <;>
      unfold eps at hh <;> split at hh <;> omega
  apply prime_test hp ho (Or.inl hs) (m:=true) (J:=A.symbol)
  intro r hr hr₁
  rw [show r=p by omega]
  exact A.twisted_condition h hd (by omega)

lemma Point.prime_exclusion {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hs : A.z.re*(A.F p:ℤ)=(x:ℤ)^2) : False := by
  have hz : (A.z.re.toNat:ℤ)=A.z.re := Int.toNat_of_nonneg A.pos.le
  have hu : A.z.re.toNat*A.F p=x^2 := by
    rw [← hz] at hs
    exact_mod_cast hs
  obtain ⟨e,u,v,_,hx,hy⟩ := common_twist (show 0<A.z.re.toNat by have := A.pos;omega) hu
  have hd : (e:ℤ) ∣ A.z.re := by
    rw [← hz]
    exact_mod_cast (show e ∣ A.z.re.toNat from ⟨u^2,hx.symm⟩)
  have hv : (e:ℤ) ∣ A.F p := by exact_mod_cast (show e ∣ A.F p from ⟨v^2,hy.symm⟩)
  have hpp : e ∣ p := by
    obtain ⟨i,hi⟩ := Nat.odd_iff.mpr ho
    have hpi : (p:ℤ)=2*i+1 := by exact_mod_cast hi
    have hmod := hd.trans (A.mod_seed i)
    rw [← hpi] at hmod
    have ha := dvd_sub hv hmod
    rw [sub_sub_cancel] at ha
    have hc : (e:ℤ) ∣ p := by
      rcases Nat.even_or_odd i with h|h
      · rwa [h.neg_one_pow,one_mul] at ha
      rwa [h.neg_one_pow,neg_one_mul,dvd_neg] at ha
    exact_mod_cast hc
  rcases (Nat.dvd_prime hp).mp hpp with rfl|rfl
  · rw [one_mul] at hy
    exact A.no_square hp ho hy.symm
  exact A.no_multiple hp ho hd hy.symm

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A : Point d)

lemma Point.square_step : A.z^2=2*A.step := by
  ext
  · simp only [step,sq,re_mul,re_ofNat,im_ofNat]
    linear_combination -A.norm_eq
  simp only [step,sq,im_mul,re_ofNat,im_ofNat]
  ring

lemma Point.rebase (B : Point d) (k : ℤ) (h : B.z=A.walk k) :
    B.unit=A.unit^(2*k+1) := by
  have hh : (2:RealOrder d)*B.step=2*A.rot (2*k+1) := by
    rw [← B.square_step,h,walk,mul_pow,A.square_step,A.rot_add,A.rot_one,
      two_mul k,A.rot_add]
    ring
  apply Units.ext
  change B.step=A.rot (2*k+1)
  have h₁ := congrArg Zsqrtd.re hh
  have h₂ := congrArg Zsqrtd.im hh
  simp only [re_mul,im_mul,re_ofNat,im_ofNat,zero_mul,mul_zero,add_zero] at h₁ h₂
  ext <;> omega

lemma Point.composition (B : Point d) (i j : ℤ) (h : B.z=A.walk i) :
    B.walk j=A.walk ((2*i+1)*j+i) := by
  rw [A.walk_add,walk,rot,A.rebase B i h,h,← zpow_mul]
  rfl

lemma Point.exists_at (i : ℕ) : ∃ B : Point d, B.z=A.walk i := by
  have ht := A.walk_pos_nat i
  exact ⟨⟨A.walk i,A.hd,ht.1,ht.2.1,A.walk_norm i⟩,rfl⟩

lemma Point.exclusion (i : ℕ) (hi : 0 < i) (x : ℕ) :
    (A.walk i).re≠(x:ℤ)^2 := by
  intro hs
  obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (show 2*i+1≠1 by omega)
  have ho : Odd (p*t) := ⟨i,ht.symm⟩
  have hpo := Odd.of_dvd_nat ho (dvd_mul_right _ _)
  have hto := Odd.of_dvd_nat ho (dvd_mul_left _ _)
  obtain ⟨j,hj⟩ := hto
  obtain ⟨B,hB⟩ := A.exists_at j
  apply B.prime_exclusion (x:=x) hp (Nat.odd_iff.mp hpo)
  rw [B.first,A.composition B _ _ hB]
  obtain ⟨l,hl⟩ := hpo
  have he : half (p:ℤ)=l := by unfold half;omega
  have heq : (2*(j:ℤ)+1)*half (p:ℤ)+j=i := by
    rw [he]
    rw [hl,hj] at ht
    exact_mod_cast (show (2*j+1)*l+j=i by nlinarith only [ht])
  rw [heq,hs]

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A B : Point d)

def Point.back (A B : Point d) := star A.step*B.z

lemma Point.back_pos : 0<(A.back B).re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hpos : 0<A.step.re := by
    change 0<A.z.re^2-1
    nlinarith only [A.large]
  have him : 0<A.step.im := mul_pos A.pos A.other
  have h₁ := A.step_norm
  rw [norm_def] at h₁
  let w := A.step.re*B.z.re+d*A.step.im*B.z.im
  have hw : 0<w := add_pos (mul_pos hpos B.pos) (mul_pos (mul_pos hd him) B.other)
  have he : (A.back B).re*w=B.z.re^2+2*d*A.step.im^2 := by
    simp only [back,w,re_mul,re_star,im_star]
    linear_combination B.z.re^2*h₁+(d:ℤ)*A.step.im^2*B.norm_eq
  apply pos_of_mul_pos_left _ hw.le
  rw [he]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero B.pos.ne') (by positivity)

lemma Point.back_def : (A.back B).re=B.z.re-
    (d:ℤ)*A.z.im*(A.z.re*B.z.im-B.z.re*A.z.im) := by
  simp only [back,step,re_mul,re_star,im_star]
  linear_combination B.z.re*A.norm_eq

lemma Point.compare : (d:ℤ)*((A.z.re*B.z.im)^2-(B.z.re*A.z.im)^2)=
    2*(B.z.re^2-A.z.re^2) := by
  linear_combination B.z.re^2*A.norm_eq-A.z.re^2*B.norm_eq

lemma Point.back_le (h : A.z.re≤B.z.re) : (A.back B).re≤B.z.re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh := sub_nonneg.mpr (pow_le_pow_left₀ A.pos.le h 2)
  have h' := nonneg_of_mul_nonneg_right ((A.compare B).symm ▸
    (mul_nonneg (by norm_num : (0:ℤ)≤2) hh)) hd
  have he := (sq_le_sq₀ (mul_pos B.pos A.other).le (mul_pos A.pos B.other).le).mp
    (sub_nonneg.mp h')
  rw [back_def]
  exact sub_le_self _ (mul_nonneg (mul_pos hd A.other).le (sub_nonneg.mpr he))

lemma Point.back_lt (h : A.z.re<B.z.re) : (A.back B).re<B.z.re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh := sub_pos.mpr ((sq_lt_sq₀ A.pos.le B.pos.le).mpr h)
  have h' : 0<(A.z.re*B.z.im)^2-(B.z.re*A.z.im)^2 := by
    apply pos_of_mul_pos_right _ hd.le
    rw [A.compare B]
    exact mul_pos (by decide) hh
  have he := (sq_lt_sq₀ (mul_pos B.pos A.other).le (mul_pos A.pos B.other).le).mp
    (sub_pos.mp h')
  rw [back_def]
  exact sub_lt_self _ (mul_pos (mul_pos hd A.other) (sub_pos.mpr he))

lemma Point.same (h : A.z.re=B.z.re) : B.z=A.z := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh : B.z.im^2=A.z.im^2 := by
    apply mul_left_cancel₀ hd.ne'
    have h₁ := A.norm_eq
    rw [h] at h₁
    linarith only [h₁,B.norm_eq]
  ext
  · exact h.symm
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right
    (by have := A.other;have := B.other;omega)

def Minimal (A : Point d) := ∀ B : Point d, A.z.re ≤ B.z.re

lemma Point.down (hm : Minimal A) (hl : A.z.re<B.z.re) :
    ∃ C : Point d, C.z.re<B.z.re ∧ B.z=A.step*C.z := by
  let u := A.back B
  have h₁ : 0<u.re := A.back_pos B
  have h₂ : u.re<B.z.re := A.back_lt B hl
  have hz : B.z=A.step*u := (A.unit.mul_inv_cancel_left B.z).symm
  have hN : u.norm=2 := by rw [show u=star A.step*B.z from rfl,norm_mul,norm_conj,
    A.step_norm,B.hn,one_mul]
  have hi : u.im≠0 := by
    intro h
    rw [norm_def,h] at hN
    norm_num at hN
    rcases le_or_gt u.re 1 with hx|hx <;> nlinarith only [h₁,hx,hN]
  rcases lt_or_gt_of_ne hi with h|h
  · let C : Point d := ⟨star u,A.hd,by rw [re_star];exact h₁,by rw [im_star];exact neg_pos.mpr h,
        by rw [norm_conj,hN]⟩
    have he : (A.back C).re=B.z.re := by
      rw [hz]
      change (star A.step*star u).re=_
      rw [mul_comm,← star_mul,re_star]
    have hh : (A.back C).re≤u.re := A.back_le C (hm C)
    rw [he] at hh
    exact (not_le.mpr h₂ hh).elim
  exact ⟨⟨u,A.hd,h₁,h,hN⟩,h₂,hz⟩

lemma Point.orbit (A B : Point d) (hm : Minimal A) : ∃ n : ℕ, B.z=A.walk n := by
  rcases (hm B).eq_or_lt with he|hl
  · exact ⟨0,by rw [Nat.cast_zero,A.walk_zero];exact A.same B he⟩
  obtain ⟨C,hc,hh⟩ := A.down B hm hl
  obtain ⟨n,hn⟩ := Point.orbit A C hm
  exact ⟨n+1,by rw [Nat.cast_succ,add_comm,A.walk_add,A.rot_one,← hn,hh]⟩
termination_by B.z.re.toNat
decreasing_by have := C.pos;omega

lemma least (P : Point d) : ∃ A : Point d, Minimal A := by
  classical
  have h : ∃ n : ℕ, ∃ B : Point d, B.z.re.toNat=n := ⟨_,P,rfl⟩
  obtain ⟨A,ha⟩ := Nat.find_spec h
  refine ⟨A,fun B => ?_⟩
  have he := Nat.find_min' h (show ∃ C : Point d, C.z.re.toNat=B.z.re.toNat from ⟨B,rfl⟩)
  have := A.pos
  have := B.pos
  omega

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d x y u v : ℕ}

lemma from_quartic (ho : Odd d) (h : d*u^2+2=x^4) :
    ∃ P : Point d, P.z=⟨(x:ℤ)^2,u⟩ := by
  have hx : 1<x := by
    by_contra! he
    interval_cases x <;> norm_num at h <;> omega
  have hu : 0<u := by
    by_contra! he
    rw [show u=0 by omega] at h
    have hh := Nat.pow_le_pow_left (show 2≤x by omega) 4
    norm_num at h hh
    omega
  refine ⟨⟨⟨(x:ℤ)^2,u⟩,ho,by dsimp;positivity,by dsimp;positivity,?_⟩,rfl⟩
  rw [Zsqrtd.norm_def]
  have hh : (d:ℤ)*u^2+2=(x:ℤ)^4 := by exact_mod_cast h
  dsimp
  linear_combination -hh

lemma start_of_square (A B : Point d) (h : Minimal A) (hx : B.z.re=(x:ℤ)^2) :
    B.z=A.z := by
  obtain ⟨n,hn⟩ := A.orbit B h
  by_cases h0 : n=0
  · rw [hn,h0,Nat.cast_zero,A.walk_zero]
  exact (A.exclusion n (by omega) x (hn ▸ hx)).elim

/-- The case with first coefficient one of Yuan and Li, Theorem 1.4.
    The coefficient d need not be squarefree. -/
theorem unique (ho : Odd d) (h : d*u^2+2=x^4) (k : d*v^2+2=y^4) :
    x=y ∧ u=v := by
  obtain ⟨P,hP⟩ := from_quartic ho h
  obtain ⟨Q,hQ⟩ := from_quartic ho k
  obtain ⟨A,ha⟩ := least P
  have hp := start_of_square (x:=x) A P ha (by rw [hP])
  have hq := start_of_square (x:=y) A Q ha (by rw [hQ])
  have he := hp.trans hq.symm
  rw [hP,hQ] at he
  have h₁ : (x:ℤ)^2=(y:ℤ)^2 := congrArg Zsqrtd.re he
  have h₂ : (u:ℤ)=v := congrArg Zsqrtd.im he
  have hx := (sq_eq_sq_iff_eq_or_eq_neg.mp h₁)
  omega

end OddIndex

end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1.H1 := by
  intro d X Y u v _ hd _ _ hx hy
  exact (TwoLogs.OddIndex.unique hd hx hy).1
