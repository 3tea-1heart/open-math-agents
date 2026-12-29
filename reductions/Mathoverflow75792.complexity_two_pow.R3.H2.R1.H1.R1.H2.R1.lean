import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1

open Mathoverflow75792
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1 hiding H1 H2
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1 hiding H1 H2

-- Credit: @MonMothma1ABY. The offset estimates, multilinear residue
-- argument and product classification build on our earlier
-- branches (PR 395721 and PR 394886). All needed variants are proved below.
/-- When all three factors decompose into powers and a residual
product, it suffices to estimate the price after cancelling the binary power.
The small coefficient Q is constrained by both a congruence and a size bound. -/
def H1 : Prop :=
  ∀ n x r z a b t u S W m Q : ℕ, 465 ≤ n → n%2=1 → 730 ≤ z →
    0 < x → 0 < r → 0 < S → 0 < W →
    let i := complexity x
    let j := complexity r
    let f := (if S=1 then 0 else complexity S)
    let g := (if W=1 then 0 else complexity W)
    let e := f+g+complexity z
    let B := S*W*z
    let T := t+u
    let w := 2^b*3^u*W
    let R := (x+r*w)*z+1
    2 ≤ w → r^14 < 2^a*3^t*S → 730 ≤ r+2^a*3^t*S →
    S^256 ≤ 2^(127*f) → W^256 ≤ 2^(127*g) → z^256 ≤ 2^(127*complexity z) →
    2^b ∣ x*z+1 → R=2^(a+b)*Q → m+(a+b)=n → Q+3^T*B=2^m →
    Q^2 ≤ 2^(2*i+2*j+e)*3^(2*u) → R ≤ 2^(2*i+j+e)*3^u →
    480*2^n ≤ 481*(2^(a+b)*3^T*B) →
    127*j ≤ 2*a+25*t → (u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n) →
    (u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i)) →
    640*(i+j+Nat.sqrt n)+636+5*e ≤ 109*T →
    10*n+635*(i+j+Nat.sqrt n)+631 ≤ 10*(a+b)+124*T →
    10*n+1900*i+1910*j+1920*Nat.sqrt n+1898 ≤ 343*T+16*u →
    134*n+27220*i+28650*j+28800*Nat.sqrt n+28470 ≤ 5145*T →
    i+g+complexity z < complexity (x*z)+complexity (W*z) →
    i+j+e < complexity (R-1)+complexity B →
    2*n ≤ i+j+(2*(a+b)+3*T+e)+Nat.sqrt n

/-- The other possibility has a third efficient sum. Its larger summand v
is an optimal product. Each possible position gives a cubic polynomial
with the same leading product and the same price. -/
def H2 : Prop :=
  ∀ n x r p v b c d : ℕ, 187 ≤ n → n%2=1 →
    0 < x → 0 < r → 0 < p → 0 < v → 0 < b → 0 < c → 0 < d → ¬3 ∣ d →
    730 ≤ p+v → p^14 < v → 14*complexity p < complexity v →
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i+complexity j=complexity v) →
    2^(127*(complexity p+complexity v)) < (p+v)^256 →
    (((1+(x+(r+(p+v)*b)*c)*d=2^n ∨ 1+(x+(r+c)*((p+v)*b))*d=2^n) ∧
       730 ≤ d ∧ d^256 ≤ 2^(127*complexity d)) ∨
      (1+(x+(r+b)*c)*((p+v)*d)=2^n ∧ ¬3 ∣ p+v ∧ ((p+v)%8=1 ∨ (p+v)%8=7))) →
    (n=187 → v*b*c*d ≠ 238*3^113) → 288*2^n ≤ 289*(v*b*c*d) →
    485*(complexity x+complexity r+complexity p+Nat.sqrt n+1) ≤ 52*n+7 →
    2*n ≤ complexity x+complexity r+complexity p+
      (complexity v+(if b=1 then 0 else complexity b)+
        (if c=1 then 0 else complexity c)+(if d=1 then 0 else complexity d))+Nat.sqrt n

/- The initial price estimates and decomposition apply to all three possible
locations of a sum. An empty product has value one and costs zero. -/
lemma plus_one {x a : ℕ} (hx : Reachable x a) : x+1 ≤ 2^a := by
  obtain ⟨_,_,_,ha⟩ := hx.dec
  change x < 2^a
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply lt_of_le_of_lt (cube_bound hx)
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

lemma power_ratio {X Y r p q d : ℕ} (h : X*r ≤ Y*p) (hx : 0 < X)
    (hp : Y^d ≤ q*X^d) : r^d ≤ q*p^d := by
  have hpow := Nat.pow_le_pow_left h d
  rw [mul_pow X,mul_pow Y] at hpow
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hx d)
  rw [← mul_assoc,Nat.mul_comm (X^d) q]
  exact hpow.trans (Nat.mul_le_mul_right _ hp)

-- Five copies of the 256th power reduce the rounding loss.
lemma charge_at {n a c d t e P B j : ℕ} (h2 : (2^n)^1280 ≤ 2^j*P^1280)
    (hp : 2^d*3^t*B=P) (hc : 2*d+3*t+e ≤ c)
    (hb : B^256 ≤ 2^(127*e)) (hs : a+c+Nat.sqrt n < 2*n) :
    640*(a+Nat.sqrt n)+640+5*e ≤ 109*t+j ∧
    10*n+635*(a+Nat.sqrt n)+635 ≤ 10*d+124*t+j := by
  have ht : (3^t)^1280 ≤ (2:ℕ)^(2029*t) := by
    rw [← pow_mul,mul_comm t,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have hb' : B^1280 ≤ 2^(635*e) := by
    have h5 := Nat.pow_le_pow_left hb 5
    rw [← pow_mul,← pow_mul,show 127*e*5=635*e by omega,show (256:ℕ)*5=1280 by decide] at h5
    exact h5
  have hh : P^1280 ≤ 2^(d*1280+2029*t+635*e) := by
    rw [← hp,mul_pow,mul_pow,← pow_mul 2,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hb'
  have hm := h2.trans (Nat.mul_le_mul_left _ hh)
  rw [← pow_mul,← pow_add] at hm
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hm
  omega

lemma charge_more {n a c d t e P B : ℕ} (h : 200*2^n ≤ 201*P)
    (hp : 2^d*3^t*B=P) (hc : 2*d+3*t+e ≤ c)
    (hb : B^256 ≤ 2^(127*e)) (hs : a+c+Nat.sqrt n < 2*n) :
    640*(a+Nat.sqrt n)+629+5*e < 109*t := by
  have h2 := power_ratio h (by decide) (by decide +kernel : (201:ℕ)^1280 ≤ 2^10*200^1280)
  have := charge_at h2 hp hc hb hs
  omega

lemma reduced_size {B e : ℕ} (hb : B^256 ≤ 2^(127*e)) : B^2 ≤ 2^e := by
  apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
  rw [← pow_mul,← pow_mul]
  exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma ternary_size (t : ℕ) : ((3:ℕ)^t)^5 ≤ 2^(8*t) := by
  rw [← pow_mul,mul_comm t,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

-- Allow an empty cofactor when a factor itself ends in addition.
theorem exterior {w j : ℕ} (hw : Reachable w j) (hj : complexity w = j) (h2 : 2 ≤ w) :
    (∃ b s B f : ℕ, 2^b*3^s*B=w ∧ 2*b+3*s+f ≤ j ∧
      (Reachable B f ∨ B=1 ∧ f=0) ∧ B^256 ≤ 2^(127*f)) ∨
    (∃ p q z a c e : ℕ, p ≤ q ∧ 730 ≤ p+q ∧ (p+q)*z=w ∧ a+c+e ≤ j ∧
      Reachable p a ∧ Reachable q c ∧ (Reachable z e ∨ z=1 ∧ e=0) ∧
      2^(127*(a+c)) < (p+q)^256) := by
  cases hw with
  | one => omega
  | @mul x y i l hx hy =>
    obtain ⟨_,_,hx1,hi⟩ := hx.dec
    obtain ⟨_,_,hy1,hl⟩ := hy.dec
    have hx2 : 2 ≤ x := by
      by_contra! h
      rw [show x=1 by omega,one_mul] at hj
      have := hy.complexity_le
      omega
    have hy2 : 2 ≤ y := by
      by_contra! h
      rw [show y=1 by omega,mul_one] at hj
      have := hx.complexity_le
      omega
    rcases split_with_cost hx hy hx2 hy2 with hs|⟨p,q,z,a,c,e,h1,h2,_,h3,h4,h5,h6,h7,h8⟩
    · exact .inl hs
    exact .inr ⟨p,q,z,a,c,e,h1,h2,h3,h4,h5,h6,.inl h7,h8⟩
  | @add x y i l hx hy =>
    by_cases h : (x+y)^256 ≤ 2^(127*(i+l))
    · exact .inl ⟨0,0,x+y,i+l,by simp,by simp,.inl (hx.add hy),h⟩
    by_cases hs : 5 ≤ x+y
    · right
      rcases le_total x y with he|he
      · exact ⟨x,y,1,i,l,0,he,near_floor hx hy he hs (by omega),by simp,le_rfl,
          hx,hy,.inr ⟨rfl,rfl⟩,by omega⟩
      rw [add_comm x y,add_comm i l] at h ⊢
      exact ⟨y,x,1,l,i,0,he,near_floor hy hx he (by omega) (by omega),by simp,le_rfl,
        hy,hx,.inr ⟨rfl,rfl⟩,by omega⟩
    rcases smooth_or_sum (hx.add hy) Reachable.one with
      ⟨b,s,B,f,h1,h2,hb,h3⟩|⟨p,q,z,a,c,e,_,h730,hz,he,_⟩
    · exact .inl ⟨b,s,B,f,h1,h2,hb,h3⟩
    have hh : p+q ≤ (p+q)*z := by simpa using Nat.mul_le_mul_left (p+q) hz
    omega

lemma split_any {w j : ℕ} (hw : Reachable w j ∨ w=1 ∧ j=0) :
    (∃ b s B f : ℕ, 2^b*3^s*B=w ∧ 2*b+3*s+f ≤ j ∧ B^256 ≤ 2^(127*f)) ∨
    (∃ p q z a c e : ℕ, p ≤ q ∧ 730 ≤ p+q ∧ (p+q)*z=w ∧ a+c+e ≤ j ∧
      Reachable p a ∧ Reachable q c ∧ (Reachable z e ∨ z=1 ∧ e=0) ∧
      2^(127*(a+c)) < (p+q)^256) := by
  by_cases h1 : w=1
  · exact .inl ⟨0,0,1,0,by simp [h1],by simp,by decide⟩
  have hr := hw.resolve_right (by omega)
  obtain ⟨_,_,hw1,_⟩ := hr.dec
  have h2 : 2 ≤ w := by omega
  have hc := hr.complexity_le
  rcases exterior (Reachable.complexity (show 0 < w by omega)) rfl h2 with
    ⟨b,s,B,f,he,hi,_,hh⟩|⟨p,q,z,a,c,e,hpq,hd,he,hi,hs⟩
  · exact .inl ⟨b,s,B,f,he,hi.trans hc,hh⟩
  exact .inr ⟨p,q,z,a,c,e,hpq,hd,he,hi.trans hc,hs⟩

lemma power_split {y w k l : ℕ} (h : 3^(k+l) ∣ y*w) : 3^k ∣ y ∨ 3^(l+1) ∣ w := by
  by_cases hw : 3 ∣ w
  · induction l generalizing w with
    | zero => exact .inr hw
    | succ j ih =>
      obtain ⟨z,rfl⟩ := hw
      rw [show k+j.succ=k+j+1 by omega,pow_succ',mul_left_comm y] at h
      have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h
      by_cases hz : 3 ∣ z
      · rcases ih hd hz with hy|hz'
        · exact .inl hy
        right
        rw [pow_succ' 3 (j+1)]
        exact Nat.mul_dvd_mul_left _ hz'
      have hz' := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hz
      exact .inl ((pow_dvd_pow _ (by omega : k ≤ k+j)).trans
        ((hz'.pow_left _).dvd_of_dvd_mul_right hd))
  have hc := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hw
  exact .inl ((pow_dvd_pow _ (by omega : k ≤ k+l)).trans
    ((hc.pow_left _).dvd_of_dvd_mul_right h))

lemma ratio_log {P c l f : ℕ} (h : P^3 ≤ 3^c) (h3 : 3^l ≤ 2^f) :
    P^(3*l) ≤ 2^(f*c) := by
  have hp := Nat.pow_le_pow_left h l
  rw [← pow_mul,← pow_mul,Nat.mul_comm c,pow_mul 3] at hp
  rw [pow_mul 2]
  exact hp.trans (Nat.pow_le_pow_left h3 c)

lemma offset_budget {X Y p c n z k : ℕ} (h : X*(2^n) ≤ Y*p) (hx : 0 < X)
    (hp : Y^918 ≤ 2^k*X^918) (hc : p^3 ≤ 3^c)
    (hs : z+c+Nat.sqrt n < 2*n) : 485*(z+Nat.sqrt n+1) ≤ 52*n+k := by
  have ht := power_ratio h hx hp
  have hh := ratio_log hc (by decide +kernel : (3:ℕ)^306 ≤ 2^485)
  rw [show (3:ℕ)*306=918 by decide] at hh
  have hl := ht.trans (Nat.mul_le_mul_left _ hh)
  rw [← pow_mul,← pow_add] at hl
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
  omega

lemma double_budget {n a i p : ℕ} (hp : p^3 ≤ 3^i)
    (h : 200*(2^n) ≤ 201*p) (hs : a+i+Nat.sqrt n < 2*n) :
    485*(a+Nat.sqrt n+1) ≤ 52*n+7 :=
  offset_budget h (by decide) (by decide +kernel) hp hs

lemma unit_offset {x i : ℕ} (hx : Reachable x i) (hi : i ≤ 1) : x ≤ 1 := by
  have := (plus_one hx).trans (Nat.pow_le_pow_right (by decide) hi)
  omega

lemma unit_cube {x i : ℕ} (hx : Reachable x i ∨ x=1 ∧ i=0) : x^3 ≤ 3^i := by
  rcases hx with h|⟨rfl,rfl⟩
  · exact cube_bound h
  decide

lemma unit_pos {x i : ℕ} (hx : Reachable x i ∨ x=1 ∧ i=0) : 0 < x := by
  rcases hx with h|⟨rfl,rfl⟩
  · obtain ⟨_,_,h',_⟩ := h.dec
    omega
  decide

lemma empty_reach {q : ℕ} (hq : 0 < q) :
    Reachable q (if q=1 then 0 else complexity q) ∨
      q=1 ∧ (if q=1 then 0 else complexity q)=0 := by
  by_cases h : q=1
  · exact .inr ⟨h,if_pos h⟩
  rw [if_neg h]
  exact .inl (Reachable.complexity hq)

lemma empty_min {q c : ℕ} (h : Reachable q c ∨ q=1 ∧ c=0) :
    (if q=1 then 0 else complexity q) ≤ c := by
  rcases h with h|⟨rfl,rfl⟩
  · split
    · omega
    exact h.complexity_le
  simp

lemma empty_pow {q : ℕ} (h : 0 < q) (r : ℕ) :
    Reachable (q^r) (q*r) ∨ q^r=1 ∧ q*r=0 := by
  by_cases hr : r=0
  · right; simp [hr]
  exact .inl (Reachable.pow _ _ h (by omega))

theorem priced_split {w : ℕ} (hw : 2 ≤ w) :
    (∃ b s B : ℕ, 0 < B ∧ 2^b*3^s*B=w ∧
      2*b+3*s+(if B=1 then 0 else complexity B)=complexity w ∧
      B^256 ≤ 2^(127*(if B=1 then 0 else complexity B))) ∨
    (∃ p v u : ℕ, 0 < p ∧ 0 < v ∧ 0 < u ∧ 730 ≤ p+v ∧
      p^14 < v ∧ 14*complexity p < complexity v ∧
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i + complexity j=complexity v) ∧
      2^(127*(complexity p+complexity v)) < (p+v)^256 ∧
      w=(p+v)*u ∧ complexity w=
        complexity p+complexity v+(if u=1 then 0 else complexity u)) := by
  have h1 : w ≠ 1 := by omega
  rcases exterior (Reachable.complexity (by omega : 0 < w)) rfl hw with
    ⟨b,s,B,f,he,hc,hr,hb⟩|⟨x,y,u,a,c,e,hxy,h730,he,hc,hx,hy,hu,hhigh⟩
  · have hp := unit_pos hr
    have hcost := empty_min (pack (pack (empty_pow (by decide : 0 < 2) b)
      (empty_pow (by decide : 0 < 3) s)) (empty_reach hp))
    rw [he,if_neg h1] at hcost
    have hm := empty_min hr
    have hf : (if B=1 then 0 else complexity B) = f := by omega
    exact .inl ⟨b,s,B,hp,he,by omega,by rw [hf]; exact hb⟩
  obtain ⟨p,i,j,g,k,l,hi,hij,hpij,he',hc',hp,hi',hj'⟩ :=
    end_product hy hx hxy h730 hhigh
  obtain ⟨_,_,hp1,_⟩ := hp.dec
  have hpi : 0 < p := by omega
  have hv := Nat.mul_pos (show 0 < i by omega) (show 0 < j by omega)
  have hu1 := unit_pos hu
  have hu2 := empty_min hu
  have hw' : w=(p+i*j)*u := by rw [he',he]
  have hcost := empty_min (pack (.inl ((Reachable.complexity hpi).add
    (Reachable.complexity hv))) (empty_reach hu1))
  rw [← hw',if_neg h1] at hcost
  have hvg := (hi'.mul hj').complexity_le
  have hvi := ((Reachable.complexity (show 0 < i by omega)).mul
    (Reachable.complexity (show 0 < j by omega))).complexity_le
  have hpg := hp.complexity_le
  have hik := hi'.complexity_le
  have hjl := hj'.complexity_le
  have hsum : 2^(127*(complexity p+complexity (i*j))) < (p+i*j)^256 := by
    rw [he']
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hhigh
  have h730' : 730 ≤ p+i*j := by omega
  obtain ⟨hprice,hsmall⟩ := inner_small (Reachable.complexity hpi)
    (Reachable.complexity hv) hpij h730' hsum
  exact .inr ⟨p,i*j,u,hpi,hv,hu1,h730',hsmall,hprice,
    ⟨i,j,hi,hij,rfl,by omega⟩,hsum,hw',by omega⟩

lemma offset_small {x y j : ℕ} (hx : 0 < x) (hd : 730 ≤ x+y) (hj : 14 ≤ j)
    (hs : x^j < y) : 729*x ≤ y := by
  by_cases h1 : x=1
  · omega
  have h13 := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 2 ≤ x by omega) 13)
  rw [← pow_succ, show (13:ℕ)+1=14 by decide] at h13
  have hg := (Nat.pow_le_pow_right hx hj).trans_lt hs
  omega

lemma shorten {a b z : ℕ} (ha : 0 < a) (hd : 730 ≤ a+b) (hab : a^14 < b) :
    729*((a+b)*z) ≤ 730*(b*z) := by
  have h := Nat.mul_le_mul_right z (offset_small ha hd (by decide) hab)
  rw [mul_assoc] at h
  rw [add_mul]
  omega

-- Two successive small addends with a nonunit between them.
lemma near_product {x r s w z n : ℕ} (hx : 0 < x) (hr : 0 < r)
    (hd : 730 ≤ r+s) (hw : 2 ≤ w) (hz : 730 ≤ z)
    (hs : r^14 < s) (hy : x^17 < (r+s)*w) (h : (x+(r+s)*w)*z+1=2^n) :
    480*2^n ≤ 481*(s*w*z) := by
  have ht : 1458*(x*z+1) ≤ (r+s)*w*z := by
    by_cases he : x=1
    · subst x
      have hm := Nat.mul_le_mul_right z (Nat.mul_le_mul hd hw)
      rw [one_mul]
      omega
    have h16 := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 2 ≤ x by omega) 16)
    rw [← pow_succ, show (16:ℕ)+1=17 by decide] at h16
    have hm := Nat.mul_le_mul_right z (show 1458*(x+1) ≤ (r+s)*w by omega)
    rw [mul_assoc 1458,add_mul x,one_mul] at hm
    omega
  have hu := shorten (z:=w*z) hr hd hs
  rw [← mul_assoc (r+s),← mul_assoc s] at hu
  rw [add_mul x] at h
  omega

/- First case. Write s = 2^a 3^t S and w = 2^b 3^u W. The leading
term s*w*z differs from 2^n by R = 1+(x+r*w)*z. Use its magnitude
and its residue, then divide both sides by 2^(a+b) and repeat. -/

-- The binary divisor of the remainder controls the total height.
lemma strong_height {i j n d T u e R B : ℕ}
    (hn : 393 ≤ n) (hi : 1 ≤ i)
    (h2 : 2^n ≤ 2*(2^d*3^T*B))
    (hr : 0 < R) (hd : 2^d ∣ R)
    (ha : R ≤ 2^(2*i+j+e)*3^u)
    (hb : B^256 ≤ 2^(127*e))
    (hc : 640*(i+j+Nat.sqrt n)+640+5*e ≤ 109*T+4)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n) :
    10*n+1900*i+1910*j+1920*Nat.sqrt n+1898 ≤ 343*T+16*u ∧
    134*n+27220*i+28650*j+28800*Nat.sqrt n+28470 ≤ 5145*T := by
  have h1 := (Nat.le_of_dvd hr hd).trans ha
  have hh : 2^n ≤ 2^(1+2*i+j+e)*3^(T+u)*B := by
    calc
      _ ≤ 2*(2^d*3^T*B) := h2
      _ ≤ 2*(2^(2*i+j+e)*3^u*3^T*B) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))
      _ = _ := by rw [show 1+2*i+j+e=1+(2*i+j+e) by omega,pow_add 2 1,pow_add 3]; ring
  have hh2 := Nat.pow_le_pow_left hh 2
  rw [mul_pow,mul_pow,← pow_mul 2,← pow_mul 3,← pow_mul 2] at hh2
  have hh' := hh2.trans (Nat.mul_le_mul_left _ (reduced_size hb))
  rw [mul_right_comm,← pow_add] at hh'
  have h5 := Nat.pow_le_pow_left hh' 5
  rw [mul_pow,← pow_mul 2,← pow_mul 2] at h5
  have h5' := h5.trans (Nat.mul_le_mul_left _ (ternary_size _))
  rw [← pow_add] at h5'
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h5'
  have hu' : 15*u ≤ n+80*i := by omega
  omega

lemma inside_price {r s j a t S f : ℕ} (hr : 0 < r)
    (hd : 730 ≤ r+s) (hsmall : r^14 < s)
    (hs : 2^a*3^t*S=s) (hh : S^256 ≤ 2^(127*f))
    (hf : 2^(127*(j+(2*a+3*t+f))) < (r+s)^256) :
    127*j ≤ 2*a+25*t := by
  have hratio := offset_small hr hd (by decide) hsmall
  have h := power_ratio (show 729*(r+s) ≤ 730*s by omega)
    (by decide) (by decide +kernel : (730:ℕ)^256 ≤ 2*729^256)
  have ht : (3^t)^256 ≤ (2:ℕ)^(406*t) := by
    rw [← pow_mul,mul_comm t,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have hl : 2^(127*(j+(2*a+3*t+f))) < 2^(1+(a*256+406*t+127*f)) := by
    calc
      _ < (r+s)^256 := hf
      _ ≤ 2*s^256 := h
      _ = 2*((2^a)^256*(3^t)^256*S^256) := by rw [← hs,mul_pow,mul_pow]
      _ ≤ 2*((2^a)^256*2^(406*t)*2^(127*f)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hh)
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add,pow_add 2 1,pow_one]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl
  omega

lemma binary_remainder {x r s w z S W n a b t u : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hz : 0 < z)
    (he : (x+(r+s)*w)*z+1=2^n)
    (hs' : 2^a*3^t*S=s) (hw' : 2^b*3^u*W=w) :
    2^b ∣ x*z+1 ∧ 2^(a+b) ∣ (x+r*w)*z+1 ∧
    (x+r*w)*z+1+s*w*z=2^n ∧ 2^(a+b)*3^(t+u)*(S*W*z)=s*w*z := by
  have hv : (x+r*w)*z+1+s*w*z=2^n := by rw [← he]; ring
  have hh : 2^(a+b)*3^(t+u)*(S*W*z)=s*w*z := by rw [← hs',← hw',pow_add,pow_add]; ring
  have hp : 0 < 3^(t+u)*(S*W*z) := by
    rw [mul_assoc] at hh
    exact Nat.pos_of_mul_pos_left (hh.symm ▸ Nat.mul_pos (Nat.mul_pos hs hw) hz)
  have hab : a+b ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_assoc] at hh
    exact (Nat.le_mul_of_pos_right _ hp).trans (by omega)
  refine ⟨?_,?_,hv,hh⟩
  · have hd : 2^b ∣ (r+s)*w*z := by rw [← hw']; exact ⟨3^u*W*(r+s)*z,by ring⟩
    apply (Nat.dvd_add_iff_left hd).mpr
    rw [show x*z+1+(r+s)*w*z=2^n by rw [← he]; ring]
    exact pow_dvd_pow _ (by omega)
  have hd : 2^(a+b) ∣ s*w*z := ⟨3^(t+u)*(S*W*z),by rw [← hh,mul_assoc]⟩
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [hv]
  exact pow_dvd_pow _ hab

lemma absolute_remainder {x r w z S W i j b u e : ℕ}
    (hx : Reachable x i) (hr : Reachable r j)
    (hS : 0 < S) (hw : 0 < w) (hz : 0 < z)
    (hw' : 2^b*3^u*W=w) (hb : 2^b ∣ x*z+1)
    (hB : (S*W*z)^256 ≤ 2^(127*e)) :
    (x+r*w)*z+1 ≤ 2^(2*i+j+e)*3^u := by
  have hb' : 2^b ≤ 2^i*z := by
    have h1 := Nat.le_of_dvd (by omega) hb
    have h2 := Nat.mul_le_mul_right z (plus_one hx)
    rw [add_mul,one_mul] at h2
    omega
  have hz' : W*z ≤ S*W*z := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hS)
  have hp : 0 < W := by
    by_contra! h0
    rw [show W=0 by omega,mul_zero] at hw'
    omega
  have hz2 := (Nat.le_mul_of_pos_left _ hp).trans hz'
  have h1 : (x+r*w)*z+1 ≤ (x+r+1)*(w*z) := by
    have ha := Nat.mul_le_mul_right z (Nat.le_mul_of_pos_right x hw)
    have h2 := Nat.mul_pos hw hz
    rw [← mul_assoc,add_mul (x+r),one_mul,add_mul x,add_mul x,add_mul,add_mul (x*w)]
    omega
  calc
    _ ≤ 2^(i+j)*(w*z) := h1.trans (Nat.mul_le_mul_right _ (plus_one (hx.add hr)))
    _ = 2^(i+j)*(2^b*(W*z))*3^u := by rw [← hw']; ring
    _ ≤ 2^(i+j)*(2^i*(S*W*z)*(S*W*z))*3^u := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hb'.trans (Nat.mul_le_mul_left _ hz2)) hz'))
    _ = 2^(2*i+j)*(S*W*z)^2*3^u := by rw [show 2*i+j=i+j+i by omega,pow_add]; ring
    _ ≤ _ := by
      rw [pow_add 2 (2*i+j)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (reduced_size hB))

-- A cheap representation forces many threes in the larger inside summand.
lemma cut_length {i j n t u e : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : 20 ≤ e) (hc : 640*(i+j+Nat.sqrt n)+640+5*e ≤ 109*(t+u)+4)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n) :
    let K := (640*(Nat.sqrt n+3)+204)/109
    let V := max 17 ((n-20)/15)
    K ≤ t+u ∧ (V < K → K-V-1+(i+j+3)/3 ≤ t) := by
  dsimp only
  have h0 : (640*(Nat.sqrt n+3)+204)/109 ≤ t+u := by omega
  by_cases h : i+j=2
  · rw [h,show (2+3)/3=(1:ℕ) by decide]
    omega
  omega

lemma small_remainder {x r s w z n i j k t : ℕ}
    (hx : Reachable x i) (hr : Reachable r j) (hs : 0 < s)
    (hw : 0 < w) (hz : 0 < z) (h : (x+(r+s)*w)*z+1=2^n)
    (hdiv : 3^t ∣ s) (ht : k+(i+j+3)/3 ≤ t) :
    ((x+r*w)*z+1)*3^k ≤ 2^n := by
  have h1 : x+r+1 ≤ 3^((i+j+3)/3) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul]
    exact (cube_bound ((hx.add hr).add .one)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : (x+r*w)*z+1 ≤ (x+r+1)*(w*z) := by
    have ha := Nat.mul_le_mul_right z (Nat.le_mul_of_pos_right x hw)
    have hb := Nat.mul_pos hw hz
    rw [← mul_assoc,add_mul (x+r),one_mul,add_mul x,add_mul x,add_mul,add_mul (x*w)]
    omega
  have h3 : 3^(k+(i+j+3)/3) ≤ s :=
    (Nat.pow_le_pow_right (by decide) ht).trans (Nat.le_of_dvd hs hdiv)
  calc
    _ ≤ 3^((i+j+3)/3)*(w*z)*3^k :=
      Nat.mul_le_mul_right _ (h2.trans (Nat.mul_le_mul_right _ h1))
    _ = 3^(k+(i+j+3)/3)*(w*z) := by rw [pow_add]; ring
    _ ≤ s*(w*z) := Nat.mul_le_mul_right _ h3
    _ ≤ 2^n := by rw [← h,add_mul r,add_mul x,add_mul (r*w),← mul_assoc]; omega

set_option maxRecDepth 6000 in
lemma high_window {n : ℕ} (hn : 143 ≤ n) (ho : n%2=1) (hn' : n ≤ 375) :
    let K := (640*(Nat.sqrt n+3)+204)/109
    let V := max 17 ((n-20)/15)
    V < K ∧ 2^n < 2^n%3^K * 3^(K-V-1) := by
  have h : ∀ i : Fin 117,
      let m := 143+2*i.val
      let K := (640*(Nat.sqrt m+3)+204)/109
      let V := max 17 ((m-20)/15)
      V < K ∧ 2^m < 2^m%3^K * 3^(K-V-1) := by decide +kernel
  have hh := h ⟨(n-143)/2,by omega⟩
  dsimp only at hh
  rw [show 143+2*((n-143)/2)=n by omega] at hh
  exact hh

theorem outer_limit {x r s w z n a b t W e : ℕ}
    (hx : Reachable x a) (hr : 0 < r) (hs : 0 < s) (hw : 0 < w)
    (ho : complexity (x+(r+s)*w) = a+(complexity r+complexity s+complexity w))
    (hnc : ∀ u : ℕ, 18 ≤ u → 3^u ∣ (r+s)*w → x^10 < 2^u → 2^n ≤ 2^(15*u)*z^2 →
      complexity (x+(r+s)*w) ≠ a+(3*u+
      (if (x+(r+s)*w)/3^u=1 then 0 else complexity ((x+(r+s)*w)/3^u))))
    (he : 2^b*3^t*W=w) (hc : 2*b+3*t+e ≤ complexity w)
    (hW : Reachable W e ∨ W=1 ∧ e=0) :
    t ≤ 17 ∨ 3*t ≤ 16*a ∨ 2^(15*t)*z^2 < 2^n := by
  by_contra! h
  obtain ⟨h1,h2,h3⟩ := h
  have hh : x^10 < 2^t := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      (x^10)^3 = (x^3)^10 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (3^a)^10 := Nat.pow_le_pow_left (cube_bound hx) _
      _ = (3^10)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a]
      _ ≤ (2^16)^a := Nat.pow_le_pow_left (by decide) _
      _ < (2^t)^3 := by
        rw [← pow_mul, ← pow_mul]
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have hdiv : 3^t ∣ (r+s)*w := ⟨(r+s)*2^b*W,by rw [← he]; ring⟩
  have he' : 2^b*3^t*((r+s)*W)=(r+s)*w := by rw [← he]; ring
  have hp := pack (.inl ((Reachable.complexity hr).add (Reachable.complexity hs))) hW
  have hcost := shift_cost hx (by omega : 18 ≤ t) (by positivity) hh ho he' (by omega) hp
  apply hnc t (by omega) hdiv hh h3
  exact ho.trans (congrArg (a+·) hcost)

lemma outer_residue {x r s w z n u i : ℕ} (hx : Reachable x i)
    (hz : 730 ≤ z) (h : (x+(r+s)*w)*z+1=2^n) (hdiv : 3^u ∣ w)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 2^(15*u)*z^2 < 2^n) :
    (u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n) ∧
    (u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i)) := by
  rcases hu with h1|h1|h1
  · exact ⟨.inl h1,.inl h1⟩
  · exact ⟨.inr (.inl h1),.inr (.inl h1)⟩
  have hz2 := (show (2:ℕ)^19 ≤ 730^2 by decide).trans (Nat.pow_le_pow_left hz 2)
  have h2 := (Nat.mul_le_mul_left _ hz2).trans_lt h1
  rw [← pow_add] at h2
  have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 : 2^n%3^u ≤ 2^i*z := by
    have hd := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv (r+s)) z
    rw [← show x*z+1+(r+s)*w*z=2^n by rw [← h]; ring,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
    have hh := Nat.mul_le_mul_right z (plus_one hx)
    rw [add_mul,one_mul] at hh
    exact (Nat.mod_le _ _).trans (by omega)
  refine ⟨.inr (.inr (by omega)),.inr (.inr ?_)⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4 2))
  rw [mul_pow,← pow_mul,Nat.mul_comm i 2,pow_add 2 n,mul_comm (2^n),mul_assoc,mul_comm (z^2)]
  exact Nat.mul_lt_mul_of_pos_left h1 (by positivity)

lemma terminal_shift {i u n : ℕ} (hn : 455 ≤ n) (hm : n ≤ 463) (ho : n%2=1)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n)
    (he : u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i)) :
    u ≤ 25 ∨ 3*u ≤ 16*i ∨ (4 ≤ i ∧ u ≤ 29) := by
  by_contra! h
  have hu' : 26 ≤ u ∧ u ≤ 29 ∧ i ≤ 3 := by omega
  have tab : ∀ v : Fin 5, ∀ j : Fin 4,
      let N := 455+2*v.val
      let U := 26+j.val
      2^(N+2*3) ≤ (2^N%3^U)^2*2^(15*U) := by decide +kernel
  have hh := tab ⟨(n-455)/2,by omega⟩ ⟨u-26,by omega⟩
  dsimp only at hh
  rw [show 455+2*((n-455)/2)=n by omega,show 26+(u-26)=u by omega] at hh
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+2*i ≤ n+2*3 by omega)
  omega

lemma remove_binary {x r s w z n i j a b t u S W e : ℕ}
    (hx : Reachable x i) (hr : Reachable r j) (hz : 0 < z)
    (hS : 0 < S) (hs : 0 < s) (hw : 0 < w)
    (h : (x+(r+s)*w)*z+1=2^n) (hs' : 2^a*3^t*S=s) (hw' : 2^b*3^u*W=w)
    (hB : (S*W*z)^256 ≤ 2^(127*e)) :
    ∃ m Q : ℕ, m+(a+b)=n ∧ (x+r*w)*z+1=2^(a+b)*Q ∧
      Q+3^(t+u)*(S*W*z)=2^m ∧ Q^2 ≤ 2^(2*i+2*j+e)*3^(2*u) := by
  obtain ⟨_,⟨Q,hQ⟩,hv,hmain⟩ := binary_remainder hs hw hz h hs' hw'
  have hq : 0 < Q := Nat.pos_of_mul_pos_left (by rw [← hQ]; omega : 0 < 2^(a+b)*Q)
  have hab : a+b ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_right _ hq).trans (by omega)
  refine ⟨n-(a+b),Q,Nat.sub_add_cancel hab,hQ,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(a+b))
    rw [mul_add,← hQ,← mul_assoc (2^(a+b)),hmain,hv,← pow_add,Nat.add_sub_of_le hab]
  have h1 : (x+r*w)*z+1 ≤ (x+r+1)*(w*z) := by
    have ha := Nat.mul_le_mul_right z (Nat.le_mul_of_pos_right x hw)
    have h2 := Nat.mul_pos hw hz
    rw [← mul_assoc,add_mul (x+r),one_mul,add_mul x,add_mul x,add_mul,add_mul (x*w)]
    omega
  have h2 : Q ≤ 2^(i+j)*3^u*(S*W*z) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(a+b))
    rw [← hQ]
    calc
      _ ≤ 2^(i+j)*(w*z) := h1.trans (Nat.mul_le_mul_right _ (plus_one (hx.add hr)))
      _ = 2^b*(2^(i+j)*3^u*(W*z)) := by rw [← hw']; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hS)))
  have hh := Nat.pow_le_pow_left h2 2
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show (i+j)*2=2*i+2*j by omega,
    Nat.mul_comm u 2] at hh
  rw [pow_add 2 (2*i+2*j),mul_right_comm (2^(2*i+2*j))]
  exact hh.trans (Nat.mul_le_mul_left _ (reduced_size hB))

-- In each finite range, not reaching the next required ternary exponent
-- would make the binary quotient smaller than its own reduced residue.
lemma next_height {i j n t u e g V L E : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hg : g ≤ Nat.sqrt n) (hv : 25 ≤ V) (hvL : V < L)
    (hl : 109*L ≤ 640*(g+3)+5*E+89) (hE : E ≤ 400)
    (hc : 640*(i+j+Nat.sqrt n)+640+5*e ≤ 109*(t+u)+4)
    (hu : u ≤ V ∨ 3*u ≤ 16*i ∨ (4 ≤ i ∧ u ≤ 29)) :
    (L ≤ t+u ∧ L-V-1+(i+j+3)/3 ≤ t) ∨
      ((2*i+2*j+e ≤ E ∧ u ≤ V) ∨ (2*i+2*j+e+16 ≤ E ∧ u ≤ V+4)) := by
  by_cases hi2 : i+j=2
  · rw [hi2,show (2+3)/3=(1:ℕ) by decide]
    omega
  omega

lemma raise_threshold {i j n t u e g V K L E M m Q B : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hg : g ≤ Nat.sqrt n) (hv : 25 ≤ V) (hvL : V < L)
    (hl : 109*L ≤ 640*(g+3)+5*E+89) (hE : E ≤ 400)
    (hc : 640*(i+j+Nat.sqrt n)+640+5*e ≤ 109*(t+u)+4)
    (hu : u ≤ V ∨ 3*u ≤ 16*i ∨ (4 ≤ i ∧ u ≤ 29))
    (hB : 730 ≤ B) (hm : m ≤ M)
    (he : Q+3^(t+u)*B=2^m) (hQ : Q^2 ≤ 2^(2*i+2*j+e)*3^(2*u))
    (hk : K ≤ t+u)
    (hcheck : ∀ x : Fin (M+1), 3^K*730 ≤ 2^x.val →
      2^E*3^(2*V) < (2^x.val%3^K)^2) :
    L ≤ t+u ∧ L-V-1+(i+j+3)/3 ≤ t := by
  rcases next_height hi hj hg hv hvL hl hE hc hu with h|hbad
  · exact h
  have h3 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hk) hB
  have h4 : 2^m%3^K ≤ Q := by
    have hd := dvd_mul_of_dvd_left (pow_dvd_pow 3 hk) B
    rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
    exact Nat.mod_le _ _
  have hp := Nat.pow_le_pow_left h4 2
  have ha := hcheck ⟨m,by omega⟩ (by dsimp only; omega)
  apply False.elim
  apply not_le.mpr ha
  apply (hp.trans hQ).trans
  rcases hbad with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h3' := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2*u ≤ 8+2*V by omega)
  rw [pow_add] at h3'
  calc
    _ ≤ 2^(2*i+2*j+e)*(2^16*3^(2*V)) := Nat.mul_le_mul_left _
      (h3'.trans (Nat.mul_le_mul_right _ (by decide)))
    _ ≤ _ := by rw [← mul_assoc,← pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h1)

set_option maxRecDepth 8000 in
theorem quotient_cutoff {i j n t u e m Q B : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hn : 377 ≤ n) (ho : n%2=1) (hmin : 20 ≤ e)
    (hc : 640*(i+j+Nat.sqrt n)+640+5*e ≤ 109*(t+u)+4)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n)
    (hres : u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i))
    (hB : 730 ≤ B) (hm : m ≤ n)
    (he : Q+3^(t+u)*B=2^m) (hQ : Q^2 ≤ 2^(2*i+2*j+e)*3^(2*u))
    (htest : ∀ k l : ℕ, k ≤ t+u → l+(i+j+3)/3 ≤ t → 2^n%3^k * 3^l ≤ 2^n) :
    465 ≤ n := by
  by_contra! hlt
  by_cases hs1 : n ≤ 399
  · have hn0 : 377 ≤ n := by omega
    have hroot := Nat.sqrt_le_sqrt hn0
    rw [show Nat.sqrt 377=19 by decide +kernel] at hroot
    have h0 : 131 ≤ t+u := by omega
    have hv : u ≤ 25 ∨ 3*u ≤ 16*i ∨ (4 ≤ i ∧ u ≤ 29) := by omega
    have h1 := raise_threshold (V:=25) (L:=140) (E:=219) (M:=399)
      hi hj hroot (by decide) (by decide) (by decide) (by decide) hc hv hB
      (by omega : m ≤ 399) he hQ h0 (by decide +kernel)
    have tab : ∀ j : Fin 12,
        let w := 377+2*j.val
        2^w < 2^w%3^140 * 3^(140-25-1) := by decide +kernel
    have hh := tab ⟨(n-377)/2,by omega⟩
    dsimp only at hh
    rw [show 377+2*((n-377)/2)=n by omega] at hh
    exact (not_le.mpr hh) (htest 140 (140-25-1) h1.1 h1.2)
  by_cases hs2 : n ≤ 439
  · have hn0 : 401 ≤ n := by omega
    have hroot := Nat.sqrt_le_sqrt hn0
    rw [show Nat.sqrt 401=20 by decide +kernel] at hroot
    have h0 : 136 ≤ t+u := by omega
    have hv : u ≤ 27 ∨ 3*u ≤ 16*i ∨ (4 ≤ i ∧ u ≤ 29) := by omega
    have h1 := raise_threshold (V:=27) (L:=150) (E:=309) (M:=439)
      hi hj hroot (by decide) (by decide) (by decide) (by decide) hc hv hB
      (by omega : m ≤ 439) he hQ h0 (by decide +kernel)
    have h2 := raise_threshold (V:=27) (L:=153) (E:=374) (M:=439)
      hi hj hroot (by decide) (by decide) (by decide) (by decide) hc hv hB
      (by omega : m ≤ 439) he hQ h1.1 (by decide +kernel)
    have tab : ∀ j : Fin 20,
        let w := 401+2*j.val
        2^w < 2^w%3^153 * 3^(153-27-1) := by decide +kernel
    have hh := tab ⟨(n-401)/2,by omega⟩
    dsimp only at hh
    rw [show 401+2*((n-401)/2)=n by omega] at hh
    exact (not_le.mpr hh) (htest 153 (153-27-1) h2.1 h2.2)
  by_cases hs3 : n ≤ 453
  · have hn0 : 441 ≤ n := by omega
    have hroot := Nat.sqrt_le_sqrt hn0
    rw [show Nat.sqrt 441=21 by decide +kernel] at hroot
    have h0 : 142 ≤ t+u := by omega
    have hv : u ≤ 28 ∨ 3*u ≤ 16*i ∨ (4 ≤ i ∧ u ≤ 29) := by omega
    have h1 := raise_threshold (V:=28) (L:=156) (E:=311) (M:=453)
      hi hj hroot (by decide) (by decide) (by decide) (by decide) hc hv hB
      (by omega : m ≤ 453) he hQ h0 (by decide +kernel)
    have h2 := raise_threshold (V:=28) (L:=159) (E:=377) (M:=453)
      hi hj hroot (by decide) (by decide) (by decide) (by decide) hc hv hB
      (by omega : m ≤ 453) he hQ h1.1 (by decide +kernel)
    have tab : ∀ j : Fin 7,
        let w := 441+2*j.val
        2^w < 2^w%3^159 * 3^(159-28-1) := by decide +kernel
    have hh := tab ⟨(n-441)/2,by omega⟩
    dsimp only at hh
    rw [show 441+2*((n-441)/2)=n by omega] at hh
    exact (not_le.mpr hh) (htest 159 (159-28-1) h2.1 h2.2)
  · have hn0 : 455 ≤ n := by omega
    have hroot := Nat.sqrt_le_sqrt hn0
    rw [show Nat.sqrt 455=21 by decide +kernel] at hroot
    have h0 : 142 ≤ t+u := by omega
    have hv : u ≤ 25 ∨ 3*u ≤ 16*i ∨ (4 ≤ i ∧ u ≤ 29) := terminal_shift hn0 (by omega) ho hu hres
    have h1 := raise_threshold (V:=25) (L:=157) (E:=333) (M:=463)
      hi hj hroot (by decide) (by decide) (by decide) (by decide) hc hv hB
      (by omega : m ≤ 463) he hQ h0 (by decide +kernel)
    have h2 := raise_threshold (V:=25) (L:=160) (E:=399) (M:=463)
      hi hj hroot (by decide) (by decide) (by decide) (by decide) hc hv hB
      (by omega : m ≤ 463) he hQ h1.1 (by decide +kernel)
    have tab : ∀ j : Fin 5,
        let w := 455+2*j.val
        2^w < 2^w%3^160 * 3^(160-25-1) := by decide +kernel
    have hh := tab ⟨(n-455)/2,by omega⟩
    dsimp only at hh
    rw [show 455+2*((n-455)/2)=n by omega] at hh
    exact (not_le.mpr hh) (htest 160 (160-25-1) h2.1 h2.2)

theorem remainder_cutoff {x r s w z n i j t u e m Q B : ℕ}
    (hx : Reachable x i) (hr : Reachable r j)
    (hs : 0 < s) (hw : 0 < w) (hz : 0 < z)
    (hn : 143 ≤ n) (ho : n%2=1) (h : (x+(r+s)*w)*z+1=2^n)
    (hdiv : 3^t ∣ s) (ht : 3^(t+u) ∣ s*w*z)
    (he : 20 ≤ e) (hc : 640*(i+j+Nat.sqrt n)+640+5*e ≤ 109*(t+u)+4)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n)
    (hres : u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i))
    (hB : 730 ≤ B) (hm : m ≤ n)
    (heq : Q+3^(t+u)*B=2^m) (hQ : Q^2 ≤ 2^(2*i+2*j+e)*3^(2*u)) : 465 ≤ n := by
  obtain ⟨_,_,_,hi⟩ := hx.dec
  obtain ⟨_,_,_,hj⟩ := hr.dec
  have h1 : ∀ k : ℕ, k ≤ t+u → 2^n%3^k ≤ (x+r*w)*z+1 := by
    intro k hk
    have hd := (pow_dvd_pow _ hk).trans ht
    rw [← show (x+r*w)*z+1+s*w*z=2^n by rw [← h]; ring, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
    exact Nat.mod_le _ _
  have h2 : ∀ k l : ℕ, k ≤ t+u → l+(i+j+3)/3 ≤ t → 2^n%3^k * 3^l ≤ 2^n := by
    intro k l hk hl
    exact (Nat.mul_le_mul_right _ (h1 k hk)).trans (small_remainder hx hr hs hw hz h hdiv hl)
  by_cases hm' : n ≤ 375
  · obtain ⟨hv,hbad⟩ := high_window hn ho hm'
    obtain ⟨hk,hl⟩ := cut_length (by omega : 1 ≤ i) (by omega : 1 ≤ j) he hc hu
    exact ((not_le.mpr hbad) (h2 _ _ hk (hl hv))).elim
  exact quotient_cutoff (by omega) (by omega) (by omega) ho he hc hu hres hB hm heq hQ h2

-- A distributed addition cannot attain the minimum. Cancel the displayed
-- prices of the pure powers on both sides of the strict inequality.
lemma strict_products {x r s w z a b t u S W : ℕ}
    (hx : 0 < x) (hr : 0 < r) (hs : 0 < s) (hw : 0 < w)
    (hz : 730 ≤ z) (hS : 0 < S) (hW : 0 < W)
    (hs' : 2^a*3^t*S=s) (hw' : 2^b*3^u*W=w)
    (hs1 : 2*a+3*t+(if S=1 then 0 else complexity S)=complexity s)
    (hw1 : 2*b+3*u+(if W=1 then 0 else complexity W)=complexity w)
    (hm : ∀ i j : ℕ, 0 < i → 0 < j → i+j=(x+(r+s)*w)*z →
      complexity x+complexity r+complexity s+complexity w+complexity z <
        complexity i+complexity j) :
    complexity x+(if W=1 then 0 else complexity W)+complexity z <
      complexity (x*z)+complexity (W*z) ∧
    complexity x+complexity r+((if S=1 then 0 else complexity S)+
      (if W=1 then 0 else complexity W)+complexity z) <
      complexity ((x+r*w)*z)+complexity (S*W*z) := by
  have hz0 : 0 < z := by omega
  have hs2 : 730 ≤ s*w*z := hz.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hw))
  have h1 := hm (x*z) ((r+s)*w*z) (by positivity) (by positivity) (by ring)
  have hc := empty_min (pack (pack (pack (.inl
    ((Reachable.complexity hr).add (Reachable.complexity hs))) (empty_pow (by decide : 0 < 2) b))
    (empty_pow (by decide : 0 < 3) u)) (.inl (Reachable.complexity (Nat.mul_pos hW hz0))))
  have hz1 : (r+s)*w*z ≠ 1 := by rw [add_mul,add_mul]; omega
  rw [show (r+s)*2^b*3^u*(W*z)=(r+s)*w*z by rw [← hw']; ring,if_neg hz1] at hc
  have h2 := hm ((x+r*w)*z) (s*w*z) (by positivity) (by positivity) (by ring)
  have hc' := empty_min (pack (pack (empty_pow (by decide : 0 < 2) (a+b))
    (empty_pow (by decide : 0 < 3) (t+u))) (.inl
      (Reachable.complexity (Nat.mul_pos (Nat.mul_pos hS hW) hz0))))
  rw [show 2^(a+b)*3^(t+u)*(S*W*z)=s*w*z by rw [← hs',← hw',pow_add,pow_add]; ring,
    if_neg (by omega : s*w*z ≠ 1)] at hc'
  omega

theorem powers_case (hA : H1) {n x r s w z a b t u S W : ℕ}
    (hn : 143 ≤ n) (ho : n%2=1) (hz : 730 ≤ z)
    (hx : 0 < x) (hr : 0 < r) (hs : 0 < s) (hw : 2 ≤ w)
    (hd : 730 ≤ r+s) (hsmall : r^14 < s)
    (hf : 2^(127*(complexity r+complexity s)) < (r+s)^256)
    (h : (x+(r+s)*w)*z+1=2^n)
    (hfrac : 480*2^n ≤ 481*(s*w*z))
    (hu : u ≤ 17 ∨ 3*u ≤ 16*complexity x ∨ 15*u+20 ≤ n)
    (hres : u ≤ 17 ∨ 3*u ≤ 16*complexity x ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*complexity x))
    (hS : 0 < S) (hW : 0 < W)
    (hs' : 2^a*3^t*S=s) (hw' : 2^b*3^u*W=w)
    (hs1 : 2*a+3*t+(if S=1 then 0 else complexity S)=complexity s)
    (hw1 : 2*b+3*u+(if W=1 then 0 else complexity W)=complexity w)
    (hs2 : S^256 ≤ 2^(127*(if S=1 then 0 else complexity S)))
    (hw2 : W^256 ≤ 2^(127*(if W=1 then 0 else complexity W)))
    (hz2 : z^256 ≤ 2^(127*complexity z))
    (hmul : ∀ i j : ℕ, 0 < i → 0 < j → i+j=(x+(r+s)*w)*z →
      complexity x+complexity r+complexity s+complexity w+complexity z <
        complexity i+complexity j)
    (hc : complexity x+complexity r+(complexity s+complexity w+complexity z)+Nat.sqrt n < 2*n) :
    False := by
  let e := (if S=1 then 0 else complexity S)+(if W=1 then 0 else complexity W)+complexity z
  have he : 2*(a+b)+3*(t+u)+e=complexity s+complexity w+complexity z := by
    unfold e
    omega
  have hB : (S*W*z)^256 ≤ 2^(127*e) := by
    unfold e
    rw [mul_pow,mul_pow,mul_add 127,mul_add 127,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hs2 hw2) hz2
  have h730 : 730 ≤ S*W*z := hz.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hS hW))
  have h20 : 20 ≤ e := by
    by_contra! hlt
    have h1 := (Nat.pow_le_pow_left h730 256).trans hB
    have h19 : 127*e ≤ 127*19 := by omega
    have h2 := h1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h19)
    apply Nat.not_lt_of_ge h2
    decide +kernel
  have hx' := Reachable.complexity hx
  have hr' := Reachable.complexity hr
  obtain ⟨_,_,_,hi⟩ := hx'.dec
  have hw0 : 0 < w := by omega
  have hz0 : 0 < z := by omega
  obtain ⟨hb,hdv,hR,hP⟩ := binary_remainder hs hw0 hz0 h hs' hw'
  have hpow := power_ratio hfrac (by decide)
    (by decide +kernel : (481:ℕ)^1280 ≤ 2^4*480^1280)
  obtain ⟨hlo,hhi⟩ := charge_at hpow hP he.le hB hc
  have ha := absolute_remainder hx' hr' hS hw0 hz0 hw' hb hB
  obtain ⟨m,Q,hm,hQ,hQ',hQ2⟩ := remove_binary hx' hr' hz0 hS hs hw0 h hs' hw' hB
  have hdiv : 3^t ∣ s := by rw [← hs']; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ht : 3^(t+u) ∣ s*w*z := by rw [← hP]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hcut := remainder_cutoff hx' hr' hs hw0 hz0 hn ho h hdiv ht h20 hlo hu hres h730
    (by omega : m ≤ n) hQ' hQ2
  have hprod : 480*2^n ≤ 481*(2^(a+b)*3^(t+u)*(S*W*z)) := by rw [hP]; exact hfrac
  have hp := inside_price hr hd hsmall hs' hs2 (by rw [hs1]; exact hf :
    2^(127*(complexity r+(2*a+3*t+(if S=1 then 0 else complexity S)))) < (r+s)^256)
  obtain ⟨hheight,hheight'⟩ := strong_height (by omega : 393 ≤ n) (by omega : 1 ≤ complexity x)
    (by omega : 2^n ≤ 2*(2^(a+b)*3^(t+u)*(S*W*z))) (by omega) hdv ha hB hlo hu
  have hh := hA n x r z a b t u S W m Q hcut ho hz hx hr hS hW
  dsimp only at hh
  rw [hs',hw',Nat.add_sub_cancel] at hh
  obtain ⟨hstrict,hstrict'⟩ := strict_products hx hr hs hw0 hz hS hW hs' hw' hs1 hw1 hmul
  have hfinal := hh hw hsmall hd hs2 hw2 hz2 hb hQ hm hQ' hQ2 ha hprod hp hu hres
    (by change 640*(complexity x+complexity r+Nat.sqrt n)+636+5*e ≤ _; omega)
    (by omega) hheight hheight' hstrict hstrict'
  rw [← he] at hc
  exact (not_le.mpr hc) hfinal

/- Second case. Remove one more small summand. A fourth removal,
or three summands with total cost at least four, leads to a product
whose cubic ratio is below 7.62 for every odd exponent through 185.
To analyze that range, refine the elementary profile from PR 394886. -/
lemma pure_mul {x y i j : ℕ} (hx : (∃ r t : ℕ, x=2^r*3^t ∧ 2*r+3*t ≤ i))
    (hy : (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ y=p*(2^r*3^t) ∧ h+2*r+3*t ≤ j)) :
    (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ (x*y)=p*(2^r*3^t) ∧ h+2*r+3*t ≤ (i+j)) := by
  obtain ⟨a,b,rfl,hi⟩ := hx
  obtain ⟨p,h,c,d,hp,rfl,hj⟩ := hy
  exact ⟨p,h,a+c,b+d,hp,by rw [pow_add,pow_add]; ring,by omega⟩

lemma small_gap {m c : ℕ} (h : (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ m=p*(2^r*3^t) ∧ h+2*r+3*t ≤ c)) :
    243*m^3 ≤ 125*3^c := by
  obtain ⟨p,k,r,t,hp,rfl,hk⟩ := h
  have hp' : 243*p^3 ≤ 125*3^k := by rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h2 : (2^r)^3 ≤ (3:ℕ)^(2*r) := by
    rw [← pow_mul, Nat.mul_comm r, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h3 : (3^t)^3 = (3:ℕ)^(3*t) := by rw [← pow_mul,Nat.mul_comm t]
  refine le_trans ?_ (Nat.mul_le_mul_left 125 (Nat.pow_le_pow_right (by decide) hk))
  rw [mul_pow,mul_pow (2^r),h3,pow_add 3 (k+2*r),pow_add 3 k]
  have hhh := Nat.mul_le_mul_right (3^(3*t)) (Nat.mul_le_mul hp' h2)
  simpa only [mul_assoc] using hhh

lemma quarter_profile_mul {x y i j : ℕ} (hx : ((∃ r t : ℕ, x=2^r*3^t ∧ 2*r+3*t ≤ i) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ x=p*(2^r*3^t) ∧ h+2*r+3*t ≤ i) ∨
      14*x^3 ≤ 5*3^i)) (hy : ((∃ r t : ℕ, y=2^r*3^t ∧ 2*r+3*t ≤ j) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ y=p*(2^r*3^t) ∧ h+2*r+3*t ≤ j) ∨
      14*y^3 ≤ 5*3^j))
    (hi : x^3 ≤ 3^i) (hj : y^3 ≤ 3^j) : ((∃ r t : ℕ, (x*y)=2^r*3^t ∧ 2*r+3*t ≤ (i+j)) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ (x*y)=p*(2^r*3^t) ∧ h+2*r+3*t ≤ (i+j)) ∨
      14*(x*y)^3 ≤ 5*3^(i+j)) := by
  rcases hx with hx|hx|hx
  · rcases hy with hy|hy|hy
    · obtain ⟨a,b,rfl,ha⟩ := hx
      obtain ⟨c,d,rfl,hb⟩ := hy
      exact .inl ⟨a+c,b+d,by rw [pow_add,pow_add]; ring,by omega⟩
    · exact .inr (.inl (pure_mul hx hy))
    right; right
    rw [mul_pow,pow_add]
    convert Nat.mul_le_mul hi hy using 1 <;> ring
  · rcases hy with hy|hy|hy
    · rw [mul_comm,add_comm]
      exact .inr (.inl (pure_mul hy hx))
    · right; right
      have h := Nat.mul_le_mul (small_gap hx) (small_gap hy)
      rw [show 243*x^3*(243*y^3)=59049*(x^3*y^3) by ring,
        show 125*3^i*(125*3^j)=15625*(3^i*3^j) by ring] at h
      rw [mul_pow,pow_add]
      omega
    right; right
    rw [mul_pow,pow_add]
    convert Nat.mul_le_mul hi hy using 1 <;> ring
  right; right
  rw [mul_pow,pow_add]
  convert Nat.mul_le_mul hx hj using 1 <;> ring

lemma quarter_profile_add {m c : ℕ} (hm : 2 ≤ m) (hb : m^3 ≤ 3^c) (hs : 3*(m-1)^3 ≤ 3^c) :
    ((∃ r t : ℕ, m=2^r*3^t ∧ 2*r+3*t ≤ c) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ m=p*(2^r*3^t) ∧ h+2*r+3*t ≤ c) ∨
      14*m^3 ≤ 5*3^c) := by
  by_cases hi : 45 ≤ m
  · right; right
    have hh := Nat.pow_le_pow_left (show 44*m ≤ 45*(m-1) by omega) 3
    rw [mul_pow, mul_pow 45] at hh
    omega
  by_cases hg : 14*m^3 ≤ 5*3^c
  · exact .inr (.inr hg)
  have hc : c ≤ 11 := by
    by_contra! hl
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) hl
    have h' := Nat.pow_le_pow_left (show m ≤ 44 by omega) 3
    omega
  have cert : ∀ v : Fin 45, ∀ b : Fin 12, 2 ≤ (v:ℕ) →
      (v:ℕ)^3 ≤ 3^(b:ℕ) → 3*((v:ℕ)-1)^3 ≤ 3^(b:ℕ) → 14*(v:ℕ)^3 > 5*3^(b:ℕ) →
      ((v:ℕ)=2 ∧ 2 ≤ (b:ℕ)) ∨ ((v:ℕ)=3 ∧ 3 ≤ (b:ℕ)) ∨ ((v:ℕ)=4 ∧ 4 ≤ (b:ℕ)) ∨
      ((v:ℕ)=5 ∧ 5 ≤ (b:ℕ)) ∨ ((v:ℕ)=7 ∧ 6 ≤ (b:ℕ)) ∨ ((v:ℕ)=10 ∧ 7 ≤ (b:ℕ)) ∨
      ((v:ℕ)=28 ∧ 10 ≤ (b:ℕ)) := by decide +kernel
  have hh := cert ⟨m,by omega⟩ ⟨c,by omega⟩ hm hb hs (lt_of_not_ge hg)
  dsimp only at hh
  rcases hh with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨1,0,rfl,h⟩
  · exact .inl ⟨0,1,rfl,h⟩
  · exact .inl ⟨2,0,rfl,h⟩
  · exact .inr (.inl ⟨5,5,0,0,by decide,rfl,h⟩)
  · exact .inr (.inl ⟨7,6,0,0,by decide,rfl,h⟩)
  · exact .inr (.inl ⟨5,5,1,0,by decide,rfl,h⟩)
  · exact .inr (.inl ⟨7,6,2,0,by decide,rfl,h⟩)

theorem quarter_profile {m c : ℕ} (h : Reachable m c) : ((∃ r t : ℕ, m=2^r*3^t ∧ 2*r+3*t ≤ c) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ m=p*(2^r*3^t) ∧ h+2*r+3*t ≤ c) ∨
      14*m^3 ≤ 5*3^c) := by
  induction h with
  | one => exact .inl ⟨0,0,rfl,by decide⟩
  | mul hx hy ihx ihy => exact quarter_profile_mul ihx ihy (cube_bound hx) (cube_bound hy)
  | add hx hy _ _ =>
    obtain ⟨_,_,hx1,_⟩ := hx.dec
    obtain ⟨_,_,hy1,_⟩ := hy.dec
    exact quarter_profile_add (by omega) (cube_bound (hx.add hy)) (sum_cube hx hy)

-- A cubic ratio below 4.76 allows one shifted pure product, or two
-- exceptional factors chosen from 5 and 7.
lemma absorb_pure {x y i j : ℕ} (hx : ∃ a b : ℕ, x=2^a*3^b ∧ 2*a+3*b ≤ i)
    (hy : (∃ a b : ℕ, y=2^a*3^b ∧ 2*a+3*b ≤ j) ∨
    (∃ a b r s : ℕ, y=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ j) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      y=2^a*3^b*p ∧ 2*a+3*b+h ≤ j)) :
    (∃ a b : ℕ, x*y=2^a*3^b ∧ 2*a+3*b ≤ i+j) ∨
    (∃ a b r s : ℕ, x*y=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ i+j) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      x*y=2^a*3^b*p ∧ 2*a+3*b+h ≤ i+j) := by
  obtain ⟨k,l,rfl,h⟩ := hx
  rcases hy with ⟨a,b,rfl,h'⟩|⟨a,b,r,s,rfl,h'⟩|⟨a,b,p,g,hp,rfl,h'⟩
  · exact .inl ⟨k+a,l+b,by rw [pow_add,pow_add]; ring,by omega⟩
  · exact .inr (.inl ⟨k+a,l+b,r,s,by rw [pow_add,pow_add]; ring,by omega⟩)
  exact .inr (.inr ⟨k+a,l+b,p,g,hp,by rw [pow_add,pow_add]; ring,by omega⟩)

lemma no_two_costs {x y i j : ℕ} (hx : 14*x^3 ≤ 5*3^i) (hy : 243*y^3 ≤ 125*3^j)
    (hc : 100*3^(i+j) < 476*(x*y)^3) : False := by
  have hh := Nat.mul_le_mul hx hy
  rw [show 14*x^3*(243*y^3)=3402*(x^3*y^3) by ring,
      show 5*3^i*(125*3^j)=625*(3^i*3^j) by ring] at hh
  rw [pow_add,mul_pow] at hc
  omega

lemma low_mul {x y i j : ℕ} (hx : Reachable x i) (hy : Reachable y j)
    (ix : 100*3^i < 476*x^3 →
    (∃ a b : ℕ, x=2^a*3^b ∧ 2*a+3*b ≤ i) ∨
    (∃ a b r s : ℕ, x=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ i) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      x=2^a*3^b*p ∧ 2*a+3*b+h ≤ i))
    (iy : 100*3^j < 476*y^3 →
    (∃ a b : ℕ, y=2^a*3^b ∧ 2*a+3*b ≤ j) ∨
    (∃ a b r s : ℕ, y=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ j) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      y=2^a*3^b*p ∧ 2*a+3*b+h ≤ j))
    (hc : 100*3^(i+j) < 476*(x*y)^3) :
    (∃ a b : ℕ, x*y=2^a*3^b ∧ 2*a+3*b ≤ i+j) ∨
    (∃ a b r s : ℕ, x*y=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ i+j) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      x*y=2^a*3^b*p ∧ 2*a+3*b+h ≤ i+j) := by
  have h1 := cube_bound hx
  have h2 := cube_bound hy
  have hi : 100*3^i < 476*x^3 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=y^3)
    rw [mul_assoc,mul_assoc]
    rw [pow_add,mul_pow] at hc
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)) hc
  have hj : 100*3^j < 476*y^3 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x^3)
    rw [mul_left_comm _ 100,mul_left_comm _ 476]
    rw [pow_add,mul_pow] at hc
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)) hc
  rcases quarter_profile hx with h|h
  · exact absorb_pure h (iy hj)
  rcases quarter_profile hy with h'|h'
  · rw [mul_comm x,add_comm i]
    exact absorb_pure h' (ix hi)
  rcases h with h|h <;> rcases h' with h'|h'
  · obtain ⟨p,k,a,b,hp,rfl,hi'⟩ := h
    obtain ⟨q,l,d,e,hq,rfl,hj'⟩ := h'
    refine .inr (.inr ⟨a+d,b+e,p*q,k+l,?_,by rw [pow_add,pow_add]; ring,by omega⟩)
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rw [add_comm i,mul_comm x] at hc
    exact (no_two_costs h' (small_gap h) hc).elim
  · exact (no_two_costs h (small_gap h') hc).elim
  exact (no_two_costs h (by omega) hc).elim

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
lemma small_sum_shape {m c : ℕ} (hlo : 2 ≤ m) (hm : m < 16) (hm3 : m^3 ≤ 3^c)
    (h3 : 3*(m-1)^3 ≤ 3^c) (hc : 100*3^c < 476*m^3) :
    (∃ a b : ℕ, m=2^a*3^b ∧ 2*a+3*b ≤ c) ∨
    (∃ a b r s : ℕ, m=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ c) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      m=2^a*3^b*p ∧ 2*a+3*b+h ≤ c) := by
  have h1 : c < 10 := by
    by_contra! hh
    have hl := Nat.pow_le_pow_right (by decide : 0 < 3) hh
    have hu := Nat.pow_le_pow_left (show m ≤ 15 by omega) 3
    omega
  have tab : ∀ v : Fin 16, ∀ l : Fin 10,
      let y := v.val
      let i := l.val
      2 ≤ y → y^3 ≤ 3^i → 3*(y-1)^3 ≤ 3^i → 100*3^i < 476*y^3 →
      (y=2 ∧ 2 ≤ i) ∨ (y=3 ∧ 3 ≤ i) ∨ (y=4 ∧ 4 ≤ i) ∨ (y=5 ∧ 5 ≤ i) ∨
      (y=6 ∧ 5 ≤ i) ∨ (y=7 ∧ 6 ≤ i) ∨ (y=8 ∧ 6 ≤ i) ∨ (y=9 ∧ 6 ≤ i) ∨
      (y=10 ∧ 7 ≤ i) ∨ (y=12 ∧ 7 ≤ i) ∨ (y=13 ∧ 8 ≤ i) := by decide +kernel
  have ht := tab ⟨m,hm⟩ ⟨c,h1⟩ hlo hm3 h3 hc
  dsimp only at ht
  rcases ht with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|
    ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨1,0,rfl,h⟩
  · exact .inl ⟨0,1,rfl,h⟩
  · exact .inl ⟨2,0,rfl,h⟩
  · exact .inr (.inl ⟨0,0,2,0,rfl,h⟩)
  · exact .inl ⟨1,1,rfl,h⟩
  · exact .inr (.inl ⟨0,0,1,1,rfl,h⟩)
  · exact .inl ⟨3,0,rfl,h⟩
  · exact .inl ⟨0,2,rfl,h⟩
  · exact .inr (.inl ⟨1,0,2,0,rfl,h⟩)
  · exact .inl ⟨2,1,rfl,h⟩
  exact .inr (.inl ⟨0,0,2,1,rfl,h⟩)

lemma low_add {x y i j : ℕ} (hx : Reachable x i) (hy : Reachable y j)
    (hxy : x ≤ y) (h : 16 ≤ x+y) (hc : 100*3^(i+j) < 476*(x+y)^3) :
    (∃ a b : ℕ, x+y=2^a*3^b ∧ 2*a+3*b ≤ i+j) ∨
    (∃ a b r s : ℕ, x+y=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ i+j) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      x+y=2^a*3^b*p ∧ 2*a+3*b+h ≤ i+j) := by
  obtain ⟨_,_,hx1,hi⟩ := hx.dec
  have h1 : x=1 := by
    by_contra! hne
    have hi2 : 2 ≤ x := by omega
    have h4 : 2*(x+y) ≤ x*y+4 := by nlinarith [Nat.mul_le_mul hi2 (show 2 ≤ y by omega)]
    have hp := Nat.pow_le_pow_left (show 7*(x+y) ≤ 4*(x*y) by omega) 3
    rw [mul_pow 7,mul_pow 4] at hp
    have hh := cube_bound (hx.mul hy)
    omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1+j ≤ i+j by omega)
  rw [pow_add,pow_one] at hh
  have ht := Nat.pow_le_pow_left (show 15*(x+y) ≤ 16*y by omega) 3
  rw [mul_pow 15,mul_pow 16] at ht
  have hsmall : 125*3^j < 243*y^3 := by omega
  rcases quarter_profile hy with ⟨a,b,rfl,hb⟩|hs|hs
  · exact .inr (.inl ⟨0,0,a,b,by simp [h1],by omega⟩)
  · exact (not_le.mpr hsmall (small_gap hs)).elim
  omega

theorem close_shape {x i : ℕ} (hx : Reachable x i)
    (hc : 100*3^i < 476*x^3) :
    (∃ a b : ℕ, x=2^a*3^b ∧ 2*a+3*b ≤ i) ∨
    (∃ a b r s : ℕ, x=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ i) ∨
    (∃ a b p h : ℕ, (p=25 ∧ h=10 ∨ p=35 ∧ h=11 ∨ p=49 ∧ h=12) ∧
      x=2^a*3^b*p ∧ 2*a+3*b+h ≤ i) := by
  induction hx with
  | one => exact .inl ⟨0,0,rfl,by decide⟩
  | mul hx hy ix iy => exact low_mul hx hy ix iy hc
  | @add x y i j hx hy _ _ =>
    by_cases h : 16 ≤ x+y
    · rcases le_total x y with hxy|hxy
      · exact low_add hx hy hxy h hc
      rw [add_comm x,add_comm i] at hc ⊢
      exact low_add hy hx hxy (by omega) hc
    obtain ⟨_,_,hx1,_⟩ := hx.dec
    obtain ⟨_,_,hy1,_⟩ := hy.dec
    exact small_sum_shape (by omega) (by omega) (cube_bound (hx.add hy)) (sum_cube hx hy) hc

lemma gap_near {n a w c X Y : ℕ} (hx : 0 < X) (hxy : Y ≤ 2*X) (hw : 0 < w)
    (h : X*2^n ≤ Y*(2^a*w)) (hu : 2^a*w < 2^n)
    (hc : 2*a+c+4+Nat.sqrt n < 2*n)
    (ht : let j := Nat.log 2 w+1
          j ≤ n → X*2^j ≤ Y*w → 2*j ≤ c+Nat.sqrt j+4) : False := by
  have han : a < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ hw).trans_lt hu)
  have he : 2^n=2^a*2^(n-a) := by rw [← pow_add,Nat.add_sub_of_le han.le]
  rw [he,mul_left_comm X,mul_left_comm Y] at h
  rw [he] at hu
  have h0 := Nat.le_of_mul_le_mul_left h (by positivity : 0 < 2^a)
  have h1 := Nat.log_lt_of_lt_pow (show w ≠ 0 by omega) (Nat.lt_of_mul_lt_mul_left hu)
  have h2 : n-a=Nat.log 2 w+1 := by
    by_contra! hne
    have ht' : w < 2^(Nat.log 2 w+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.log 2 w+1+1 ≤ n-a by omega)
    rw [pow_succ] at hh
    have hy : Y*w ≤ X*(2*w) := by
      rw [mul_left_comm X,← mul_assoc 2]
      exact Nat.mul_le_mul_right _ hxy
    have := Nat.le_of_mul_le_mul_left (h0.trans hy) hx
    omega
  dsimp only at ht
  rw [← h2] at ht
  have := ht (by omega) h0
  have hs := Nat.sqrt_le_sqrt (Nat.sub_le n a)
  omega

set_option maxRecDepth 6000 in
lemma small_terminal {a b n m i : ℕ} (hu : n ≤ 185)
    (hm : 0 < m) (hm' : m < 45) (hm3 : m^3 ≤ 3^i) (hmi : 3*(m-1)^3 ≤ 3^i)
    (hg : 200*2^n ≤ 201*(2^a*3^b*m)) (hg' : 2^a*3^b*m < 2^n)
    (hc : 2*a+3*b+i+4+Nat.sqrt n < 2*n) : False := by
  have hb : b < 123 := by omega
  rw [mul_assoc (2^a)] at hg hg'
  apply gap_near (c:=3*b+i) (by decide) (by decide) (by positivity) hg hg' (by omega)
  have tab : ∀ t : Fin 123, ∀ d : Fin 45,
      let w := 3^t.val*d.val
      let j := Nat.log 2 w+1
      let k := 2*j-(3*t.val+Nat.sqrt j+5)
      0 < d.val → 200*2^j ≤ 201*w → 2*j ≤ 3*t.val+Nat.sqrt j+4 ∨
      3^k < d.val^3 ∨ 3^k < 3*(d.val-1)^3 := by decide +kernel
  have ht := tab ⟨b,hb⟩ ⟨m,hm'⟩
  dsimp only at ht ⊢
  intro _ h
  by_contra! hl
  have hi := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show i ≤ 2*(Nat.log 2 (3^b*m)+1)-(3*b+Nat.sqrt (Nat.log 2 (3^b*m)+1)+5) by omega)
  rcases ht hm h with hh|hh|hh
  · omega
  · exact (not_le.mpr hh) (hm3.trans hi)
  exact (not_le.mpr hh) (hmi.trans hi)

set_option maxRecDepth 6000 in
lemma large_terminal {a b n p h : ℕ} (hu : n ≤ 185) (hp : (p=1 ∧ h=0 ∨ p=5 ∧ h=5 ∨ p=7 ∧ h=6))
    (hg : 80000*2^n ≤ 80601*(2^a*3^b*p)) (hg' : 2^a*3^b*p < 2^n)
    (hc : 2*a+3*b+h+4+Nat.sqrt n < 2*n) : False := by
  have hb : b < 123 := by omega
  have hp' : 0 < p := by omega
  rw [mul_assoc (2^a)] at hg hg'
  apply gap_near (c:=3*b+h) (by decide) (by decide) (by positivity) hg hg' (by omega)
  intro j hj h0
  have tab : ∀ t : Fin 123, ∀ l : Fin 3,
      let w := if l.val=0 then 1 else if l.val=1 then 5 else 7
      let c := if l.val=0 then 0 else if l.val=1 then 5 else 6
      let v := 3^t.val*w
      let u := Nat.log 2 v+1
      u ≤ 185 → 80000*2^u ≤ 80601*v → 2*u ≤ 3*t.val+c+Nat.sqrt u+4 := by decide +kernel
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact tab ⟨b,hb⟩ 0 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 1 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 2 (hj.trans hu) h0


set_option maxRecDepth 6000 in
lemma extra_terminal {a b n p h f g : ℕ} (hu : n ≤ 185) (hp : p=5 ∧ h=5 ∨ p=7 ∧ h=6)
    (hf : f=25 ∧ g=10 ∨ f=35 ∧ g=11 ∨ f=49 ∧ g=12)
    (hg : 200*2^n ≤ 201*(2^a*3^b*(p*f))) (hg' : 2^a*3^b*(p*f) < 2^n)
    (hc : 2*a+3*b+(h+g)+4+Nat.sqrt n < 2*n) : False := by
  have hb : b < 123 := by omega
  have hp' : 0 < p := by omega
  have hf' : 0 < f := by omega
  rw [mul_assoc (2^a)] at hg hg'
  apply gap_near (c:=3*b+(h+g)) (by decide) (by decide) (by positivity) hg hg' (by omega)
  intro j hj h0
  have tab : ∀ t : Fin 123, ∀ l : Fin 4,
      let w := if l.val=0 then 125 else if l.val=1 then 175 else if l.val=2 then 245 else 343
      let c := 15+l.val
      let v := 3^t.val*w
      let u := Nat.log 2 v+1
      u ≤ 185 → 200*2^u ≤ 201*v → 2*u ≤ 3*t.val+c+Nat.sqrt u+4 := by decide +kernel
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact tab ⟨b,hb⟩ 0 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 1 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 2 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 1 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 2 (hj.trans hu) h0
  · exact tab ⟨b,hb⟩ 3 (hj.trans hu) h0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma shift_terminal {n a b f p g r s : ℕ} (hu : n ≤ 185)
    (hp : (f=1 ∧ p=1 ∧ g=0) ∨ (f=5 ∧ p=1 ∧ g=5) ∨ (f=7 ∧ p=1 ∧ g=6) ∨
      (f=1 ∧ p=5 ∧ g=5) ∨ (f=1 ∧ p=7 ∧ g=6))
    (hg : 200*2^n ≤ 201*(2^a*3^b*(f*(1+p*2^r*3^s))))
    (hg' : 2^a*3^b*(f*(1+p*2^r*3^s)) < 2^n)
    (hc : 2*a+3*b+g+1+2*r+3*s+4+Nat.sqrt n < 2*n) : False := by
  have hf : 0 < f := by omega
  have hp' : 0 < p := by omega
  by_cases hbig : 400 ≤ p*2^r*3^s
  · have hv := Nat.mul_le_mul_left (2^a*3^b*f)
      (show 400*(1+p*2^r*3^s) ≤ 401*(p*2^r*3^s) by omega)
    rw [mul_left_comm _ 400,mul_left_comm _ 401,mul_assoc (2^a*3^b) f,
      show 2^a*3^b*f*(p*2^r*3^s)=2^(a+r)*3^(b+s)*(f*p) by rw [pow_add,pow_add]; ring] at hv
    have hv' : 2^(a+r)*3^(b+s)*(f*p) < 2^n := by
      rw [mul_add f 1,mul_one,mul_add (2^a*3^b),
        show 2^a*3^b*(f*(p*2^r*3^s))=2^(a+r)*3^(b+s)*(f*p)
          by rw [pow_add,pow_add]; ring] at hg'
      omega
    have ht : ((f*p)=1 ∧ g=0 ∨ (f*p)=5 ∧ g=5 ∨ (f*p)=7 ∧ g=6) := by
      rcases hp with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
    exact large_terminal hu ht (by omega) hv' (by omega)
  have hb : b < 123 := by omega
  have hr : r < 9 := by
    have h0 := Nat.le_mul_of_pos_left (2^r) hp'
    have h1 := Nat.le_mul_of_pos_right (p*2^r) (by positivity : 0 < 3^s)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hs : s < 6 := by
    have h0 := Nat.le_mul_of_pos_left (3^s) (by positivity : 0 < p*2^r)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  rw [mul_assoc (2^a)] at hg hg'
  apply gap_near (c:=3*b+g+1+2*r+3*s) (by decide) (by decide) (by positivity) hg hg' (by omega)
  intro j hj h0
  have tab : ∀ u : Fin 5, ∀ l : Fin 6, ∀ i : Fin 9,
      let y := if u.val=1 then 5 else if u.val=2 then 7 else 1
      let z := if u.val=3 then 5 else if u.val=4 then 7 else 1
      let c := if u.val=0 then 0 else if u.val=1 ∨ u.val=3 then 5 else 6
      z*2^i.val*3^l.val < 400 → ∀ t : Fin 123,
      let v := 3^t.val*(y*(1+z*2^i.val*3^l.val))
      let j := Nat.log 2 v+1
      j ≤ 185 → 200*2^j ≤ 201*v →
        2*j ≤ 3*t.val+c+1+2*i.val+3*l.val+Nat.sqrt j+4 := by decide +kernel
  have hshort := lt_of_not_ge hbig
  rcases hp with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact tab 0 ⟨s,hs⟩ ⟨r,hr⟩ hshort ⟨b,hb⟩ (hj.trans hu) h0
  · exact tab 1 ⟨s,hs⟩ ⟨r,hr⟩ hshort ⟨b,hb⟩ (hj.trans hu) h0
  · exact tab 2 ⟨s,hs⟩ ⟨r,hr⟩ hshort ⟨b,hb⟩ (hj.trans hu) h0
  · exact tab 3 ⟨s,hs⟩ ⟨r,hr⟩ hshort ⟨b,hb⟩ (hj.trans hu) h0
  · exact tab 4 ⟨s,hs⟩ ⟨r,hr⟩ hshort ⟨b,hb⟩ (hj.trans hu) h0

lemma extra_product {n a b x y i j : ℕ} (hu : n ≤ 185) (hy : Reachable y j)
    (hx : ∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ x=p*(2^r*3^t) ∧ h+2*r+3*t ≤ i)
    (hr : 100*3^(i+j) < 762*(x*y)^3)
    (hg : 200*2^n ≤ 201*(2^a*3^b*(x*y))) (hg' : 2^a*3^b*(x*y) < 2^n)
    (hc : 2*a+3*b+(i+j)+4+Nat.sqrt n < 2*n) : False := by
  have hl : 100*3^j < 476*y^3 := by
    by_contra! h
    have hh := Nat.mul_le_mul (small_gap hx) h
    rw [show 243*x^3*(476*y^3)=115668*(x^3*y^3) by ring,
        show 125*3^i*(100*3^j)=12500*(3^i*3^j) by ring] at hh
    rw [pow_add,mul_pow] at hr
    omega
  obtain ⟨p,k,r,t,hp,rfl,hk⟩ := hx
  rcases close_shape hy hl with ⟨u,v,rfl,hc'⟩|⟨u,v,l,m,rfl,hc'⟩|⟨u,v,f,g,hf,rfl,hc'⟩
  · rw [show 2^a*3^b*(p*(2^r*3^t)*(2^u*3^v))=2^(a+r+u)*3^(b+t+v)*p
          by simp only [pow_add]; ring] at hg hg'
    exact large_terminal hu (.inr hp) (by omega) hg' (by omega)
  · rw [show 2^a*3^b*(p*(2^r*3^t)*(2^u*3^v*(1+2^l*3^m)))=
        2^(a+r+u)*3^(b+t+v)*(p*(1+1*2^l*3^m)) by simp only [pow_add]; ring] at hg hg'
    exact shift_terminal (g:=k) hu (by omega) hg hg' (by omega)
  rw [show 2^a*3^b*(p*(2^r*3^t)*(2^u*3^v*f))=2^(a+r+u)*3^(b+t+v)*(p*f)
        by simp only [pow_add]; ring] at hg hg'
  exact extra_terminal hu hp hf hg hg' (by omega)

lemma large_addition {n a b x y i j : ℕ} (hu : n ≤ 185) (hx : Reachable x i)
    (hy : Reachable y j) (hxy : x ≤ y) (h45 : 45 ≤ x+y)
    (hr : 100*3^(i+j) < 762*(x+y)^3)
    (hg : 200*2^n ≤ 201*(2^a*3^b*(x+y))) (hg' : 2^a*3^b*(x+y) < 2^n)
    (hc : 2*a+3*b+(i+j)+4+Nat.sqrt n < 2*n) : False := by
  obtain ⟨_,_,hx1,hi⟩ := hx.dec
  have h1 : x=1 := by
    by_contra! h
    by_cases h2 : x=2
    · have h2i : 2 ≤ i := by
        have := hx.complexity_le
        rw [h2,complexity_two] at this
        exact this
      have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h2i) (cube_bound hy)
      rw [← pow_add] at hh
      have hp := Nat.pow_le_pow_left (show 43*(x+y) ≤ 45*y by omega) 3
      rw [mul_pow 43,mul_pow 45] at hp
      omega
    have ht : 3*(x+y) ≤ x*y+9 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x by omega)
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ y by omega)
      rw [hk,hl]
      nlinarith [Nat.zero_le (k*l)]
    have hp := Nat.pow_le_pow_left (show 2*(x+y) ≤ x*y by omega) 3
    rw [mul_pow 2] at hp
    have hh := cube_bound (hx.mul hy)
    omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1+j ≤ i+j by omega)
  rw [pow_add,pow_one] at hh
  have ht := Nat.pow_le_pow_left (show 44*(x+y) ≤ 45*y by omega) 3
  rw [mul_pow 44,mul_pow 45] at ht
  have hsmall : 5*3^j < 14*y^3 := by omega
  rw [h1] at hg hg'
  rcases quarter_profile hy with ⟨r,s,hv,hc'⟩|⟨p,k,r,s,hp,hv,hc'⟩|h
  · rw [show 1+y=1*(1+1*2^r*3^s) by rw [hv]; ring] at hg hg'
    exact shift_terminal (g:=0) hu (by decide) hg hg' (by omega)
  · rw [show 1+y=1*(1+p*2^r*3^s) by rw [hv]; ring] at hg hg'
    exact shift_terminal (g:=k) hu (by omega) hg hg' (by omega)
  omega

-- Carry pure factors down the expression tree. A non-pure product
-- has at least one exceptional factor by the 14/5 profile.
lemma enlarged_gap {n x i a b : ℕ} (hu : n ≤ 185) (hx : Reachable x i)
    (hr : 100*3^i < 762*x^3)
    (hg : 200*2^n ≤ 201*(2^a*3^b*x)) (hg' : 2^a*3^b*x < 2^n)
    (hc : 2*a+3*b+i+4+Nat.sqrt n < 2*n) : False := by
  induction hx generalizing a b with
  | one =>
    exact small_terminal (i:=1) hu (by decide) (by decide) (by decide) (by decide) hg hg' hc
  | @mul x y i j hx hy ihx ihy =>
    rcases quarter_profile hx with ⟨u,v,hv,hi⟩|hp|h
    · have hl : 100*3^j < 762*y^3 := by
        rw [mul_pow,pow_add] at hr
        apply Nat.lt_of_mul_lt_mul_left (a:=x^3)
        rw [mul_left_comm _ 100,mul_left_comm _ 762]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (cube_bound hx))) hr
      rw [show 2^a*3^b*(x*y)=2^(a+u)*3^(b+v)*y by rw [hv,pow_add,pow_add]; ring] at hg hg'
      exact ihy hl hg hg' (by omega)
    · exact extra_product hu hy hp hr hg hg' hc
    rcases quarter_profile hy with ⟨u,v,hv,hj⟩|hp|h'
    · have hl : 100*3^i < 762*x^3 := by
        rw [mul_pow,pow_add] at hr
        apply Nat.lt_of_mul_lt_mul_right (a:=y^3)
        rw [mul_assoc,mul_assoc]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (cube_bound hy))) hr
      rw [show 2^a*3^b*(x*y)=2^(a+u)*3^(b+v)*x by rw [hv,pow_add,pow_add]; ring] at hg hg'
      exact ihx hl hg hg' (by omega)
    · rw [mul_comm x y] at hg hg' hr
      rw [add_comm i j] at hr
      exact extra_product hu hx hp hr hg hg' (by omega)
    have hh := Nat.mul_le_mul h h'
    rw [show 14*x^3*(14*y^3)=196*(x^3*y^3) by ring,
        show 5*3^i*(5*3^j)=25*(3^i*3^j) by ring] at hh
    rw [mul_pow,pow_add] at hr
    omega
  | @add x y i j hx hy _ _ =>
    by_cases h : 45 ≤ x+y
    · rcases le_total x y with he|he
      · exact large_addition hu hx hy he h hr hg hg' hc
      rw [add_comm x y] at hg hg' hr h
      rw [add_comm i j] at hr
      exact large_addition hu hy hx he h hr hg hg' (by omega)
    obtain ⟨_,_,hx1,_⟩ := hx.dec
    exact small_terminal hu (by omega) (by omega) (cube_bound (hx.add hy)) (sum_cube hx hy) hg hg' hc

theorem after_four {n P c : ℕ} (hn : 141 ≤ n) (hu : n ≤ 185) (ho : n%2=1)
    (h : 200*2^n ≤ 201*P) (h' : P < 2^n) (hs : 4+c+Nat.sqrt n < 2*n)
    (hp : Reachable P c ∨ P=1 ∧ c=0) : False := by
  have tab : ∀ i : Fin 23,
      let m := 141+2*i.val
      100*201^3*3^(2*m-Nat.sqrt m-5) < 762*200^3*(2^m)^3 := by decide +kernel
  have ht := tab ⟨(n-141)/2,by omega⟩
  dsimp only at ht
  rw [show 141+2*((n-141)/2)=n by omega] at ht
  have hh := Nat.pow_le_pow_left h 3
  rw [mul_pow 200,mul_pow 201] at hh
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) (show c ≤ 2*n-Nat.sqrt n-5 by omega)
  have hcost : 100*3^c < 762*P^3 := by omega
  rcases hp with hp|⟨rfl,rfl⟩
  · exact enlarged_gap (a:=0) (b:=0) hu hp hcost (by simpa using h) (by simpa using h') (by omega)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

/- With exactly three units removed, a large power of three divides
the leading product. Split it among three factors. If all three contain
3^12 at the last two exponents, test the remaining factor directly. -/
set_option maxRecDepth 4000 in
lemma low_table {n : ℕ} (hn : 141 ≤ n) (hu : n ≤ 181) (ho : n%2=1) :
    let J := (640*(3+Nat.sqrt n)+629)/109+1+(if n=181 then 1 else 0)
    40 ≤ J ∧
    3^J+1*2^n < 2^n%3^14*3^J ∧
    3^(J-13)+2*2^n < 2^n%3^28*3^(J-13) ∧
    3^(J-40)+4*2^n < 2^n%3^(J-40)*3^(J-40) := by
  have tab : ∀ i : Fin 21,
      let m := 141+2*i.val
      let J := (640*(3+Nat.sqrt m)+629)/109+1+(if m=181 then 1 else 0)
      40 ≤ J ∧
      3^J+1*2^m < 2^m%3^14*3^J ∧
      3^(J-13)+2*2^m < 2^m%3^28*3^(J-13) ∧
      3^(J-40)+4*2^m < 2^m%3^(J-40)*3^(J-40) := by
    decide +kernel
  have hh := tab ⟨(n-141)/2,by omega⟩
  dsimp only at hh
  rw [show 141+2*((n-141)/2)=n by omega] at hh
  exact hh

lemma clash {N r s u v K L C : ℕ} (he : 1+r+s=N) (hs : 3^L ∣ s)
    (hr : r ≤ C*u) (hv : 0 < v) (hdiv : 3^K ∣ v) (h : v*u ≤ N)
    (ht : 3^K+C*N < N%3^L*3^K) : False := by
  have hm : N%3^L ≤ 1+r := by
    rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hs,Nat.add_zero,Nat.mod_mod]
    exact Nat.mod_le _ _
  apply (not_le.mpr ht)
  calc
    _ ≤ (1+C*u)*3^K := Nat.mul_le_mul_right _ (by omega)
    _ = 3^K+C*(3^K*u) := by ring
    _ ≤ _ := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right u (Nat.le_of_dvd hv hdiv)).trans h)) _

lemma two_last_values {n d : ℕ} (hn : 183 ≤ n) (hu : n ≤ 185) (ho : n%2=1)
    (hd : d ∣ 2^n-1) (hl : 3^101*d ≤ 2^n)
    (he : 2^n%3^12=(1+d)%3^12) : False := by
  have tab : ∀ k : Fin 2, ∀ i : Fin 60,
      let j := 183+2*k.val
      ¬ (2^j%3^12+3^12*i.val-1) ∣ 2^j-1 := by decide +kernel
  have ht := tab ⟨(n-183)/2,by omega⟩
  have hsmall : (1+d)/3^12 < 60 := by
    have h := hl.trans (Nat.pow_le_pow_right (by decide) hu)
    omega
  have hh := ht ⟨(1+d)/3^12,hsmall⟩
  dsimp only at hh
  rw [show 183+2*((n-183)/2)=n by omega,he,Nat.mod_add_div,show 1+d-1=d by omega] at hh
  exact hh hd

lemma last_stage {n t : ℕ} (hn : 141 ≤ n) (hu : n ≤ 185) (ho : n%2=1)
    (ht : 640*(3+Nat.sqrt n)+629 < 109*t) (ht' : 181 ≤ n → 101 ≤ t) :
    ∃ k l j : ℕ, l+j ≤ k ∧ k ≤ t ∧
      (3^k+1*2^n < 2^n%3^(l+1)*3^k ∨ (183 ≤ n ∧ k=101 ∧ l=11)) ∧
      3^(k-l)+2*2^n < 2^n%3^(j+1)*3^(k-l) ∧
      3^(k-l-j)+4*2^n < 2^n%3^(k-l-j)*3^(k-l-j) := by
  by_cases hh : n ≤ 181
  · obtain ⟨hk,h14,h28,hbig⟩ := low_table hn hh ho
    let k := (640*(3+Nat.sqrt n)+629)/109+1+(if n=181 then 1 else 0)
    have hkt : k ≤ t := by
      unfold k
      by_cases h181 : n=181
      · rw [h181,if_pos rfl,show Nat.sqrt 181=13 by decide +kernel]
        exact ht' h181.ge
      rw [if_neg h181]
      omega
    refine ⟨k,13,27,hk,hkt,.inl h14,h28,?_⟩
    rw [Nat.sub_sub]
    exact hbig
  refine ⟨101,11,28,by decide,ht' (by omega),.inr ⟨by omega,rfl,rfl⟩,?_⟩
  rcases (show n=183 ∨ n=185 by omega) with rfl|rfl <;> decide +kernel

-- After pruning three additions, each of a,b,c occurs with degree at most one.
lemma triple_deep {a b c d D E F G I J L N k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : D ≤ 1) (hF : F ≤ 1) (hG : G ≤ 1) (hL : L ≤ 1)
    (h : 1+(D+E*a+F*b+G*c+I*a*b+J*a*c+L*b*c+a*b*c)*d=N)
    (ha' : 3^k ∣ a) (ht : 3^k+4*N < N%3^k*3^k) : False := by
  have hl : a*(b*c*d) ≤ N := by rw [← h,add_mul,← mul_assoc,← mul_assoc]; omega
  have hr : D+F*b+G*c+L*b*c ≤ 4*(b*c) := by
    have h1 := Nat.mul_le_mul_right b hF
    have h2 := Nat.mul_le_mul_right c hG
    have h3 := Nat.mul_le_mul_right (b*c) hL
    rw [← mul_assoc L] at h3
    have h4 := Nat.le_mul_of_pos_right b hc
    have h5 := Nat.le_mul_of_pos_left c hb
    omega
  exact clash (r:=(D+F*b+G*c+L*b*c)*d) (s:=a*((E+I*b+J*c+b*c)*d))
    (by rw [← h]; ring) (dvd_mul_of_dvd_left ha' _) (by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ hr) ha ha' hl ht

lemma triple_shallow {a b c d D E F G I J L N k l j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : D ≤ 1) (hE : E ≤ 1) (hF : F ≤ 1) (hG : G ≤ 1)
    (hJ : J ≤ 1) (hL : L ≤ 1)
    (h : 1+(D+E*a+F*b+G*c+I*a*b+J*a*c+L*b*c+a*b*c)*d=N)
    (hk : l+j ≤ k) (hab : 3^(k-l) ∣ a*b)
    (ht : 3^(k-l)+2*N < N%3^(j+1)*3^(k-l))
    (ht' : 3^(k-l-j)+4*N < N%3^(k-l-j)*3^(k-l-j)) : False := by
  have h1 : 3^(k-l-j+j) ∣ a*b := by rw [show k-l-j+j=k-l by omega]; exact hab
  rcases power_split (k:=k-l-j) (l:=j) h1 with ha'|hb'
  · exact triple_deep ha hb hc hD hF hG hL h ha' ht'
  rw [mul_comm a b] at h1
  rcases power_split (k:=k-l-j) (l:=j) h1 with hb''|ha'
  · exact triple_deep (d:=d) (E:=F) (I:=I) (J:=L) hb ha hc hD hE hG hJ
      (by rw [← h]; ring) hb'' ht'
  have hd : 3^(j+1) ∣ (a*(E+I*b+J*c+b*c)+b*(F+L*c))*d :=
    dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left ha' _) (dvd_mul_of_dvd_left hb' _)) _
  have hl : a*b*(c*d) ≤ N := by rw [← h,add_mul,← mul_assoc]; omega
  exact clash (r:=(D+G*c)*d) (by rw [← h]; ring) hd
    (by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ (by nlinarith))
    (Nat.mul_pos ha hb) hab hl ht

lemma three_less {a b c k l : ℕ} (hk : l ≤ k) (hd : 3^k ∣ a*b*c)
    (h : ¬ 3^(l+1) ∣ c) : 3^(k-l) ∣ a*b := by
  have hh : 3^(k-l+l) ∣ a*b*c := by rw [Nat.sub_add_cancel hk]; exact hd
  exact (power_split (k:=k-l) (l:=l) hh).resolve_right h

theorem no_triple {a b c d D E F G I J L n t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD1 : D=1) (hE : E ≤ 1) (hF : F ≤ 1) (hG : G ≤ 1)
    (hI : I ≤ 1) (hJ : J ≤ 1) (hL : L ≤ 1)
    (hn : 141 ≤ n) (hu : n ≤ 185) (ho : n%2=1)
    (h : 1+(D+E*a+F*b+G*c+I*a*b+J*a*c+L*b*c+a*b*c)*d=2^n)
    (h3 : ¬3 ∣ d) (hg : 3^t ∣ a*b*c*d) (ht : 640*(3+Nat.sqrt n)+629 < 109*t)
    (ht' : 181 ≤ n → 101 ≤ t) : False := by
  have hD : D ≤ 1 := hD1.le
  obtain ⟨k,l,j,hk,hkt,h14,h28,hbig⟩ := last_stage hn hu ho ht ht'
  have habc : 3^k ∣ a*b*c := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3).pow_left k
    |>.dvd_of_dvd_mul_right ((pow_dvd_pow _ hkt).trans hg)
  by_cases hc' : 3^(l+1) ∣ c
  · by_cases hb' : 3^(l+1) ∣ b
    · by_cases ha' : 3^(l+1) ∣ a
      · have hd : 3^(l+1) ∣ (a*(E+I*b+J*c+b*c)+b*(F+L*c)+c*G)*d :=
          dvd_mul_of_dvd_left (dvd_add (dvd_add (dvd_mul_of_dvd_left ha' _)
            (dvd_mul_of_dvd_left hb' _)) (dvd_mul_of_dvd_left hc' _)) _
        have hle : a*b*c*d ≤ 2^n := by rw [← h,add_mul]; omega
        have hval : 1+D*d+(a*(E+I*b+J*c+b*c)+b*(F+L*c)+c*G)*d=2^n := by rw [← h]; ring
        have hp := Nat.mul_pos (Nat.mul_pos ha hb) hc
        rcases h14 with h14|⟨hn',rfl,rfl⟩
        · exact clash hval hd (Nat.mul_le_mul_right d hD) hp habc hle h14
        have hd' : d ∣ 2^n-1 := by rw [← h, Nat.add_sub_cancel_left]; exact dvd_mul_left _ _
        apply two_last_values hn' hu ho hd' ((Nat.mul_le_mul_right _ (Nat.le_of_dvd hp habc)).trans hle)
        rw [← hval,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod,hD1,one_mul]
      have hh : 3^k ∣ b*c*a := by rw [mul_comm _ a,← mul_assoc]; exact habc
      exact triple_shallow (d:=d) (I:=L) hb hc ha hD hF hG hE hI hJ (by rw [← h]; ring)
        hk (three_less (by omega : l ≤ k) hh ha') h28 hbig
    have hh : 3^k ∣ a*c*b := by rw [mul_right_comm]; exact habc
    exact triple_shallow (d:=d) (I:=J) ha hc hb hD hE hG hF hI hL (by rw [← h]; ring)
      hk (three_less (by omega : l ≤ k) hh hb') h28 hbig
  exact triple_shallow ha hb hc hD hE hF hG hJ hL h hk (three_less (by omega : l ≤ k) habc hc') h28 hbig

theorem tighter_end {d t e B P c n : ℕ} (hn : 181 ≤ n) (hu : n ≤ 185) (ho : n%2=1)
    (h : 288*2^n ≤ 289*P) (h' : P < 2^n)
    (hc : 2*d+3*t+e ≤ c) (hs : 3+c+Nat.sqrt n < 2*n)
    (hp : 2^d*3^t*B=P) (hb : B^256 ≤ 2^(127*e)) : 101 ≤ t := by
  have ht := charge_more (by omega : 200*2^n ≤ 201*P) hp hc hb hs
  have hsq := Nat.sqrt_le_sqrt hn
  rw [show Nat.sqrt 181=13 by decide +kernel] at hsq
  by_contra! hlt
  have ht' : t=100 := by omega
  have hB : B ≤ 8 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 256 ≠ 0)).mp
    apply hb.trans
    have h6 : 127*e ≤ 127*6 := by omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h6).trans (by decide +kernel)
  rw [ht'] at hp
  have hd : n-163 ≤ d := by
    by_contra! hsmall
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right (3^100)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ n-164 by omega))) hB
    rcases (show n=181 ∨ n=183 ∨ n=185 by omega) with rfl|rfl|rfl <;> omega
  have hw : 2^(n-163)*3^100 ∣ P := by
    rw [← hp]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (pow_dvd_pow 2 hd) (dvd_refl _)) _
  obtain ⟨u,he⟩ := hw
  rcases (show n=181 ∨ n=183 ∨ n=185 by omega) with rfl|rfl|rfl <;> omega

lemma after_three {a b c d D E F G I J L n m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : D=1) (hE : E ≤ 1) (hF : F ≤ 1) (hG : G ≤ 1)
    (hI : I ≤ 1) (hJ : J ≤ 1) (hL : L ≤ 1)
    (hn : 141 ≤ n) (hu : n ≤ 185) (ho : n%2=1)
    (h : 1+(D+E*a+F*b+G*c+I*a*b+J*a*c+L*b*c+a*b*c)*d=2^n)
    (h3 : ¬3 ∣ d) (hv : 288*2^n ≤ 289*(a*b*c*d)) (hs : 3+m+Nat.sqrt n < 2*n)
    (hp : Reachable (a*b*c*d) m ∨ a*b*c*d=1 ∧ m=0) : False := by
  rcases split_any hp with ⟨r,t,B,e,he,hc',hb'⟩|⟨p,q,z,i,j,l,hpq,hd,he,hc',hr,hq,hz,hl⟩
  · have hh := charge_more (by omega : 200*2^n ≤ 201*(a*b*c*d)) he hc' hb' hs
    have hg : 3^t ∣ a*b*c*d := by
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact no_triple ha hb hc hD hE hF hG hI hJ hL hn hu ho h h3 hg (by omega) (by
      intro h181
      exact tighter_end h181 hu ho hv (by rw [← h,add_mul]; omega) hc' hs he hb')
  obtain ⟨_,_,hp1,hi⟩ := hr.dec
  have hh := shorten (z:=z) (by omega : 0 < p) hd (inner_small hr hq hpq hd hl).2
  rw [he] at hh
  have h1 : a*b*c*d < 2^n := by rw [← h,add_mul]; omega
  have h2 : q*z ≤ a*b*c*d := by rw [← he,add_mul]; omega
  exact after_four hn hu ho (by omega : 200*2^n ≤ 201*(q*z)) (h2.trans_lt h1)
    (by omega : 4+(j+l)+Nat.sqrt n < 2*n) (pack (.inl hq) hz)

-- Every position of the next addition produces one of three explicit
-- polynomials in v,b,c, with the same leading product v*b*c*d.
theorem three_cutoff {n x r p v b c d : ℕ}
    (hn : 143 ≤ n) (ho : n%2=1)
    (hx : 0 < x) (hr : 0 < r) (hp : 0 < p) (hv : 0 < v)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hd3 : ¬3 ∣ d)
    (h : (1+(x+(r+(p+v)*b)*c)*d=2^n ∨
      1+(x+(r+c)*((p+v)*b))*d=2^n ∨
      1+(x+(r+b)*c)*((p+v)*d)=2^n))
    (hf : 288*2^n ≤ 289*(v*b*c*d))
    (hs : complexity x+complexity r+complexity p+
      (complexity v+(if b=1 then 0 else complexity b)+
        (if c=1 then 0 else complexity c)+(if d=1 then 0 else complexity d))+Nat.sqrt n < 2*n) :
    187 ≤ n ∧ 485*(complexity x+complexity r+complexity p+Nat.sqrt n+1) ≤ 52*n+7 := by
  have hvb := pack (.inl (Reachable.complexity hv)) (empty_reach hb)
  have hvbcd := pack (pack hvb (empty_reach hc)) (empty_reach hd)
  have hf' : 200*2^n ≤ 201*(v*b*c*d) := by omega
  refine ⟨?_,double_budget (unit_cube hvbcd) hf' hs⟩
  by_contra! hlt
  have hlt' : v*b*c*d < 2^n := by
    rcases h with h|h|h <;> rw [← h] <;> ring_nf <;> omega
  have hi : complexity x+complexity r+complexity p ≤ 3 := by
    by_contra! hmore
    exact after_four (by omega) (by omega) ho hf' hlt' (by omega) hvbcd
  have hxx := Reachable.complexity hx
  have hrr := Reachable.complexity hr
  have hpp := Reachable.complexity hp
  obtain ⟨_,_,_,hi'⟩ := hxx.dec
  obtain ⟨_,_,_,hj'⟩ := hrr.dec
  obtain ⟨_,_,_,hl'⟩ := hpp.dec
  have hx1 : x=1 := by have := unit_offset hxx (by omega); omega
  have hr1 : r=1 := by have := unit_offset hrr (by omega); omega
  have hp1 : p=1 := by have := unit_offset hpp (by omega); omega
  rw [hx1,hr1,hp1] at h
  rcases h with h|h|h
  · exact after_three (D:=1) (E:=0) (F:=0) (G:=1) (I:=0) (J:=0) (L:=1) hv hb hc
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) ho (by rw [← h]; ring) hd3 hf (by omega) hvbcd
  · exact after_three (D:=1) (E:=0) (F:=1) (G:=0) (I:=1) (J:=0) (L:=1) hv hb hc
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) ho (by rw [← h]; ring) hd3 hf (by omega) hvbcd
  exact after_three (D:=1) (E:=1) (F:=0) (G:=1) (I:=0) (J:=1) (L:=1) hv hb hc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) ho (by rw [← h]; ring) hd3 hf (by omega) hvbcd

-- At 187 the relaxed fourth-removal gap already fails for 238 * 3^113.
-- This number cannot itself be the leading product for three removals.
set_option maxRecDepth 6000 in
lemma impossible_factor {p v : ℕ} (hp : 1 ≤ p ∧ p ≤ 4) (hv : v ∣ 238*3^113)
    (hs : 730 ≤ p+v) (hd : p+v ∣ 2^187-1) : False := by
  obtain ⟨c,d,hc,hd',h⟩ := Nat.dvd_mul.mp hv
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd'
  have hc' := Nat.le_of_dvd (by decide : 0 < 238) hc
  have tab : ∀ i : Fin 239, i.val ∣ 238 → ∀ j : Fin 114,
      let q := i.val*3^j.val
      ∀ g : Fin 5, 1 ≤ g.val → 730 ≤ g.val+q → ¬ (g.val+q) ∣ 2^187-1 := by
    decide +kernel
  have tt := tab ⟨c,by omega⟩ hc ⟨k,by omega⟩
  dsimp only at tt
  rw [h] at tt
  exact tt ⟨p,by omega⟩ hp.1 hs hd

theorem exact_three_exclusion {n x r p v b c d : ℕ}
    (hn : n=187) (hp : 1 ≤ p ∧ p ≤ 4) (hs : 730 ≤ p+v) (hd : ¬3 ∣ d)
    (hP : v*b*c*d=238*3^113)
    (hw : 730 ≤ d ∨ 1+(x+(r+b)*c)*((p+v)*d)=2^n) : False := by
  subst n
  rcases hw with hw|hw
  · have h1 : d ∣ 238*3^113 := by rw [← hP]; exact dvd_mul_left _ _
    have h2 := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hd).symm.pow_right 113
    have h3 := Nat.le_of_dvd (by decide : 0 < 238) (h2.dvd_of_dvd_mul_right h1)
    omega
  apply impossible_factor hp _ hs
  · rw [← hw,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [← hP]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma exclude_endpoint {n x r p v b c d : ℕ}
    (hx : 0 < x) (hr : 0 < r) (hp : 0 < p) (hv : 0 < v)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hd3 : ¬3 ∣ d) (hs : 730 ≤ p+v)
    (hw : 730 ≤ d ∨ 1+(x+(r+b)*c)*((p+v)*d)=2^n)
    (hl : complexity x+complexity r+complexity p+
      (complexity v+(if b=1 then 0 else complexity b)+
        (if c=1 then 0 else complexity c)+(if d=1 then 0 else complexity d))+Nat.sqrt n < 2*n) :
    n=187 → v*b*c*d ≠ 238*3^113 := by
  rintro rfl hP
  have hcost := unit_cube (pack (pack (pack (.inl (Reachable.complexity hv))
    (empty_reach hb)) (empty_reach hc)) (empty_reach hd))
  rw [hP] at hcost
  have h353 : (3:ℕ)^353 < (238*3^113)^3 := by decide +kernel
  have h0 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (h353.trans_le hcost)
  obtain ⟨_,_,_,hx1⟩ := (Reachable.complexity hx).dec
  obtain ⟨_,_,_,hr1⟩ := (Reachable.complexity hr).dec
  rw [show Nat.sqrt 187=13 by decide +kernel] at hl
  have hp4 : complexity p ≤ 4 := by omega
  have h4 := (cube_bound (Reachable.complexity hp)).trans (Nat.pow_le_pow_right (by decide) hp4)
  have hsmall : p ≤ 4 := by
    by_contra! hh
    have hbad := (Nat.pow_le_pow_left (show 5 ≤ p by omega) 3).trans h4
    contradiction
  exact exact_three_exclusion rfl ⟨hp,hsmall⟩ hs hd3 hP hw

theorem sum_case (hB : H2) {n x r p v b c d : ℕ}
    (hn : 143 ≤ n) (ho : n%2=1)
    (hx : 0 < x) (hr : 0 < r) (hp : 0 < p) (hv : 0 < v)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hd3 : ¬3 ∣ d)
    (h730 : 730 ≤ p+v) (hsmall : p^14 < v) (h14 : 14*complexity p < complexity v)
    (hfac : ∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i+complexity j=complexity v)
    (hhigh : 2^(127*(complexity p+complexity v)) < (p+v)^256)
    (h : (((1+(x+(r+(p+v)*b)*c)*d=2^n ∨ 1+(x+(r+c)*((p+v)*b))*d=2^n) ∧
       730 ≤ d ∧ d^256 ≤ 2^(127*complexity d)) ∨
      (1+(x+(r+b)*c)*((p+v)*d)=2^n ∧ ¬3 ∣ p+v ∧ ((p+v)%8=1 ∨ (p+v)%8=7))))
    (hf : 480*2^n ≤ 481*((p+v)*b*c*d))
    (hs : complexity x+complexity r+complexity p+
      (complexity v+(if b=1 then 0 else complexity b)+
        (if c=1 then 0 else complexity c)+(if d=1 then 0 else complexity d))+Nat.sqrt n < 2*n) : False := by
  have ht := shorten (z:=b*c*d) hp h730 hsmall
  rw [← mul_assoc (p+v),← mul_assoc (p+v),← mul_assoc v,← mul_assoc v] at ht
  have he : (1+(x+(r+(p+v)*b)*c)*d=2^n ∨
      1+(x+(r+c)*((p+v)*b))*d=2^n ∨
      1+(x+(r+b)*c)*((p+v)*d)=2^n) := by
    rcases h with ⟨he|he,_⟩|⟨he,_⟩
    · exact .inl he
    · exact .inr (.inl he)
    exact .inr (.inr he)
  have hf' : 288*2^n ≤ 289*(v*b*c*d) := by omega
  obtain ⟨hcut,hl⟩ := three_cutoff hn ho hx hr hp hv hb hc hd hd3 he hf' hs
  have hend := exclude_endpoint hx hr hp hv hb hc hd hd3 h730
    (by
      rcases h with ⟨_,hd0,_⟩|⟨he0,_⟩
      · exact .inl hd0
      exact .inr he0) hs
  exact (not_le.mpr hs) (hB n x r p v b c d hcut ho hx hr hp hv hb hc hd hd3
    h730 hsmall h14 hfac hhigh h hend hf' hl)

/- The last factor is odd and prime to three. Look for the third
addition there first, then in the two inner factors. -/
lemma plain_last {z n b t B : ℕ} (ho : n%2=1) (hd : z ∣ 2^n-1)
    (hz : 730 ≤ z) (he : 2^b*3^t*B=z)
    (hb : B^256 ≤ 2^(127*(if B=1 then 0 else complexity B))) :
    z^256 ≤ 2^(127*complexity z) := by
  have h8 := factor_residue ho hd
  have h3 := factor_three ho hd
  have hb0 : b=0 := by
    by_contra! h
    have hv : 2 ∣ z := by
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ h) _) _
    omega
  have ht0 : t=0 := by
    by_contra! h
    apply h3
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ h) _) _
  rw [hb0,ht0,pow_zero,pow_zero,one_mul,one_mul] at he
  rw [he,if_neg (by omega : z ≠ 1)] at hb
  exact hb

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1.H2 := by
  intro hA hB n x r s w z hn _ _ _ ho hz hx hr _ hd hw hsmall _ _ hf
  dsimp only
  intro h hy _ _ hcost hnc hmin hmul
  by_contra! hlt
  have hn' : 143 ≤ n := by omega
  have hw0 : 0 < w := by omega
  have hz0 : 0 < z := by omega
  have hs : 2 ≤ s := by
    have ht : 1 ≤ r^14 := Nat.one_le_pow _ _ hr
    omega
  have hs0 : 0 < s := by omega
  have hz1 : z ≠ 1 := by omega
  have hs1 : s ≠ 1 := by omega
  have hw1 : w ≠ 1 := by omega
  have hdz : z ∣ 2^n-1 := ⟨x+(r+s)*w,by rw [← h,Nat.add_sub_cancel,mul_comm]⟩
  have h3 := factor_three ho hdz
  have hfrac := near_product hx hr hd hw hz hsmall hy h
  rw [hcost] at hlt
  rcases priced_split (by omega : 2 ≤ z) with
    ⟨k,l,Z,_,hz',_,hZ⟩|⟨p,v,d,hp,hv,hd0,h730,hp14,h14,hfac,hhigh,he,hc⟩
  case inr =>
    have hd3 : ¬3 ∣ d := fun H => h3 (by rw [he]; exact dvd_mul_of_dvd_right H _)
    have hpv : p+v ∣ 2^n-1 := dvd_trans (show p+v ∣ z from ⟨d,he⟩) hdz
    apply sum_case hB hn' ho hx hr hp hv hs0 hw0 hd0 hd3 h730 hp14 h14 hfac hhigh
    · exact .inr ⟨by rw [← h,he]; ring,factor_three ho hpv,factor_residue ho hpv⟩
    · rw [show (p+v)*s*w*d=s*w*z by rw [he]; ring]
      exact hfrac
    rw [if_neg hs1,if_neg hw1]
    omega
  have hz2 := plain_last ho hdz hz hz' hZ
  rcases priced_split hs with
    ⟨a,t,S,hS,hs',hcs,hs2⟩|⟨p,v,b,hp,hv,hb,h730,hp14,h14,hfac,hhigh,he,hc⟩
  case inr =>
    apply sum_case hB hn' ho hx hr hp hv hb hw0 hz0 h3 h730 hp14 h14 hfac hhigh
    · exact .inl ⟨.inl (by rw [← h,he]; ring),hz,hz2⟩
    · rw [← he]; exact hfrac
    rw [if_neg hw1,if_neg hz1]
    omega
  rcases priced_split hw with
    ⟨b,u,W,hW,hw',hcw,hw2⟩|⟨p,v,b,hp,hv,hb,h730,hp14,h14,hfac,hhigh,he,hc⟩
  case inr =>
    apply sum_case hB hn' ho hx hr hp hv hb hs0 hz0 h3 h730 hp14 h14 hfac hhigh
    · exact .inl ⟨.inr (by rw [← h,he]; ring),hz,hz2⟩
    · rw [← he,mul_comm w]; exact hfrac
    rw [if_neg hs1,if_neg hz1]
    omega
  have hu' := outer_limit (Reachable.complexity hx) hr hs0 hw0 hcost hnc
    hw' hcw.le (empty_reach hW)
  have hu3 : 3^u ∣ w := by rw [← hw']; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨hu,hres⟩ := outer_residue (Reachable.complexity hx) hz h hu3 hu'
  exact powers_case hA hn' ho hz hx hr hs0 hw hd hsmall hf h hfrac hu hres hS hW
    hs' hw' hcs hcw hs2 hw2 hz2 (by
      intro i j hi hj he
      have hstrict := hmul i j hi hj he
      rw [hmin,hcost] at hstrict
      omega) (by omega)

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1
