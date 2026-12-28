import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H1.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H1_R1

open Mathoverflow75792
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1 hiding H1 H2
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1 hiding H1 H2

/- The argument starts at main and normalized_case. First move any
optimally removable threes out of q. A cofactor equal to one may
be represented by the empty product at cost zero.

If the residuals satisfy power bounds, simultaneous binary and ternary
estimates restrict the possible remainder of 2^n-1. Otherwise an optimal
addition in one of them has a small summand. Deleting small summands
leaves products very close to 2^n. Congruences exclude two and three
deletions, and close_shape excludes four, in the stated finite range. -/

/-- After moving all cost-preserving factors of three into the exponent,
the remaining two factors satisfy quantitative power bounds. -/
def H1 : Prop :=
  ∀ n z t x q b B : ℕ, 565 ≤ n → n%2=1 → 730 ≤ z → 18 ≤ t → 0 < x → 0 < q →
    let d := x+3^t*q
    let c := if q=1 then 0 else complexity q
    d*z+1=2^n → x^17 < 3^t*q → x^10 < 2^t → 2^n ≤ 2^(15*t)*z^2 →
    2^n%(3^t*z)=x*z+1 → (∀ j : ℕ, j < n → 2^j%(3^t*z) ≠ x*z+1) →
    (∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ∣ x*z+1) →
    485*(complexity x+Nat.sqrt n+2) ≤ 52*n →
    complexity d=complexity x+(3*t+c) → 2^(complexity d+2) < d^2 →
    complexity (d*z)=complexity d+complexity z →
    (∀ i j : ℕ, 0 < i → 0 < j → i+j=d*z → complexity (d*z) < complexity i+complexity j) →
    (∀ w : ℕ, q=3*w → c < 3+(if w=1 then 0 else complexity w)) →
    ¬3 ∣ x → x%3=z%3 → (x+q)%2=1 → (x+3^(t%2)*q)%8+z%8=8 → (q=1 → 4 ≤ x) →
    complexity x+c+complexity z < complexity (x*z)+complexity (q*z) →
    complexity x < complexity (x*z) → c < complexity (q*z) →
    0 < B → q=2^b*B → c=2*b+(if B=1 then 0 else complexity B) →
    B^256 ≤ 2^(127*(if B=1 then 0 else complexity B)) → z^256 ≤ 2^(127*complexity z) →
    let A := complexity x+Nat.sqrt n
    5*n+635*A+632 < 117*t → 20*n+1900*A+1891 < 375*t →
    640*A+637 < 109*t → 10*n+635*A+632 < 10*b+124*t →
    2^b ≤ x*z+1 → (2^b ≤ 3^t*B ∨ (2^b)^2 ≤ x*(x*z+1)) →
    2*n ≤ complexity d+complexity z+Nat.sqrt n

/-- Otherwise an efficient addition with an optimal product as its larger
child occurs in z or, if z satisfies the power bound, in q. -/
def H2 : Prop :=
  ∀ n z t x q p v u : ℕ, 181 ≤ n → n%2=1 → 730 ≤ z → 18 ≤ t → 0 < x → 0 < q →
    let d := x+3^t*q
    let c := if q=1 then 0 else complexity q
    d*z+1=2^n → x^17 < 3^t*q → x^10 < 2^t → 2^n ≤ 2^(15*t)*z^2 →
    2^n%(3^t*z)=x*z+1 → (∀ j : ℕ, j < n → 2^j%(3^t*z) ≠ x*z+1) →
    (∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ∣ x*z+1) →
    485*(complexity x+Nat.sqrt n+2) ≤ 52*n →
    complexity d=complexity x+(3*t+c) → 2^(complexity d+2) < d^2 →
    complexity (d*z)=complexity d+complexity z →
    (∀ i j : ℕ, 0 < i → 0 < j → i+j=d*z → complexity (d*z) < complexity i+complexity j) →
    (∀ w : ℕ, q=3*w → c < 3+(if w=1 then 0 else complexity w)) →
    ¬3 ∣ x → x%3=z%3 → (x+q)%2=1 → (x+3^(t%2)*q)%8+z%8=8 → (q=1 → 4 ≤ x) →
    complexity x+c+complexity z < complexity (x*z)+complexity (q*z) →
    complexity x < complexity (x*z) → c < complexity (q*z) →
    0 < p → 0 < v → 0 < u → 730 ≤ p+v → p^14 < v → 14*complexity p < complexity v →
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i+complexity j=complexity v) →
    2^(127*(complexity p+complexity v)) < (p+v)^256 →
    485*(complexity x+complexity p+Nat.sqrt n+1) ≤ 52*n+7 →
    let price := complexity p+complexity v+(if u=1 then 0 else complexity u)
    ((2^(127*complexity z) < z^256 ∧ z=(p+v)*u ∧ complexity z=price) ∨
     (z^256 ≤ 2^(127*complexity z) ∧ q=(p+v)*u ∧ c=price ∧
       ¬∃ b B : ℕ, 0 < B ∧ q=2^b*B ∧ c=2*b+(if B=1 then 0 else complexity B) ∧
         B^256 ≤ 2^(127*(if B=1 then 0 else complexity B)))) →
    2*n ≤ complexity d+complexity z+Nat.sqrt n

lemma low_classes {x q t n z : ℕ} (hn : 140 < n) (ho : n%2=1) (ht : 18 ≤ t)
    (he : (x+3^t*q)*z+1=2^n) :
    ¬3 ∣ x ∧ x%3=z%3 ∧ (x+q)%2=1 ∧
    (x+3^(t%2)*q)%8 + z%8 = 8 := by
  have hd : x+3^t*q ∣ 2^n-1 := ⟨z,by omega⟩
  have hz : z ∣ 2^n-1 := ⟨x+3^t*q,by rw [mul_comm]; omega⟩
  have hd8 := factor_residue ho hd
  have hz8 := factor_residue ho hz
  have h3 : 3 ∣ 3^t*q := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hx3 : ¬3 ∣ x := fun h => factor_three ho hd (dvd_add h h3)
  have hn3 : 2^n%3=2 := by
    rw [period (by decide : 2^2 ≡ 1 [MOD 3]),ho]
    decide
  have hn8 : 2^n%8=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ n))
  have ht8 := period (by decide : 3^2 ≡ 1 [MOD 8]) t
  have h8 : (x+3^t*q)%8 = (x+3^(t%2)*q)%8 := by
    rw [Nat.add_mod,Nat.mul_mod,ht8,← Nat.mul_mod,← Nat.add_mod]
  rw [← he,Nat.add_mod,Nat.mul_mod,Nat.add_mod x,Nat.mod_eq_zero_of_dvd h3] at hn3
  rw [← he,Nat.add_mod,Nat.mul_mod] at hn8
  have hxz : x%3=z%3 := by
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;>
      rcases (show z%3=0 ∨ z%3=1 ∨ z%3=2 by omega) with g|g|g <;>
      rw [h,g] at hn3 <;> omega
  have hs : (x+3^t*q)%8+z%8=8 := by
    rcases hd8 with h|h <;> rcases hz8 with g|g <;> rw [h,g] at hn8 <;>
      omega
  have ht2 : 3^t%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have h2 : (x+3^t*q)%2=(x+q)%2 := by
    rw [Nat.add_mod,Nat.mul_mod,ht2,one_mul,Nat.mod_mod,← Nat.add_mod]
  exact ⟨hx3,hxz,by omega,by omega⟩

lemma plus_one {x a : ℕ} (hx : Reachable x a) : x+1 ≤ 2^a := by
  obtain ⟨_,_,_,ha⟩ := hx.dec
  change x < 2^a
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply lt_of_le_of_lt (cube_bound hx)
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

lemma tiny_shift {x q t : ℕ} (hq : 0 < q) (ht : 18 ≤ t)
    (hh : x^10 < 2^t) : 4096*(x+1) ≤ 3^t*q := by
  have h : 4*(x+1) ≤ 2^t := by
    by_cases h : x ≤ 1
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) ht
      omega
    have h8 := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 2 ≤ x by omega) 9)
    rw [← pow_succ,show (9:ℕ)+1=10 by decide] at h8
    omega
  have hp : 1024*2^t ≤ (3:ℕ)^t := by
    clear h hh
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t _ ih => rw [pow_succ,pow_succ]; omega
  rw [show 4096*(x+1)=1024*(4*(x+1)) by ring]
  exact (Nat.mul_le_mul_left _ h).trans (hp.trans (Nat.le_mul_of_pos_right _ hq))

lemma close_root {n x y z : ℕ} (he : (x+y)*z+1=2^n) (hz : 0 < z)
    (hy : 4096*(x+1) ≤ y) : 4096*2^n ≤ 4097*(y*z) := by
  have hh := Nat.mul_le_mul_right z hy
  rw [mul_assoc,add_mul,one_mul] at hh
  rw [add_mul] at he
  omega

lemma tie_price {x q z t c : ℕ} (hx : 0 < x) (hq : 0 < q)
    (hz : 0 < z) (ht : 18 ≤ t) (hq' : Reachable q c ∨ q=1 ∧ c=0)
    (hmin : ∀ i j : ℕ, 0 < i → 0 < j → i+j=(x+3^t*q)*z →
      complexity x+(3*t+c)+complexity z < complexity i+complexity j) :
    complexity x+c+complexity z < complexity (x*z)+complexity (q*z) ∧
    complexity x < complexity (x*z) ∧ c < complexity (q*z) := by
  have hqz := Nat.mul_pos hq hz
  have hxz := Nat.mul_pos hx hz
  have h1 := hmin (x*z) (3^t*(q*z)) hxz (by positivity) (by ring)
  have h2 := ((Reachable.pow 3 t (by decide) (by omega)).mul
    (Reachable.complexity hqz)).complexity_le
  have h3 := ((Reachable.complexity hx).mul (Reachable.complexity hz)).complexity_le
  have h4 : complexity (q*z) ≤ c+complexity z := by
    rcases hq' with h|⟨rfl,rfl⟩
    · exact (h.mul (Reachable.complexity hz)).complexity_le
    simp
  omega

-- Write x*z+1 as 2^b*u. A second division by 2^b puts x*u
-- and the complementary factor h in the same residue class.
theorem binary_cut {x h z b n : ℕ} (ho : n%2=1) (hz : 0 < z)
    (hx : x+1 ≤ h) (he : (x+2^b*h)*z+1=2^n) :
    2^b ≤ x*z+1 ∧ (2^b ≤ h ∨ (2^b)^2 ≤ x*(x*z+1)) := by
  have hpos : 0 < h*z := Nat.mul_pos (by omega) hz
  have hN : x*z+1+2^b*(h*z)=2^n := by rw [← he]; ring
  have hbn : b ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ hpos).trans (by omega))
  have hd : 2^b ∣ x*z+1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right _ (h*z))).mpr
    rw [hN]
    exact pow_dvd_pow _ hbn
  have hl := Nat.le_of_dvd (by omega) hd
  refine ⟨hl,?_⟩
  have hh : x*z+1 ≤ h*z := by
    have := Nat.mul_le_mul_right z hx
    rw [add_mul,one_mul] at this
    omega
  have hbn' : 2*b ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [two_mul,pow_add]
    exact (Nat.mul_le_mul_left _ (hl.trans hh)).trans (by omega)
  obtain ⟨u,hu⟩ := hd
  have hb : 2^b ∣ u+h*z := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2^b by positivity)
    rw [← pow_add,mul_add,← hu,hN]
    exact pow_dvd_pow _ (by omega)
  have hr : x*u ≡ h [MOD 2^b] := by
    have h1 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hb x)
    have h2 : x*(u+h*z)+h=x*u+2^b*(h*u) := by
      have : x*(u+h*z)+h=x*u+h*(x*z+1) := by ring
      rw [this,hu]; ring
    change x*u%2^b=h%2^b
    rw [← Nat.add_mul_mod_self_left (x*u) (2^b) (h*u),← h2,Nat.add_mod,h1,
      zero_add,Nat.mod_mod]
  by_contra! hlt
  rw [hu,mul_left_comm x] at hlt
  have hx' : x*u < 2^b := Nat.lt_of_mul_lt_mul_left (a:=2^b) (by rw [← pow_two]; exact hlt.2)
  have hxu : x*u=h := by
    unfold Nat.ModEq at hr
    rwa [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hlt.1] at hr
  have heq : 2^n=(2^b*u)^2 := by
    rw [← hN,hu,← hxu]
    calc
      _ = 2^b*u*(x*z+1) := by ring
      _ = _ := by rw [hu,pow_two]
  have hn3 : 2^n%3=2 := by rw [period (by decide : 2^2 ≡ 1 [MOD 3]),ho]; decide
  rw [heq,Nat.pow_mod] at hn3
  rcases (show (2^b*u)%3=0 ∨ (2^b*u)%3=1 ∨ (2^b*u)%3=2 by omega) with h|h|h <;>
    rw [h] at hn3 <;> contradiction

lemma double_lock {x h z b a : ℕ} (hx : Reachable x a) (hz : 0 < z)
    (hl : 2^b ≤ x*z+1) (hb : 2^b ≤ h ∨ (2^b)^2 ≤ x*(x*z+1)) (hh : 0 < h) :
    (2^b)^2 ≤ (2^a)^2*(h*z) := by
  have hx1 := plus_one hx
  have h1 : x*z+1 ≤ 2^a*z := by
    have := Nat.mul_le_mul_right z hx1
    rw [add_mul,one_mul] at this
    omega
  rcases hb with hb|hb
  · rw [pow_two (2^b)]
    have h2 := Nat.mul_le_mul (hl.trans h1) hb
    have h3 : 2^a ≤ (2^a)^2 := Nat.le_self_pow (by decide) _
    rw [mul_assoc,mul_comm z h] at h2
    exact h2.trans (Nat.mul_le_mul_right _ h3)
  have h2 := Nat.mul_le_mul (show x ≤ 2^a by omega) h1
  rw [← mul_assoc (2^a),← pow_two] at h2
  exact (hb.trans h2).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hh))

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
    rw [← pow_mul,← pow_mul,show 127*e*5=635*e by omega,
      show (256:ℕ)*5=1280 by decide] at h5
    exact h5
  have hh : P^1280 ≤ 2^(d*1280+2029*t+635*e) := by
    rw [← hp,mul_pow,mul_pow,← pow_mul 2,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hb'
  have hm := h2.trans (Nat.mul_le_mul_left _ hh)
  rw [← pow_mul,← pow_add] at hm
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hm
  omega

lemma charge_five {n a c d t e P B : ℕ} (h : 1024*2^n ≤ 1025*P)
    (hp : 2^d*3^t*B=P) (hc : 2*d+3*t+e ≤ c)
    (hb : B^256 ≤ 2^(127*e)) (hs : a+c+Nat.sqrt n < 2*n) :
    640*(a+Nat.sqrt n)+637+5*e < 109*t ∧
    10*n+635*(a+Nat.sqrt n)+632 < 10*d+124*t := by
  have h2 := power_ratio h (by decide) (by decide +kernel : (1025:ℕ)^1280 ≤ 2^2*1024^1280)
  have := charge_at h2 hp hc hb hs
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

lemma first_height {x z b t B a e n : ℕ} (hx : Reachable x a)
    (hz : 0 < z) (hzb : z ≤ B) (hb : B^256 ≤ 2^(127*e))
    (hxb : 2^b ≤ x*z+1) (h : 2^n ≤ 2*(2^b*3^t*B))
    (hc : 640*(a+Nat.sqrt n)+637+5*e < 109*t) :
    5*n+635*(a+Nat.sqrt n)+632 < 117*t := by
  have hh : 2^b ≤ 2^a*B := by
    have h1 := Nat.mul_le_mul (plus_one hx) hzb
    rw [add_mul,one_mul] at h1
    omega
  have hw : 2^n ≤ 2^(1+a+e)*3^t := by
    calc
      _ ≤ 2*(2^b*3^t*B) := h
      _ ≤ 2*(2^a*B*3^t*B) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))
      _ = 2^(1+a)*B^2*3^t := by rw [pow_add]; ring
      _ ≤ _ := by
        rw [pow_add 2 (1+a)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (reduced_size hb))
  have hh5 := Nat.pow_le_pow_left hw 5
  rw [mul_pow,← pow_mul,← pow_mul] at hh5
  have hp := hh5.trans (Nat.mul_le_mul_left _ (ternary_size t))
  rw [← pow_add] at hp
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

lemma second_height {b t B a e n : ℕ}
    (hb : B^256 ≤ 2^(127*e)) (hxb : (2^b)^2 ≤ (2^a)^2*(3^t*B))
    (h : 2^n ≤ 2*(2^b*3^t*B)) (hc : 640*(a+Nat.sqrt n)+637+5*e < 109*t) :
    20*n+1900*(a+Nat.sqrt n)+1891 < 375*t := by
  have hw : (2^n)^2 ≤ 2^(2+2*a)*(3^t*B)^3 := by
    calc
      _ ≤ (2*(2^b*3^t*B))^2 := Nat.pow_le_pow_left h _
      _ = 2^2*((2^b)^2*(3^t*B)^2) := by ring
      _ ≤ 2^2*((2^a)^2*(3^t*B)*(3^t*B)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hxb)
      _ = _ := by rw [pow_add,mul_comm 2 a,pow_mul]; ring
  have h30 : (3^t*B)^30 ≤ 2^(48*t+15*e) := by
    have ht := Nat.pow_le_pow_left (ternary_size t) 6
    have hb' := Nat.pow_le_pow_left (reduced_size hb) 15
    rw [← pow_mul (3^t),← pow_mul 2,show 8*t*6=48*t by omega] at ht
    rw [← pow_mul,← pow_mul,Nat.mul_comm e] at hb'
    rw [mul_pow,pow_add]
    exact Nat.mul_le_mul ht hb'
  have hh := Nat.pow_le_pow_left hw 10
  rw [mul_pow,← pow_mul (3^t*B),← pow_mul (2^n),← pow_mul 2,← pow_mul 2] at hh
  have hp := hh.trans (Nat.mul_le_mul_left _ h30)
  rw [← pow_add] at hp
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

lemma cutoff {x y z n a c b t B e h : ℕ} (hx : Reachable x a)
    (ho : n%2=1) (hz : 0 < z) (hh : x+1 ≤ h) (he : (x+y)*z+1=2^n)
    (hy : y=2^b*h) (hzB : z ≤ B) (hV : h*z=3^t*B)
    (hcost : 2*b+3*t+e ≤ c) (hB : B^256 ≤ 2^(127*e))
    (hr : 1024*2^n ≤ 1025*(y*z)) (hs : a+c+Nat.sqrt n < 2*n) :
    5*n+635*(a+Nat.sqrt n)+632 < 117*t ∧
    20*n+1900*(a+Nat.sqrt n)+1891 < 375*t ∧
    640*(a+Nat.sqrt n)+637 < 109*t ∧
    10*n+635*(a+Nat.sqrt n)+632 < 10*b+124*t := by
  have hp : 2^b*3^t*B=y*z := by rw [mul_assoc,← hV,hy,mul_assoc]
  have hN : 2^n ≤ 2*(2^b*3^t*B) := by rw [hp]; omega
  obtain ⟨hc,hwt⟩ := charge_five hr hp hcost hB hs
  rw [hy] at he
  obtain ⟨h1,h2⟩ := binary_cut ho hz hh he
  have hb := double_lock hx hz h1 h2 (by omega)
  rw [hV] at hb
  exact ⟨first_height hx hz hzB hB h1 hN hc,second_height hB hb hN hc,by omega,hwt⟩

-- In each of four ranges for the exponent b, choose divisors
-- m and w of the large summand for the cases x=1 and cost(x)≥2.
-- Only the displayed pairs (n,m) can survive the first estimate.
set_option maxRecDepth 8000 in
lemma mixed_table {n r k l : ℕ} (hn : 141 ≤ n) (hu : n ≤ 563) (ho : n%2=1)
    (h : (r=0 ∧ k=(10*n+635*(1+Nat.sqrt n)+602)/124+1 ∧ l=(10*n+635*(2+Nat.sqrt n)+602)/124+1) ∨
      (r=4 ∧ k=(10*n+635*(1+Nat.sqrt n)+522)/124+1 ∧ l=(10*n+635*(2+Nat.sqrt n)+522)/124+1) ∨
      (r=12 ∧ k=(10*n+635*(1+Nat.sqrt n)+332)/124+1 ∧ l=(10*n+635*(2+Nat.sqrt n)+332)/124+1) ∨
      (r=31 ∧ k=(5*n+635*(1+Nat.sqrt n)+632)/117+1 ∧ l=(5*n+635*(2+Nat.sqrt n)+632)/117+1)) :
    let D := 2^n-1
    let m := 2^(max 1 r)*3^k
    let w := 2^r*3^l
    4*D < D%w*w ∧ (D%m*m ≤ D → D < (D%m+m*691)*m ∧
        ((n=525 ∧ m=2^1*3^165) ∨
          (n=527 ∧ m=2^1*3^166) ∨
          (n=547 ∧ m=2^1*3^172) ∨
          (n=551 ∧ m=2^1*3^173) ∨
          (n=553 ∧ m=2^1*3^173) ∨
          (n=553 ∧ m=2^4*3^172) ∨
          (n=555 ∧ m=2^1*3^173) ∨
          (n=555 ∧ m=2^4*3^172) ∨
          (n=557 ∧ m=2^1*3^173) ∨
          (n=557 ∧ m=2^4*3^173) ∨
          (n=559 ∧ m=2^1*3^173) ∨
          (n=559 ∧ m=2^4*3^173) ∨
          (n=561 ∧ m=2^1*3^174) ∨
          (n=561 ∧ m=2^4*3^173) ∨
          (n=561 ∧ m=2^12*3^171) ∨
          (n=563 ∧ m=2^1*3^174) ∨
          (n=563 ∧ m=2^4*3^173) ∨
          (n=563 ∧ m=2^12*3^171))) := by
  have tab : ∀ i : Fin 212,
      let n := 141+2*i.val
      let D := 2^n-1
      let ok := fun (r k l : ℕ) =>
        let m := 2^(max 1 r)*3^k
        let w := 2^r*3^l
        decide (4*D < D%w*w ∧ (D%m*m ≤ D → D < (D%m+m*691)*m ∧
          ((n=525 ∧ m=2^1*3^165) ∨
          (n=527 ∧ m=2^1*3^166) ∨
          (n=547 ∧ m=2^1*3^172) ∨
          (n=551 ∧ m=2^1*3^173) ∨
          (n=553 ∧ m=2^1*3^173) ∨
          (n=553 ∧ m=2^4*3^172) ∨
          (n=555 ∧ m=2^1*3^173) ∨
          (n=555 ∧ m=2^4*3^172) ∨
          (n=557 ∧ m=2^1*3^173) ∨
          (n=557 ∧ m=2^4*3^173) ∨
          (n=559 ∧ m=2^1*3^173) ∨
          (n=559 ∧ m=2^4*3^173) ∨
          (n=561 ∧ m=2^1*3^174) ∨
          (n=561 ∧ m=2^4*3^173) ∨
          (n=561 ∧ m=2^12*3^171) ∨
          (n=563 ∧ m=2^1*3^174) ∨
          (n=563 ∧ m=2^4*3^173) ∨
          (n=563 ∧ m=2^12*3^171))))
      (ok 0 ((10*n+635*(1+Nat.sqrt n)+602)/124+1) ((10*n+635*(2+Nat.sqrt n)+602)/124+1) &&
        ok 4 ((10*n+635*(1+Nat.sqrt n)+522)/124+1) ((10*n+635*(2+Nat.sqrt n)+522)/124+1) &&
        ok 12 ((10*n+635*(1+Nat.sqrt n)+332)/124+1) ((10*n+635*(2+Nat.sqrt n)+332)/124+1) &&
        ok 31 ((5*n+635*(1+Nat.sqrt n)+632)/117+1) ((5*n+635*(2+Nat.sqrt n)+632)/117+1)) = true := by
    decide +kernel
  have hh := tab ⟨(n-141)/2,by omega⟩
  dsimp only at hh
  rw [show 141+2*((n-141)/2)=n by omega] at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact hh.1.1.1
  · exact hh.1.1.2
  · exact hh.1.2
  exact hh.2

-- For these pairs z has the form (2^n-1)%m + m*j, with j below 691.
-- The following finite certificate checks the divisibility directly.
set_option maxRecDepth 18000 in
lemma no_divisor {n m j : ℕ} (hj : j < 691)
    (h : (n=525 ∧ m=2^1*3^165) ∨
          (n=527 ∧ m=2^1*3^166) ∨
          (n=547 ∧ m=2^1*3^172) ∨
          (n=551 ∧ m=2^1*3^173) ∨
          (n=553 ∧ m=2^1*3^173) ∨
          (n=553 ∧ m=2^4*3^172) ∨
          (n=555 ∧ m=2^1*3^173) ∨
          (n=555 ∧ m=2^4*3^172) ∨
          (n=557 ∧ m=2^1*3^173) ∨
          (n=557 ∧ m=2^4*3^173) ∨
          (n=559 ∧ m=2^1*3^173) ∨
          (n=559 ∧ m=2^4*3^173) ∨
          (n=561 ∧ m=2^1*3^174) ∨
          (n=561 ∧ m=2^4*3^173) ∨
          (n=561 ∧ m=2^12*3^171) ∨
          (n=563 ∧ m=2^1*3^174) ∨
          (n=563 ∧ m=2^4*3^173) ∨
          (n=563 ∧ m=2^12*3^171)) :
    ¬ ((2^n-1)%m+m*j) ∣ 2^n-1 := by
  have chk : ∀ i : Fin 691,
      let test := fun (n m : ℕ) => decide (¬ ((2^n-1)%m+m*i.val) ∣ 2^n-1)
      (test 525 (2^1*3^165) &&
        test 527 (2^1*3^166) &&
        test 547 (2^1*3^172) &&
        test 551 (2^1*3^173) &&
        test 553 (2^1*3^173) &&
        test 553 (2^4*3^172) &&
        test 555 (2^1*3^173) &&
        test 555 (2^4*3^172) &&
        test 557 (2^1*3^173) &&
        test 557 (2^4*3^173) &&
        test 559 (2^1*3^173) &&
        test 559 (2^4*3^173) &&
        test 561 (2^1*3^174) &&
        test 561 (2^4*3^173) &&
        test 561 (2^12*3^171) &&
        test 563 (2^1*3^174) &&
        test 563 (2^4*3^173) &&
        test 563 (2^12*3^171)) = true := by decide +kernel
  have hh := chk ⟨j,hj⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases h with ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩
  · exact hh.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact hh.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.1.2
  · exact hh.1.1.1.1.1.2
  · exact hh.1.1.1.1.2
  · exact hh.1.1.1.2
  · exact hh.1.1.2
  · exact hh.1.2
  exact hh.2

lemma choose_band {n a b t : ℕ}
    (ht : 5*n+635*(a+Nat.sqrt n)+632 < 117*t)
    (hwt : 10*n+635*(a+Nat.sqrt n)+632 < 10*b+124*t) :
    ∃ r k l : ℕ,
      ((r=0 ∧ k=(10*n+635*(1+Nat.sqrt n)+602)/124+1 ∧ l=(10*n+635*(2+Nat.sqrt n)+602)/124+1) ∨
       (r=4 ∧ k=(10*n+635*(1+Nat.sqrt n)+522)/124+1 ∧ l=(10*n+635*(2+Nat.sqrt n)+522)/124+1) ∨
       (r=12 ∧ k=(10*n+635*(1+Nat.sqrt n)+332)/124+1 ∧ l=(10*n+635*(2+Nat.sqrt n)+332)/124+1) ∨
       (r=31 ∧ k=(5*n+635*(1+Nat.sqrt n)+632)/117+1 ∧ l=(5*n+635*(2+Nat.sqrt n)+632)/117+1)) ∧
      r ≤ b ∧ (a=1 → k ≤ t) ∧ (2 ≤ a → l+(a-2) ≤ t) := by
  by_cases h0 : b ≤ 3
  · exact ⟨0, (10*n+635*(1+Nat.sqrt n)+602)/124+1, (10*n+635*(2+Nat.sqrt n)+602)/124+1,
      .inl ⟨rfl,rfl,rfl⟩, by omega, by omega, by omega⟩
  by_cases h1 : b ≤ 11
  · exact ⟨4, (10*n+635*(1+Nat.sqrt n)+522)/124+1, (10*n+635*(2+Nat.sqrt n)+522)/124+1,
      .inr (.inl ⟨rfl,rfl,rfl⟩), by omega, by omega, by omega⟩
  by_cases h2 : b ≤ 30
  · exact ⟨12, (10*n+635*(1+Nat.sqrt n)+332)/124+1, (10*n+635*(2+Nat.sqrt n)+332)/124+1,
      .inr (.inr (.inl ⟨rfl,rfl,rfl⟩)), by omega, by omega, by omega⟩
  exact ⟨31, (5*n+635*(1+Nat.sqrt n)+632)/117+1, (5*n+635*(2+Nat.sqrt n)+632)/117+1,
      .inr (.inr (.inr ⟨rfl,rfl,rfl⟩)), by omega, by omega, by omega⟩

lemma inside_range {x y z m n : ℕ} (he : (x+y)*z+1=2^n) (hd : m ∣ y) :
    (2^n-1)%m ≤ x*z := by
  have h : 2^n-1 = x*z+y*z := by rw [← he,Nat.add_sub_cancel,add_mul]
  rw [h,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd z)]
  simp only [Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_le _ _

theorem large_factor_min {n x y z b t a : ℕ} (hx : Reachable x a)
    (hn : 140 < n) (ho : n%2=1) (hy : 0 < y) (he : (x+y)*z+1=2^n)
    (hd : 2^b*3^t ∣ y) (ht : 5*n+635*(a+Nat.sqrt n)+632 < 117*t)
    (hwt : 10*n+635*(a+Nat.sqrt n)+632 < 10*b+124*t) : 565 ≤ n := by
  by_contra! h
  obtain ⟨r,k,l,hw,hr,hk,hl'⟩ := choose_band ht hwt
  obtain ⟨hu,hl⟩ := mixed_table hn (by omega) ho hw
  have hval : 2^n-1 = (x+y)*z := by omega
  have hyv : y*z ≤ 2^n-1 := by rw [hval,add_mul]; omega
  obtain ⟨_,_,hx1,ha⟩ := hx.dec
  by_cases ha1 : a=1
  · have hx' : x=1 := by
      have hh := plus_one hx
      rw [ha1] at hh
      omega
    let m := 2^(max 1 r)*3^k
    have h2 : 2 ∣ y := by
      have hr' := factor_residue ho (show x+y ∣ 2^n-1 from ⟨z,hval⟩)
      omega
    have hm2 : 2^(max 1 r) ∣ y := by
      rcases le_total 1 r with h|h
      · rw [max_eq_right h]
        exact ((pow_dvd_pow 2 hr).trans (dvd_mul_right _ _)).trans hd
      rwa [max_eq_left h,pow_one]
    have hm3 : 3^k ∣ y := ((pow_dvd_pow 3 (hk ha1)).trans (dvd_mul_left _ _)).trans hd
    have hd' : m ∣ y :=
      ((by decide : Nat.Coprime 2 3).pow _ _).mul_dvd_of_dvd_of_dvd hm2 hm3
    have hr' : (2^n-1)%m = z%m := by
      rw [hval,hx',add_mul,one_mul,Nat.add_mod,Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left hd' z)]
      simp only [Nat.add_zero,Nat.mod_mod]
    have hle : z*m ≤ 2^n-1 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd hy hd')).trans hyv
    obtain ⟨hb,hrange⟩ := hl ((Nat.mul_le_mul_right _
      (hr'.trans_le (Nat.mod_le _ _))).trans hle)
    have hj : z/m < 691 := by
      by_contra! hv
      have hi : (2^n-1)%m+m*691 ≤ z := by
        rw [hr']
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _).trans
          (Nat.mod_add_div z m).le
      exact (not_le.mpr hb) ((Nat.mul_le_mul_right _ hi).trans hle)
    have hm : (2^n-1)%m+m*(z/m)=z := by rw [hr',Nat.mod_add_div]
    apply no_divisor hj hrange
    change (2^n-1)%m+m*(z/m) ∣ 2^n-1
    rw [hm,hval]
    exact dvd_mul_left _ _
  let w := 2^r*3^l
  have ht' := hl' (by omega)
  have hh : w*3^(a-2) ∣ y := by
    unfold w
    rw [mul_assoc,← pow_add]
    exact (Nat.mul_dvd_mul (pow_dvd_pow 2 hr) (pow_dvd_pow 3 ht')).trans hd
  have hx' : x ≤ 4*3^(a-2) := by
    have h2 := plus_one hx
    have hp : 2^a = 4*2^(a-2) := by rw [show (4:ℕ)=2^2 by decide,← pow_add]; congr 1; omega
    rw [hp] at h2
    exact (show x ≤ 4*2^(a-2) by omega).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  have hdiv : w ∣ y := dvd_trans (dvd_mul_right _ _) hh
  have hstop : (2^n-1)%w*w ≤ 4*(2^n-1) := by
    calc
      _ ≤ (4*3^(a-2)*z)*w := Nat.mul_le_mul_right _
        ((inside_range he hdiv).trans (Nat.mul_le_mul_right _ hx'))
      _ = 4*(w*3^(a-2)*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.le_of_dvd hy hh)).trans hyv)
  exact (not_le.mpr hu) hstop

lemma high_end {x q z n t b B : ℕ}
    (hx : 0 < x) (hz : 0 < z) (hB : 0 < B)
    (hn : 141 ≤ n) (ho : n%2=1) (hx10 : x^10 < 2^t)
    (he : (x+3^t*q)*z+1=2^n) (hq : q=2^b*B)
    (hq' : (if q=1 then 0 else complexity q)=2*b+(if B=1 then 0 else complexity B))
    (hb : B^256 ≤ 2^(127*(if B=1 then 0 else complexity B)))
    (hz' : z^256 ≤ 2^(127*complexity z))
    (hfrac : 4096*2^n ≤ 4097*(3^t*q*z))
    (hcost : complexity x+(3*t+(if q=1 then 0 else complexity q))+complexity z+Nat.sqrt n < 2*n) :
    let A := complexity x+Nat.sqrt n
    565 ≤ n ∧ 5*n+635*A+632 < 117*t ∧ 20*n+1900*A+1891 < 375*t ∧
    640*A+637 < 109*t ∧ 10*n+635*A+632 < 10*b+124*t ∧
    2^b ≤ x*z+1 ∧ (2^b ≤ 3^t*B ∨ (2^b)^2 ≤ x*(x*z+1)) := by
  have hh : x+1 ≤ 3^t*B :=
    (((Nat.le_self_pow (by decide : 10 ≠ 0) x).trans_lt hx10).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).trans_le (Nat.le_mul_of_pos_right _ hB)
  have h1 : 3^t*q=2^b*(3^t*B) := by rw [hq]; ring
  have h2 : 3^t*B*z=3^t*(B*z) := mul_assoc _ _ _
  have h3 : z ≤ B*z := Nat.le_mul_of_pos_left _ hB
  have h4 : (B*z)^256 ≤ 2^(127*((if B=1 then 0 else complexity B)+complexity z)) := by
    rw [mul_pow,mul_add,pow_add]
    exact Nat.mul_le_mul hb hz'
  have hh' := Reachable.complexity hx
  obtain ⟨hv,hw,hl,hu⟩ := cutoff (c:=3*t+(if q=1 then 0 else complexity q)+complexity z)
    hh' ho hz hh he h1 h3 h2 (by omega) h4 (by omega) (by omega)
  have hd : 2^b*3^t ∣ 3^t*q := ⟨B,by rw [hq]; ring⟩
  have hy : 0 < 3^t*q := by rw [hq]; positivity
  have hm := large_factor_min hh' hn ho hy he hd hv hu
  rw [h1] at he
  exact ⟨hm,hv,hw,hl,hu,binary_cut ho hz hh he⟩

lemma unit_digit {x t n z : ℕ} (hn : 140 < n) (ho : n%2=1) (ht : 18 ≤ t)
    (hx : 0 < x) (he : (x+3^t*1)*z+1=2^n) : 4 ≤ x := by
  have hl := (low_classes hn ho ht he).2.2.1
  have hd : (x+3^t*1) ∣ 2^n-1 := ⟨z,by omega⟩
  have h8 := factor_residue ho hd
  have ht8 := period (by decide : 3^2 ≡ 1 [MOD 8]) t
  rw [mul_one,Nat.add_mod,ht8] at h8
  rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;> rw [h] at h8 <;> omega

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

lemma budget_five {l n : ℕ} (hn : 141 ≤ n) (hn' : n ≤ 179)
    (hb : 485*(l+Nat.sqrt n+1) ≤ 52*n+7) : l ≤ 5 := by
  by_cases h : 169 ≤ n
  · have hh := Nat.sqrt_le_sqrt h
    rw [show Nat.sqrt 169=13 by decide +kernel] at hh
    omega
  by_cases h' : 144 ≤ n
  · have hh := Nat.sqrt_le_sqrt h'
    rw [show Nat.sqrt 144=12 by decide +kernel] at hh
    omega
  have hh := Nat.sqrt_le_sqrt hn
  rw [show Nat.sqrt 141=11 by decide +kernel] at hh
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

-- Move every optimally removable three into the displayed power of three.
lemma strip_threes (q : ℕ) (hq : 0 < q) :
    ∃ s w : ℕ, 0 < w ∧ q=3^s*w ∧
      (if q=1 then 0 else complexity q) = 3*s+(if w=1 then 0 else complexity w) ∧
      (∀ v : ℕ, w=3*v → (if w=1 then 0 else complexity w) <
        3+(if v=1 then 0 else complexity v)) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hp : ∀ v : ℕ, q=3*v → (if q=1 then 0 else complexity q) <
        3+(if v=1 then 0 else complexity v)
    · exact ⟨0,q,hq,by simp,by simp,hp⟩
    push Not at hp
    obtain ⟨v,he,hl⟩ := hp
    have hv : 0 < v := by omega
    have hh := empty_min (pack (Or.inl (Reachable.self 3 (by decide))) (empty_reach hv))
    rw [← he] at hh
    obtain ⟨s,w,hw,hev,hc,hf⟩ := ih v (by omega) hv
    refine ⟨s+1,w,hw,?_,by omega,hf⟩
    rw [he,hev,pow_succ',mul_assoc]

lemma no_hidden_three {q b s B f : ℕ} (he : 2^b*3^s*B=q)
    (hc : 2*b+3*s+f ≤ (if q=1 then 0 else complexity q))
    (hr : Reachable B f ∨ B=1 ∧ f=0)
    (ht : ∀ v : ℕ, q=3*v → (if q=1 then 0 else complexity q) <
        3+(if v=1 then 0 else complexity v)) :
    s=0 ∧ (if q=1 then 0 else complexity q)=2*b+f ∧
      (if B=1 then 0 else complexity B)=f := by
  have hB := unit_pos hr
  have hmin := empty_min hr
  have hs : s=0 := by
    by_contra! hne
    let v := 2^b*3^(s-1)*B
    have hv : q=3*v := by
      unfold v
      rw [← he,show 3^s=3*3^(s-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ s)]]
      ring
    have h1 := ht v hv
    have h2 := empty_min (pack (pack (empty_pow (by decide : 0 < 2) b)
      (empty_pow (by decide : 0 < 3) (s-1))) hr)
    change (if v=1 then 0 else complexity v) ≤ _ at h2
    omega
  rw [hs,pow_zero,mul_one] at he
  have hh := empty_min (pack (empty_pow (by decide : 0 < 2) b) (empty_reach hB))
  rw [he] at hh
  exact ⟨hs,by omega,by omega⟩

theorem normalized_choice {w : ℕ} (hw : 0 < w)
    (ht : ∀ v : ℕ, w=3*v → (if w=1 then 0 else complexity w) <
      3+(if v=1 then 0 else complexity v)) :
    (∃ b B : ℕ, 0 < B ∧ w=2^b*B ∧
      (if w=1 then 0 else complexity w)=2*b+(if B=1 then 0 else complexity B) ∧
      B^256 ≤ 2^(127*(if B=1 then 0 else complexity B))) ∨
    (∃ p v u : ℕ, 0 < p ∧ 0 < v ∧ 0 < u ∧ 730 ≤ p+v ∧
      p^14 < v ∧ 14*complexity p < complexity v ∧
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=v ∧ complexity i + complexity j=complexity v) ∧
      2^(127*(complexity p+complexity v)) < (p+v)^256 ∧
      w=(p+v)*u ∧ (if w=1 then 0 else complexity w)=
        complexity p+complexity v+(if u=1 then 0 else complexity u)) := by
  by_cases h1 : w=1
  · exact .inl ⟨0,1,by decide,by simp [h1],by simp [h1],by decide⟩
  rcases exterior (Reachable.complexity hw) rfl (by omega) with
    ⟨b,s,B,f,he,hc,hr,hb⟩|⟨x,y,u,a,c,e,hxy,h730,he,hc,hx,hy,hu,hhigh⟩
  · obtain ⟨rfl,hd,hf⟩ := no_hidden_three he (by rw [if_neg h1]; exact hc) hr ht
    rw [pow_zero,mul_one] at he
    exact .inl ⟨b,B,unit_pos hr,he.symm,by rw [hf]; exact hd,by rw [hf]; exact hb⟩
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
    ⟨i,j,hi,hij,rfl,by omega⟩,hsum,hw',by rw [if_neg h1]; omega⟩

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

set_option maxRecDepth 4000 in
lemma low_table {n : ℕ} (hn : 141 ≤ n) (hu : n ≤ 179) (ho : n%2=1) :
    let K := (640*(2+Nat.sqrt n)+629)/109+1
    let J := (640*(3+Nat.sqrt n)+629)/109+1
    83 ≤ K ∧ 40 ≤ J ∧
    3^K+9*2^n < 2^n%3^24*3^K ∧
    3^60+18*2^n < 2^n%3^60*3^60 ∧
    3^J+1*2^n < 2^n%3^14*3^J ∧
    3^(J-13)+2*2^n < 2^n%3^28*3^(J-13) ∧
    3^(J-40)+4*2^n < 2^n%3^(J-40)*3^(J-40) := by
  have tab : ∀ i : Fin 20,
      let m := 141+2*i.val
      let K := (640*(2+Nat.sqrt m)+629)/109+1
      let J := (640*(3+Nat.sqrt m)+629)/109+1
      83 ≤ K ∧ 40 ≤ J ∧
      3^K+9*2^m < 2^m%3^24*3^K ∧
      3^60+18*2^m < 2^m%3^60*3^60 ∧
      3^J+1*2^m < 2^m%3^14*3^J ∧
      3^(J-13)+2*2^m < 2^m%3^28*3^(J-13) ∧
      3^(J-40)+4*2^m < 2^m%3^(J-40)*3^(J-40) := by
    decide +kernel
  have hh := tab ⟨(n-141)/2,by omega⟩
  dsimp only at hh
  rw [show 141+2*((n-141)/2)=n by omega] at hh
  exact hh

-- If the omitted terms are multiples of 3^L, then the remainder
-- is at most 1+r. The surviving terms are at most C*u, where
-- u is small because a factor v divisible by 3^K has been removed.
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

lemma two_deep {a b c D E F N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : D ≤ 9) (hf : F ≤ 9) (h : 1+(D+E*a+F*b+a*b)*c=N)
    (ha' : 3^60 ∣ a) (ht : 3^60+18*N < N%3^60*3^60) : False := by
  have hl : a*(b*c) ≤ N := by rw [← h,add_mul,← mul_assoc]; omega
  exact clash (r:=(D+F*b)*c) (s:=a*((E+b)*c)) (by rw [← h]; ring)
    (dvd_mul_of_dvd_left ha' _) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right c (by nlinarith))
    ha ha' hl ht

theorem no_pair {n a b c D E F t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : D ≤ 9) (he : E ≤ 9) (hf : F ≤ 9)
    (hn : 141 ≤ n) (hu : n ≤ 179) (ho : n%2=1)
    (h : 1+(D+E*a+F*b+a*b)*c=2^n)
    (h3 : ¬3 ∣ c) (hg : 3^t ∣ a*b*c) (ht : 640*(2+Nat.sqrt n)+629 < 109*t) : False := by
  obtain ⟨hk,_,h24,h60,_⟩ := low_table hn hu ho
  let k := (640*(2+Nat.sqrt n)+629)/109+1
  have hab : 3^k ∣ a*b := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3).pow_left k
    |>.dvd_of_dvd_mul_right ((pow_dvd_pow _ (by unfold k; omega : k ≤ t)).trans hg)
  have hh := dvd_trans (pow_dvd_pow 3 (by unfold k; omega : 60+23 ≤ k)) hab
  rcases power_split (k:=60) (l:=23) hh with ha60|hb24
  · exact two_deep ha hb hd hf h ha60 h60
  rw [Nat.mul_comm a b] at hh
  rcases power_split (k:=60) (l:=23) hh with hb60|ha24
  · exact two_deep (a:=b) (b:=a) (c:=c) (E:=F) hb ha hd he (by rw [← h]; ring) hb60 h60
  have hh' : 3^24 ∣ (E*a+F*b+a*b)*c := dvd_mul_of_dvd_left
    (dvd_add (dvd_add (dvd_mul_of_dvd_right ha24 _) (dvd_mul_of_dvd_right hb24 _))
      (dvd_mul_of_dvd_left ha24 _)) _
  exact clash (r:=D*c) (by rw [← h]; ring) hh' (Nat.mul_le_mul_right c hd)
    (Nat.mul_pos ha hb) hab (by rw [← h,add_mul]; omega) h24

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

lemma triple_shallow {a b c d D E F G I J L N k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : D ≤ 1) (hE : E ≤ 1) (hF : F ≤ 1) (hG : G ≤ 1)
    (hJ : J ≤ 1) (hL : L ≤ 1)
    (h : 1+(D+E*a+F*b+G*c+I*a*b+J*a*c+L*b*c+a*b*c)*d=N)
    (hk : 40 ≤ k) (hab : 3^(k-13) ∣ a*b)
    (ht : 3^(k-13)+2*N < N%3^28*3^(k-13))
    (ht' : 3^(k-40)+4*N < N%3^(k-40)*3^(k-40)) : False := by
  have h1 : 3^(k-40+27) ∣ a*b := by rw [show k-40+27=k-13 by omega]; exact hab
  rcases power_split (k:=k-40) (l:=27) h1 with ha'|hb'
  · exact triple_deep ha hb hc hD hF hG hL h ha' ht'
  rw [mul_comm a b] at h1
  rcases power_split (k:=k-40) (l:=27) h1 with hb''|ha'
  · exact triple_deep (d:=d) (E:=F) (I:=I) (J:=L) hb ha hc hD hE hG hJ
      (by rw [← h]; ring) hb'' ht'
  have hd : 3^28 ∣ (a*(E+I*b+J*c+b*c)+b*(F+L*c))*d :=
    dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left ha' _) (dvd_mul_of_dvd_left hb' _)) _
  have hl : a*b*(c*d) ≤ N := by rw [← h,add_mul,← mul_assoc]; omega
  exact clash (r:=(D+G*c)*d) (by rw [← h]; ring) hd
    (by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ (by nlinarith))
    (Nat.mul_pos ha hb) hab hl ht

lemma three_less {a b c k : ℕ} (hk : 40 ≤ k) (hd : 3^k ∣ a*b*c)
    (h : ¬ 3^14 ∣ c) : 3^(k-13) ∣ a*b := by
  have hh : 3^(k-13+13) ∣ a*b*c := by rw [show k-13+13=k by omega]; exact hd
  exact (power_split (k:=k-13) (l:=13) hh).resolve_right h

theorem no_triple {a b c d D E F G I J L n t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : D ≤ 1) (hE : E ≤ 1) (hF : F ≤ 1) (hG : G ≤ 1)
    (hI : I ≤ 1) (hJ : J ≤ 1) (hL : L ≤ 1)
    (hn : 141 ≤ n) (hu : n ≤ 179) (ho : n%2=1)
    (h : 1+(D+E*a+F*b+G*c+I*a*b+J*a*c+L*b*c+a*b*c)*d=2^n)
    (h3 : ¬3 ∣ d) (hg : 3^t ∣ a*b*c*d) (ht : 640*(3+Nat.sqrt n)+629 < 109*t) : False := by
  obtain ⟨_,hk,_,_,h14,h28,hbig⟩ := low_table hn hu ho
  let k := (640*(3+Nat.sqrt n)+629)/109+1
  have habc : 3^k ∣ a*b*c := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3).pow_left k
    |>.dvd_of_dvd_mul_right ((pow_dvd_pow _ (by unfold k; omega : k ≤ t)).trans hg)
  by_cases hc' : 3^14 ∣ c
  · by_cases hb' : 3^14 ∣ b
    · by_cases ha' : 3^14 ∣ a
      · have hd : 3^14 ∣ (a*(E+I*b+J*c+b*c)+b*(F+L*c)+c*G)*d :=
          dvd_mul_of_dvd_left (dvd_add (dvd_add (dvd_mul_of_dvd_left ha' _)
            (dvd_mul_of_dvd_left hb' _)) (dvd_mul_of_dvd_left hc' _)) _
        exact clash (r:=D*d) (by rw [← h]; ring) hd (Nat.mul_le_mul_right d hD)
          (Nat.mul_pos (Nat.mul_pos ha hb) hc) habc (by rw [← h,add_mul]; omega) h14
      have hh : 3^k ∣ b*c*a := by rw [mul_comm _ a,← mul_assoc]; exact habc
      exact triple_shallow (d:=d) (I:=L) hb hc ha hD hF hG hE hI hJ (by rw [← h]; ring)
        hk (three_less hk hh ha') h28 hbig
    have hh : 3^k ∣ a*c*b := by rw [mul_right_comm]; exact habc
    exact triple_shallow (d:=d) (I:=J) ha hc hb hD hE hG hF hI hL (by rw [← h]; ring)
      hk (three_less hk hh hb') h28 hbig
  exact triple_shallow ha hb hc hD hE hF hG hJ hL h hk (three_less hk habc hc') h28 hbig

-- A factor outside the first alternative of close_shape has
-- 3^i/x^3 at least 243/125. Two such factors exceed 376/100.
lemma one_more {x y i j : ℕ} (hx : Reachable x i) (hy : Reachable y j)
    (hxy : x ≤ y) (h : 10 ≤ x+y) (hc : 100*3^(i+j) < 376*(x+y)^3) :
    x=1 ∧ 243*(x+y)^3 ≤ 125*3^(i+j) ∧ 125*3^j < 243*y^3 := by
  obtain ⟨_,_,hx1,hi⟩ := hx.dec
  have h1 : x=1 := by
    by_contra! hne
    have hi2 : 2 ≤ x := by omega
    have ht : 8*(x+y) ≤ 5*(x*y) := by
      have hh : 2*(x+y) ≤ x*y+4 := by nlinarith [Nat.mul_le_mul hi2 (show 2 ≤ y by omega)]
      omega
    have hp := Nat.pow_le_pow_left ht 3
    rw [mul_pow 8,mul_pow 5] at hp
    have hh := cube_bound (hx.mul hy)
    omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1+j ≤ i+j by omega)
  rw [pow_add,pow_one] at hh
  have hb := cube_bound hy
  have ht := Nat.pow_le_pow_left (show 9*(x+y) ≤ 10*y by omega) 3
  rw [mul_pow 9,mul_pow 10] at ht
  exact ⟨h1,by omega,by omega⟩

theorem close_shape {x i : ℕ} (hx : Reachable x i)
    (hc : 100*3^i < 376*x^3) :
    (∃ a b : ℕ, x=2^a*3^b ∧ 2*a+3*b ≤ i) ∨
    (243*x^3 ≤ 125*3^i ∧ ∃ a b r s : ℕ,
      x=2^a*3^b*(1+2^r*3^s) ∧ 2*a+3*b+1+2*r+3*s ≤ i) := by
  induction hx with
  | one => exact .inl ⟨0,0,rfl,by decide⟩
  | @mul x y i j hx hy ihx ihy =>
    have h1 := cube_bound hx
    have h2 := cube_bound hy
    rw [pow_add,mul_pow] at hc
    have hi : 100*3^i < 376*x^3 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=y^3)
      rw [mul_assoc,mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)) hc
    have hj : 100*3^j < 376*y^3 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=x^3)
      rw [mul_left_comm _ 100,mul_left_comm _ 376]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)) hc
    rcases ihx hi with ⟨a,b,hx',hi'⟩|⟨hx3,a,b,r,s,hx',hi'⟩ <;>
      rcases ihy hj with ⟨d,e,hy',hj'⟩|⟨hy3,d,e,u,v,hy',hj'⟩
    · exact .inl ⟨a+d,b+e,by rw [hx',hy',pow_add,pow_add]; ring,by omega⟩
    · refine .inr ⟨?_,a+d,b+e,u,v,by rw [hx',hy',pow_add,pow_add]; ring,by omega⟩
      rw [mul_pow,pow_add,mul_left_comm 243,mul_left_comm 125]
      exact Nat.mul_le_mul h1 hy3
    · refine .inr ⟨?_,a+d,b+e,r,s,by rw [hx',hy',pow_add,pow_add]; ring,by omega⟩
      rw [mul_pow,pow_add,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul hx3 h2
    have hh := Nat.mul_le_mul hx3 hy3
    rw [show 243*x^3*(243*y^3)=59049*(x^3*y^3) by ring,
      show 125*3^i*(125*3^j)=15625*(3^i*3^j) by ring] at hh
    omega
  | @add x y i j hx hy ihx ihy =>
    by_cases hm : 10 ≤ x+y
    · rcases le_total x y with h|h
      · obtain ⟨rfl,h3,hj⟩ := one_more hx hy h hm hc
        rcases ihy (by omega) with ⟨r,s,he,hs⟩|⟨hh,_⟩
        · obtain ⟨_,_,_,hi⟩ := hx.dec
          exact .inr ⟨h3,0,0,r,s,by simp [he],by omega⟩
        omega
      rw [add_comm x y,add_comm i j] at hc ⊢
      rw [add_comm x y] at hm
      obtain ⟨rfl,h3,hi⟩ := one_more hy hx h hm hc
      rcases ihx (by omega) with ⟨r,s,he,hs⟩|⟨hh,_⟩
      · obtain ⟨_,_,_,hj⟩ := hy.dec
        exact .inr ⟨h3,0,0,r,s,by simp [he],by omega⟩
      omega
    have hh := cube_bound (hx.add hy)
    obtain ⟨_,_,hx',_⟩ := hx.dec
    obtain ⟨_,_,hy',_⟩ := hy.dec
    generalize he : x+y=m at hh hm ⊢
    have hm' : 2 ≤ m := by omega
    generalize i+j=c at hh ⊢
    interval_cases m
    · have h : 2 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 1 by omega))
        contradiction
      exact .inl ⟨1,0,rfl,h⟩
    · have h : 3 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 2 by omega))
        contradiction
      exact .inl ⟨0,1,rfl,h⟩
    · have h : 4 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 3 by omega))
        contradiction
      exact .inl ⟨2,0,rfl,h⟩
    · have h : 5 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 4 by omega))
        contradiction
      exact .inr ⟨(show 243*5^3 ≤ 125*3^5 by decide).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)),0,0,2,0,rfl,h⟩
    · have h : 5 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 4 by omega))
        contradiction
      exact .inl ⟨1,1,rfl,h⟩
    · have h : 6 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 5 by omega))
        contradiction
      exact .inr ⟨(show 243*7^3 ≤ 125*3^6 by decide).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)),0,0,1,1,rfl,h⟩
    · have h : 6 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 5 by omega))
        contradiction
      exact .inl ⟨3,0,rfl,h⟩
    · have h : 6 ≤ c := by
        by_contra! hh'
        have := hh.trans (Nat.pow_le_pow_right (by decide) (show c ≤ 5 by omega))
        contradiction
      exact .inl ⟨0,2,rfl,h⟩

-- After cancelling the binary part the required exponent would
-- have to be one more than the integer binary logarithm of w.
lemma gap_near {n a w c X Y : ℕ} (hx : 0 < X) (hxy : Y ≤ 2*X) (hw : 0 < w)
    (h : X*2^n ≤ Y*(2^a*w)) (hu : 2^a*w < 2^n)
    (hc : 2*a+c+4+Nat.sqrt n < 2*n)
    (ht : let j := Nat.log 2 w+1
          X*2^j ≤ Y*w → 2*j ≤ c+Nat.sqrt j+4) : False := by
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
  have := ht h0
  have hs := Nat.sqrt_le_sqrt (Nat.sub_le n a)
  omega

set_option maxRecDepth 6000 in
lemma pure_gap {n a b : ℕ} (hu : n ≤ 179)
    (h : 40000*2^n ≤ 40401*(2^a*3^b)) (h' : 2^a*3^b < 2^n)
    (hc : 2*a+3*b+4+Nat.sqrt n < 2*n) : False := by
  have hb : b < 118 := by omega
  apply gap_near (by decide) (by decide) (by positivity) h h' hc
  have hh : ∀ t : Fin 118,
      let v := 3^t.val
      let j := Nat.log 2 v+1
      40000*2^j ≤ 40401*v → 2*j ≤ 3*t.val+Nat.sqrt j+4 := by
    decide +kernel
  exact hh ⟨b,hb⟩

set_option maxRecDepth 6000 in
lemma one_gap {n a b r s : ℕ} (hu : n ≤ 179)
    (h : 200*2^n ≤ 201*(2^a*3^b*(1+2^r*3^s))) (h' : 2^a*3^b*(1+2^r*3^s) < 2^n)
    (hc : 2*a+3*b+1+2*r+3*s+4+Nat.sqrt n < 2*n) : False := by
  by_cases hbig : 200 ≤ 2^r*3^s
  · have hh := Nat.mul_le_mul_left (2^a*3^b)
      (show 200*(1+2^r*3^s) ≤ 201*(2^r*3^s) by omega)
    rw [mul_left_comm _ 200,mul_left_comm _ 201,
      show 2^a*3^b*(2^r*3^s)=2^(a+r)*3^(b+s) by rw [pow_add,pow_add]; ring] at hh
    rw [mul_add _ 1,mul_one,show 2^a*3^b*(2^r*3^s)=2^(a+r)*3^(b+s)
      by rw [pow_add,pow_add]; ring] at h'
    exact pure_gap (a:=a+r) (b:=b+s) hu (by omega) (by omega) (by omega)
  have hb : b < 118 := by omega
  have hr : r < 8 := by
    have h0 := Nat.le_mul_of_pos_right (2^r) (by positivity : 0 < 3^s)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hs : s < 5 := by
    have h0 := Nat.le_mul_of_pos_left (3^s) (by positivity : 0 < 2^r)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  rw [mul_assoc (2^a)] at h h'
  apply gap_near (c:=3*b+1+2*r+3*s) (by decide) (by decide) (by positivity) h h' (by omega)
  have hh : ∀ t : Fin 118, ∀ i : Fin 8, ∀ l : Fin 5,
      let v := 3^t.val*(1+2^i.val*3^l.val)
      let j := Nat.log 2 v+1
      2^i.val*3^l.val < 200 → 200*2^j ≤ 201*v →
        2*j ≤ 3*t.val+1+2*i.val+3*l.val+Nat.sqrt j+4 := by decide +kernel
  exact hh ⟨b,hb⟩ ⟨r,hr⟩ ⟨s,hs⟩ (by dsimp only; omega)

theorem after_four {n P c : ℕ} (hn : 141 ≤ n) (hu : n ≤ 179) (ho : n%2=1)
    (h : 200*2^n ≤ 201*P) (h' : P < 2^n) (hs : 4+c+Nat.sqrt n < 2*n)
    (hp : Reachable P c ∨ P=1 ∧ c=0) : False := by
  have tab : ∀ i : Fin 20,
      let m := 141+2*i.val
      100*201^3*3^(2*m-Nat.sqrt m-5) < 376*200^3*(2^m)^3 := by decide +kernel
  have ht := tab ⟨(n-141)/2,by omega⟩
  dsimp only at ht
  rw [show 141+2*((n-141)/2)=n by omega] at ht
  have hh := Nat.pow_le_pow_left h 3
  rw [mul_pow 200,mul_pow 201] at hh
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) (show c ≤ 2*n-Nat.sqrt n-5 by omega)
  have hcost : 100*3^c < 376*P^3 := by omega
  rcases hp with hp|⟨rfl,rfl⟩
  · rcases close_shape hp hcost with ⟨a,b,rfl,hc⟩|⟨_,a,b,r,s,rfl,hc⟩
    · exact pure_gap (a:=a) (b:=b) hu (by omega) h' (by omega)
    exact one_gap hu h h' (by omega)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

lemma after_three {a b c d D E F G I J L n m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : D ≤ 1) (hE : E ≤ 1) (hF : F ≤ 1) (hG : G ≤ 1)
    (hI : I ≤ 1) (hJ : J ≤ 1) (hL : L ≤ 1)
    (hn : 141 ≤ n) (hu : n ≤ 179) (ho : n%2=1)
    (h : 1+(D+E*a+F*b+G*c+I*a*b+J*a*c+L*b*c+a*b*c)*d=2^n)
    (h3 : ¬3 ∣ d) (hv : 320*2^n ≤ 321*(a*b*c*d)) (hs : 3+m+Nat.sqrt n < 2*n)
    (hp : Reachable (a*b*c*d) m ∨ a*b*c*d=1 ∧ m=0) : False := by
  rcases split_any hp with ⟨r,t,B,e,he,hc',hb'⟩|⟨p,q,z,i,j,l,hpq,hd,he,hc',hr,hq,hz,hl⟩
  · have hh := charge_more (by omega : 200*2^n ≤ 201*(a*b*c*d)) he hc' hb' hs
    have hg : 3^t ∣ a*b*c*d := by
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact no_triple ha hb hc hD hE hF hG hI hJ hL hn hu ho h h3 hg (by omega)
  obtain ⟨_,_,hp1,hi⟩ := hr.dec
  have hh := shorten (z:=z) (by omega : 0 < p) hd (inner_small hr hq hpq hd hl).2
  rw [he] at hh
  have h1 : a*b*c*d < 2^n := by rw [← h,add_mul]; omega
  have h2 : q*z ≤ a*b*c*d := by rw [← he,add_mul]; omega
  exact after_four hn hu ho (by omega : 200*2^n ≤ 201*(q*z)) (h2.trans_lt h1)
    (by omega : 4+(j+l)+Nat.sqrt n < 2*n) (pack (.inl hq) hz)

-- In the first form an inner factor (f+v)*u of the bilinear
-- expression splits. In the second form its outer multiplier splits.
lemma third_location {x p f v u w z n D E F i j l m r s t : ℕ}
    (hx : Reachable x i) (hp : Reachable p j) (hf : Reachable f l)
    (hv : Reachable v m) (hu : Reachable u r ∨ u=1 ∧ r=0)
    (hw : Reachable w s ∨ w=1 ∧ s=0) (hz : Reachable z t ∨ z=1 ∧ t=0)
    (hfv : f ≤ v) (hd : 730 ≤ f+v) (hhigh : 2^(127*(l+m)) < (f+v)^256)
    (hD : D ≤ x*p) (hE : E ≤ x*p) (hF : F ≤ x*p)
    (hn : 141 ≤ n) (hn' : n ≤ 179) (ho : n%2=1) (hz3 : ¬3 ∣ z)
    (h : 1+(D+E*((f+v)*u)+F*w+(f+v)*u*w)*z=2^n ∨
         1+(D+E*u+F*w+u*w)*((f+v)*z)=2^n)
    (hfrac : 600*2^n ≤ 601*((f+v)*u*w*z))
    (hcost : i+j+l+(m+r+s+t)+Nat.sqrt n < 2*n) : False := by
  obtain ⟨_,_,hf1,hl⟩ := hf.dec
  obtain ⟨_,_,hv1,_⟩ := hv.dec
  obtain ⟨_,_,_,hi⟩ := hx.dec
  obtain ⟨_,_,_,hj⟩ := hp.dec
  have h1 := shorten (z:=u*w*z) (by omega : 0 < f) hd (inner_small hf hv hfv hd hhigh).2
  rw [← mul_assoc (f+v),← mul_assoc (f+v),← mul_assoc v,← mul_assoc v] at h1
  have hh : 320*2^n ≤ 321*(v*u*w*z) := by omega
  have hr := pack (pack (pack (.inl hv) hu) hw) hz
  have hlt : v*u*w*z < 2^n := by
    rcases h with he|he
    · rw [← he,add_mul _ ((f+v)*u*w),add_mul f v,add_mul (f*u) (v*u),
        add_mul (f*u*w) (v*u*w)]
      omega
    rw [← he,add_mul _ (u*w),add_mul f v,mul_add (u*w)]
    rw [show u*w*(v*z)=v*u*w*z by ring]
    omega
  have hc : i+j+l ≤ 3 := by
    by_contra! hcost'
    exact after_four hn hn' ho (by omega) hlt (by omega) hr
  have hf2 := unit_offset hf (by omega)
  have h3 : x*p ≤ 1 := (Nat.mul_le_mul (unit_offset hx (by omega))
    (unit_offset hp (by omega))).trans (by decide)
  have h2 : x*p*f ≤ 1 := (Nat.mul_le_mul h3 hf2).trans (by decide)
  have hc3 : 3+(m+r+s+t)+Nat.sqrt n < 2*n := by omega
  have hEf := (Nat.mul_le_mul_right f hE).trans h2
  rcases h with h|h
  · exact after_three (D:=D) (E:=0) (F:=E*f) (G:=F) (I:=E) (J:=0) (L:=f)
      (by omega : 0 < v) (unit_pos hu) (unit_pos hw)
      (hD.trans h3) (by decide) hEf (hF.trans h3) (hE.trans h3) (by decide) hf2
      hn hn' ho (by rw [← h]; ring) hz3 hh hc3 hr
  exact after_three (D:=D*f) (E:=D) (F:=E*f) (G:=F*f) (I:=E) (J:=F) (L:=f)
    (by omega : 0 < v) (unit_pos hu) (unit_pos hw)
    ((Nat.mul_le_mul_right f hD).trans h2) (hD.trans h3) hEf
    ((Nat.mul_le_mul_right f hF).trans h2) (hE.trans h3) (hF.trans h3) hf2
    hn hn' ho (by rw [← h]; ring) hz3 hh hc3 hr

lemma join_plain {x y i j : ℕ}
    (hx : ∃ b s B f : ℕ, 2^b*3^s*B=x ∧ 2*b+3*s+f ≤ i ∧ B^256 ≤ 2^(127*f))
    (hy : ∃ b s B f : ℕ, 2^b*3^s*B=y ∧ 2*b+3*s+f ≤ j ∧ B^256 ≤ 2^(127*f)) :
    ∃ b s B f : ℕ, 2^b*3^s*B=x*y ∧ 2*b+3*s+f ≤ i+j ∧ B^256 ≤ 2^(127*f) := by
  obtain ⟨b,s,B,f,he,hc,hb⟩ := hx
  obtain ⟨b',s',B',f',he',hc',hb'⟩ := hy
  refine ⟨b+b',s+s',B*B',f+f',?_,by omega,?_⟩
  · rw [pow_add,pow_add,← he,← he']
    ring
  rw [mul_pow,Nat.mul_add,pow_add]
  exact Nat.mul_le_mul hb hb'

lemma after_two {x p a b c n D E F i j l m r : ℕ}
    (hx : Reachable x i) (hp : Reachable p j)
    (ha : Reachable a l ∨ a=1 ∧ l=0) (hb : Reachable b m ∨ b=1 ∧ m=0)
    (hc : Reachable c r ∨ c=1 ∧ r=0)
    (hD : D ≤ x*p) (hE : E ≤ x*p) (hF : F ≤ x*p)
    (hn : 141 ≤ n) (hn' : n ≤ 179) (ho : n%2=1) (hc3 : ¬3 ∣ c)
    (h : 1+(D+E*a+F*b+a*b)*c=2^n)
    (hfrac : 600*2^n ≤ 601*(a*b*c))
    (hcost : i+j+(l+m+r)+Nat.sqrt n < 2*n) : False := by
  rcases split_any ha with sa|⟨f,v,u,k,o,t,hfv,hd,he,his,hf,hv,hu,hhigh⟩
  case inr =>
    rw [← he] at h hfrac
    exact third_location hx hp hf hv hu hb hc hfv hd hhigh hD hE hF hn hn' ho hc3
      (.inl h) hfrac (by omega)
  rcases split_any hb with sb|⟨f,v,u,k,o,t,hfv,hd,he,his,hf,hv,hu,hhigh⟩
  case inr =>
    rw [← he] at h hfrac
    rw [mul_comm a ((f+v)*u)] at hfrac
    exact third_location hx hp hf hv hu ha hc hfv hd hhigh hD hF hE hn hn' ho hc3
      (.inl (by rw [← h]; ring)) hfrac (by omega)
  rcases split_any hc with sc|⟨f,v,u,k,o,t,hfv,hd,he,his,hf,hv,hu,hhigh⟩
  case inr =>
    rw [← he] at h hfrac hc3
    have hu3 : ¬3 ∣ u := fun hu3 => hc3 (dvd_mul_of_dvd_right hu3 _)
    rw [show a*b*((f+v)*u)=(f+v)*a*b*u by ring] at hfrac
    exact third_location hx hp hf hv ha hb hu hfv hd hhigh hD hE hF hn hn' ho hu3
      (.inr h) hfrac (by omega)
  obtain ⟨d,t,B,e,he,hc',hb'⟩ := join_plain (join_plain sa sb) sc
  have hf : 200*2^n ≤ 201*(a*b*c) := by omega
  have hlim := budget_five hn hn' (double_budget (unit_cube (pack (pack ha hb) hc)) hf hcost)
  have hxp : x*p ≤ 9 := by
    have hh := (cube_bound (hx.mul hp)).trans (Nat.pow_le_pow_right (by decide) hlim)
    by_contra! hv
    have hh' := (Nat.pow_le_pow_left (show 10 ≤ x*p by omega) _).trans hh
    contradiction
  have hh := charge_more hf he hc' hb' hcost
  have hg : 3^t ∣ a*b*c := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨_,_,_,hi⟩ := hx.dec
  obtain ⟨_,_,_,hj⟩ := hp.dec
  exact no_pair (unit_pos ha) (unit_pos hb) (hD.trans hxp) (hE.trans hxp) (hF.trans hxp)
    hn hn' ho h hc3 hg (by omega)

theorem short_window {x p a b c n D E F i j l m r : ℕ}
    (hx : Reachable x i) (hp : Reachable p j)
    (ha : Reachable a l ∨ a=1 ∧ l=0) (hb : Reachable b m ∨ b=1 ∧ m=0)
    (hc : Reachable c r ∨ c=1 ∧ r=0)
    (hD : D ≤ x*p) (hE : E ≤ x*p) (hF : F ≤ x*p)
    (hn : 141 ≤ n) (ho : n%2=1) (hc3 : ¬3 ∣ c)
    (h : 1+(D+E*a+F*b+a*b)*c=2^n)
    (hfrac : 600*2^n ≤ 601*(a*b*c))
    (hcost : i+j+(l+m+r)+Nat.sqrt n < 2*n) :
    181 ≤ n ∧ 485*(i+j+Nat.sqrt n+1) ≤ 52*n+7 := by
  have ht := double_budget (unit_cube (pack (pack ha hb) hc))
    (by omega : 200*2^n ≤ 201*(a*b*c)) hcost
  refine ⟨?_,ht⟩
  by_contra! h'
  exact after_two hx hp ha hb hc hD hE hF hn (by omega) ho hc3 h hfrac hcost

lemma low_end {x p v u q z t n : ℕ}
    (hx : 0 < x) (hp : 0 < p) (hv : 0 < v) (hu : 0 < u) (hq : 0 < q) (hz : 0 < z)
    (hd : 730 ≤ p+v) (hsmall : p^14 < v) (hn : 141 ≤ n) (ho : n%2=1)
    (h3 : ¬3 ∣ z) (he : (x+3^t*q)*z+1=2^n)
    (hfrac : 4096*2^n ≤ 4097*(3^t*q*z))
    (hcost : complexity x+(3*t+(if q=1 then 0 else complexity q))+complexity z+Nat.sqrt n < 2*n)
    (hs : (q=(p+v)*u ∧ (if q=1 then 0 else complexity q)=
      complexity p+complexity v+(if u=1 then 0 else complexity u)) ∨
      (z=(p+v)*u ∧ complexity z=
      complexity p+complexity v+(if u=1 then 0 else complexity u))) :
    181 ≤ n ∧ 485*(complexity x+complexity p+Nat.sqrt n+1) ≤ 52*n+7 := by
  have hxp := Nat.le_mul_of_pos_right x hp
  have hpx := Nat.le_mul_of_pos_left p hx
  have ht := empty_pow (by decide : 0 < 3) t
  rcases hs with ⟨hval,hc⟩|⟨hval,hc⟩
  · have hh := shorten (z:=3^t*u*z) hp hd hsmall
    rw [show (p+v)*(3^t*u*z)=3^t*q*z by rw [hval]; ring,
        show v*(3^t*u*z)=v*(3^t*u)*z by ring] at hh
    exact short_window (E:=0) (Reachable.complexity hx) (Reachable.complexity hp)
      (.inl (Reachable.complexity hv)) (pack ht (empty_reach hu))
      (.inl (Reachable.complexity hz)) hxp (by omega) hpx hn ho h3
      (by rw [← he,hval]; ring) (by omega) (by omega)
  have hh := shorten (z:=3^t*q*u) hp hd hsmall
  rw [show (p+v)*(3^t*q*u)=3^t*q*z by rw [hval]; ring,
      show v*(3^t*q*u)=v*(3^t*q)*u by ring] at hh
  have hu3 : ¬3 ∣ u := by
    intro h
    exact h3 (by rw [hval]; exact dvd_mul_of_dvd_right h _)
  exact short_window (D:=x*p) (Reachable.complexity hx) (Reachable.complexity hp)
    (.inl (Reachable.complexity hv)) (pack ht (empty_reach hq))
    (empty_reach hu) le_rfl hxp hpx hn ho hu3
    (by rw [← he,hval]; ring) (by omega) (by omega)

-- Test z first. When z satisfies the bound, test q after extracting
-- an optimal binary part. All other cases require a second addition.
lemma normalized_case {n z t x q : ℕ} (hA : 565 ≤ n → H1) (hB : 181 ≤ n → H2)
    (hn : 140 < n) (ho : n%2=1) (hz : 730 ≤ z) (ht : 18 ≤ t)
    (hx : 0 < x) (hq : 0 < q) (he : (x+3^t*q)*z+1=2^n)
    (hs : x^17 < 3^t*q) (hx10 : x^10 < 2^t) (hb : 2^n ≤ 2^(15*t)*z^2)
    (hbound : 485*(complexity x+Nat.sqrt n+2) ≤ 52*n)
    (hcost : complexity (x+3^t*q)=complexity x+(3*t+(if q=1 then 0 else complexity q)))
    (hg : 2^(complexity (x+3^t*q)+2) < (x+3^t*q)^2)
    (hc : complexity ((x+3^t*q)*z)=complexity (x+3^t*q)+complexity z)
    (hm : ∀ i j : ℕ, 0 < i → 0 < j → i+j=(x+3^t*q)*z →
      complexity ((x+3^t*q)*z) < complexity i+complexity j)
    (hstrip : ∀ w : ℕ, q=3*w → (if q=1 then 0 else complexity q) <
        3+(if w=1 then 0 else complexity w)) :
    2*n ≤ complexity (x+3^t*q)+complexity z+Nat.sqrt n := by
  by_contra! hbad
  have hbad' := hbad
  rw [hcost] at hbad'
  have hz0 : 0 < z := by omega
  have hz3 := factor_three ho (show z ∣ 2^n-1 from
    ⟨x+3^t*q,by rw [mul_comm]; omega⟩)
  obtain ⟨_,hm0,hf,hprime⟩ := low_digits ho ht hz hx
    (show 0 < 3^t*q by positivity) (dvd_mul_right _ _) he hx10 hb
  obtain ⟨hx3,hx3',hx2,h8⟩ := low_classes hn ho ht he
  have h4 : q=1 → 4 ≤ x := by
    intro hq1
    rw [hq1] at he
    exact unit_digit hn ho ht hx he
  have hm' := hm
  rw [hc,hcost] at hm'
  obtain ⟨hp1,hp2,hp3⟩ := tie_price hx hq hz0 ht (empty_reach hq) hm'
  have hh := close_root he hz0 (tiny_shift hq ht hx10)
  apply not_le.mpr hbad
  by_cases hz' : z^256 ≤ 2^(127*complexity z)
  · by_cases hq' : ∃ b B : ℕ, 0 < B ∧ q=2^b*B ∧
        (if q=1 then 0 else complexity q)=2*b+(if B=1 then 0 else complexity B) ∧
        B^256 ≤ 2^(127*(if B=1 then 0 else complexity B))
    · obtain ⟨b,B,hB0,hqB,hprice,hres⟩ := hq'
      obtain ⟨hn',h1,h2,h3,h5,h6,h7⟩ :=
        high_end hx hz0 hB0 hn ho hx10 he hqB hprice hres hz' hh hbad'
      exact hA hn' n z t x q b B hn' ho hz ht hx hq he hs hx10 hb hm0 hf hprime
        hbound hcost hg hc hm hstrip hx3 hx3' hx2 h8 h4 hp1 hp2 hp3
        hB0 hqB hprice hres hz' h1 h2 h3 h5 h6 h7
    obtain ⟨p,v,u,hp,hv,hu,hd,hl,hpr,hprod,hhigh,hval,hprice⟩ :=
      (normalized_choice hq hstrip).resolve_left hq'
    obtain ⟨hn',hbud⟩ := low_end hx hp hv hu hq hz0 hd hl hn ho hz3 he hh hbad'
      (.inl ⟨hval,hprice⟩)
    exact hB hn' n z t x q p v u hn' ho hz ht hx hq he hs hx10 hb hm0 hf hprime
      hbound hcost hg hc hm hstrip hx3 hx3' hx2 h8 h4 hp1 hp2 hp3
      hp hv hu hd hl hpr hprod hhigh hbud (.inr ⟨hz',hval,hprice,hq'⟩)
  have hstrip' : ∀ w : ℕ, z=3*w → (if z=1 then 0 else complexity z) <
      3+(if w=1 then 0 else complexity w) := by
    intro w hw
    exact (hz3 ⟨w,hw⟩).elim
  rcases normalized_choice hz0 hstrip' with ⟨b,B,hB0,hval,_,hres⟩|
    ⟨p,v,u,hp,hv,hu,hd,hl,hpr,hprod,hhigh,hval,hprice⟩
  · have h8' := factor_residue ho (show z ∣ 2^n-1 from
      ⟨x+3^t*q,by rw [mul_comm]; omega⟩)
    have hb0 : b=0 := by
      by_contra! hb'
      have hd : 2 ∣ z := by rw [hval]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hb') _
      omega
    rw [hb0,pow_zero,one_mul] at hval
    rw [← hval,if_neg (show z ≠ 1 by omega)] at hres
    exact (hz' hres).elim
  rw [if_neg (show z ≠ 1 by omega)] at hprice
  obtain ⟨hn',hbud⟩ := low_end hx hp hv hu hq hz0 hd hl hn ho hz3 he hh hbad'
    (.inr ⟨hval,hprice⟩)
  exact hB hn' n z t x q p v u hn' ho hz ht hx hq he hs hx10 hb hm0 hf hprime
    hbound hcost hg hc hm hstrip hx3 hx3' hx2 h8 h4 hp1 hp2 hp3
    hp hv hu hd hl hpr hprod hhigh hbud (.inl ⟨lt_of_not_ge hz',hval,hprice⟩)

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1.H1 := by
  intro hA hB n z t hn _ ho hz hd ht
  let d := (2^n-1)/z
  let x := d%3^t
  let q := d/3^t
  intro _ _ _ h3 hx hs hx10 hb _ _ _ hbound hcost hg hc hm
  have hq : 0 < q := Nat.div_pos h3 (by positivity)
  have hdx : x+3^t*q=d := Nat.mod_add_div d _
  obtain ⟨s,w,hw,hqw,hprice,hstrip⟩ := strip_threes q hq
  have he : x+3^(t+s)*w=d := by rw [pow_add,mul_assoc,← hqw,hdx]
  have hn1 : 0 < (2:ℕ)^n := by positivity
  have he' : (x+3^(t+s)*w)*z+1=2^n := by
    rw [he,show d*z=2^n-1 from Nat.div_mul_cancel hd]
    omega
  have hs' : x^17 < 3^(t+s)*w := by
    have hv : d-x=3^(t+s)*w := by rw [← he,Nat.add_sub_cancel_left]
    rw [← hv]
    exact hs
  have hx10' : x^10 < 2^(t+s) :=
    hx10.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb' : 2^n ≤ 2^(15*(t+s))*z^2 :=
    hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hcost' : complexity (x+3^(t+s)*w) =
      complexity x+(3*(t+s)+(if w=1 then 0 else complexity w)) := by
    rw [he]
    change complexity d=complexity x+(3*t+(if q=1 then 0 else complexity q)) at hcost
    rw [hcost,hprice]
    ring
  have h := normalized_case (fun _ => hA) (fun _ => hB) hn ho hz
    (by omega : 18 ≤ t+s) hx hw he' hs' hx10'
    hb' hbound hcost'
  rw [he] at h
  exact h hg hc hm hstrip

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H1_R1
