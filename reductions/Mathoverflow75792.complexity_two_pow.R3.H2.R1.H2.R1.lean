import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1

open Mathoverflow75792
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1 hiding H1 H2

/-
Write y for the product in the inner sum. The exact optimality comparisons
give the actual costs of y and r+y, even if a different root operation ties.
The cubic bound alone misses small exponents. Classify products with
4 * 3^cost < 11 * value^3, then exclude exceptional unit-offset residues.

After removing the first two offsets there are two possibilities.
If there is no third efficient addition, charge the cost of every factor
apart from twos and threes. The binary part of w divides x+1. Bounding
the binary part of y*w as well gives the second term in k.

In the other case keep the position of the third addition. Both resulting
expressions have the form X + (D + E*q + F*b + q*b)*c. Up through 177,
a fourth addition forces an impossible approximation to a power of two.
Without it, two residue tests on this expression suffice.
-/

/-- A high power of three occurs. The residue first occurs
at n and has a restricted size if x+1 is a power of two. -/
def H1 : Prop :=
  ∀ n x r y w : ℕ, 421 ≤ n → n%2=1 → 0 < x → 0 < r → 2 ≤ w →
    730 ≤ r+y → x+1+(r+y)*w = 2^n → x^17 < (r+y)*w → r^14 < y →
    (∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y) →
    2^(127*(complexity r+complexity y)) < (r+y)^256 →
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    let C := complexity x+complexity r+complexity y+complexity w
    complexity (2^n-1)=C → complexity (r+y)=complexity r+complexity y →
    14*complexity r < complexity y → 485*(A+1) ≤ 52*n+7 →
    700*2^n ≤ 701*(y*w) → 3^k ∣ y*w →
    (∀ j : ℕ, j < n → (x+1+r*w)%3^k ≠ 2^j%3^k) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ x+1+r*w) →
    (∀ j : ℕ, x+1=2^j → (2^n%3^k)*3^k ≤ (x+1)*3^k + r*(3*n)*(2^n)) →
    2*n ≤ C + Nat.sqrt n

/-- Below the valuation cutoff there must be a third efficient addition.
Its smaller term is charged against the same linear budget as x and r. -/
def H2 : Prop :=
  ∀ n x r y w : ℕ, 179 ≤ n → n%2=1 → 0 < x → 0 < r → 2 ≤ w →
    730 ≤ r+y → x+1+(r+y)*w = 2^n → x^17 < (r+y)*w → r^14 < y →
    (∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y) →
    2^(127*(complexity r+complexity y)) < (r+y)^256 →
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    let C := complexity x+complexity r+complexity y+complexity w
    complexity (2^n-1)=C → complexity (r+y)=complexity r+complexity y →
    14*complexity r < complexity y → 485*(A+1) ≤ 52*n+7 →
    700*2^n ≤ 701*(y*w) → ¬ 3^k ∣ y*w →
    ∀ p q b c : ℕ, 0 < p → p^14 < q → 730 ≤ p+q → 2 ≤ b*c →
      (y=(p+q)*b ∧ w=c ∨ y=b ∧ w=(p+q)*c) →
      14*complexity p < complexity q →
      2^(127*(complexity p+complexity q)) < (p+q)^256 →
      complexity p+complexity q+complexity (b*c) ≤ complexity y+complexity w →
      485*(A+complexity p+1) ≤ 52*n+7 → 350*2^n ≤ 351*(q*(b*c)) →
      2*n ≤ C + Nat.sqrt n

lemma period {a m d : ℕ} (h : a^d ≡ 1 [MOD m]) (n : ℕ) :
    a^n % m = a^(n%d) % m := by
  change a^n ≡ a^(n%d) [MOD m]
  have hh := (h.pow (n/d)).mul_left (a^(n%d))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hh
  exact hh


lemma no_five {t n : ℕ} (hn : 6 ≤ n) (he : 5+3^t=2^n) : False := by
  have h64 : (5+3^(t%16))%64=0 := by
    have hh : (5+3^t)%64=0 := by rw [he]; exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hn)
    rw [Nat.add_mod,period (by decide : 3^16 ≡ 1 [MOD 64])] at hh
    rwa [Nat.add_mod]
  have ht : t%16=11 := by
    have := Nat.mod_lt t (by decide : 0 < 16)
    interval_cases t%16 <;> first | rfl | contradiction
  have h : 2^(n%8)%17=12 := by
    rw [← period (by decide : 2^8 ≡ 1 [MOD 17]),← he,Nat.add_mod,
      period (by decide : 3^16 ≡ 1 [MOD 17]),ht]
    decide
  have := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n%8 <;> contradiction

lemma remove_twos {r n c t : ℕ} (hn : 6 ≤ n) (hc : c=1 ∨ c=5)
    (he : c+2^r*3^t=2^n) : False := by
  have h2 : 2 ∣ 2^n := dvd_pow_self 2 (by omega)
  have hr : r=0 := by
    by_contra! hr
    have h : 2 ∣ 2^r*3^t := dvd_mul_of_dvd_left (dvd_pow_self 2 hr) _
    omega
  rw [hr,pow_zero,one_mul] at he
  rcases hc with rfl|rfl
  · have h8 : 8 ∣ 2^n := pow_dvd_pow 2 (by omega : 3 ≤ n)
    have h := period (by decide : 3^2 ≡ 1 [MOD 8]) t
    have := Nat.mod_lt t (by decide : 0 < 2)
    interval_cases t%2 <;> norm_num at h <;> omega
  exact no_five hn he

lemma scaled_obstruction {n r j c t : ℕ} (hn : 130 < n) (hj : j ≤ 3)
    (hc : c=1 ∨ c=5) (he : 2^j*c+2^r*3^t=2^n) : False := by
  have h3 : ¬ 2 ∣ 3^t := by
    intro h
    exact (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
  have hjr : j ≤ r := by
    by_contra! h
    have hp := pow_dvd_pow 2 (by omega : r+1 ≤ j)
    have hq := pow_dvd_pow 2 (by omega : r+1 ≤ n)
    have hdiv : 2^(r+1) ∣ 2^r*3^t :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hp _)).mpr (by rw [he]; exact hq)
    rw [pow_succ] at hdiv
    exact h3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv)
  apply remove_twos (n:=n-j) (r:=r-j) (t:=t) (by omega) hc
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^j by positivity)
  rwa [mul_add,← mul_assoc (2^j) (2^(r-j)),← pow_add,← pow_add,
    Nat.add_sub_of_le hjr,Nat.add_sub_of_le (show j ≤ n by omega)]

lemma forced_133 {n d b s : ℕ} (hs : 3 ≤ s)
    (he : 2+d*(2^b*3^s)=2^n) : 133 ∣ d := by
  have h27 : 27 ∣ d*(2^b*3^s) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow 3 hs) _) _
  have h27' : 2^(n%18)%27=2 := by
    rw [← period (by decide : 2^18 ≡ 1 [MOD 27]), ← he]
    omega
  have hm : n%18=1 := by
    have := Nat.mod_lt n (by decide : 0 < 18)
    interval_cases n%18 <;> first | rfl | contradiction
  have h133 : 2^n%133=2 := by
    rw [period (by decide : 2^18 ≡ 1 [MOD 133]),hm]
    decide
  have hp : 133 ∣ d*(2^b*3^s) := by omega
  have hc : Nat.Coprime 133 (2^b*3^s) :=
    ((by decide : Nat.Coprime 133 2).pow_right b).mul_right
      ((by decide : Nat.Coprime 133 3).pow_right s)
  exact hc.dvd_of_dvd_mul_right hp


lemma large_exponent {n a b t s : ℕ} (hn : 130 < n) (ha : a ≤ 2) (hs : 3 ≤ s)
    (he : 2+(1+2^a*3^t)*(2^b*3^s)=2^n) : False := by
  have hd := Nat.mod_eq_zero_of_dvd (forced_133 hs he)
  rw [Nat.add_mod, Nat.mul_mod, period (by decide : 3^18 ≡ 1 [MOD 133])] at hd
  have hcase : a=0 ∧ t%18=9 := by
    have := Nat.mod_lt t (by decide : 0 < 18)
    interval_cases a <;> interval_cases t%18 <;> first | contradiction | exact ⟨rfl,rfl⟩
  rw [hcase.1,pow_zero,one_mul] at he
  have hr := period (by decide : 3^2 ≡ 1 [MOD 4]) t
  rw [show t%2=1 by omega,pow_one] at hr
  have hh : 4 ∣ (1+3^t)*(2^b*3^s) := dvd_mul_of_dvd_left (by omega) _
  have h4 : 4 ∣ 2^n := pow_dvd_pow 2 (by omega : 2 ≤ n)
  omega

lemma unit_shape {n a b t s : ℕ} (hn : 130 < n)
    (he : 2+(1+2^a*3^t)*(2^b*3^s)=2^n) :
    (a=0 ∧ b=0) ∨ (1 ≤ a ∧ a ≤ 2 ∧ b=1) := by
  have hs := period (by decide : 3^2 ≡ 1 [MOD 8]) s
  have h16 : 16 ∣ 2^n := pow_dvd_pow 2 (by omega : 4 ≤ n)
  have hb : b ≤ 1 := by
    by_contra! h
    have h4 : 4 ∣ (1+2^a*3^t)*(2^b*3^s) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _) _
    omega
  interval_cases b
  · left
    refine ⟨?_,rfl⟩
    by_contra! ha
    rw [pow_zero,one_mul,add_mul,one_mul] at he
    have h2 : 2 ∣ 2^a*3^t*3^s :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _) _
    have h3 : ¬ 2 ∣ 3^s := fun h => (by decide : ¬2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    omega
  right
  rw [pow_one,add_mul,one_mul] at he
  have ha : a ≤ 2 := by
    by_contra! h
    have h8 : 8 ∣ 2^a*3^t := dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
    have hh : 16 ∣ 2^a*3^t*(2*3^s) := Nat.mul_dvd_mul h8 (dvd_mul_right _ _)
    have : s%2=0 ∨ s%2=1 := by omega
    rcases this with h|h <;> rw [h] at hs <;> norm_num at hs <;> omega
  refine ⟨?_,ha,rfl⟩
  by_contra! h
  rw [show a=0 by omega,pow_zero,one_mul] at he
  have hp : 4 ∣ (1+3^t)*(2*3^s) := Nat.mul_dvd_mul
    (show 2 ∣ 1+3^t by
      have : ¬ 2 ∣ 3^t := fun h => (by decide : ¬2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
      omega) (dvd_mul_right _ _)
  rw [add_mul,one_mul] at hp
  omega

theorem smooth_impossible {n a b t s : ℕ} (hn : 130 < n) (hw : 2 ≤ 2^b*3^s)
    (he : 2+(1+2^a*3^t)*(2^b*3^s)=2^n) : False := by
  have h := unit_shape hn he
  by_cases h3 : 3 ≤ s
  · exact large_exponent hn (by omega : a ≤ 2) h3 he
  rcases h with ⟨rfl,rfl⟩|⟨_,_,rfl⟩
  · simp only [pow_zero,one_mul] at he hw
    interval_cases s
    · contradiction
    · apply no_five (n:=n) (t:=t+1) (by omega)
      rw [← he]
      ring
    · have hp := period (by decide : 3^2 ≡ 1 [MOD 8]) t
      have hh : 8 ∣ 2^n := pow_dvd_pow 2 (by omega : 3 ≤ n)
      have : t%2=0 ∨ t%2=1 := by omega
      rcases this with h|h <;> rw [h] at hp <;> norm_num at hp he <;> omega
  interval_cases s
  · apply scaled_obstruction (j:=2) (r:=a+1) (c:=1) (t:=t) hn (by decide) (by decide)
    rw [← he]
    ring
  · apply scaled_obstruction (j:=3) (r:=a+1) (c:=1) (t:=t+1) hn (by decide) (by decide)
    rw [← he]
    ring
  · apply scaled_obstruction (j:=2) (r:=a+1) (c:=5) (t:=t+2) hn (by decide) (by decide)
    rw [← he]
    ring

lemma two_even {n b t s : ℕ} (hn : 130 < n) (ho : n%2=1)
    (hd : 730 ≤ 2+3^t) (he : 2+(2+3^t)*(2^b*3^s)=2^n) : False := by
  have h8 : 8 ∣ 2^n := pow_dvd_pow 2 (by omega : 3 ≤ n)
  have hb : b=1 := by
    by_cases h : 2 ≤ b
    · have h4 : 4 ∣ (2+3^t)*(2^b*3^s) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _) _
      omega
    interval_cases b
    · rw [pow_zero,one_mul,add_mul,← pow_add] at he
      have hh : ¬ 2 ∣ 3^(t+s) :=
        fun hc => (by decide : ¬2∣(3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow hc)
      omega
    rfl
  by_cases hs : 3 ≤ s
  · have hh := Nat.mod_eq_zero_of_dvd (forced_133 hs he)
    rw [Nat.add_mod,period (by decide : 3^18 ≡ 1 [MOD 133])] at hh
    have := Nat.mod_lt t (by decide : 0 < 18)
    interval_cases t%18 <;> contradiction
  subst b
  have hhalf : 1+(2+3^t)*3^s=2^(n-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n),← he]
    ring
  have hpp : 8 ∣ 2^(n-1) := pow_dvd_pow 2 (by omega : 3 ≤ n-1)
  interval_cases s
  · have ht : 0 < t := by
      by_contra! h
      rw [show t=0 by omega] at hd
      contradiction
    rw [pow_zero,mul_one] at hhalf
    have ht3 : 3 ∣ 3^t := dvd_pow_self _ (by omega)
    have hp : 3 ∣ 2^(n-1) := by omega
    exact (by decide : ¬3∣(2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hp)
  · have h : 7+3^(t+1)=2^(n-1) := by rw [← hhalf]; ring
    have ht := period (by decide : 3^2 ≡ 1 [MOD 8]) (t+1)
    have ht' : (t+1)%2=0 := by
      by_contra! hu
      rw [show (t+1)%2=1 by omega,pow_one] at ht
      omega
    have hx : 8 ≤ 2^(n/2) := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ n/2 by omega)
    rw [show t+1=(t+1)/2*2 by omega,show n-1=n/2*2 by omega,pow_mul,pow_mul] at h
    generalize 2^(n/2)=X at hx h
    generalize 3^((t+1)/2)=Y at h
    have hy : Y < X := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have hh := Nat.pow_le_pow_left (show Y ≤ X-1 by omega) 2
    zify [show 1 ≤ X by omega] at hh h hx
    nlinarith
  · have h : 19+3^(t+2)=2^(n-1) := by rw [← hhalf]; ring
    have ht := period (by decide : 3^2 ≡ 1 [MOD 8]) (t+2)
    have : (t+2)%2=0 ∨ (t+2)%2=1 := by omega
    rcases this with h'|h' <;> rw [h'] at ht <;> norm_num at ht <;> omega

lemma optimal {m b : ℕ} (h : Reachable m b) (h2 : 2 ≤ m)
    (ha : ∀ i j : ℕ, 0 < i → 0 < j → i+j=m → b ≤ complexity i + complexity j)
    (hm : ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i*j=m → b ≤ complexity i + complexity j) :
    complexity m=b := by
  refine le_antisymm h.complexity_le ?_
  obtain ⟨i,hi,j,hj,k,_,l,_,he,hk,hl,hij⟩ := (reachable_iff_of_two_le _ _ h2).mp
    (Reachable.complexity (by omega : 0 < m))
  obtain ⟨_,_,hi',_⟩ := hk.dec
  obtain ⟨_,_,hj',_⟩ := hl.dec
  have hk' := hk.complexity_le
  have hl' := hl.complexity_le
  rcases hij with h|h
  · have := ha i j (by omega) (by omega) h
    omega
  have hi2 : 2 ≤ i := by
    by_contra! hlt
    rw [show i=1 by omega,one_mul] at h
    omega
  have hj2 : 2 ≤ j := by
    by_contra! hlt
    rw [show j=1 by omega,mul_one] at h
    omega
  have := hm i j hi2 hj2 h
  omega

lemma optimal_inner {x r y w i j k l : ℕ} (hx : Reachable x i) (hr : Reachable r j)
    (hy : Reachable y k) (hw : Reachable w l)
    (h : complexity (x+(r+y)*w) = i+j+k+l) :
    complexity y = k ∧ complexity (r+y) = j+k ∧ complexity ((r+y)*w) = j+k+l := by
  obtain ⟨_,_,hrp,_⟩ := hr.dec
  obtain ⟨_,_,hyp,_⟩ := hy.dec
  obtain ⟨_,_,hwp,_⟩ := hw.dec
  have h1 := hy.complexity_le
  have h2 := (hr.add hy).complexity_le
  have h3 := ((hr.add hy).mul hw).complexity_le
  have h4 := (hx.add ((hr.add (Reachable.complexity (show 0 < y by omega))).mul hw)).complexity_le
  have h5 := (hx.add ((Reachable.complexity (show 0 < r+y by omega)).mul hw)).complexity_le
  have h6 := (hx.add (Reachable.complexity
    (Nat.mul_pos (show 0 < r+y by omega) (show 0 < w by omega)))).complexity_le
  omega

theorem rough_gap {m a : ℕ} (h : Reachable m a) :
    (∃ r t : ℕ, m=2^r*3^t) ∨ 243*m^3 ≤ 125*3^a := by
  induction h with
  | one => exact .inl ⟨0,0,rfl⟩
  | @mul x y i j hx hy ihx ihy =>
    rcases ihx with ⟨r,t,hx'⟩|h
    · rcases ihy with ⟨s,u,hy'⟩|h
      · exact .inl ⟨r+s,t+u,by rw [hx',hy',pow_add,pow_add]; ring⟩
      right
      rw [mul_pow,pow_add]
      convert Nat.mul_le_mul (cube_bound hx) h using 1 <;> ring
    right
    rw [mul_pow,pow_add]
    convert Nat.mul_le_mul h (cube_bound hy) using 1 <;> ring
  | @add x y i j hx hy _ _ =>
    obtain ⟨_,_,hx1,_⟩ := hx.dec
    obtain ⟨_,_,hy1,_⟩ := hy.dec
    have h := sum_cube hx hy
    have hb := cube_bound (hx.add hy)
    have h2 : 2 ≤ x+y := by omega
    by_cases hs : x+y ≤ 7
    · interval_cases x+y
      · exact .inl ⟨1,0,rfl⟩
      · exact .inl ⟨0,1,rfl⟩
      · exact .inl ⟨2,0,rfl⟩
      · have hp : 3^4 < (3:ℕ)^(i+j) := lt_of_lt_of_le (by decide : (3:ℕ)^4 < 5^3) hb
        have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hp
        have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ i+j by omega)
        exact .inr (by omega)
      · exact .inl ⟨1,1,rfl⟩
      · have hp : 3^5 < (3:ℕ)^(i+j) := lt_of_lt_of_le (by decide : (3:ℕ)^5 < 7^3) hb
        have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hp
        have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ i+j by omega)
        exact .inr (by omega)
    right
    have hh := Nat.pow_le_pow_left (show 7*(x+y) ≤ 8*(x+y-1) by omega) 3
    rw [mul_pow,mul_pow 8] at hh
    omega

lemma pure_mul {x y i j : ℕ} (hx : (∃ r t : ℕ, x=2^r*3^t ∧ 2*r+3*t ≤ i)) (hy : (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ y=p*(2^r*3^t) ∧ h+2*r+3*t ≤ j)) : (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ (x*y)=p*(2^r*3^t) ∧ h+2*r+3*t ≤ (i+j)) := by
  obtain ⟨a,b,rfl,hi⟩ := hx
  obtain ⟨p,h,c,d,hp,rfl,hj⟩ := hy
  exact ⟨p,h,a+c,b+d,hp,by rw [pow_add,pow_add]; ring,by omega⟩

lemma small_gap {m c : ℕ} (h : (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ m=p*(2^r*3^t) ∧ h+2*r+3*t ≤ c)) : 243*m^3 ≤ 125*3^c := by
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

lemma profile_mul {x y i j : ℕ} (hx : ((∃ r t : ℕ, x=2^r*3^t ∧ 2*r+3*t ≤ i) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ x=p*(2^r*3^t) ∧ h+2*r+3*t ≤ i) ∨
      11*x^3 ≤ 4*3^i)) (hy : ((∃ r t : ℕ, y=2^r*3^t ∧ 2*r+3*t ≤ j) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ y=p*(2^r*3^t) ∧ h+2*r+3*t ≤ j) ∨
      11*y^3 ≤ 4*3^j))
    (hi : x^3 ≤ 3^i) (hj : y^3 ≤ 3^j) : ((∃ r t : ℕ, (x*y)=2^r*3^t ∧ 2*r+3*t ≤ (i+j)) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ (x*y)=p*(2^r*3^t) ∧ h+2*r+3*t ≤ (i+j)) ∨
      11*(x*y)^3 ≤ 4*3^(i+j)) := by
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

lemma profile_add {m c : ℕ} (hm : 2 ≤ m) (hb : m^3 ≤ 3^c) (hs : 3*(m-1)^3 ≤ 3^c) :
    ((∃ r t : ℕ, m=2^r*3^t ∧ 2*r+3*t ≤ c) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ m=p*(2^r*3^t) ∧ h+2*r+3*t ≤ c) ∨
      11*m^3 ≤ 4*3^c) := by
  by_cases hi : 35 ≤ m
  · right; right
    have hh := Nat.pow_le_pow_left (show 34*m ≤ 35*(m-1) by omega) 3
    rw [mul_pow, mul_pow 35] at hh
    omega
  by_cases hg : 11*m^3 ≤ 4*3^c
  · exact .inr (.inr hg)
  have hc : c ≤ 10 := by
    by_contra! hl
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) hl
    have h' := Nat.pow_le_pow_left (show m ≤ 34 by omega) 3
    omega
  have cert : ∀ v : Fin 35, ∀ b : Fin 11, 2 ≤ (v:ℕ) →
      (v:ℕ)^3 ≤ 3^(b:ℕ) → 3*((v:ℕ)-1)^3 ≤ 3^(b:ℕ) → 11*(v:ℕ)^3 > 4*3^(b:ℕ) →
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

theorem profile {m c : ℕ} (h : Reachable m c) : ((∃ r t : ℕ, m=2^r*3^t ∧ 2*r+3*t ≤ c) ∨
      (∃ p h r t : ℕ, (p=5 ∧ h=5 ∨ p=7 ∧ h=6) ∧ m=p*(2^r*3^t) ∧ h+2*r+3*t ≤ c) ∨
      11*m^3 ≤ 4*3^c) := by
  induction h with
  | one => exact .inl ⟨0,0,rfl,by decide⟩
  | mul hx hy ihx ihy => exact profile_mul ihx ihy (cube_bound hx) (cube_bound hy)
  | add hx hy _ _ =>
    obtain ⟨_,_,hx1,_⟩ := hx.dec
    obtain ⟨_,_,hy1,_⟩ := hy.dec
    exact profile_add (by omega) (cube_bound (hx.add hy)) (sum_cube hx hy)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
lemma table_small (p q b s j k : ℕ) (hp' : (p=1 ∧ q=5) ∨ (p=1 ∧ q=7) ∨ (p=5 ∧ q=1) ∨ (p=7 ∧ q=1)) (hb : 1 ≤ b ∧ b ≤ 2)
    (hs : s < 3) (hj : j < 18) (hk : k < 18) (ho : j%2=1) (hw : 2 ≤ b*p*3^s)
    (h27 : (2+b*p*3^s)%27=2^j%27)
    (hM : (2+(1+b*q*3^k)*(b*p*3^s))%1064=2^(j+18)%1064) : False := by
  have cert : ∀ i : Fin 3, ∀ j k : Fin 18, (j:ℕ)%2=1 →
      let c := 3^(i:ℕ)
      let u := 3^(k:ℕ)
      let A := 2^(j:ℕ)%27
      let B := 2^((j:ℕ)+18)%1064
      let check := fun w d : ℕ => decide (2 ≤ w*c → (2+w*c)%27=A → (2+(1+d*u)*(w*c))%1064 ≠ B)
      (check 1 5 && (check 1 7 && (check 5 1 && (check 7 1 &&
        (check 2 10 && (check 2 14 && (check 10 2 && check 14 2))))))) = true := by decide +kernel
  have ht := cert ⟨s,hs⟩ ⟨j,hj⟩ ⟨k,hk⟩ ho
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := ht
  have hb' : b=1 ∨ b=2 := by omega
  rcases hb' with rfl|rfl <;>
    rcases hp' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | exact a₁ hw h27 hM | exact a₂ hw h27 hM | exact a₃ hw h27 hM | exact a₄ hw h27 hM
          | exact a₅ hw h27 hM | exact a₆ hw h27 hM | exact a₇ hw h27 hM | exact a₈ hw h27 hM

lemma table_large {p q b s n t : ℕ}
    (hp : (p=1 ∧ q=5) ∨ (p=1 ∧ q=7) ∨ (p=5 ∧ q=1) ∨ (p=7 ∧ q=1))
    (hb : b=1 ∨ b=2) (hs : 3 ≤ s)
    (he : 2+(1+b*q*3^t)*(b*p*3^s)=2^n) : False := by
  have h27 : 27 ∣ (1+b*q*3^t)*(b*p*3^s) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow 3 hs) _) _
  have hm : n%18=1 := by
    have h27' : 2^(n%18)%27=2 := by
      rw [← period (by decide : 2^18 ≡ 1 [MOD 27]), ← he]
      omega
    have := Nat.mod_lt n (by decide : 0 < 18)
    interval_cases n%18 <;> first | rfl | contradiction
  have h9709 : 2^n%9709=2 := by
    rw [period (by decide : 2^18 ≡ 1 [MOD 9709]),hm]
    decide
  have hd : 9709 ∣ p*(1+b*q*3^t)*(b*3^s) := by
    rw [show p*(1+b*q*3^t)*(b*3^s)=(1+b*q*3^t)*(b*p*3^s) by ring]
    omega
  have hc : Nat.Coprime 9709 b := by rcases hb with rfl|rfl <;> decide
  have hg := Nat.mod_eq_zero_of_dvd
    ((hc.mul_right ((by decide : Nat.Coprime 9709 3).pow_right s)).dvd_of_dvd_mul_right hd)
  have ht : p*(1+b*q*3^(t%36)) ≡ 0 [MOD 9709] := by
    have hu : 3^t ≡ 3^(t%36) [MOD 9709] := period (by decide) t
    exact ((((hu.symm.mul_left (b*q)).add_left 1).mul_left p).trans hg)
  have cert : ∀ k : Fin 36, ∀ a : Fin 3, 1 ≤ (a:ℕ) →
      ¬ 1*(1+(a:ℕ)*5*3^(k:ℕ)) ≡ 0 [MOD 9709] ∧
      ¬ 1*(1+(a:ℕ)*7*3^(k:ℕ)) ≡ 0 [MOD 9709] ∧
      ¬ 5*(1+(a:ℕ)*1*3^(k:ℕ)) ≡ 0 [MOD 9709] ∧
      ¬ 7*(1+(a:ℕ)*1*3^(k:ℕ)) ≡ 0 [MOD 9709] := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := cert ⟨t%36,by omega⟩ ⟨b,by omega⟩ (by change 1 ≤ b; omega)
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h1 ht
  · exact h2 ht
  · exact h3 ht
  · exact h4 ht

lemma low_core {p q b s n t : ℕ}
    (hp : (p=1 ∧ q=5) ∨ (p=1 ∧ q=7) ∨ (p=5 ∧ q=1) ∨ (p=7 ∧ q=1))
    (hb : b=1 ∨ b=2) (hn : 130 < n) (ho : n%2=1) (hd : 730 ≤ 1+b*q*3^t)
    (hw : 2 ≤ b*p*3^s) (he : 2+(1+b*q*3^t)*(b*p*3^s)=2^n) : False := by
  by_cases hs : 3 ≤ s
  · exact table_large hp hb hs he
  have ht : 3 ≤ t := by
    by_contra! h
    have hq : q ≤ 7 := by omega
    have hu := Nat.mul_le_mul (Nat.mul_le_mul (by omega : b ≤ 2) hq)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show t ≤ 2 by omega))
    omega
  apply table_small p q b s (n%18) (t%18) hp (by omega) (by omega) (by omega) (by omega)
    (by omega) hw
  · have h27 : 27 ∣ b*q*3^t*(b*p*3^s) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 ht) _) _
    rw [← period (by decide : 2^18 ≡ 1 [MOD 27])]
    rw [add_mul,one_mul] at he
    omega
  have hmod : 2^n ≡ 2^(n%18+18) [MOD 1064] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 133)).mp
    constructor
    · exact (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ n))).trans
        (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ n%18+18))).symm
    · have h := period (by decide : 2^18 ≡ 1 [MOD 133])
      exact (h n).trans (by rw [h (n%18+18),Nat.add_mod_right,Nat.mod_mod])
  have h3 : 3^t ≡ 3^(t%18) [MOD 1064] := period (by decide) t
  have hu := ((((h3.symm.mul_left (b*q)).add_left 1).mul_right (b*p*3^s)).add_left 2)
  rw [he] at hu
  exact hu.trans hmod

lemma many_twos {a t p h c : ℕ} (ha : 3 ≤ a)
    (hp : p=5 ∧ h=5 ∨ p=7 ∧ h=6) (hc : h+2*a+3*t ≤ c) :
    11*(p*(2^a*3^t))^3 ≤ 4*3^c := by
  let d := a-3
  have hi : a=3+d := by unfold d; omega
  have h1 : 11*(p*2^3)^3 ≤ 4*3^(h+6) := by rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h2 : (2^d)^3 ≤ (3:ℕ)^(2*d) := by
    rw [← pow_mul, Nat.mul_comm d, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h3 : (3^t)^3 = (3:ℕ)^(3*t) := by rw [← pow_mul,Nat.mul_comm t]
  have hh := Nat.mul_le_mul_right (3^(3*t)) (Nat.mul_le_mul h1 h2)
  refine le_trans ?_ (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_right (by decide) (show h+6+2*d+3*t ≤ c by omega)))
  rw [show p*(2^a*3^t)=(p*2^3)*2^d*3^t by rw [hi,pow_add]; ring,
    mul_pow, mul_pow (p*2^3),h3,pow_add 3 (h+6+2*d),pow_add 3 (h+6)]
  simpa only [mul_assoc] using hh

lemma core_cost {p q a b t s h n c : ℕ}
    (hp : (p=1 ∧ q=5) ∨ (p=1 ∧ q=7) ∨ (p=5 ∧ q=1) ∨ (p=7 ∧ q=1))
    (hk : p*q=5 ∧ h=5 ∨ p*q=7 ∧ h=6)
    (hn : 130 < n) (ho : n%2=1) (hd : 730 ≤ 1+2^a*q*3^t)
    (hw : 2 ≤ 2^b*p*3^s) (he : 2+(1+2^a*q*3^t)*(2^b*p*3^s)=2^n)
    (hc : h+2*(a+b)+3*(t+s) ≤ c) : 11*(2^a*q*3^t*(2^b*p*3^s))^3 ≤ 4*3^c := by
  by_cases hh : 3 ≤ a+b
  · rw [show 2^a*q*3^t*(2^b*p*3^s)=p*q*(2^(a+b)*3^(t+s)) by rw [pow_add,pow_add]; ring]
    exact many_twos hh hk hc
  have h4 : 4 ∣ 2^n := pow_dvd_pow 2 (by omega : 2 ≤ n)
  have ep : Odd (p*3^s) := (show Odd p by rw [Nat.odd_iff]; omega).mul (Odd.pow (by decide))
  have eq : Odd (q*3^t) := (show Odd q by rw [Nat.odd_iff]; omega).mul (Odd.pow (by decide))
  have hboth : (a=0 ∧ b=0) ∨ (a=1 ∧ b=1) := by
    rw [mul_assoc (2^a),mul_assoc (2^b)] at he
    by_cases hb : b=0
    · subst b
      simp only [pow_zero,one_mul] at he
      by_cases ha : a=0
      · exact .inl ⟨ha,rfl⟩
      have ho' := ((Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd
        (dvd_pow_self 2 ha))).mul_right (q*3^t)).one_add
      have hh1 := Nat.odd_iff.mp (ho'.mul ep)
      omega
    have hb1 : b=1 := by
      by_contra! hh'
      have hh1 : 4 ∣ (1+2^a*(q*3^t))*(2^b*(p*3^s)) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 ≤ b)) _) _
      omega
    subst b
    by_cases ha : a=0
    · subst a
      simp only [pow_zero,one_mul,pow_one] at he
      have heq : 2 ∣ 1+q*3^t := by have := Nat.odd_iff.mp eq; omega
      have hs : 4 ∣ (1+q*3^t)*(2*(p*3^s)) := Nat.mul_dvd_mul heq (dvd_mul_right _ _)
      omega
    omega
  rcases hboth with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (low_core hp (Or.inl rfl : (2:ℕ)^0=1 ∨ 2^0=2) hn ho hd hw he).elim
  · exact (low_core hp (Or.inr rfl : (2:ℕ)^1=1 ∨ 2^1=2) hn ho hd hw he).elim

theorem unit_cost {y w i j n : ℕ} (hy : Reachable y i) (hw : Reachable w j)
    (hn : 130 < n) (ho : n%2=1) (hd : 730 ≤ 1+y)
    (hw2 : 2 ≤ w) (he : 2+(1+y)*w=2^n) : 11*(y*w)^3 ≤ 4*3^(i+j) := by
  rcases profile hy with ⟨a,t,rfl,hc⟩|hs|hg
  · rcases profile hw with ⟨b,s,rfl,hb⟩|hs|hg
    · exact (smooth_impossible hn hw2 he).elim
    · obtain ⟨p,h,b,s,hp,rfl,hk⟩ := hs
      rw [show p*(2^b*3^s)=2^b*p*3^s by ring] at he hw2 ⊢
      simpa using core_cost (p:=p) (q:=1) (a:=a) (b:=b) (t:=t) (s:=s)
        (h:=h) (c:=i+j) (by omega) (by simpa using hp) hn ho (by simpa) hw2
        (by simpa using he) (by omega)
    rw [mul_pow,pow_add]
    convert Nat.mul_le_mul (cube_bound hy) hg using 1 <;> ring
  · rcases profile hw with ⟨b,s,rfl,hb⟩|ht|hg
    · obtain ⟨q,h,a,t,hp,rfl,hk⟩ := hs
      rw [show q*(2^a*3^t)=2^a*q*3^t by ring] at he hd ⊢
      simpa using core_cost (p:=1) (q:=q) (a:=a) (b:=b) (t:=t) (s:=s)
        (h:=h) (c:=i+j) (by omega) (by simpa using hp) hn ho hd (by simpa)
        (by simpa using he) (by omega)
    · have h := Nat.mul_le_mul (small_gap hs) (small_gap ht)
      rw [show 243*y^3*(243*w^3)=59049*(y^3*w^3) by ring,
        show 125*3^i*(125*3^j)=15625*(3^i*3^j) by ring] at h
      rw [mul_pow,pow_add]
      omega
    rw [mul_pow,pow_add]
    convert Nat.mul_le_mul (cube_bound hy) hg using 1 <;> ring
  rw [mul_pow,pow_add]
  convert Nat.mul_le_mul hg (cube_bound hw) using 1 <;> ring

lemma off_two {x r n y w i j : ℕ} (hy : Reachable y i) (hw : Reachable w j)
    (hn : 130 < n) (ho : n%2=1) (hd : 730 ≤ r+y)
    (hw2 : 2 ≤ w) (he : x+1+(r+y)*w=2^n) (hc : x=2 ∧ r=1 ∨ x=1 ∧ r=2) :
    243*(y*w)^3 ≤ 125*3^(i+j) := by
  rcases rough_gap hy with ⟨a,t,rfl⟩|h
  · rcases rough_gap hw with ⟨b,s,rfl⟩|h
    · rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have hb : b=0 := by
          by_contra! h
          have h2 : 2 ∣ 2^n := dvd_pow_self _ (by omega)
          have h2' : 2 ∣ (1+2^a*3^t)*(2^b*3^s) :=
            dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ h) _) _
          omega
        subst b
        rw [pow_zero,one_mul] at hw2 he
        have hs : s ≠ 0 := by intro h; rw [h] at hw2; contradiction
        have h3 : 3 ∣ (1+2^a*3^t)*3^s := dvd_mul_of_dvd_right (dvd_pow_self _ hs) _
        have h3' : 3 ∣ 2^n := by omega
        exact ((by decide : ¬ 3∣(2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3')).elim
      · cases a with
        | zero =>
          rw [pow_zero,one_mul] at hd he
          exact (two_even hn ho hd he).elim
        | succ a =>
          have hp : 2 ≤ 2^(b+1)*3^s := by rw [pow_succ]; nlinarith
          apply False.elim
          apply smooth_impossible (a:=a) (t:=t) hn hp
          rw [← he,pow_succ,pow_succ]
          ring
    rw [mul_pow,pow_add]
    convert Nat.mul_le_mul (cube_bound hy) h using 1 <;> ring
  rw [mul_pow,pow_add]
  convert Nat.mul_le_mul h (cube_bound hw) using 1 <;> ring

lemma three_entries {x r a b : ℕ} (hx : Reachable x a) (hr : Reachable r b)
    (hab : a+b ≤ 3) (h : ¬ (x=1 ∧ r=1)) :
    x=2 ∧ r=1 ∨ x=1 ∧ r=2 := by
  obtain ⟨_,_,hx1,ha⟩ := hx.dec
  obtain ⟨_,_,hr1,hb⟩ := hr.dec
  have h3 := (cube_bound (hx.mul hr)).trans (Nat.pow_le_pow_right (by decide) hab)
  have he : x*r ≤ 3 := by
    by_contra! hlt
    exact (show ¬ (4:ℕ)^3 ≤ 3^3 by decide)
      ((Nat.pow_le_pow_left (by omega : 4 ≤ x*r) _).trans h3)
  have hs (x a : ℕ) (hx : Reachable x a) (ha : a ≤ 2) : x ≤ 2 := by
    by_contra! hlt
    have h := (cube_bound hx).trans (Nat.pow_le_pow_right (by decide) ha)
    exact (show ¬ (3:ℕ)^3 ≤ 3^2 by decide)
      ((Nat.pow_le_pow_left (by omega : 3 ≤ x) _).trans h)
  have := hs x a hx (by omega)
  have := hs r b hr (by omega)
  have hh : ¬ (x=2 ∧ r=2) := by rintro ⟨rfl,rfl⟩; contradiction
  omega

lemma threshold {x r y w n a b i j : ℕ} (hx : Reachable x a) (hr : Reachable r b)
    (hy : Reachable y i) (hw : Reachable w j) (hn : 130 < n) (ho : n%2=1)
    (hd : 730 ≤ r+y) (hw2 : 2 ≤ w) (he : x+1+(r+y)*w=2^n)
    (h : 200*(2^n) ≤ 201*(y*w)) :
    243*(2^n)^3 ≤ 10*3^(a+b+(i+j)) ∧
      ((x=1 ∧ r=1) ∨ 51*(2^n)^3 ≤ 3^(a+b+(i+j))) := by
  obtain ⟨_,_,_,ha⟩ := hx.dec
  obtain ⟨_,_,_,hb⟩ := hr.dec
  have hp := Nat.pow_le_pow_left h 3
  rw [mul_pow 200,mul_pow 201] at hp
  rw [pow_add 3 (a+b)]
  by_cases h1 : x=1 ∧ r=1
  · refine ⟨?_,.inl h1⟩
    obtain ⟨rfl,rfl⟩ := h1
    have hg := unit_cost hy hw hn ho hd hw2 he
    have hm := Nat.mul_le_mul_right (3^(i+j))
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ a+b by omega))
    omega
  suffices hs : 51*(2^n)^3 ≤ 3^(a+b)*3^(i+j) from ⟨by omega,.inr hs⟩
  by_cases hab : a+b ≤ 3
  · have hc := three_entries hx hr hab h1
    have hg := off_two hy hw hn ho hd hw2 he hc
    have hh : 3 ≤ a+b := by
      have hh := cube_bound (hx.mul hr)
      rw [show x*r=2 by rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide] at hh
      by_contra! hlt
      have hax := cube_bound hx
      have hrx := cube_bound hr
      rw [show a=1 by omega] at hax
      rw [show b=1 by omega] at hrx
      rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
    rw [show a+b=3 by omega]
    omega
  have hm := Nat.mul_le_mul_right (3^(i+j))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ a+b by omega))
  have hg := cube_bound (hy.mul hw)
  omega

theorem candidates {n a : ℕ} (hn : 130 < n) (ho : n%2=1) (hc : a+Nat.sqrt n < 2*n)
    (h : 243*(2^n)^3 ≤ 10*3^a) : 141 ≤ n ∧ n ≠ 145 ∧ n ≠ 147 := by
  have ha : a ≤ 2*n-Nat.sqrt n-1 := by omega
  have hh := h.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide) ha))
  by_contra! hlt
  have hl : n=131 ∨ n=133 ∨ n=135 ∨ n=137 ∨ n=139 ∨ n=145 ∨ n=147 := by omega
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hh <;> decide +kernel

lemma scale_three (a : ℕ) : ((3:ℕ)^a)^256 ≤ 2^(406*a) := by
  rw [← pow_mul, Nat.mul_comm a, pow_mul, pow_mul 2]
  exact Nat.pow_le_pow_left (by decide +kernel) _

lemma scale_offset {x y a c b j : ℕ} (hx : Reachable x a)
    (hs : 2^(127*(a+c)) < (x+y)^256) (h : (x+y)^256 ≤ 2^b*y^256)
    (hj : 3*b+406*j*a ≤ 381*(a+c)) : x^j < y := by
  have hle : ((x^j)^3)^256 ≤ 2^(406*j*a) := by
    rw [show ((x^j)^3)^256 = ((x^3)^256)^j by simp only [← pow_mul]; ring_nf]
    have hh := Nat.pow_le_pow_left (cube_bound hx) 256
    rw [show 406*j*a = 406*a*j by ring, pow_mul]
    exact Nat.pow_le_pow_left (hh.trans (scale_three a)) _
  by_contra! hy
  have ht := Nat.pow_lt_pow_left (hs.trans_le h) (by decide : 3 ≠ 0)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 256, pow_mul y,
    show 127*(a+c)*3=381*(a+c) by ring, Nat.mul_comm b 3] at ht
  have hh := Nat.mul_le_mul_left (2^(3*b))
    ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hy 3) 256).trans hle)
  rw [← pow_add] at hh
  exact (not_le.mpr (ht.trans_le hh)) (Nat.pow_le_pow_right (by decide) hj)

lemma ratio64 {x y a c : ℕ} (hx : Reachable x a) (hy : Reachable y c)
    (hxy : x ≤ y) (hd : 730 ≤ x+y) (hs : 2^(127*(a+c)) < (x+y)^256) :
    (x+y)^256 ≤ 2^6*y^256 := by
  have hc : 17 ≤ c := by
    have h : 3^16 < (3:ℕ)^c := lt_of_lt_of_le (by decide : (3:ℕ)^16 < 365^3)
      ((Nat.pow_le_pow_left (show 365 ≤ y by omega) _).trans (cube_bound hy))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h
  have ha := near_ratio hy hxy hs
  have h4 : x^4 < y := by
    have h := Nat.pow_le_pow_left (show x+y ≤ 2*y by omega) 256
    rw [mul_pow] at h
    exact scale_offset hx hs h (by omega)
  have hh : 64*x ≤ y := by
    by_cases h : x<4
    · omega
    have hx3 := Nat.mul_le_mul_left x (Nat.pow_le_pow_left (show 4 ≤ x by omega) 3)
    rw [← pow_succ', show (3:ℕ)+1=4 by decide] at hx3
    omega
  have hpow := Nat.pow_le_pow_left (show 64*(x+y) ≤ 65*y by omega) 256
  rw [mul_pow, mul_pow 65] at hpow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64^256 by positivity)
  rw [← mul_assoc]
  exact hpow.trans (Nat.mul_le_mul_right _ (by decide +kernel))

theorem inner_small {x y a c : ℕ} (hx : Reachable x a) (hy : Reachable y c)
    (hxy : x ≤ y) (hd : 730 ≤ x+y) (hs : 2^(127*(a+c)) < (x+y)^256) :
    14*a < c ∧ x^14 < y := by
  have h := ratio64 hx hy hxy hd hs
  have ht := Nat.pow_lt_pow_left (hs.trans_le h) (by decide : 3 ≠ 0)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 256, pow_mul y,
    show 127*(a+c)*3=381*(a+c) by ring] at ht
  have hh := Nat.mul_le_mul_left (2^(6*3))
    ((Nat.pow_le_pow_left (cube_bound hy) 256).trans (scale_three c))
  rw [← pow_add] at hh
  have hx1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ht.trans_le hh)
  obtain ⟨_,_,_,ha⟩ := hx.dec
  exact ⟨by omega, scale_offset hx hs h (by omega)⟩

lemma offset_small {x y j : ℕ} (hx : 0 < x) (hd : 730 ≤ x+y) (hj : 14 ≤ j)
    (hs : x^j < y) : 729*x ≤ y := by
  by_cases h1 : x=1
  · omega
  have h13 := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 2 ≤ x by omega) 13)
  rw [← pow_succ, show (13:ℕ)+1=14 by decide] at h13
  have hg := (Nat.pow_le_pow_right hx hj).trans_lt hs
  omega


lemma tighten_first {x r y w n : ℕ} (hx : 0 < x) (hr : 0 < r) (hn : 130 < n)
    (hd : 730 ≤ r+y) (he : x+1+(r+y)*w=2^n) (hx' : x^17 < (r+y)*w) (hr' : r^14 < y) :
    700*(2^n) ≤ 701*(y*w) := by
  have h : 50000*(x+1) ≤ (r+y)*w := by
    by_cases hl : x ≤ 2
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 20 ≤ n by omega)
      omega
    have hi := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 3 ≤ x by omega) 16)
    rw [← pow_succ,show (16:ℕ)+1=17 by decide] at hi
    omega
  have hi := Nat.mul_le_mul_right w (offset_small hr hd (by decide) hr')
  rw [mul_assoc] at hi
  rw [add_mul] at h he
  omega

lemma power_ratio {X Y r p q d : ℕ} (h : X*r ≤ Y*p) (hx : 0 < X)
    (hp : Y^d ≤ q*X^d) : r^d ≤ q*p^d := by
  have hpow := Nat.pow_le_pow_left h d
  rw [mul_pow X,mul_pow Y] at hpow
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hx d)
  rw [← mul_assoc,Nat.mul_comm (X^d) q]
  exact hpow.trans (Nat.mul_le_mul_right _ hp)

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

lemma dyadic_gap {f a t n : ℕ} (hf : f=1 ∨ f=5 ∨ f=7)
    (hn : 130 < n) (hn' : n ≤ 175) (ha : a ≤ 9)
    (hlo : 200*(2^n) ≤ 201*(f*(2^a*3^t))) (hhi : f*(2^a*3^t) < 2^n) : False := by
  have hf' : 1 ≤ f := by omega
  have ht : t < 111 := by
    by_contra! he
    have h : (3:ℕ)^111 ≤ f*(2^a*3^t) := calc
      _ ≤ 3^t := Nat.pow_le_pow_right (by decide) he
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have hh := h.trans_lt (hhi.trans_le (Nat.pow_le_pow_right (by decide) hn'))
    exact (by decide +kernel : ¬ (3:ℕ)^111 < 2^175) hh
  have ht' : 70 ≤ t := by
    by_contra! he
    have hx := Nat.mul_le_mul (show f ≤ 7 by omega)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
        (Nat.pow_le_pow_right (by decide : 0 < 3) (show t ≤ 69 by omega)))
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show 131 ≤ n by omega)
    omega
  have tab : ∀ k : Fin 41, ∀ p : Fin 8, p.val=1 ∨ p.val=5 ∨ p.val=7 →
      let v := p.val*3^(k.val+70)
      201*v < 200*2^(Nat.log 2 v+1) := by decide +kernel
  have h0 := tab ⟨t-70,by omega⟩ ⟨f,by omega⟩ hf
  dsimp only at h0
  rw [Nat.sub_add_cancel ht'] at h0
  rw [show f*(2^a*3^t) = 2^a*(f*3^t) by ring,
    show n=a+(n-a) by omega,pow_add] at hhi hlo
  have hlg := Nat.log_lt_of_lt_pow (show f*3^t ≠ 0 by positivity)
    (Nat.lt_of_mul_lt_mul_left hhi)
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hlg
  have hp := Nat.mul_lt_mul_of_pos_left
    (h0.trans_le (Nat.mul_le_mul_left 200 hh)) (show 0 < 2^a by positivity)
  rw [mul_left_comm _ 201,mul_left_comm _ 200] at hp
  omega

lemma small_defect {m c n : ℕ} (hn : 141 ≤ n) (hn' : n ≤ 175) (ho : n%2=1)
    (hc : (n ≤ 157 ∧ c+3+Nat.sqrt n < 2*n) ∨ c+4+Nat.sqrt n < 2*n)
    (h : 200*2^n ≤ 201*m) : 4*3^c < 11*m^3 := by
  have hh : 1000*3^c < 2701*(2^n)^3 := by
    rcases hc with ⟨hl,hc⟩|hc
    · apply lt_of_le_of_lt (Nat.mul_le_mul_left 1000
        (Nat.pow_le_pow_right (by decide : 0 < 3) (show c ≤ 2*n-Nat.sqrt n-4 by omega)))
      have hval : n=141 ∨ n=143 ∨ n=145 ∨ n=147 ∨ n=149 ∨ n=151 ∨ n=153 ∨ n=155 ∨ n=157 := by omega
      rcases hval with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 1000
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show c ≤ 2*n-Nat.sqrt n-5 by omega)))
    have hval : n=141 ∨ n=143 ∨ n=145 ∨ n=147 ∨ n=149 ∨ n=151 ∨ n=153 ∨ n=155 ∨ n=157 ∨ n=159 ∨ n=161 ∨ n=163 ∨ n=165 ∨ n=167 ∨ n=169 ∨ n=171 ∨ n=173 ∨ n=175 := by omega
    rcases hval with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hp := Nat.pow_le_pow_left h 3
  rw [mul_pow 200,mul_pow 201] at hp
  omega

lemma binary_limit {a t f c g : ℕ} (hf : f^3 ≤ 3^g) (hc : g+2*a+3*t ≤ c)
    (h : 4*3^c < 11*(f*(2^a*3^t))^3) : a ≤ 9 := by
  by_contra! ha
  have hb : 3*(2^a)^3 ≤ (3:ℕ)^(2*a) := by
    clear hc h
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      rw [pow_succ 2 d,mul_pow,mul_add,mul_one,pow_add]
      omega
  have hh := Nat.mul_le_mul_right ((3^t)^3) (Nat.mul_le_mul hf hb)
  rw [show f^3*(3*(2^a)^3)*(3^t)^3=3*(f*(2^a*3^t))^3 by ring,
    ← pow_mul 3 t,mul_comm t 3,← pow_add,← pow_add] at hh
  have := hh.trans (Nat.pow_le_pow_right (by decide) hc)
  omega

theorem close_cost {m c n : ℕ} (hm : Reachable m c) (hn : 141 ≤ n) (ho : n%2=1)
    (hn' : n ≤ 175)
    (hc : (n ≤ 157 ∧ c+3+Nat.sqrt n < 2*n) ∨ c+4+Nat.sqrt n < 2*n)
    (h : 200*2^n ≤ 201*m) (hh : m < 2^n) :
    False := by
  have hd := small_defect hn (by omega) ho hc h
  rcases profile hm with ⟨a,t,rfl,hc⟩|⟨f,g,a,t,hf,rfl,hc⟩|hg
  · have ha := binary_limit (a:=a) (t:=t) (f:=1) (g:=0) (c:=c) (by decide)
      (by omega) (by simpa)
    exact dyadic_gap (n:=n) (a:=a) (t:=t) (f:=1) (by omega) (by omega) (by omega) ha
      (by simpa) (by simpa)
  · have hfg : f^3 ≤ 3^g := by rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    exact dyadic_gap (by omega) (by omega) (by omega) (binary_limit hfg hc hd) h hh
  omega

-- The extra unit comes from strict shortness. Changing the denominator
-- by 201/200 costs less than two binary digits at the 256th power.
lemma total_charge {a c n t d B e P : ℕ} (h : 200*2^n ≤ 201*P)
    (he : 2^d*3^t*B=P) (hc : 2*d+3*t+e ≤ c) (hb : B^256 ≤ 2^(127*e))
    (hs : a+c+Nat.sqrt n < 2*n) : 128*(a+Nat.sqrt n)+125+e < 22*t := by
  have h2 := power_ratio h (by decide) (by decide +kernel : (201:ℕ)^256 ≤ 2^2*200^256)
  have hh : P^256 ≤ 2^(d*256+406*t+127*e) := by
    rw [← he,mul_pow,mul_pow,← pow_mul 2,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (scale_three t)) hb
  have hm := h2.trans (Nat.mul_le_mul_left _ hh)
  rw [← pow_mul,← pow_add] at hm
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hm
  omega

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


lemma third_tests {n : ℕ} (hn : 159 ≤ n) (hn' : n ≤ 177) (ho : n%2=1) :
    3 < 2^n%729 ∧ 3+2*2^32 < 2^n%(3^26) ∧ 2^87 < 2^n%(3^63) := by
  have hval : n=159 ∨ n=161 ∨ n=163 ∨ n=165 ∨ n=167 ∨ n=169 ∨ n=171 ∨ n=173 ∨ n=175 ∨ n=177 := by omega
  rcases hval with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma one_deep {a b c D E F X n : ℕ} (ha0 : 0 < a) (hb : 0 < b) (hd : D ≤ 2) (hf : F ≤ 2)
    (hx : X ≤ 3) (hn : n ≤ 177) (hl : 2^87 < 2^n%(3^63))
    (he : X+(D+E*a+F*b+a*b)*c=2^n) (ha : 3^63 ∣ a) : False := by
  have h1 : X+(D+F*b)*c + a*((E+b)*c) = 2^n := by rw [← he]; ring
  have h2 : 3^63 ∣ a*((E+b)*c) := dvd_mul_of_dvd_left ha _
  have hh : b*c < 2^84 := by
    by_contra! h
    have ht := Nat.mul_le_mul (Nat.le_of_dvd ha0 ha) h
    have hm : a*(b*c) ≤ 2^n := by rw [← h1,add_mul E,mul_add a]; omega
    have hnn := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have h3 : (D+F*b)*c ≤ 4*(b*c) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right c (by nlinarith)
  rw [← h1,Nat.add_mod,Nat.mod_eq_zero_of_dvd h2] at hl
  omega

theorem pair_impossible {a b c D E F X n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : D ≤ 2) (he : E ≤ 2) (hf : F ≤ 2) (hx : X ≤ 3)
    (hn : 159 ≤ n) (hn' : n ≤ 177) (ho : n%2=1)
    (h : X+(D+E*a+F*b+a*b)*c=2^n) (hg : 3^93 ∣ a*b*c)
    (hg' : 169 ≤ n → 3^99 ∣ a*b*c) : False := by
  obtain ⟨h6,h26,h63⟩ := third_tests hn hn' ho
  have hc : ¬ 3^6 ∣ c := by
    intro hc
    have hh : 729 ∣ (D+E*a+F*b+a*b)*c := dvd_mul_of_dvd_right hc _
    rw [← h,Nat.add_mod,Nat.mod_eq_zero_of_dvd hh] at h6
    omega
  have hab : 3^88 ∣ a*b := (power_split (k:=88) (l:=5) hg).resolve_right hc
  have hcc : c < 2^32 := by
    by_contra! hge
    have hle : a*b*c ≤ 2^n := by rw [← h,add_mul]; omega
    by_cases h169 : 169 ≤ n
    · have hp := (power_split (k:=94) (l:=5) (hg' h169)).resolve_right hc
      have hh := Nat.mul_le_mul (Nat.le_of_dvd (Nat.mul_pos ha hb) hp) hge
      have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hn'
      omega
    have hh := Nat.mul_le_mul (Nat.le_of_dvd (Nat.mul_pos ha hb) hab) hge
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 167 by omega)
    omega
  rcases power_split (k:=63) (l:=25) hab with ha63|hb26
  · exact one_deep ha hb hd hf hx hn' h63 h ha63
  rw [Nat.mul_comm a b] at hab
  rcases power_split (k:=63) (l:=25) hab with hb63|ha26
  · exact one_deep (a:=b) (b:=a) (c:=c) (E:=F) hb ha hd he hx hn' h63
      (by rw [← h]; ring) hb63
  have hdiv : 3^26 ∣ (E*a+F*b+a*b)*c := dvd_mul_of_dvd_left
    (dvd_add (dvd_add (dvd_mul_of_dvd_right ha26 _) (dvd_mul_of_dvd_right hb26 _))
      (dvd_mul_of_dvd_left ha26 _)) _
  have h1 : X+D*c+(E*a+F*b+a*b)*c=2^n := by rw [← h]; ring
  have h2 := Nat.mul_le_mul hd (le_of_lt hcc)
  rw [← h1,Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv] at h26
  omega

lemma shorten {a b z : ℕ} (ha : 0 < a) (hd : 730 ≤ a+b) (hab : a^14 < b) :
    729*((a+b)*z) ≤ 730*(b*z) := by
  have h := Nat.mul_le_mul_right z (offset_small ha hd (by decide) hab)
  rw [mul_assoc] at h
  rw [add_mul]
  omega

lemma cut_three {n p q z : ℕ} (hp : 0 < p) (hd : 730 ≤ p+q) (hpq : p^14 < q)
    (h : 700*2^n ≤ 701*((p+q)*z)) : 350*2^n ≤ 351*(q*z) := by
  have := shorten (z:=z) hp hd hpq
  omega

lemma cut_four {n p q z : ℕ} (hp : 0 < p) (hd : 730 ≤ p+q) (hpq : p^14 < q)
    (h : 350*2^n ≤ 351*((p+q)*z)) : 200*2^n ≤ 201*(q*z) := by
  have := shorten (z:=z) hp hd hpq
  omega

lemma early_offset {x a : ℕ} (hx : Reachable x a) (ha : a ≤ 2) : x ≤ 2 := by
  by_contra! h
  have ht := (Nat.pow_le_pow_left (show 3 ≤ x by omega) 3).trans (cube_bound hx)
  exact (by decide : ¬ (3:ℕ)^3 ≤ 3^2) (ht.trans (Nat.pow_le_pow_right (by decide) ha))

lemma small_pair {r p a b : ℕ} (hr : Reachable r a) (hp : Reachable p b)
    (hab : a+b ≤ 3) : r*p ≤ 2 := by
  obtain ⟨_,_,_,ha⟩ := hr.dec
  obtain ⟨_,_,_,hb⟩ := hp.dec
  have hr' := early_offset hr (by omega)
  have hp' := early_offset hp (by omega)
  by_cases h : r=2 ∧ p=2
  · obtain ⟨rfl,rfl⟩ := h
    have hh := (cube_bound (hr.mul hp)).trans (Nat.pow_le_pow_right (by decide) hab)
    contradiction
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;> omega

lemma budget_four {l n : ℕ} (ho : n%2=1) (hn : 159 ≤ n) (hn' : n ≤ 177)
    (hb : 485*(l+Nat.sqrt n+1) ≤ 52*n+7) : l ≤ 4 := by
  by_cases h : 169 ≤ n
  · have hh := Nat.sqrt_le_sqrt h
    rw [show Nat.sqrt 169=13 by decide +kernel] at hh
    omega
  have hh := Nat.sqrt_le_sqrt hn
  rw [show Nat.sqrt 159=12 by decide +kernel] at hh
  omega

lemma deep_three {n y w x r p q b c i j l t : ℕ} (hn : 159 ≤ n) (hn' : n ≤ 177)
    (ho : n%2=1) (hx : Reachable x i) (hr : Reachable r j) (hp : Reachable p l)
    (hq : 0 < q) (hb : 0 < b)
    (hs : y=(p+q)*b ∧ w=c ∨ y=b ∧ w=(p+q)*c)
    (he : x+1+(r+y)*w=2^n) (hi : i+j+l ≤ 4)
    (ht : 128*(i+j+l+Nat.sqrt n)+125 < 22*t) (hd : 3^t ∣ q*(b*c)) : False := by
  obtain ⟨_,_,_,hi1⟩ := hx.dec
  obtain ⟨_,_,_,hj1⟩ := hr.dec
  obtain ⟨_,_,_,hl1⟩ := hp.dec
  have hx2 := early_offset hx (by omega)
  have hr2 := early_offset hr (by omega)
  have hp2 := early_offset hp (by omega)
  have hpr := small_pair hr hp (by omega)
  rw [← mul_assoc] at hd
  have h93 : 3^93 ∣ q*b*c := by
    have h := Nat.sqrt_le_sqrt hn
    rw [show Nat.sqrt 159=12 by decide +kernel] at h
    exact dvd_trans (pow_dvd_pow _ (by omega : 93 ≤ t)) hd
  have h99 : 169 ≤ n → 3^99 ∣ q*b*c := by
    intro hn
    have h := Nat.sqrt_le_sqrt hn
    rw [show Nat.sqrt 169=13 by decide +kernel] at h
    exact dvd_trans (pow_dvd_pow _ (by omega : 99 ≤ t)) hd
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pair_impossible (E:=0) (X:=x+1) hq hb hr2 (by omega) hp2 (by omega)
      hn hn' ho (by rw [← he]; ring) h93 h99
  exact pair_impossible (X:=x+1) hq hb hpr hr2 hp2 (by omega)
    hn hn' ho (by rw [← he]; ring) h93 h99

lemma incompatible_powers {u v i j l : ℕ} (hu : u ≤ v) (hi : i ≤ j)
    (h : v^l ≤ 2^i) (hb : ¬ u^l ≤ 2^j) : False :=
  hb (((Nat.pow_le_pow_left hu _).trans h).trans (Nat.pow_le_pow_right (by decide) hi))

-- At 177 the ratio alone is just too large. In the absence of
-- another addition, the number of threes has only two possible values.
lemma last_gap {P d t B e : ℕ} (h : 200*2^177 ≤ 201*P) (h' : P < 2^177)
    (he : 2^d*3^t*B=P) (hc : 2*d+3*t+e ≤ 336) (hb : B^256 ≤ 2^(127*e)) : False := by
  have hu := total_charge (n:=177) (a:=4) (c:=336) h he hc hb (by decide +kernel)
  rw [show Nat.sqrt 177=13 by decide +kernel] at hu
  by_cases ht : 107 ≤ t
  · have hd : 3^107 ∣ P := by
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ ht) _) _
    obtain ⟨z,hz⟩ := hd
    omega
  have hv : 3^t*(2^d*B)=P := by rw [← he]; ring
  have hm : (2^d*B)^256 ≤ 2^(d*256+127*e) := by
    rw [mul_pow,← pow_mul,pow_add]
    exact Nat.mul_le_mul_left _ hb
  rcases (show t=105 ∨ t=106 by omega) with rfl|rfl
  · have h1450 : 1450 ≤ 2^d*B := by omega
    exact incompatible_powers h1450 (by omega : d*256+127*e ≤ 2688) hm (by decide +kernel)
  have hd : d ≤ 2 := by
    by_contra! h3
    have hdv : 8 ∣ 2^d*B := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ d)) _
    omega
  have h508 : 508 ≤ 2^d*B := by omega
  exact incompatible_powers h508 (by omega : d*256+127*e ≤ 2290) hm (by decide +kernel)

lemma last_product {u v a b : ℕ} (hu : Reachable u a) (hv : Reachable v b)
    (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hc : a+b ≤ 336)
    (h : 200*2^177 ≤ 201*(u*v)) (h' : u*v < 2^177) : False := by
  rcases product_split hu hv hu2 hv2 with ⟨d,t,B,e,he,hc',hb⟩|
    ⟨p,q,z,i,j,k,hpq,hd,_,he,hc',hp,hq,hz,hs⟩
  · exact last_gap h h' he (hc'.trans hc) hb
  obtain ⟨_,_,hp1,hi⟩ := hp.dec
  have hh := shorten (z:=z) (by omega : 0 < p) hd (inner_small hp hq hpq hd hs).2
  rw [he] at hh
  have hm := Nat.pow_le_pow_left (by omega : (200*729)*2^177 ≤ (201*730)*(q*z)) 3
  rw [mul_pow (200*729),mul_pow (201*730)] at hm
  have hq' := (cube_bound (hq.mul hz)).trans
    (Nat.pow_le_pow_right (by decide) (by omega : j+k ≤ 335))
  omega

-- If the third addition is present, another pruning or a pair of residue
-- tests is enough up to 177.
theorem third_minimum {n y w x r p q b c i j l g h : ℕ} (hn : 141 ≤ n) (ho : n%2=1)
    (hx : Reachable x i) (hr : Reachable r j) (hp : Reachable p l)
    (hq : Reachable q g) (hz : Reachable (b*c) h) (hq2 : 2 ≤ q) (hz2 : 2 ≤ b*c)
    (hs : y=(p+q)*b ∧ w=c ∨ y=b ∧ w=(p+q)*c)
    (he : x+1+(r+y)*w=2^n) (hc : i+j+l+(g+h)+Nat.sqrt n < 2*n)
    (hh : 350*2^n ≤ 351*(q*(b*c))) (hlt : q*(b*c) < 2^n) : 178 ≤ n := by
  by_contra! hn'
  have hhi : 200*2^n ≤ 201*(q*(b*c)) := by omega
  obtain ⟨_,_,_,hi⟩ := hx.dec
  obtain ⟨_,_,_,hj⟩ := hr.dec
  obtain ⟨_,_,_,hl⟩ := hp.dec
  have hn1 : 159 ≤ n := by
    by_contra! h
    exact close_cost (hq.mul hz) hn ho (by omega) (.inl ⟨by omega,by omega⟩) hhi hlt
  rcases product_split hq hz hq2 hz2 with ⟨d,t,B,e,h1,h2,h3⟩|
    ⟨u,v,z,a,f,k,huv,hd,hz2',h1,h2,hu,hv,hz',hf⟩
  · have hbud := double_budget (cube_bound (hq.mul hz)) hhi hc
    have ht := total_charge hhi h1 h2 h3 hc
    have hbp : 0 < b := by
      by_contra! hb
      rw [show b=0 by omega,zero_mul] at hz2
      omega
    apply deep_three (t:=t) hn1 (by omega) ho hx hr hp (by omega : 0 < q) hbp hs he
      (budget_four ho hn1 (by omega) hbud) (by omega)
    rw [← h1]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨_,_,hu',ha⟩ := hu.dec
  have hsm := (inner_small hu hv huv hd hf).2
  rw [← h1] at hh hlt
  have hlower := cut_four (by omega : 0 < u) hd hsm hh
  have hupper := (Nat.mul_le_mul_right z (show v ≤ u+v by omega)).trans_lt hlt
  by_cases hn177 : n=177
  · subst n
    rw [show Nat.sqrt 177=13 by decide +kernel] at hc
    exact last_product hv hz' (by omega) hz2' (by omega) hlower hupper
  exact close_cost (hv.mul hz') hn ho (by omega) (.inr (by omega)) hlower hupper

-- Allow an empty cofactor when it is w itself which ends in addition.
theorem exterior {w j : ℕ} (hw : Reachable w j) (hj : complexity w = j) (h2 : 2 ≤ w) :
    (∃ b s B f : ℕ, 2^b*3^s*B=w ∧ 2*b+3*s+f ≤ j ∧ B^256 ≤ 2^(127*f)) ∨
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
    rcases product_split hx hy hx2 hy2 with hs|⟨p,q,z,a,c,e,h1,h2,_,h3,h4,h5,h6,h7,h8⟩
    · exact .inl hs
    exact .inr ⟨p,q,z,a,c,e,h1,h2,h3,h4,h5,h6,.inl h7,h8⟩
  | @add x y i l hx hy =>
    by_cases h : (x+y)^256 ≤ 2^(127*(i+l))
    · exact .inl ⟨0,0,x+y,i+l,by simp,by simp,h⟩
    by_cases hs : 5 ≤ x+y
    · right
      rcases le_total x y with he|he
      · exact ⟨x,y,1,i,l,0,he,near_floor hx hy he hs (by omega),by simp,le_rfl,
          hx,hy,.inr ⟨rfl,rfl⟩,by omega⟩
      rw [add_comm x y,add_comm i l] at h ⊢
      exact ⟨y,x,1,l,i,0,he,near_floor hy hx he (by omega) (by omega),by simp,le_rfl,
        hy,hx,.inr ⟨rfl,rfl⟩,by omega⟩
    rcases smooth_or_sum (hx.add hy) Reachable.one with
      ⟨b,s,B,f,h1,h2,_,h3⟩|⟨p,q,z,a,c,e,_,h730,hz,he,_⟩
    · exact .inl ⟨b,s,B,f,h1,h2,h3⟩
    have hh : p+q ≤ (p+q)*z := by simpa using Nat.mul_le_mul_left (p+q) hz
    omega

-- Preserve which factor contains the third addition. This distinguishes
-- the two bilinear expansions of the target.
lemma stages {u v w i j k : ℕ} (hu : Reachable u i) (hv : Reachable v j)
    (hw : Reachable w k) (hopt : complexity w=k) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w) :
    (∃ d t B e : ℕ, 2^d*3^t*B=u*v*w ∧ 2*d+3*t+e ≤ i+j+k ∧ B^256 ≤ 2^(127*e)) ∨
    (∃ p q b c l g h : ℕ, p ≤ q ∧ 730 ≤ p+q ∧ 2 ≤ b*c ∧
      (u*v=(p+q)*b ∧ w=c ∨ u*v=b ∧ w=(p+q)*c) ∧ l+g+h ≤ i+j+k ∧
      Reachable p l ∧ Reachable q g ∧ Reachable (b*c) h ∧ 2^(127*(l+g)) < (p+q)^256) := by
  rcases product_split hu hv hu2 hv2 with ⟨a,t,A,e,ha,hi,hA⟩|
    ⟨p,q,b,l,g,m,hpq,hd,hb,h1,h2,hp,hq,hb',hh⟩
  · rcases exterior hw hopt hw2 with ⟨d,s,B,f,hd,hk,hB⟩|
      ⟨p,q,c,l,g,m,hpq,hd,h1,h2,hp,hq,hc,hh⟩
    · left
      refine ⟨a+d,t+s,A*B,e+f,?_,by omega,?_⟩
      · rw [pow_add,pow_add,← ha,← hd]
        ring
      rw [mul_pow,mul_add,pow_add]
      exact Nat.mul_le_mul hA hB
    right
    have hbc : 2 ≤ u*v*c := by
      have hc1 : 0 < c := by
        by_contra! h
        rw [show c=0 by omega,mul_zero] at h1
        omega
      exact (hu2.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < v))).trans (Nat.le_mul_of_pos_right _ hc1)
    refine ⟨p,q,u*v,c,l,g,i+j+m,hpq,hd,hbc,.inr ⟨rfl,h1.symm⟩,by omega,hp,hq,?_,hh⟩
    rcases hc with hc|⟨rfl,rfl⟩
    · exact (hu.mul hv).mul hc
    simpa using hu.mul hv
  right
  exact ⟨p,q,b,w,l,g,m+k,hpq,hd,hb.trans (Nat.le_mul_of_pos_right _ (by omega)),.inl ⟨h1.symm,rfl⟩,
    by omega,hp,hq,hb'.mul hw,hh⟩

lemma factor_three {d n : ℕ} (ho : n%2=1) (hd : d ∣ 2^n-1) : ¬ 3 ∣ d := by
  intro h
  have hx : 1 ≡ 2^n [MOD 3] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (h.trans hd)
  have hr : 2^n ≡ 2 [MOD 3] := by
    rw [show n=n/2*2+1 by omega, pow_succ, Nat.mul_comm (n/2) 2, pow_mul]
    simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow (n/2)).mul_right 2
  exact (by decide : ¬ 1 ≡ 2 [MOD 3]) (hx.trans hr)

-- A power of three dividing y*w can mostly occur in y when the
-- leading gap x+1 is itself a power of two.
lemma three_part {n j k : ℕ} (hj : j < n) (h : 3^k ∣ 2^n-2^j) :
    3^k ≤ 3*n := by
  by_cases hk : k=0
  · rw [hk,pow_zero]
    omega
  have hd : 3^k ∣ 2^(n-j)-1 := by
    have hc : Nat.Coprime (3^k) (2^j) := (by decide : Nat.Coprime 3 2).pow k j
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hj.le]
    exact h
  have hg : (n-j)%2 ≠ 1 := fun ho => factor_three ho hd (dvd_pow_self 3 hk)
  let m := (n-j)/2
  have hgk : n-j=2*m := by unfold m; omega
  have hm : m ≠ 0 := by omega
  rw [hgk,pow_mul,show (2:ℕ)^2=4 by decide] at hd
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h4 : 1 < 4^m := Nat.one_lt_pow hm (by decide)
  have hh := (padicValNat_dvd_iff_le (by omega : 4^m-1 ≠ 0)).mp hd
  have hval := padicValNat.pow_sub_pow (p:=3) (by decide) (by decide : 1 < 4)
    (by decide) (by decide) hm
  rw [one_pow, show (4:ℕ)-1=3 by decide, padicValNat.self (by decide)] at hval
  have hdiv : 3^(k-1) ∣ m := (padicValNat_dvd_iff_le hm).mpr (by omega)
  have hh' := Nat.le_of_dvd (by omega : 0 < m) hdiv
  rw [show k=k-1+1 by omega,pow_succ]
  omega

lemma residue_window {n x r y w t : ℕ} (he : x+1+(r+y)*w=2^n)
    (hp : 0 < y*w) (hd : 3^t ∣ y*w) :
    ∀ j : ℕ, x+1=2^j →
      (2^n%3^t)*3^t ≤ (x+1)*3^t + r*(3*n)*(2^n) := by
  intro j hj
  have hsub : 2^n-2^j=(r+y)*w := by omega
  have hj' : j < n := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [add_mul] at he
    omega
  let G := Nat.gcd (3^t) (2^n-2^j)
  have hg : G ≤ 3*n := by
    have hG : G ∣ 3^t := Nat.gcd_dvd_left _ _
    obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hG
    rw [hs]
    exact three_part hj' (by rw [← hs]; exact Nat.gcd_dvd_right _ _)
  obtain ⟨Z,hZ⟩ := hd
  have hw : w ∣ G*Z := by
    unfold G
    rw [← Nat.gcd_mul_right,← hZ,hsub]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hw' : w ≤ (3*n)*Z := by
    have hg0 : 0 < G := Nat.gcd_pos_of_pos_left _ (by positivity)
    have hz0 : 0 < Z := Nat.pos_of_dvd_of_pos
      (show Z ∣ y*w from ⟨3^t,by rw [hZ,mul_comm]⟩) hp
    exact (Nat.le_of_dvd (Nat.mul_pos hg0 hz0) hw).trans (Nat.mul_le_mul_right _ hg)
  have hh : 2^n%3^t ≤ x+1+r*w := by
    rw [← he,add_mul,← add_assoc,hZ,Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  have hyl : y*w ≤ 2^n := by rw [add_mul] at he; omega
  have hq := Nat.mul_le_mul_right (3^t) hh
  rw [add_mul] at hq
  apply hq.trans
  apply Nat.add_le_add_left
  calc
    r*w*3^t ≤ r*(3*n*Z)*3^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw')
    _ = r*(3*n)*(y*w) := by rw [hZ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hyl

lemma three_growth {t : ℕ} (ht : 6 ≤ t) : 30*t < 3^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-1 = j-1+1 by omega, pow_succ]
    omega

lemma unique_hit {n t V : ℕ} (ht : 6 ≤ t) (hl : n < 26*t)
    (hm : V ≡ 2^n [MOD 3^t]) : ∀ j : ℕ, j < n → V%3^t ≠ 2^j%3^t := by
  intro j hj he
  have h : 2^j ≡ 2^n [MOD 3^t] := Nat.ModEq.trans (Nat.ModEq.symm he) hm
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide) hj.le)).mp h
  have h3 := three_part hj hd
  have ht' := three_growth ht
  rw [show t=t-1+1 by omega,pow_succ] at h3
  omega

lemma odd_prime {n t V : ℕ} (ht : 6 ≤ t) (hl : n < 26*t)
    (hv : 0 < V) (hv' : V < 2^n) (hm : V ≡ 2^n [MOD 3^t]) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ V := by
  have h3 : ¬ 3 ∣ V := by
    intro hh
    have h1 := (Nat.modEq_iff_dvd' hv'.le).mp hm
    have h2 : 3 ∣ 2^n-V := dvd_trans (dvd_pow_self _ (by omega)) h1
    have h3 := (Nat.dvd_sub_iff_left hv'.le hh).mp h2
    exact (by decide : ¬3∣(2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
  by_contra! h
  have he : V=2^V.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    have h5 : p < 5 := by by_contra! hh; exact h p hp hh hd
    interval_cases p <;> first | rfl | exact h3 hd | contradiction
  have hj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (he ▸ hv' : 2^V.primeFactorsList.length < 2^n)
  exact unique_hit ht hl hm _ hj (congrArg (fun v => v%3^t) he)

lemma plus_one {x a : ℕ} (hx : Reachable x a) : x+1 ≤ 2^a := by
  obtain ⟨_,_,_,ha⟩ := hx.dec
  change x < 2^a
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply lt_of_le_of_lt (cube_bound hx)
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

lemma remove_binary {x r y w n d Z : ℕ} (he : x+1+(r+y)*w=2^n)
    (hp : 0 < y*w) (hz : 2^d*Z=y*w) :
    w ≤ (x+1)*Z ∧ 2^d ≤ x+1+r*w := by
  have hd : 2^d ∣ y*w := ⟨Z,hz.symm⟩
  have hm : 2^d ∣ 2^n := by
    apply pow_dvd_pow
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [add_mul] at he
    exact (Nat.le_of_dvd hp hd).trans (by omega)
  let U := Nat.gcd (2^d) w
  have hu : U ∣ x+1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2^d) w) (r+y))).mpr
    rw [he]
    exact dvd_trans (Nat.gcd_dvd_left _ _) hm
  have hZ : w ∣ U*Z := by
    unfold U
    rw [← Nat.gcd_mul_right,hz]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_right _ _)
  constructor
  · have hpos := Nat.pos_of_dvd_of_pos hu (by omega)
    have hz0 := Nat.pos_of_dvd_of_pos (show Z ∣ y*w from ⟨2^d,by rw [← hz,mul_comm]⟩) hp
    exact (Nat.le_of_dvd (Nat.mul_pos hpos hz0) hZ).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega) hu))
  apply Nat.le_of_dvd (by omega)
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [add_mul] at he
  rw [show x+1+r*w+y*w=2^n by omega]
  exact hm

lemma linear_three {x r y w n d t B e a b : ℕ} (hx : Reachable x a) (hr : Reachable r b)
    (he : x+1+(r+y)*w=2^n) (hp : 0 < y*w) (hw : 2 ≤ w)
    (hz : 2^d*3^t*B=y*w) (hb : B^256 ≤ 2^(127*e))
    (h : 200*2^n ≤ 201*(y*w)) (hc : 128*(a+b+Nat.sqrt n)+125+e < 22*t) :
    n+126*(a+b+Nat.sqrt n)+125 < 26*t := by
  rw [mul_assoc] at hz
  obtain ⟨hw',hd⟩ := remove_binary he hp hz
  have hx' := plus_one hx
  have hr' := plus_one hr
  have h1 : 2^d ≤ 2^(a+b+a)*(3^t*B) := by
    have hh : x+1+r*w ≤ (x+1)*(r+1)*w := by
      calc
        _ ≤ (x+1+r)*w := by
          rw [add_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega : 0 < w)) _
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
    apply (hd.trans hh).trans
    rw [pow_add,pow_add, mul_assoc (2^a*2^b)]
    exact Nat.mul_le_mul (Nat.mul_le_mul hx' hr') (hw'.trans (Nat.mul_le_mul_right _ hx'))
  have hb' : B^2 ≤ 2^e := by
    apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
    rw [← pow_mul,← pow_mul]
    exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : (3^t)^2 ≤ (2:ℕ)^(4*t) := by
    rw [← pow_mul,mul_comm t,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hm : 2^n ≤ 2^(a+b+a+(4*t+e)+1) := by
    calc
      2^n ≤ 2*(y*w) := by omega
      _ = 2*(2^d*(3^t*B)) := by rw [hz]
      _ ≤ 2*(2^(a+b+a)*(3^t*B)^2) := by
        rw [pow_two,← mul_assoc (2^(a+b+a))]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ ≤ _ := by
        rw [pow_succ' 2 (a+b+a+(4*t+e)),pow_add 2 (a+b+a),pow_add 2 (4*t),mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 hb'))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hm
  obtain ⟨_,_,_,hb1⟩ := hr.dec
  omega

lemma large_table {n : ℕ} (hn : 141 ≤ n) (hn' : n ≤ 419) (ho : n%2=1) :
    let k := (128*(3+Nat.sqrt n)+125)/22+1
    64 < 2^n%3^9 ∧ 2^30 < 2^n%3^24 ∧
    (2^30)*3^(k-14)+2^n < (2^n%3^k)*3^(k-14) := by
  have h : ∀ j : Fin 140,
      let m := 141+2*j.val
      let k := (128*(3+Nat.sqrt m)+125)/22+1
      64 < 2^m%3^9 ∧ 2^30 < 2^m%3^24 ∧
        (2^30)*3^(k-14)+2^m < (2^m%3^k)*3^(k-14) := by decide +kernel
  have hh := h ⟨(n-141)/2, by omega⟩
  dsimp only at hh
  rw [show 141+2*((n-141)/2)=n by omega] at hh
  exact hh

lemma three_cost {r b : ℕ} (hr : Reachable r b) : r ≤ 3^(b-1) := by
  obtain ⟨_,_,_,hb⟩ := hr.dec
  by_cases h : b=1
  · have h1 := cube_bound hr
    by_contra! hl
    rw [h] at h1 hl
    have hh := Nat.pow_le_pow_left (by omega : 2 ≤ r) 3
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [← pow_mul]
  exact (cube_bound hr).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma bind_small {x r y w n k d : ℕ} (he : x+1+(r+y)*w=2^n)
    (h : x+1 < 2^n%3^(d+1)) (hd : 3^(k+d) ∣ y*w) : 3^k ∣ y := by
  rcases power_split hd with h1|h1
  · exact h1
  have hh : 3^(d+1) ∣ (r+y)*w := dvd_mul_of_dvd_right h1 _
  rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hh] at h
  simp only [Nat.add_zero,Nat.mod_mod] at h
  exact (not_le.mpr h (Nat.mod_le _ _)).elim

lemma residue_size {n x r y w b k l Z : ℕ} (hr : Reachable r b) (hx : x+1 ≤ Z)
    (he : x+1+(r+y)*w=2^n) (hy : 0 < y)
    (hd : 3^(b-1+l) ∣ y) (hm : 3^k ∣ y*w) :
    (2^n%3^k)*3^l ≤ Z*3^l+2^n := by
  have hh := Nat.le_of_dvd hy hd
  rw [pow_add] at hh
  have hh' := (Nat.mul_le_mul_right (3^l) (three_cost hr)).trans hh
  have hy' : r*w*3^l ≤ 2^n := by
    rw [mul_right_comm]
    rw [add_mul] at he
    exact (Nat.mul_le_mul_right w hh').trans (by omega)
  have hmod : 2^n%3^k ≤ Z+r*w := by
    rw [← he,add_mul,← add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd hm,Nat.add_zero,Nat.mod_mod]
    exact (Nat.mod_le _ _).trans (by omega)
  have hu := Nat.mul_le_mul_right (3^l) hmod
  rw [add_mul] at hu
  exact hu.trans (Nat.add_le_add_left hy' _)

lemma unit_table {n : ℕ} (hn : 141 ≤ n) (hn' : n ≤ 419) (ho : n%2=1) :
    let k := (128*(2+Nat.sqrt n)+125)/22+1
    let d := if n ≤ 393 then 6 else if n=419 then 1 else 3
    2 < 2^n%3^(d+1) ∧ 2*3^(k-d)+2^n < (2^n%3^k)*3^(k-d) := by
  have h : ∀ j : Fin 140,
      let m := 141+2*j.val
      let k := (128*(2+Nat.sqrt m)+125)/22+1
      let d := if m ≤ 393 then 6 else if m=419 then 1 else 3
      2 < 2^m%3^(d+1) ∧ 2*3^(k-d)+2^m < (2^m%3^k)*3^(k-d) := by decide +kernel
  have hh := h ⟨(n-141)/2, by omega⟩
  dsimp only at hh
  rw [show 141+2*((n-141)/2)=n by omega] at hh
  exact hh

theorem large_min {n x r y w a b t : ℕ} (hx : Reachable x a) (hr : Reachable r b)
    (hy : 0 < y) (hn : 141 ≤ n) (ho : n%2=1) (he : x+1+(r+y)*w=2^n)
    (hb : 485*(a+b+Nat.sqrt n+1) ≤ 52*n+7) (ht : 128*(a+b+Nat.sqrt n)+125<22*t)
    (hd : 3^t ∣ y*w) : 421 ≤ n := by
  by_contra! hl
  obtain ⟨_,_,_,ha⟩ := hx.dec
  obtain ⟨_,_,_,hb1⟩ := hr.dec
  by_cases hunit : a+b=2
  · let d := if n ≤ 393 then 6 else if n=419 then 1 else 3
    let k := (128*(2+Nat.sqrt n)+125)/22+1
    obtain ⟨hh,hk⟩ := unit_table hn (by omega) ho
    have hx1 : x+1 ≤ 2 := by simpa [show a=1 by omega] using plus_one hx
    have hkt : k ≤ t := by unfold k; omega
    have hd' : 3^(b-1+(k-d)) ∣ y := by
      apply bind_small (d:=d) he (hx1.trans_lt hh)
      have hd6 : d ≤ 6 := by unfold d; split_ifs <;> omega
      exact dvd_trans (pow_dvd_pow _ (by unfold k at *; omega : b-1+(k-d)+d ≤ t)) hd
    exact (not_le.mpr hk) (residue_size hr hx1 he hy hd' (dvd_trans (pow_dvd_pow _ hkt) hd))
  let k := (128*(3+Nat.sqrt n)+125)/22+1
  obtain ⟨h9,h24,hk⟩ := large_table hn (by omega) ho
  have hx30 := (plus_one hx).trans (Nat.pow_le_pow_right (by decide) (show a ≤ 30 by
    by_cases h : n < 169
    · omega
    have h13 := Nat.sqrt_le_sqrt (by omega : 169 ≤ n)
    rw [show Nat.sqrt 169=13 by decide +kernel] at h13
    omega))
  have hd' : 3^(b-1+(k-14)) ∣ y := by
    by_cases h : a+b ≤ 7
    · have hx6 := (plus_one hx).trans (Nat.pow_le_pow_right (by decide) (show a ≤ 6 by omega))
      apply bind_small (d:=8) he (hx6.trans_lt h9)
      exact dvd_trans (pow_dvd_pow _ (by unfold k; omega : b-1+(k-14)+8 ≤ t)) hd
    apply bind_small (d:=23) he (hx30.trans_lt h24)
    exact dvd_trans (pow_dvd_pow _ (by unfold k; omega : b-1+(k-14)+23 ≤ t)) hd
  exact (not_le.mpr hk) (residue_size hr hx30 he hy hd'
    (dvd_trans (pow_dvd_pow _ (by unfold k; omega : k ≤ t)) hd))

lemma high_case (solve : H1) {n x r y w : ℕ} (hn : 141 ≤ n) (ho : n%2=1)
    (hx : 0 < x) (hr : 0 < r) (hw : 2 ≤ w) (hd : 730 ≤ r+y)
    (he : x+1+(r+y)*w=2^n) (hx' : x^17 < (r+y)*w) (hr' : r^14 < y)
    (hy : ∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y)
    (hs : 2^(127*(complexity r+complexity y)) < (r+y)^256)
    (hc : complexity (2^n-1)=complexity x+complexity r+complexity y+complexity w)
    (hry : complexity (r+y)=complexity r+complexity y) (hrc : 14*complexity r < complexity y)
    (hbud : 485*(complexity x+complexity r+Nat.sqrt n+1) ≤ 52*n+7)
    (hsize : 700*2^n ≤ 701*(y*w)) :
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    3^k ∣ y*w → 2*n ≤ complexity x+complexity r+complexity y+complexity w+Nat.sqrt n := by
  intro A k h3
  have ht : 128*A+125 < 22*k := by unfold k; omega
  have hn' : n < 26*k := by unfold k; omega
  have hy0 : 0 < y := by omega
  have hn421 := large_min (Reachable.complexity hx) (Reachable.complexity hr)
    hy0 hn ho he hbud ht h3
  have h6 : 6 ≤ k := by omega
  have hrel : x+1+r*w ≡ 2^n [MOD 3^k] := by
    have hh : x+1+r*w+y*w=2^n := by rw [← he]; ring
    rw [← hh]
    exact Nat.modEq_iff_dvd' (by omega) |>.mpr (by rwa [Nat.add_sub_cancel_left])
  have hv : x+1+r*w < 2^n := by
    have := Nat.mul_pos hy0 (by omega : 0 < w)
    rw [add_mul] at he
    omega
  exact solve n x r y w hn421 ho hx hr hw hd he hx' hr' hy hs hc hry hrc hbud hsize h3
    (unique_hit h6 hn' hrel) (odd_prime h6 hn' (by omega) hv hrel)
    (residue_window he (Nat.mul_pos hy0 (by omega)) h3)

lemma third_case (solve : H2) {n x r y w : ℕ} (hn : 141 ≤ n) (ho : n%2=1)
    (hx : 0 < x) (hr : 0 < r) (hw : 2 ≤ w) (hd : 730 ≤ r+y)
    (he : x+1+(r+y)*w=2^n) (hx' : x^17 < (r+y)*w) (hr' : r^14 < y)
    (hy : ∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y)
    (hs : 2^(127*(complexity r+complexity y)) < (r+y)^256)
    (hc : complexity (2^n-1)=complexity x+complexity r+complexity y+complexity w)
    (hry : complexity (r+y)=complexity r+complexity y) (hrc : 14*complexity r < complexity y)
    (hbud : 485*(complexity x+complexity r+Nat.sqrt n+1) ≤ 52*n+7)
    (hsize : 700*2^n ≤ 701*(y*w)) (hshort : complexity (2^n-1)+Nat.sqrt n < 2*n)
    {p q b c l g h : ℕ} (hpq : p ≤ q) (h730 : 730 ≤ p+q) (hz2 : 2 ≤ b*c)
    (ht : y=(p+q)*b ∧ w=c ∨ y=b ∧ w=(p+q)*c)
    (hcost : l+g+h ≤ complexity y+complexity w) (hp : Reachable p l)
    (hq : Reachable q g) (hz : Reachable (b*c) h) (heff : 2^(127*(l+g)) < (p+q)^256) :
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    ¬ 3^k ∣ y*w → 2*n ≤ complexity x+complexity r+complexity y+complexity w+Nat.sqrt n := by
  intro A k h3
  obtain ⟨_,_,hp0,_⟩ := hp.dec
  obtain ⟨_,_,hq0,_⟩ := hq.dec
  have hp1 : 0 < p := by omega
  have hprice : complexity p+complexity q+complexity (b*c) ≤ complexity y+complexity w :=
    (Nat.add_le_add (Nat.add_le_add hp.complexity_le hq.complexity_le) hz.complexity_le).trans hcost
  have heff' : 2^(127*(complexity p+complexity q)) < (p+q)^256 := by
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.add_le_add hp.complexity_le hq.complexity_le))) heff
  obtain ⟨h14,hp14⟩ := inner_small (Reachable.complexity hp1)
    (Reachable.complexity (by omega : 0 < q)) hpq h730 heff'
  have hprod : (p+q)*(b*c) = y*w := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have h350 := cut_three (z:=b*c) hp1 h730 hp14 (by rwa [hprod])
  have hlt : q*(b*c) < 2^n := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show q ≤ p+q by omega))
    rw [hprod]
    rw [add_mul] at he
    omega
  have hcut : complexity x+complexity r+l+(g+h)+Nat.sqrt n < 2*n := by omega
  have hn' := third_minimum hn ho (Reachable.complexity hx) (Reachable.complexity hr)
    hp hq hz (by omega) hz2 ht he hcut h350 hlt
  have hbudget := double_budget (cube_bound (hq.mul hz)) (by omega) hcut
  have hbp : 485*(A+complexity p+1) ≤ 52*n+7 := by
    have := hp.complexity_le
    unfold A
    omega
  exact solve n x r y w (by omega) ho hx hr hw hd he hx' hr' hy hs hc hry hrc hbud hsize h3
    p q b c hp1 hp14 h730 hz2 ht h14 heff' hprice hbp h350

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1.H2 := by
  intro high low n x r u v w hn ho hx hr hu hv hw hd he hx17 hry hs
  dsimp only
  intro ha hm
  have Hx := Reachable.complexity hx
  have Hr := Reachable.complexity hr
  have Hu := Reachable.complexity (show 0 < u by omega)
  have Hv := Reachable.complexity (show 0 < v by omega)
  have Hy := Hu.mul Hv
  have Hw := Reachable.complexity (show 0 < w by omega)
  have hy : 0 < u*v := Nat.mul_pos (by omega) (by omega)
  have hyw : 0 < u*v*w := Nat.mul_pos hy (by omega)
  have he' : x+1+(r+u*v)*w=2^n := by omega
  have htop : 2 ≤ x+(r+u*v)*w := by
    have h := Nat.mul_pos (show 0 < r+u*v by omega) (show 0 < w by omega)
    omega
  have hop := optimal (b:=complexity x+complexity r+complexity u+complexity v+complexity w)
    (by simpa only [add_assoc] using Hx.add ((Hr.add Hy).mul Hw)) htop ha hm
  obtain ⟨hcy,hcd,_⟩ := optimal_inner Hx Hr Hy Hw (by omega)
  have hsplit : ∃ z t : ℕ, 2 ≤ z ∧ z ≤ t ∧ z*t=u*v ∧ complexity z+complexity t=complexity (u*v) :=
    ⟨u,v,hu,hv,rfl,hcy.symm⟩
  have heff : 2^(127*(complexity r+complexity (u*v))) < (r+u*v)^256 := by
    rw [hcy,← add_assoc]; exact hs
  have hroot : complexity (2^n-1)=complexity x+complexity r+complexity (u*v)+complexity w := by
    rw [← he,Nat.add_sub_cancel]
    omega
  have hprice : complexity (r+u*v)=complexity r+complexity (u*v) := by omega
  obtain ⟨h14,hr14⟩ := inner_small Hr (Reachable.complexity hy) hry hd heff
  have h700 := tighten_first hx hr hn hd he' hx17 hr14
  have h200 : 200*2^n ≤ 201*(u*v*w) := by omega
  by_contra! hshort
  have hc : complexity (2^n-1)+Nat.sqrt n < 2*n := by omega
  have hcut : complexity x+complexity r+(complexity u+complexity v+complexity w)+Nat.sqrt n < 2*n := by omega
  have hbud := double_budget (cube_bound (Hy.mul Hw)) h200 hcut
  have hb := (threshold Hx Hr Hy Hw hn ho hd hw he' h200).1
  have hn' := (candidates hn ho hcut hb).1
  let A := complexity x+complexity r+Nat.sqrt n
  let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
  by_cases h3 : 3^k ∣ u*v*w
  · have h := high_case high hn' ho hx hr hw hd he' hx17 hr14 hsplit heff hroot hprice h14
      hbud h700 h3
    omega
  rcases stages Hu Hv Hw rfl hu (hu.trans hv) hw with ⟨d,t,B,e,h1,h2,h3'⟩|
    ⟨p,q,b,c,l,g,f,hpq,h730,hbc,ht,h1,hp,hq,hz,h2⟩
  · have h := total_charge h200 h1 h2 h3' hcut
    have hl := linear_three Hx Hr he' hyw hw h1 h3' h200 h
    have hkt : k ≤ t := by unfold k A; omega
    apply h3
    rw [← h1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hkt) _) _
  have h := third_case low hn' ho hx hr hw hd he' hx17 hr14 hsplit heff hroot hprice h14
    hbud h700 hc hpq h730 hbc ht (by omega) hp hq hz h2 h3
  omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1
