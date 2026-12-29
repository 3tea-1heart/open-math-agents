import OMAReductions.R_oeis_a062730_R2_H1_R2

-- Credit: @PythonProgrammer77
-- Source: https://gist.github.com/PythonProgrammer77/71133ff2f89aaaed14abcd158f77654c

/-!
An exact expansion and inversion for step R2.H1.R2.H2 of A062730.
The parent reduction, based in part on work by @yuka30240 and @UlteriorAI,
supplies the defect and target inequalities. We formalize the expansion
with rational arithmetic. Products are tracked by polynomials through
degree seven together with an explicit bound for the omitted terms.
Separate endpoint signs and monotonicity trap the integer defect. A
residual estimate and a difference quotient then certify the inverse.
For integrality we keep the sign of the final error, separating w = 1
from w ≥ 2. No assertion about the other steps is needed.
-/

namespace PascalExpansion

def aa (z v : ℚ) (i : ℕ) := (1-2*i*z)*(1+2*(i+1)*z)+v

def bb (z : ℚ) := 2*(1+z)

def pq (z v : ℚ) : ℕ → ℚ × ℚ × ℚ
  | 0 => (1,0,1)
  | i+1 =>
    let R := pq z v i
    (aa z v i * R.1 + v * bb z * R.2.1, bb z * R.1 + aa z v i * R.2.1,
      ((1+2*(i+1)*z)^2 - v)*R.2.2)

def gap (z v : ℚ) (d : ℕ) := (pq z v d).1 - (pq z v d).2.2

lemma pq_mono {z v u : ℚ} {d : ℕ} (hz : 0 ≤ z) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hu : u ≤ 1) (hb : 2*d*z ≤ 1) :
    0 ≤ (pq z v d).1 ∧ 0 ≤ (pq z v d).2.1 ∧ 0 ≤ (pq z u d).2.2 ∧
    (pq z v d).1 ≤ (pq z u d).1 ∧ (pq z v d).2.1 ≤ (pq z u d).2.1 ∧
    (pq z u d).2.2 ≤ (pq z v d).2.2 := by
  induction d with
  | zero => simp [pq]
  | succ i ih =>
    push_cast at hb
    have hi : 2*i*z ≤ 1 := by nlinarith
    obtain ⟨p,o,q,pp,oo,qq⟩ := ih hi
    have hv' := hv.trans hvu
    have ha : 0 ≤ aa z v i := by
      unfold aa
      exact add_nonneg (mul_nonneg (by linarith) (by positivity)) hv
    have hau : aa z v i ≤ aa z u i := add_le_add_right hvu _
    have hp := p.trans pp
    have ho := o.trans oo
    have hq := q.trans qq
    have hb' : 0 ≤ bb z := by unfold bb; positivity
    have hd : 0 ≤ (1+2*((i:ℚ)+1)*z)^2-u := by
      have h₁ : 1 ≤ 1+2*((i:ℚ)+1)*z := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hf := sub_le_sub_left hvu ((1+2*((i:ℚ)+1)*z)^2)
    simp only [pq]
    refine ⟨by positivity, by positivity, mul_nonneg hd q, ?_, ?_, ?_⟩
    · exact add_le_add (mul_le_mul hau pp p (ha.trans hau))
        (mul_le_mul (mul_le_mul_of_nonneg_right hvu hb') oo o (by positivity))
    · exact add_le_add (mul_le_mul_of_nonneg_left pp hb') (mul_le_mul hau oo o (ha.trans hau))
    · exact mul_le_mul hf qq q (hd.trans hf)

lemma gap_mono {z v u : ℚ} {d : ℕ} (hz : 0 ≤ z) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hu : u ≤ 1) (hb : 2*d*z ≤ 1) : gap z v d ≤ gap z u d := by
  obtain ⟨_,_,_,hp,_,hq⟩ := pq_mono hz hv hvu hu hb
  exact sub_le_sub hp hq

end PascalExpansion

namespace PascalExpansion

lemma pairProduct {n d : ℕ} {z y : ℚ} (h : 1 + y = 2*n*z) (hd : d ≤ n) :
    (pq z (y^2) d).1 + y * (pq z (y^2) d).2.1 =
    ((2*z)^2)^d * (n.descFactorial d : ℚ) * ((n+1).ascFactorial d : ℚ) := by
  induction d with
  | zero => simp [pq]
  | succ i ih =>
    have hi : i ≤ n := by omega
    have e : aa z (y^2) i + y * bb z =
        (2*z)^2 * (n-i : ℕ) * ((n+1+i : ℕ) : ℚ) := by
      unfold aa bb
      rw [Nat.cast_sub hi]
      push_cast
      rw [show y = 2*(n:ℚ)*z-1 by linarith]
      ring
    calc
      _ = (aa z (y^2) i + y * bb z) *
          ((pq z (y^2) i).1 + y * (pq z (y^2) i).2.1) := by
            simp only [pq]; ring
      _ = _ := by
        rw [ih hi, e, Nat.descFactorial_succ, Nat.ascFactorial_succ, pow_succ]
        simp only [Nat.cast_mul]
        ring

lemma bottomProduct {n m d : ℕ} {z y : ℚ} (hp : 1+y = 2*m*z) (hm : 1-y = 2*n*z) :
    (pq z (y^2) d).2.2 =
    ((2*z)^2)^d * ((n+1).ascFactorial d : ℚ) * ((m+1).ascFactorial d : ℚ) := by
  induction d with
  | zero => simp [pq]
  | succ i ih =>
    have e : (1+2*((i:ℚ)+1)*z)^2-y^2 =
        (2*z)^2 * ((n+1+i : ℕ) : ℚ) * ((m+1+i : ℕ) : ℚ) := by
      calc
        _ = ((1-y)+2*((i:ℚ)+1)*z)*((1+y)+2*((i:ℚ)+1)*z) := by ring
        _ = _ := by rw [hp,hm]; push_cast; ring
    simp only [pq]
    rw [ih, e, pow_succ _ i, Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    simp only [Nat.cast_mul]
    ring

lemma gap_zero {j d x : ℕ} {z : ℚ}
    (hd : d ≤ j) (hz : (2*j+x : ℕ) * z = 1)
    (h : 2*(j+x+d).choose d * (j+d).choose d =
      j.choose d * (j+d).choose d + (j+x+d).choose d * (j+x).choose d) :
    gap z ((x*z)^2) d = 0 := by
  have he := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at he hz
  have hp : 1+(x:ℚ)*z = 2*(↑(j+x):ℚ)*z := by push_cast; linarith
  have hm : 1-(x:ℚ)*z = 2*(j:ℚ)*z := by linarith
  have h₁ := pairProduct hp (show d ≤ j+x by omega)
  have h₂ := pairProduct (show 1 + -((x:ℚ)*z) = 2*(j:ℚ)*z by linarith) hd
  have h₃ := bottomProduct (d:=d) hp hm
  rw [neg_sq] at h₂
  simp only [← Nat.add_descFactorial_eq_ascFactorial, Nat.descFactorial_eq_factorial_mul_choose,
     Nat.cast_mul] at h₁ h₂ h₃
  unfold gap
  linear_combination h₁/2 + h₂/2 - h₃ - (((2*z)^2)^d * (d.factorial : ℚ)^2/2) * he

end PascalExpansion

namespace PascalExpansion

/-- A polynomial through degree seven in the formal parameter ρ. -/
structure Jet where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ
  c6 : ℚ
  c7 : ℚ

namespace Jet

def const (u : ℚ) : Jet := ⟨u,0,0,0,0,0,0,0⟩

def plus (p q : Jet) : Jet :=
  ⟨p.c0+q.c0,p.c1+q.c1,p.c2+q.c2,p.c3+q.c3,p.c4+q.c4,p.c5+q.c5,p.c6+q.c6,p.c7+q.c7⟩

def mul (p : Jet) (k : ℚ) : Jet :=
  ⟨k*p.c0,k*p.c1,k*p.c2,k*p.c3,k*p.c4,k*p.c5,k*p.c6,k*p.c7⟩

def tick (p : Jet) : Jet := ⟨0,p.c0,p.c1,p.c2,p.c3,p.c4,p.c5,p.c6⟩

def ev (p : Jet) (ρ : ℚ) : ℚ :=
  p.c0+p.c1*ρ+p.c2*ρ^2+p.c3*ρ^3+p.c4*ρ^4+p.c5*ρ^5+p.c6*ρ^6+p.c7*ρ^7

def mass (p : Jet) : ℚ :=
  |p.c0|+|p.c1|+|p.c2|+|p.c3|+|p.c4|+|p.c5|+|p.c6|+|p.c7|

/-- The unused part of the bound pays for terms beyond the truncation. -/
def tracks (p : Jet) (ρ x M : ℚ) : Prop :=
  |x-p.ev ρ| + ρ^8*p.mass ≤ ρ^8*M

theorem track_const (u ρ : ℚ) : (const u).tracks ρ u |u| := by
  simp [tracks, ev, const, mass]

theorem tracks.mono {p : Jet} {ρ x M N : ℚ} (h : p.tracks ρ x M) (hm : M ≤ N) :
    p.tracks ρ x N :=
  le_trans h (mul_le_mul_of_nonneg_left hm (by positivity))

theorem tracks.bound {p : Jet} {ρ x M : ℚ} (h : p.tracks ρ x M) :
    |x-p.ev ρ| ≤ ρ^8*M := by
  have hh : 0 ≤ p.mass := by unfold mass; positivity
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hh)) h

theorem tracks.plus {p q : Jet} {ρ x y M N : ℚ} (h : p.tracks ρ x M)
    (k : q.tracks ρ y N) : (p.plus q).tracks ρ (x+y) (M+N) := by
  have he : x+y - (p.plus q).ev ρ = (x - p.ev ρ) + (y - q.ev ρ) := by
    simp only [ev, Jet.plus]
    ring
  have hm : (p.plus q).mass ≤ p.mass + q.mass := by
    simp only [mass, Jet.plus]
    linarith only [abs_add_le p.c0 q.c0, abs_add_le p.c1 q.c1, abs_add_le p.c2 q.c2,
      abs_add_le p.c3 q.c3, abs_add_le p.c4 q.c4, abs_add_le p.c5 q.c5,
      abs_add_le p.c6 q.c6, abs_add_le p.c7 q.c7]
  unfold tracks at *
  rw [he]
  linarith only [h, k, abs_add_le (x-p.ev ρ) (y-q.ev ρ),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ ρ^8 by positivity)]

theorem tracks.mul {p : Jet} {ρ x M : ℚ} (h : p.tracks ρ x M) (k : ℚ) :
    (p.mul k).tracks ρ (k*x) (|k| * M) := by
  have he : k*x - (p.mul k).ev ρ = k*(x-p.ev ρ) := by
    simp only [ev,Jet.mul]
    ring
  have hm : (p.mul k).mass = |k| * p.mass := by
    simp only [mass,Jet.mul,abs_mul]
    ring
  unfold tracks at *
  rw [he, abs_mul, hm]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg k)]

theorem tracks.tick {p : Jet} {ρ x M : ℚ} (h : p.tracks ρ x M)
    (hr : 0 ≤ ρ) (hh : ρ ≤ 1) : p.tick.tracks ρ (ρ*x) M := by
  have he : ρ*x - p.tick.ev ρ = ρ*(x - p.ev ρ) + p.c7*ρ^8 := by
    simp only [ev,Jet.tick]
    ring
  have hm : p.tick.mass = p.mass - |p.c7| := by
    simp only [mass,Jet.tick,abs_zero]
    ring
  have ht := abs_add_le (ρ*(x - p.ev ρ)) (p.c7*ρ^8)
  rw [abs_mul, abs_of_nonneg hr, abs_mul, abs_of_nonneg (show 0 ≤ ρ^8 by positivity)] at ht
  unfold tracks at *
  rw [he, hm]
  linarith only [h,ht,mul_le_mul_of_nonneg_right hh (abs_nonneg (x-p.ev ρ))]

end Jet

def opA (a y s : ℚ) (p : Jet) : Jet :=
  (p.plus (p.tick.mul (6*y^2))).plus (p.tick.tick.mul (4*y^2*(s-4*a*(a+y))))

def opU (y s : ℚ) (o : Jet) : Jet :=
  ((o.tick.mul (8/5*y)).plus (o.tick.tick.mul (16/5*y*(s+y^2)))).plus
    (o.tick.tick.tick.mul (32/5*s*y^3))

def opV (y : ℚ) (p : Jet) : Jet :=
  (p.mul (5*y)).plus (p.tick.mul (10*y^3))

def opC (a y s : ℚ) (q : Jet) : Jet :=
  (q.plus (q.tick.mul ((8*a+6*y)*y))).plus
    (q.tick.tick.mul (4*y^2*(4*(a+y)^2-s)))

end PascalExpansion

namespace PascalExpansion

/- Coefficients in ρ=t/2 with a=i/d, y=1/d and s=c/d². The odd part
   is scaled by 5*y/2. Only the checked recurrences are used below. -/

private def fp0 (_a _y _s : ℚ) : ℚ :=
  1

private def fp1 (a y _s : ℚ) : ℚ :=
  4*a^2 + 2*a*y

private def fp2 (a y s : ℚ) : ℚ :=
  (8*a^4 + 8*a^3*y + 24*a^2*s - 26*a^2*y^2 - 12*a*s*y + 10*a*y^3)/3

private def fp3 (a y s : ℚ) : ℚ :=
  (32*a^6 - 720*a^5*y + 480*a^4*s + 1160*a^4*y^2 - 780*a^3*y^3 - 840*a^2*s*y^2 + 428*a^2*y^4 +
    360*a*s*y^3 - 120*a*y^5)/45

private def fp4 (a y s : ℚ) : ℚ :=
  (32*a^8 - 4032*a^7*y + 1344*a^6*s + 8848*a^6*y^2 - 10080*a^5*s*y + 15456*a^5*y^3 +
    3360*a^4*s^2 + 15120*a^4*s*y^2 - 48062*a^4*y^4 - 10080*a^3*s^2*y + 2520*a^3*s*y^3 +
    22932*a^3*y^5 + 9240*a^2*s^2*y^2 - 13944*a^2*s*y^4 + 11462*a^2*y^6 - 2520*a*s^2*y^3 +
    5040*a*s*y^5 - 6636*a*y^7)/315

private def fp5 (a y s : ℚ) : ℚ :=
  (128*a^10 - 50880*a^9*y + 11520*a^8*s + 730560*a^8*y^2 - 725760*a^7*s*y - 2671200*a^7*y^3 +
    120960*a^6*s^2 + 2822400*a^6*s*y^2 + 3288264*a^6*y^4 - 302400*a^5*s^2*y -
    3326400*a^5*s*y^3 + 321300*a^5*y^5 - 453600*a^4*s^2*y^2 + 1295280*a^4*s*y^4 -
    3557360*a^4*y^6 + 1890000*a^3*s^2*y^3 - 1542240*a^3*s*y^5 + 2264700*a^3*y^7 -
    1708560*a^2*s^2*y^4 + 2221200*a^2*s*y^6 - 234792*a^2*y^8 + 453600*a*s^2*y^5 -
    756000*a*s*y^7 - 90720*a*y^9)/14175

private def fp6 (a y s : ℚ) : ℚ :=
  (256*a^12 - 244992*a^11*y + 42240*a^10*s + 16258880*a^10*y^2 - 10074240*a^9*s*y -
    114248640*a^9*y^3 + 1140480*a^8*s^2 + 88260480*a^8*s*y^2 + 242051568*a^8*y^4 -
    26611200*a^7*s^2*y - 225529920*a^7*s*y^3 + 38857104*a^7*y^5 + 2661120*a^6*s^3 +
    150353280*a^6*s^2*y^2 - 59154480*a^6*s*y^4 - 544174180*a^6*y^6 - 19958400*a^5*s^3*y -
    345945600*a^5*s^2*y^3 + 1073512440*a^5*s*y^5 - 78870660*a^5*y^7 + 56548800*a^4*s^3*y^2 +
    329479920*a^4*s^2*y^4 - 1498918080*a^4*s*y^6 + 1159225276*a^4*y^8 - 74844000*a^3*s^3*y^3 -
    51559200*a^3*s^2*y^5 + 504294120*a^3*s*y^7 - 658560012*a^3*y^9 + 45571680*a^2*s^3*y^4 -
    91784880*a^2*s^2*y^6 + 257297040*a^2*s*y^8 - 199765800*a^2*y^10 - 9979200*a*s^3*y^5 +
    34927200*a*s^2*y^7 - 129729600*a*s*y^9 + 139471200*a*y^11)/467775

private def fp7 (a y s : ℚ) : ℚ :=
  (1024*a^14 - 2003456*a^13*y + 279552*a^12*s + 405280512*a^12*y^2 - 178354176*a^11*s*y -
    6774511744*a^11*y^3 + 15375360*a^10*s^2 + 6630624000*a^10*s*y^2 + 40611771200*a^10*y^4 -
    1868106240*a^9*s^2*y - 53264090880*a^9*s*y^3 - 97361872608*a^9*y^5 + 138378240*a^8*s^3 +
    15244669440*a^8*s^2*y^2 + 181005080256*a^8*s*y^4 + 6932518736*a^8*y^6 -
    968647680*a^7*s^3*y - 42862659840*a^7*s^2*y^3 - 296906658048*a^7*s*y^5 +
    405726769448*a^7*y^7 + 968647680*a^6*s^3*y^2 + 32227715520*a^6*s^2*y^4 +
    232553040720*a^6*s*y^6 - 697379314632*a^6*y^8 + 8475667200*a^5*s^3*y^3 +
    48765356640*a^5*s^2*y^5 - 96320143920*a^5*s*y^7 + 256378706584*a^5*y^9 -
    30451861440*a^4*s^3*y^4 - 67578551040*a^4*s^2*y^6 + 51386326992*a^4*s*y^8 +
    317769968152*a^4*y^10 + 41530769280*a^3*s^3*y^5 - 31277806560*a^3*s^2*y^7 +
    7145362224*a^3*s*y^9 - 224276611104*a^3*y^11 - 25141596480*a^2*s^3*y^6 +
    69128579520*a^2*s^2*y^8 - 52029825120*a^2*s*y^10 - 36123640992*a^2*y^12 +
    5448643200*a*s^3*y^7 - 21794572800*a*s^2*y^9 + 19978358400*a*s*y^11 + 34092938880*a*y^13)/42567525

def jp (a y s : ℚ) : Jet :=
  ⟨fp0 a y s, fp1 a y s, fp2 a y s, fp3 a y s,
   fp4 a y s, fp5 a y s, fp6 a y s, fp7 a y s⟩

theorem jp_zero (y s : ℚ) : jp 0 y s = Jet.const 1 := by
  simp [jp, Jet.const, fp0, fp1, fp2, fp3, fp4, fp5, fp6, fp7]

private def fo0 (a _y _s : ℚ) : ℚ :=
  5*a

private def fo1 (a y _s : ℚ) : ℚ :=
  (20*a^3 + 30*a^2*y - 20*a*y^2)/3

private def fo2 (a y s : ℚ) : ℚ :=
  (8*a^5 - 40*a^4*y + 40*a^3*s + 30*a^3*y^2 - 60*a^2*s*y + 10*a^2*y^3 + 20*a*s*y^2 - 8*a*y^4)/3

private def fo3 (a y s : ℚ) : ℚ :=
  (32*a^7 - 1904*a^6*y + 672*a^5*s + 3080*a^5*y^2 + 700*a^4*y^3 - 4200*a^3*s*y^2 - 532*a^3*y^4 +
    5040*a^2*s*y^3 - 2576*a^2*y^5 - 1512*a*s*y^4 + 1200*a*y^6)/63

private def fo4 (a y s : ℚ) : ℚ :=
  (32*a^9 - 7488*a^8*y + 1728*a^7*s + 40656*a^7*y^2 - 34272*a^6*s*y - 32256*a^6*y^3 +
    6048*a^5*s^2 + 136080*a^5*s*y^2 - 157710*a^5*y^4 - 30240*a^4*s^2*y - 199080*a^4*s*y^3 +
    322308*a^4*y^5 + 52920*a^3*s^2*y^2 + 99792*a^3*s*y^4 - 158666*a^3*y^6 -
    37800*a^2*s^2*y^3 + 6552*a^2*s*y^5 - 33084*a^2*y^7 + 9072*a*s^2*y^4 - 10800*a*s*y^6 +
    26208*a*y^8)/567

private def fo5 (a y s : ℚ) : ℚ :=
  (128*a^11 - 80960*a^10*y + 14080*a^9*s + 2671680*a^9*y^2 - 1647360*a^8*s*y -
    14472480*a^8*y^3 + 190080*a^7*s^2 + 8131200*a^7*s*y^2 + 28871304*a^7*y^4 -
    665280*a^6*s^2*y - 7096320*a^6*s*y^3 - 24444420*a^6*y^5 - 1663200*a^5*s^2*y^2 -
    21270480*a^5*s*y^4 + 18767320*a^5*y^6 + 10810800*a^4*s^2*y^3 + 37643760*a^4*s*y^5 -
    26849020*a^4*y^7 - 18128880*a^3*s^2*y^4 - 4061200*a^3*s*y^6 + 11605968*a^3*y^8 +
    12307680*a^2*s^2*y^5 - 18920880*a^2*s*y^7 + 8466480*a^2*y^9 - 2851200*a*s^2*y^6 +
    7207200*a*s*y^8 - 4536000*a*y^10)/31185

private def fo6 (a y s : ℚ) : ℚ :=
  (256*a^13 - 356096*a^12*y + 49920*a^11*s + 42895424*a^11*y^2 - 18944640*a^10*s*y -
    432313024*a^10*y^3 + 1647360*a^9*s^2 + 296524800*a^9*s*y^2 + 1405657968*a^9*y^4 -
    69189120*a^8*s^2*y - 1651890240*a^8*s*y^3 - 138906768*a^8*y^5 + 4942080*a^7*s^3 +
    605404800*a^7*s^2*y^2 + 3882518640*a^7*s*y^4 - 8358738388*a^7*y^6 - 51891840*a^6*s^3*y -
    2300538240*a^6*s^2*y^3 - 2243241000*a^6*s*y^5 + 15605332028*a^6*y^7 +
    216216000*a^5*s^3*y^2 + 4430265840*a^5*s^2*y^4 - 6091542600*a^5*s*y^6 -
    3958266884*a^5*y^8 - 454053600*a^4*s^3*y^3 - 4298374080*a^4*s^2*y^5 +
    10705420440*a^4*s*y^7 - 12263229836*a^4*y^9 + 501621120*a^3*s^3*y^4 +
    1708621200*a^3*s^2*y^6 - 4621205160*a^3*s*y^8 + 7767629064*a^3*y^10 -
    272432160*a^2*s^3*y^5 + 51891840*a^2*s^2*y^7 - 953512560*a^2*s*y^9 + 1705144896*a^2*y^11 +
    55598400*a*s^3*y^6 - 129729600*a*s^2*y^8 + 695822400*a*s*y^10 - 1374848640*a*y^12)/1216215

private def fo7 (a y s : ℚ) : ℚ :=
  (1024*a^15 - 2741760*a^14*y + 322560*a^13*s + 876977920*a^13*y^2 - 299120640*a^12*s*y -
    26034503040*a^12*y^3 + 20966400*a^11*s^2 + 19361422080*a^11*s*y^2 +
    238599769408*a^11*y^4 - 4036032000*a^10*s^2*y - 202001479680*a^10*s*y^3 -
    984712528800*a^10*y^5 + 230630400*a^9*s^3 + 41167526400*a^9*s^2*y^2 +
    850394825280*a^9*s*y^4 + 1899662782160*a^9*y^6 - 2075673600*a^8*s^3*y -
    131632300800*a^8*s^2*y^3 - 1602345064320*a^8*s*y^5 - 1067313166920*a^8*y^7 +
    2421619200*a^7*s^3*y^2 - 29362132800*a^7*s^2*y^4 + 1089149901840*a^7*s*y^6 -
    1736652205288*a^7*y^8 + 36324288000*a^6*s^3*y^3 + 1086247562400*a^6*s^2*y^5 -
    389898949440*a^6*s*y^7 + 2737951496280*a^6*y^9 - 184951166400*a^5*s^3*y^4 -
    2444480438400*a^5*s^2*y^6 + 2682136416960*a^5*s*y^8 - 1145458230280*a^5*y^10 +
    393210417600*a^4*s^3*y^5 + 1980531352800*a^4*s^2*y^7 - 4551021515040*a^4*s*y^9 +
    356155122960*a^4*y^11 - 426132907200*a^3*s^3*y^6 - 11805393600*a^3*s^2*y^8 +
    1581726772080*a^3*s*y^10 - 220530834144*a^3*y^12 + 226378152000*a^2*s^3*y^7 -
    724410086400*a^2*s^2*y^9 + 1024490769120*a^2*s*y^11 - 157882374720*a^2*y^13 -
    45405360000*a*s^3*y^8 + 237758976000*a*s^2*y^10 - 501694300800*a*s*y^12 +
    105340435200*a*y^14)/127702575

def jo (a y s : ℚ) : Jet :=
  ⟨fo0 a y s, fo1 a y s, fo2 a y s, fo3 a y s,
   fo4 a y s, fo5 a y s, fo6 a y s, fo7 a y s⟩

theorem jo_zero (y s : ℚ) : jo 0 y s = Jet.const 0 := by
  simp [jo, Jet.const, fo0, fo1, fo2, fo3, fo4, fo5, fo6, fo7]

private def fq0 (_a _y _s : ℚ) : ℚ :=
  1

private def fq1 (a y _s : ℚ) : ℚ :=
  4*a^2 + 2*a*y

private def fq2 (a y s : ℚ) : ℚ :=
  (24*a^4 + 8*a^3*y + 6*a^2*y^2 - 12*a*s*y + 10*a*y^3)/3

private def fq3 (a y s : ℚ) : ℚ :=
  (32*a^6 - 16*a^5*y + 24*a^4*y^2 - 48*a^3*s*y + 12*a^3*y^3 + 24*a^2*s*y^2 - 44*a^2*y^4 +
    24*a*s*y^3 - 8*a*y^5)/3

private def fq4 (a y s : ℚ) : ℚ :=
  (480*a^8 - 960*a^7*y + 1360*a^6*y^2 - 1440*a^5*s*y - 1152*a^5*y^3 + 2400*a^4*s*y^2 -
    1490*a^4*y^4 - 360*a^3*s*y^3 + 2700*a^3*y^5 + 360*a^2*s^2*y^2 - 1320*a^2*s*y^4 +
    10*a^2*y^6 - 360*a*s^2*y^3 + 720*a*s*y^5 - 948*a*y^7)/45

private def fq5 (a y s : ℚ) : ℚ :=
  (384*a^10 - 1600*a^9*y + 3520*a^8*y^2 - 1920*a^7*s*y - 5728*a^7*y^3 + 6720*a^6*s*y^2 +
    3288*a^6*y^4 - 8160*a^5*s*y^3 + 7868*a^5*y^5 + 1440*a^4*s^2*y^2 + 1680*a^4*s*y^4 -
    14160*a^4*y^6 - 3600*a^3*s^2*y^3 + 9600*a^3*s*y^5 - 972*a^3*y^7 + 720*a^2*s^2*y^4 -
    5520*a^2*s*y^6 + 7688*a^2*y^8 + 1440*a*s^2*y^5 - 2400*a*s*y^7 - 288*a*y^9)/45

private def fq6 (a y s : ℚ) : ℚ :=
  (16128*a^12 - 112896*a^11*y + 383040*a^10*y^2 - 120960*a^9*s*y - 914368*a^9*y^3 +
    725760*a^8*s*y^2 + 1442448*a^8*y^4 - 1794240*a^7*s*y^3 - 572784*a^7*y^5 +
    181440*a^6*s^2*y^2 + 2225664*a^6*s*y^4 - 2714292*a^6*y^6 - 846720*a^5*s^2*y^3 +
    12600*a^5*s*y^5 + 4388748*a^5*y^7 + 1073520*a^4*s^2*y^4 - 3613680*a^4*s*y^6 +
    221004*a^4*y^8 - 30240*a^3*s^3*y^3 + 90720*a^3*s^2*y^5 + 2235240*a^3*s*y^7 -
    3724700*a^3*y^9 + 90720*a^2*s^3*y^4 - 710640*a^2*s^2*y^6 + 1115856*a^2*s*y^8 +
    742392*a^2*y^10 - 60480*a*s^3*y^5 + 211680*a*s^2*y^7 - 786240*a*s*y^9 + 845280*a*y^11)/2835

private def fq7 (a y s : ℚ) : ℚ :=
  (9216*a^14 - 96768*a^13*y + 478464*a^12*y^2 - 96768*a^11*s*y - 1585024*a^11*y^3 +
    887040*a^10*s*y^2 + 3841600*a^10*y^4 - 3548160*a^9*s*y^3 - 5770080*a^9*y^5 +
    241920*a^8*s^2*y^2 + 8136576*a^8*s*y^4 + 1113072*a^8*y^6 - 1814400*a^7*s^2*y^3 -
    9529632*a^7*s*y^5 + 14152920*a^7*y^7 + 4898880*a^6*s^2*y^4 - 2210544*a^6*s*y^6 -
    22443960*a^6*y^8 - 120960*a^5*s^3*y^3 - 5050080*a^5*s^2*y^5 + 21021840*a^5*s*y^7 -
    1417304*a^5*y^9 + 665280*a^4*s^3*y^4 - 1451520*a^4*s^2*y^6 - 15459696*a^4*s*y^8 +
    26867624*a^4*y^10 - 967680*a^3*s^3*y^5 + 6501600*a^3*s^2*y^7 - 10266480*a^3*s*y^9 -
    7735776*a^3*y^11 + 60480*a^2*s^3*y^6 - 1874880*a^2*s^2*y^8 + 9735264*a^2*s*y^10 -
    9684576*a^2*y^12 + 362880*a*s^3*y^7 - 1451520*a*s^2*y^9 + 1330560*a*s*y^11 +
    2270592*a*y^13)/2835

def jq (a y s : ℚ) : Jet :=
  ⟨fq0 a y s, fq1 a y s, fq2 a y s, fq3 a y s,
   fq4 a y s, fq5 a y s, fq6 a y s, fq7 a y s⟩

theorem jq_zero (y s : ℚ) : jq 0 y s = Jet.const 1 := by
  simp [jq, Jet.const, fq0, fq1, fq2, fq3, fq4, fq5, fq6, fq7]

private theorem coords {p q : Jet}
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7) : p = q := by
  cases p
  cases q
  simp only at *
  subst_vars
  rfl

private theorem jp_step0 (a y s : ℚ) :
    (jp (a+y) y s).c0 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c0 := by
  change fp0 (a+y) y s =
    fp0 a y s + 6*y^2*0 + 4*y^2*(s-4*a*(a+y))*0 +
    (8/5*y*0 + 16/5*y*(s+y^2)*0 + 32/5*s*y^3*0)
  unfold fp0
  ring

private theorem jp_step1 (a y s : ℚ) :
    (jp (a+y) y s).c1 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c1 := by
  change fp1 (a+y) y s =
    fp1 a y s + 6*y^2*fp0 a y s + 4*y^2*(s-4*a*(a+y))*0 +
    (8/5*y*fo0 a y s + 16/5*y*(s+y^2)*0 + 32/5*s*y^3*0)
  unfold fo0 fp0 fp1
  ring

private theorem jp_step2 (a y s : ℚ) :
    (jp (a+y) y s).c2 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c2 := by
  change fp2 (a+y) y s =
    fp2 a y s + 6*y^2*fp1 a y s + 4*y^2*(s-4*a*(a+y))*fp0 a y s +
    (8/5*y*fo1 a y s + 16/5*y*(s+y^2)*fo0 a y s + 32/5*s*y^3*0)
  unfold fo0 fo1 fp0 fp1 fp2
  ring

private theorem jp_step3 (a y s : ℚ) :
    (jp (a+y) y s).c3 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c3 := by
  change fp3 (a+y) y s =
    fp3 a y s + 6*y^2*fp2 a y s + 4*y^2*(s-4*a*(a+y))*fp1 a y s +
    (8/5*y*fo2 a y s + 16/5*y*(s+y^2)*fo1 a y s + 32/5*s*y^3*fo0 a y s)
  unfold fo0 fo1 fo2 fp1 fp2 fp3
  ring

set_option maxHeartbeats 5000000 in
private theorem jp_step4 (a y s : ℚ) :
    (jp (a+y) y s).c4 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c4 := by
  change fp4 (a+y) y s =
    fp4 a y s + 6*y^2*fp3 a y s + 4*y^2*(s-4*a*(a+y))*fp2 a y s +
    (8/5*y*fo3 a y s + 16/5*y*(s+y^2)*fo2 a y s + 32/5*s*y^3*fo1 a y s)
  unfold fo1 fo2 fo3 fp2 fp3 fp4
  ring

set_option maxHeartbeats 5000000 in
private theorem jp_step5 (a y s : ℚ) :
    (jp (a+y) y s).c5 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c5 := by
  change fp5 (a+y) y s =
    fp5 a y s + 6*y^2*fp4 a y s + 4*y^2*(s-4*a*(a+y))*fp3 a y s +
    (8/5*y*fo4 a y s + 16/5*y*(s+y^2)*fo3 a y s + 32/5*s*y^3*fo2 a y s)
  unfold fo2 fo3 fo4 fp3 fp4 fp5
  ring

set_option maxHeartbeats 5000000 in
private theorem jp_step6 (a y s : ℚ) :
    (jp (a+y) y s).c6 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c6 := by
  change fp6 (a+y) y s =
    fp6 a y s + 6*y^2*fp5 a y s + 4*y^2*(s-4*a*(a+y))*fp4 a y s +
    (8/5*y*fo5 a y s + 16/5*y*(s+y^2)*fo4 a y s + 32/5*s*y^3*fo3 a y s)
  unfold fo3 fo4 fo5 fp4 fp5 fp6
  ring

set_option maxHeartbeats 5000000 in
private theorem jp_step7 (a y s : ℚ) :
    (jp (a+y) y s).c7 = ((opA a y s (jp a y s)).plus (opU y s (jo a y s))).c7 := by
  change fp7 (a+y) y s =
    fp7 a y s + 6*y^2*fp6 a y s + 4*y^2*(s-4*a*(a+y))*fp5 a y s +
    (8/5*y*fo6 a y s + 16/5*y*(s+y^2)*fo5 a y s + 32/5*s*y^3*fo4 a y s)
  unfold fo4 fo5 fo6 fp5 fp6 fp7
  ring

theorem jp_succ (a y s : ℚ) :
    jp (a+y) y s = (opA a y s (jp a y s)).plus (opU y s (jo a y s)) :=
  coords (jp_step0 a y s) (jp_step1 a y s) (jp_step2 a y s) (jp_step3 a y s)
    (jp_step4 a y s) (jp_step5 a y s) (jp_step6 a y s) (jp_step7 a y s)

private theorem jo_step0 (a y s : ℚ) :
    (jo (a+y) y s).c0 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c0 := by
  change fo0 (a+y) y s =
    5*y*fp0 a y s + 10*y^3*0 +
    (fo0 a y s + 6*y^2*0 + 4*y^2*(s-4*a*(a+y))*0)
  unfold fo0 fp0
  ring

private theorem jo_step1 (a y s : ℚ) :
    (jo (a+y) y s).c1 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c1 := by
  change fo1 (a+y) y s =
    5*y*fp1 a y s + 10*y^3*fp0 a y s +
    (fo1 a y s + 6*y^2*fo0 a y s + 4*y^2*(s-4*a*(a+y))*0)
  unfold fo0 fo1 fp0 fp1
  ring

private theorem jo_step2 (a y s : ℚ) :
    (jo (a+y) y s).c2 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c2 := by
  change fo2 (a+y) y s =
    5*y*fp2 a y s + 10*y^3*fp1 a y s +
    (fo2 a y s + 6*y^2*fo1 a y s + 4*y^2*(s-4*a*(a+y))*fo0 a y s)
  unfold fo0 fo1 fo2 fp1 fp2
  ring

private theorem jo_step3 (a y s : ℚ) :
    (jo (a+y) y s).c3 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c3 := by
  change fo3 (a+y) y s =
    5*y*fp3 a y s + 10*y^3*fp2 a y s +
    (fo3 a y s + 6*y^2*fo2 a y s + 4*y^2*(s-4*a*(a+y))*fo1 a y s)
  unfold fo1 fo2 fo3 fp2 fp3
  ring

set_option maxHeartbeats 5000000 in
private theorem jo_step4 (a y s : ℚ) :
    (jo (a+y) y s).c4 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c4 := by
  change fo4 (a+y) y s =
    5*y*fp4 a y s + 10*y^3*fp3 a y s +
    (fo4 a y s + 6*y^2*fo3 a y s + 4*y^2*(s-4*a*(a+y))*fo2 a y s)
  unfold fo2 fo3 fo4 fp3 fp4
  ring

set_option maxHeartbeats 5000000 in
private theorem jo_step5 (a y s : ℚ) :
    (jo (a+y) y s).c5 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c5 := by
  change fo5 (a+y) y s =
    5*y*fp5 a y s + 10*y^3*fp4 a y s +
    (fo5 a y s + 6*y^2*fo4 a y s + 4*y^2*(s-4*a*(a+y))*fo3 a y s)
  unfold fo3 fo4 fo5 fp4 fp5
  ring

set_option maxHeartbeats 5000000 in
private theorem jo_step6 (a y s : ℚ) :
    (jo (a+y) y s).c6 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c6 := by
  change fo6 (a+y) y s =
    5*y*fp6 a y s + 10*y^3*fp5 a y s +
    (fo6 a y s + 6*y^2*fo5 a y s + 4*y^2*(s-4*a*(a+y))*fo4 a y s)
  unfold fo4 fo5 fo6 fp5 fp6
  ring

set_option maxHeartbeats 5000000 in
private theorem jo_step7 (a y s : ℚ) :
    (jo (a+y) y s).c7 = ((opV y (jp a y s)).plus (opA a y s (jo a y s))).c7 := by
  change fo7 (a+y) y s =
    5*y*fp7 a y s + 10*y^3*fp6 a y s +
    (fo7 a y s + 6*y^2*fo6 a y s + 4*y^2*(s-4*a*(a+y))*fo5 a y s)
  unfold fo5 fo6 fo7 fp6 fp7
  ring

theorem jo_succ (a y s : ℚ) :
    jo (a+y) y s = (opV y (jp a y s)).plus (opA a y s (jo a y s)) :=
  coords (jo_step0 a y s) (jo_step1 a y s) (jo_step2 a y s) (jo_step3 a y s)
    (jo_step4 a y s) (jo_step5 a y s) (jo_step6 a y s) (jo_step7 a y s)

private theorem jq_step0 (a y s : ℚ) :
    (jq (a+y) y s).c0 = (opC a y s (jq a y s)).c0 := by
  change fq0 (a+y) y s =
    fq0 a y s + (8*a+6*y)*y*0 + 4*y^2*(4*(a+y)^2-s)*0
  unfold fq0
  ring

private theorem jq_step1 (a y s : ℚ) :
    (jq (a+y) y s).c1 = (opC a y s (jq a y s)).c1 := by
  change fq1 (a+y) y s =
    fq1 a y s + (8*a+6*y)*y*fq0 a y s + 4*y^2*(4*(a+y)^2-s)*0
  unfold fq0 fq1
  ring

private theorem jq_step2 (a y s : ℚ) :
    (jq (a+y) y s).c2 = (opC a y s (jq a y s)).c2 := by
  change fq2 (a+y) y s =
    fq2 a y s + (8*a+6*y)*y*fq1 a y s + 4*y^2*(4*(a+y)^2-s)*fq0 a y s
  unfold fq0 fq1 fq2
  ring

private theorem jq_step3 (a y s : ℚ) :
    (jq (a+y) y s).c3 = (opC a y s (jq a y s)).c3 := by
  change fq3 (a+y) y s =
    fq3 a y s + (8*a+6*y)*y*fq2 a y s + 4*y^2*(4*(a+y)^2-s)*fq1 a y s
  unfold fq1 fq2 fq3
  ring

set_option maxHeartbeats 5000000 in
private theorem jq_step4 (a y s : ℚ) :
    (jq (a+y) y s).c4 = (opC a y s (jq a y s)).c4 := by
  change fq4 (a+y) y s =
    fq4 a y s + (8*a+6*y)*y*fq3 a y s + 4*y^2*(4*(a+y)^2-s)*fq2 a y s
  unfold fq2 fq3 fq4
  ring

set_option maxHeartbeats 5000000 in
private theorem jq_step5 (a y s : ℚ) :
    (jq (a+y) y s).c5 = (opC a y s (jq a y s)).c5 := by
  change fq5 (a+y) y s =
    fq5 a y s + (8*a+6*y)*y*fq4 a y s + 4*y^2*(4*(a+y)^2-s)*fq3 a y s
  unfold fq3 fq4 fq5
  ring

set_option maxHeartbeats 5000000 in
private theorem jq_step6 (a y s : ℚ) :
    (jq (a+y) y s).c6 = (opC a y s (jq a y s)).c6 := by
  change fq6 (a+y) y s =
    fq6 a y s + (8*a+6*y)*y*fq5 a y s + 4*y^2*(4*(a+y)^2-s)*fq4 a y s
  unfold fq4 fq5 fq6
  ring

set_option maxHeartbeats 5000000 in
private theorem jq_step7 (a y s : ℚ) :
    (jq (a+y) y s).c7 = (opC a y s (jq a y s)).c7 := by
  change fq7 (a+y) y s =
    fq7 a y s + (8*a+6*y)*y*fq6 a y s + 4*y^2*(4*(a+y)^2-s)*fq5 a y s
  unfold fq5 fq6 fq7
  ring

theorem jq_succ (a y s : ℚ) :
    jq (a+y) y s = opC a y s (jq a y s) :=
  coords (jq_step0 a y s) (jq_step1 a y s) (jq_step2 a y s) (jq_step3 a y s)
    (jq_step4 a y s) (jq_step5 a y s) (jq_step6 a y s) (jq_step7 a y s)

end PascalExpansion

namespace PascalExpansion

def E3 (y q : ℚ) : ℚ :=
  -4/15+(2/3+y)*q+(4/3-5*q/3-16*y^2/15)*y^2

def E4 (y q : ℚ) : ℚ :=
  ((((364*q + 140*q^2) + (840*y^2 + 1015*y^2*q)) +
     ((840*y^3 + 280*y^2*q^2) + (826*y^4*q + 1600*y^6))) -
     ((88 + (168*y + 840*y*q)) +
     ((420*y*q^2 + 1365*y^3*q) + (2352*y^4 + 672*y^5))))/630

def E5 (y q : ℚ) : ℚ :=
  ((((1800*q + 3720*y) + (840*q^2 + 25725*y^3*q)) +
     ((22596*y^4 + 21000*y^3*q^2) + (36435*y^5*q + 29040*y^7))) -
     (((928 + (5460*y*q + 1260*y^2)) +
     (2100*y*q^2 + (1890*y^2*q + 11340*y^3))) +
     ((6300*y^2*q^2 + (44100*y^4*q + 21420*y^5)) +
     ((13440*y^4*q^2 + 7640*y^6) + (12510*y^6*q + 12768*y^8)))))/9450

def E6 (y q : ℚ) : ℚ :=
  (((((106480*q + 225984*y) + (89760*q^2 + 286000*y^2)) +
     ((24640*q^3 + 4618680*y^2*q) + (3391080*y^2*q^2 + 2521024*y^4))) +
     (((523600*y^2*q^3 + 9467535*y^4*q) + (9469152*y^5 + 6107640*y^4*q^2)) +
     ((283360*y^4*q^3 + 49445*y^6*q) +
     (2053920*y^6*q^2 + (16467968*y^8 + 6339960*y^8*q))))) -
     (((41792 + (1087680*y*q + 924000*y*q^2)) +
     ((3072960*y^3 + 184800*y*q^3) + (9896040*y^3*q + 5913600*y^3*q^2))) +
     (((646800*y^3*q^3 + 963270*y^5*q) + (15893680*y^6 + 4804800*y^5*q^2)) +
     ((2022240*y^7 + 8635110*y^7*q) + (4599936*y^9 + 3339520*y^10)))))/1247400

def E7 (y q : ℚ) : ℚ :=
  (((((6415136*q + 55473600*y) +
     (6086080*q^2 + (1921920*q^3 + 339539200*y^2*q))) +
     ((459194736*y^3 + 293813520*y^2*q^2) +
     (270458188*y^4 + (13453440*y^2*q^3 + 22702680*y^3*q^2)))) +
     (((142942800*y^3*q^3 + 2972600631*y^5*q) +
     (4537912808*y^6 + (5789183400*y^5*q^2 + 778617840*y^5*q^3))) +
     ((3196768575*y^7*q + (1986304320*y^7*q^2 + 2436153720*y^9)) +
     (3642320682*y^9*q + (2967242096*y^10 + 500057376*y^11))))) -
     ((((4235456 + 78366288*y*q) + (258562304*y^2 + 79279200*y*q^2)) +
     ((13453440*y*q^3 + 538738200*y^3*q) +
     (416317902*y^4*q + (2695612920*y^5 + 2465342880*y^4*q^2)))) +
     (((561681120*y^4*q^3 + 4711371665*y^6*q) +
     (755266512*y^7 + (5409323920*y^6*q^2 + 5460242788*y^8))) +
     ((361801440*y^6*q^3 + 1983991009*y^8*q) +
     (144144000*y^8*q^2 + (2428859160*y^10*q + 2052572544*y^12))))))/340540200

private theorem endpoint0 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c0 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c0 := by
  rfl

private theorem endpoint1 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c1 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c1 := by
  rfl

private theorem endpoint2 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c2 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c2 + 4/3*2^2*q := by
  let a : ℚ := 1
  let s : ℚ := 2*(1+2*y^2+q)/3
  change ((8*a^4 + 8*a^3*y + 24*a^2*s - 26*a^2*y^2 - 12*a*s*y + 10*a*y^3)/3) =
    ((24*a^4 + 8*a^3*y + 6*a^2*y^2 - 12*a*s*y + 10*a*y^3)/3) + 4/3*2^2*q
  dsimp only [a,s]
  ring

private theorem endpoint3 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c3 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c3 + 4/3*2^3*E3 y q := by
  let a : ℚ := 1
  let s : ℚ := 2*(1+2*y^2+q)/3
  change ((32*a^6 - 720*a^5*y + 480*a^4*s + 1160*a^4*y^2 - 780*a^3*y^3 - 840*a^2*s*y^2 + 428*a^2*y^4 +
    360*a*s*y^3 - 120*a*y^5)/45) =
    ((32*a^6 - 16*a^5*y + 24*a^4*y^2 - 48*a^3*s*y + 12*a^3*y^3 + 24*a^2*s*y^2 - 44*a^2*y^4 +
    24*a*s*y^3 - 8*a*y^5)/3) + 4/3*2^3*E3 y q
  unfold E3
  dsimp only [a,s]
  ring

set_option maxHeartbeats 3000000 in
private theorem endpoint4 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c4 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c4 + 4/3*2^4*E4 y q := by
  let a : ℚ := 1
  let s : ℚ := 2*(1+2*y^2+q)/3
  change ((32*a^8 - 4032*a^7*y + 1344*a^6*s + 8848*a^6*y^2 - 10080*a^5*s*y + 15456*a^5*y^3 +
    3360*a^4*s^2 + 15120*a^4*s*y^2 - 48062*a^4*y^4 - 10080*a^3*s^2*y + 2520*a^3*s*y^3 +
    22932*a^3*y^5 + 9240*a^2*s^2*y^2 - 13944*a^2*s*y^4 + 11462*a^2*y^6 - 2520*a*s^2*y^3 +
    5040*a*s*y^5 - 6636*a*y^7)/315) =
    ((480*a^8 - 960*a^7*y + 1360*a^6*y^2 - 1440*a^5*s*y - 1152*a^5*y^3 + 2400*a^4*s*y^2 -
    1490*a^4*y^4 - 360*a^3*s*y^3 + 2700*a^3*y^5 + 360*a^2*s^2*y^2 - 1320*a^2*s*y^4 +
    10*a^2*y^6 - 360*a*s^2*y^3 + 720*a*s*y^5 - 948*a*y^7)/45) + 4/3*2^4*E4 y q
  unfold E4
  dsimp only [a,s]
  ring

set_option maxHeartbeats 3000000 in
private theorem endpoint5 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c5 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c5 + 4/3*2^5*E5 y q := by
  let a : ℚ := 1
  let s : ℚ := 2*(1+2*y^2+q)/3
  change ((128*a^10 - 50880*a^9*y + 11520*a^8*s + 730560*a^8*y^2 - 725760*a^7*s*y - 2671200*a^7*y^3 +
    120960*a^6*s^2 + 2822400*a^6*s*y^2 + 3288264*a^6*y^4 - 302400*a^5*s^2*y -
    3326400*a^5*s*y^3 + 321300*a^5*y^5 - 453600*a^4*s^2*y^2 + 1295280*a^4*s*y^4 -
    3557360*a^4*y^6 + 1890000*a^3*s^2*y^3 - 1542240*a^3*s*y^5 + 2264700*a^3*y^7 -
    1708560*a^2*s^2*y^4 + 2221200*a^2*s*y^6 - 234792*a^2*y^8 + 453600*a*s^2*y^5 -
    756000*a*s*y^7 - 90720*a*y^9)/14175) =
    ((384*a^10 - 1600*a^9*y + 3520*a^8*y^2 - 1920*a^7*s*y - 5728*a^7*y^3 + 6720*a^6*s*y^2 +
    3288*a^6*y^4 - 8160*a^5*s*y^3 + 7868*a^5*y^5 + 1440*a^4*s^2*y^2 + 1680*a^4*s*y^4 -
    14160*a^4*y^6 - 3600*a^3*s^2*y^3 + 9600*a^3*s*y^5 - 972*a^3*y^7 + 720*a^2*s^2*y^4 -
    5520*a^2*s*y^6 + 7688*a^2*y^8 + 1440*a*s^2*y^5 - 2400*a*s*y^7 - 288*a*y^9)/45) + 4/3*2^5*E5 y q
  unfold E5
  dsimp only [a,s]
  ring

set_option maxHeartbeats 3000000 in
private theorem endpoint6 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c6 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c6 + 4/3*2^6*E6 y q := by
  let a : ℚ := 1
  let s : ℚ := 2*(1+2*y^2+q)/3
  change ((256*a^12 - 244992*a^11*y + 42240*a^10*s + 16258880*a^10*y^2 - 10074240*a^9*s*y -
    114248640*a^9*y^3 + 1140480*a^8*s^2 + 88260480*a^8*s*y^2 + 242051568*a^8*y^4 -
    26611200*a^7*s^2*y - 225529920*a^7*s*y^3 + 38857104*a^7*y^5 + 2661120*a^6*s^3 +
    150353280*a^6*s^2*y^2 - 59154480*a^6*s*y^4 - 544174180*a^6*y^6 - 19958400*a^5*s^3*y -
    345945600*a^5*s^2*y^3 + 1073512440*a^5*s*y^5 - 78870660*a^5*y^7 + 56548800*a^4*s^3*y^2 +
    329479920*a^4*s^2*y^4 - 1498918080*a^4*s*y^6 + 1159225276*a^4*y^8 - 74844000*a^3*s^3*y^3 -
    51559200*a^3*s^2*y^5 + 504294120*a^3*s*y^7 - 658560012*a^3*y^9 + 45571680*a^2*s^3*y^4 -
    91784880*a^2*s^2*y^6 + 257297040*a^2*s*y^8 - 199765800*a^2*y^10 - 9979200*a*s^3*y^5 +
    34927200*a*s^2*y^7 - 129729600*a*s*y^9 + 139471200*a*y^11)/467775) =
    ((16128*a^12 - 112896*a^11*y + 383040*a^10*y^2 - 120960*a^9*s*y - 914368*a^9*y^3 +
    725760*a^8*s*y^2 + 1442448*a^8*y^4 - 1794240*a^7*s*y^3 - 572784*a^7*y^5 +
    181440*a^6*s^2*y^2 + 2225664*a^6*s*y^4 - 2714292*a^6*y^6 - 846720*a^5*s^2*y^3 +
    12600*a^5*s*y^5 + 4388748*a^5*y^7 + 1073520*a^4*s^2*y^4 - 3613680*a^4*s*y^6 +
    221004*a^4*y^8 - 30240*a^3*s^3*y^3 + 90720*a^3*s^2*y^5 + 2235240*a^3*s*y^7 -
    3724700*a^3*y^9 + 90720*a^2*s^3*y^4 - 710640*a^2*s^2*y^6 + 1115856*a^2*s*y^8 +
    742392*a^2*y^10 - 60480*a*s^3*y^5 + 211680*a*s^2*y^7 - 786240*a*s*y^9 + 845280*a*y^11)/2835) + 4/3*2^6*E6 y q
  unfold E6
  dsimp only [a,s]
  ring

set_option maxHeartbeats 3000000 in
private theorem endpoint7 (y q : ℚ) :
    (jp 1 y (2*(1+2*y^2+q)/3)).c7 =
    (jq 1 y (2*(1+2*y^2+q)/3)).c7 + 4/3*2^7*E7 y q := by
  let a : ℚ := 1
  let s : ℚ := 2*(1+2*y^2+q)/3
  change ((1024*a^14 - 2003456*a^13*y + 279552*a^12*s + 405280512*a^12*y^2 - 178354176*a^11*s*y -
    6774511744*a^11*y^3 + 15375360*a^10*s^2 + 6630624000*a^10*s*y^2 + 40611771200*a^10*y^4 -
    1868106240*a^9*s^2*y - 53264090880*a^9*s*y^3 - 97361872608*a^9*y^5 + 138378240*a^8*s^3 +
    15244669440*a^8*s^2*y^2 + 181005080256*a^8*s*y^4 + 6932518736*a^8*y^6 -
    968647680*a^7*s^3*y - 42862659840*a^7*s^2*y^3 - 296906658048*a^7*s*y^5 +
    405726769448*a^7*y^7 + 968647680*a^6*s^3*y^2 + 32227715520*a^6*s^2*y^4 +
    232553040720*a^6*s*y^6 - 697379314632*a^6*y^8 + 8475667200*a^5*s^3*y^3 +
    48765356640*a^5*s^2*y^5 - 96320143920*a^5*s*y^7 + 256378706584*a^5*y^9 -
    30451861440*a^4*s^3*y^4 - 67578551040*a^4*s^2*y^6 + 51386326992*a^4*s*y^8 +
    317769968152*a^4*y^10 + 41530769280*a^3*s^3*y^5 - 31277806560*a^3*s^2*y^7 +
    7145362224*a^3*s*y^9 - 224276611104*a^3*y^11 - 25141596480*a^2*s^3*y^6 +
    69128579520*a^2*s^2*y^8 - 52029825120*a^2*s*y^10 - 36123640992*a^2*y^12 +
    5448643200*a*s^3*y^7 - 21794572800*a*s^2*y^9 + 19978358400*a*s*y^11 + 34092938880*a*y^13)/42567525) =
    ((9216*a^14 - 96768*a^13*y + 478464*a^12*y^2 - 96768*a^11*s*y - 1585024*a^11*y^3 +
    887040*a^10*s*y^2 + 3841600*a^10*y^4 - 3548160*a^9*s*y^3 - 5770080*a^9*y^5 +
    241920*a^8*s^2*y^2 + 8136576*a^8*s*y^4 + 1113072*a^8*y^6 - 1814400*a^7*s^2*y^3 -
    9529632*a^7*s*y^5 + 14152920*a^7*y^7 + 4898880*a^6*s^2*y^4 - 2210544*a^6*s*y^6 -
    22443960*a^6*y^8 - 120960*a^5*s^3*y^3 - 5050080*a^5*s^2*y^5 + 21021840*a^5*s*y^7 -
    1417304*a^5*y^9 + 665280*a^4*s^3*y^4 - 1451520*a^4*s^2*y^6 - 15459696*a^4*s*y^8 +
    26867624*a^4*y^10 - 967680*a^3*s^3*y^5 + 6501600*a^3*s^2*y^7 - 10266480*a^3*s*y^9 -
    7735776*a^3*y^11 + 60480*a^2*s^3*y^6 - 1874880*a^2*s^2*y^8 + 9735264*a^2*s*y^10 -
    9684576*a^2*y^12 + 362880*a*s^3*y^7 - 1451520*a*s^2*y^9 + 1330560*a*s*y^11 +
    2270592*a*y^13)/2835) + 4/3*2^7*E7 y q
  unfold E7
  dsimp only [a,s]
  ring

set_option maxHeartbeats 1000000 in
theorem jet_end (y q t : ℚ) :
    3/4*((jp 1 y (2*(1+2*y^2+q)/3)).ev (t/2) - (jq 1 y (2*(1+2*y^2+q)/3)).ev (t/2)) =
      q*t^2 + E3 y q*t^3 + E4 y q*t^4 + E5 y q*t^5 + E6 y q*t^6 + E7 y q*t^7 := by
  unfold Jet.ev
  rw [endpoint0, endpoint1, endpoint2, endpoint3, endpoint4, endpoint5, endpoint6, endpoint7]
  ring

end PascalExpansion

namespace PascalExpansion

namespace Maj

lemma bn (n : ℕ) : |(n : ℚ)| ≤ n :=
  le_of_eq (abs_of_nonneg (Nat.cast_nonneg n))

lemma bp {a b : ℚ} (h : |a| ≤ b) (n : ℕ) : |a^n| ≤ b^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg a) h n

lemma ba {a b c d : ℚ} (h : |a| ≤ b) (k : |c| ≤ d) : |a+c| ≤ b+d :=
  (abs_add_le a c).trans (add_le_add h k)

lemma bs {a b c d : ℚ} (h : |a| ≤ b) (k : |c| ≤ d) : |a-c| ≤ b+d := by
  rw [sub_eq_add_neg]
  exact ba h (show |-c| ≤ d by rwa [abs_neg])

lemma bm {a b c d : ℚ} (h : |a| ≤ b) (k : |c| ≤ d) : |a*c| ≤ b*d := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg c) ((abs_nonneg a).trans h)

lemma bd {a b c : ℚ} (h : |a| ≤ b) (k : 0 ≤ c) : |a/c| ≤ b/c := by
  rw [abs_div, abs_of_nonneg k]
  exact div_le_div_of_nonneg_right h k

end Maj

open Maj

set_option maxHeartbeats 2000000 in
private theorem coarse4 {y q : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) : |E4 y q| ≤ 1 := by
  have my : |y| ≤ 1/4 := by rwa [abs_of_nonneg hy]
  have mq : |q| ≤ 1/2 := by rwa [abs_of_nonneg hq]
  unfold E4
  exact le_trans (bd (bs (ba (ba (ba (bm (bn 364) mq)
     (bm (bn 140) (bp mq 2)))
     (ba (bm (bn 840) (bp my 2))
     (bm (bm (bn 1015) (bp my 2)) mq)))
     (ba (ba (bm (bn 840) (bp my 3))
     (bm (bm (bn 280) (bp my 2)) (bp mq 2)))
     (ba (bm (bm (bn 826) (bp my 4)) mq)
     (bm (bn 1600) (bp my 6)))))
     (ba (ba (bn 88)
     (ba (bm (bn 168) my)
     (bm (bm (bn 840) my) mq)))
     (ba (ba (bm (bm (bn 420) my) (bp mq 2))
     (bm (bm (bn 1365) (bp my 3)) mq))
     (ba (bm (bn 2352) (bp my 4))
     (bm (bn 672) (bp my 5)))))) (by decide : 0 ≤ (630 : ℚ)))
    (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem coarse5 {y q : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) : |E5 y q| ≤ 1 := by
  have my : |y| ≤ 1/4 := by rwa [abs_of_nonneg hy]
  have mq : |q| ≤ 1/2 := by rwa [abs_of_nonneg hq]
  unfold E5
  exact le_trans (bd (bs (ba (ba (ba (bm (bn 1800) mq)
     (bm (bn 3720) my))
     (ba (bm (bn 840) (bp mq 2))
     (bm (bm (bn 25725) (bp my 3)) mq)))
     (ba (ba (bm (bn 22596) (bp my 4))
     (bm (bm (bn 21000) (bp my 3)) (bp mq 2)))
     (ba (bm (bm (bn 36435) (bp my 5)) mq)
     (bm (bn 29040) (bp my 7)))))
     (ba (ba (ba (bn 928)
     (ba (bm (bm (bn 5460) my) mq)
     (bm (bn 1260) (bp my 2))))
     (ba (bm (bm (bn 2100) my) (bp mq 2))
     (ba (bm (bm (bn 1890) (bp my 2)) mq)
     (bm (bn 11340) (bp my 3)))))
     (ba (ba (bm (bm (bn 6300) (bp my 2)) (bp mq 2))
     (ba (bm (bm (bn 44100) (bp my 4)) mq)
     (bm (bn 21420) (bp my 5))))
     (ba (ba (bm (bm (bn 13440) (bp my 4)) (bp mq 2))
     (bm (bn 7640) (bp my 6)))
     (ba (bm (bm (bn 12510) (bp my 6)) mq)
     (bm (bn 12768) (bp my 8))))))) (by decide : 0 ≤ (9450 : ℚ)))
    (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem coarse6 {y q : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) : |E6 y q| ≤ 1 := by
  have my : |y| ≤ 1/4 := by rwa [abs_of_nonneg hy]
  have mq : |q| ≤ 1/2 := by rwa [abs_of_nonneg hq]
  unfold E6
  exact le_trans (bd (bs (ba (ba (ba (ba (bm (bn 106480) mq)
     (bm (bn 225984) my))
     (ba (bm (bn 89760) (bp mq 2))
     (bm (bn 286000) (bp my 2))))
     (ba (ba (bm (bn 24640) (bp mq 3))
     (bm (bm (bn 4618680) (bp my 2)) mq))
     (ba (bm (bm (bn 3391080) (bp my 2)) (bp mq 2))
     (bm (bn 2521024) (bp my 4)))))
     (ba (ba (ba (bm (bm (bn 523600) (bp my 2)) (bp mq 3))
     (bm (bm (bn 9467535) (bp my 4)) mq))
     (ba (bm (bn 9469152) (bp my 5))
     (bm (bm (bn 6107640) (bp my 4)) (bp mq 2))))
     (ba (ba (bm (bm (bn 283360) (bp my 4)) (bp mq 3))
     (bm (bm (bn 49445) (bp my 6)) mq))
     (ba (bm (bm (bn 2053920) (bp my 6)) (bp mq 2))
     (ba (bm (bn 16467968) (bp my 8))
     (bm (bm (bn 6339960) (bp my 8)) mq))))))
     (ba (ba (ba (bn 41792)
     (ba (bm (bm (bn 1087680) my) mq)
     (bm (bm (bn 924000) my) (bp mq 2))))
     (ba (ba (bm (bn 3072960) (bp my 3))
     (bm (bm (bn 184800) my) (bp mq 3)))
     (ba (bm (bm (bn 9896040) (bp my 3)) mq)
     (bm (bm (bn 5913600) (bp my 3)) (bp mq 2)))))
     (ba (ba (ba (bm (bm (bn 646800) (bp my 3)) (bp mq 3))
     (bm (bm (bn 963270) (bp my 5)) mq))
     (ba (bm (bn 15893680) (bp my 6))
     (bm (bm (bn 4804800) (bp my 5)) (bp mq 2))))
     (ba (ba (bm (bn 2022240) (bp my 7))
     (bm (bm (bn 8635110) (bp my 7)) mq))
     (ba (bm (bn 4599936) (bp my 9))
     (bm (bn 3339520) (bp my 10))))))) (by decide : 0 ≤ (1247400 : ℚ)))
    (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem coarse7 {y q : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) : |E7 y q| ≤ 1 := by
  have my : |y| ≤ 1/4 := by rwa [abs_of_nonneg hy]
  have mq : |q| ≤ 1/2 := by rwa [abs_of_nonneg hq]
  unfold E7
  exact le_trans (bd (bs (ba (ba (ba (ba (bm (bn 6415136) mq)
     (bm (bn 55473600) my))
     (ba (bm (bn 6086080) (bp mq 2))
     (ba (bm (bn 1921920) (bp mq 3))
     (bm (bm (bn 339539200) (bp my 2)) mq))))
     (ba (ba (bm (bn 459194736) (bp my 3))
     (bm (bm (bn 293813520) (bp my 2)) (bp mq 2)))
     (ba (bm (bn 270458188) (bp my 4))
     (ba (bm (bm (bn 13453440) (bp my 2)) (bp mq 3))
     (bm (bm (bn 22702680) (bp my 3)) (bp mq 2))))))
     (ba (ba (ba (bm (bm (bn 142942800) (bp my 3)) (bp mq 3))
     (bm (bm (bn 2972600631) (bp my 5)) mq))
     (ba (bm (bn 4537912808) (bp my 6))
     (ba (bm (bm (bn 5789183400) (bp my 5)) (bp mq 2))
     (bm (bm (bn 778617840) (bp my 5)) (bp mq 3)))))
     (ba (ba (bm (bm (bn 3196768575) (bp my 7)) mq)
     (ba (bm (bm (bn 1986304320) (bp my 7)) (bp mq 2))
     (bm (bn 2436153720) (bp my 9))))
     (ba (bm (bm (bn 3642320682) (bp my 9)) mq)
     (ba (bm (bn 2967242096) (bp my 10))
     (bm (bn 500057376) (bp my 11)))))))
     (ba (ba (ba (ba (bn 4235456)
     (bm (bm (bn 78366288) my) mq))
     (ba (bm (bn 258562304) (bp my 2))
     (bm (bm (bn 79279200) my) (bp mq 2))))
     (ba (ba (bm (bm (bn 13453440) my) (bp mq 3))
     (bm (bm (bn 538738200) (bp my 3)) mq))
     (ba (bm (bm (bn 416317902) (bp my 4)) mq)
     (ba (bm (bn 2695612920) (bp my 5))
     (bm (bm (bn 2465342880) (bp my 4)) (bp mq 2))))))
     (ba (ba (ba (bm (bm (bn 561681120) (bp my 4)) (bp mq 3))
     (bm (bm (bn 4711371665) (bp my 6)) mq))
     (ba (bm (bn 755266512) (bp my 7))
     (ba (bm (bm (bn 5409323920) (bp my 6)) (bp mq 2))
     (bm (bn 5460242788) (bp my 8)))))
     (ba (ba (bm (bm (bn 361801440) (bp my 6)) (bp mq 3))
     (bm (bm (bn 1983991009) (bp my 8)) mq))
     (ba (bm (bm (bn 144144000) (bp my 8)) (bp mq 2))
     (ba (bm (bm (bn 2428859160) (bp my 10)) mq)
     (bm (bn 2052572544) (bp my 12)))))))) (by decide : 0 ≤ (340540200 : ℚ)))
    (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem fine {y q : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 1/40)
    (hq : 0 ≤ q) (hq' : q ≤ 1/1600) : |E7 y q| ≤ 1/50 := by
  have my : |y| ≤ 1/40 := by rwa [abs_of_nonneg hy]
  have mq : |q| ≤ 1/1600 := by rwa [abs_of_nonneg hq]
  unfold E7
  exact le_trans (bd (bs (ba (ba (ba (ba (bm (bn 6415136) mq)
     (bm (bn 55473600) my))
     (ba (bm (bn 6086080) (bp mq 2))
     (ba (bm (bn 1921920) (bp mq 3))
     (bm (bm (bn 339539200) (bp my 2)) mq))))
     (ba (ba (bm (bn 459194736) (bp my 3))
     (bm (bm (bn 293813520) (bp my 2)) (bp mq 2)))
     (ba (bm (bn 270458188) (bp my 4))
     (ba (bm (bm (bn 13453440) (bp my 2)) (bp mq 3))
     (bm (bm (bn 22702680) (bp my 3)) (bp mq 2))))))
     (ba (ba (ba (bm (bm (bn 142942800) (bp my 3)) (bp mq 3))
     (bm (bm (bn 2972600631) (bp my 5)) mq))
     (ba (bm (bn 4537912808) (bp my 6))
     (ba (bm (bm (bn 5789183400) (bp my 5)) (bp mq 2))
     (bm (bm (bn 778617840) (bp my 5)) (bp mq 3)))))
     (ba (ba (bm (bm (bn 3196768575) (bp my 7)) mq)
     (ba (bm (bm (bn 1986304320) (bp my 7)) (bp mq 2))
     (bm (bn 2436153720) (bp my 9))))
     (ba (bm (bm (bn 3642320682) (bp my 9)) mq)
     (ba (bm (bn 2967242096) (bp my 10))
     (bm (bn 500057376) (bp my 11)))))))
     (ba (ba (ba (ba (bn 4235456)
     (bm (bm (bn 78366288) my) mq))
     (ba (bm (bn 258562304) (bp my 2))
     (bm (bm (bn 79279200) my) (bp mq 2))))
     (ba (ba (bm (bm (bn 13453440) my) (bp mq 3))
     (bm (bm (bn 538738200) (bp my 3)) mq))
     (ba (bm (bm (bn 416317902) (bp my 4)) mq)
     (ba (bm (bn 2695612920) (bp my 5))
     (bm (bm (bn 2465342880) (bp my 4)) (bp mq 2))))))
     (ba (ba (ba (bm (bm (bn 561681120) (bp my 4)) (bp mq 3))
     (bm (bm (bn 4711371665) (bp my 6)) mq))
     (ba (bm (bn 755266512) (bp my 7))
     (ba (bm (bm (bn 5409323920) (bp my 6)) (bp mq 2))
     (bm (bn 5460242788) (bp my 8)))))
     (ba (ba (bm (bm (bn 361801440) (bp my 6)) (bp mq 3))
     (bm (bm (bn 1983991009) (bp my 8)) mq))
     (ba (bm (bm (bn 144144000) (bp my 8)) (bp mq 2))
     (ba (bm (bm (bn 2428859160) (bp my 10)) mq)
     (bm (bn 2052572544) (bp my 12)))))))) (by decide : 0 ≤ (340540200 : ℚ)))
    (by decide +kernel)

theorem coarse {y q : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    |E4 y q| ≤ 1 ∧ |E5 y q| ≤ 1 ∧ |E6 y q| ≤ 1 ∧ |E7 y q| ≤ 1 :=
  ⟨coarse4 hy hy' hq hq', coarse5 hy hy' hq hq',
   coarse6 hy hy' hq hq', coarse7 hy hy' hq hq'⟩

end PascalExpansion

namespace PascalExpansion

open Maj

def bstar (q u : ℚ) : ℚ :=
  4/15 + q*(-1/7-4*u/3) + q^2*(-99/196-5*u/7+16*u^2/15) +
    q^3*(-8565/30184+50*u/147)

private theorem bstar_close {q u : ℚ} (mq : |q| ≤ 1/1600) (mu : |u| ≤ 1) :
    |bstar q u - 4/15| ≤ 1/1000 := by
  have hh : bstar q u - 4/15 =
    ((154000*q^3*u + 482944*q^2*u^2) -
     ((64680*q + 228690*q^2) +
     (603680*q*u + (128475*q^3 + 323400*q^2*u))))/452760 := by
      unfold bstar
      ring
  rw [hh]
  exact le_trans (bd (bs (ba (bm (bm (bn 154000) (bp mq 3)) mu)
     (bm (bm (bn 482944) (bp mq 2)) (bp mu 2)))
     (ba (ba (bm (bn 64680) mq)
     (bm (bn 228690) (bp mq 2)))
     (ba (bm (bm (bn 603680) mq) mu)
     (ba (bm (bn 128475) (bp mq 3))
     (bm (bm (bn 323400) (bp mq 2)) mu))))) (by decide : 0 ≤ (452760 : ℚ)))
    (by decide +kernel)

private def red3 (y q u : ℚ) : ℚ :=
  (15*y*q - 16*q^2*u^2 - 25*q^2*u + 20*q*u + 10*q - 4)/15

set_option maxHeartbeats 3000000 in
private theorem reduce3 {y q u : ℚ} (he : y^2 = q*u) : E3 y q = red3 y q u := by
  calc
    E3 y q = red3 y q u + (y^2-q*u)*
      ((-16*y^2 - 16*q*u - 25*q + 20)/15) := by
        unfold E3 red3
        ring
    _ = red3 y q u := by rw [he, sub_self, zero_mul, add_zero]

private def red4 (y q u : ℚ) : ℚ :=
  (-672*y*q^2*u^2 - 1365*y*q^2*u - 420*y*q^2 + 840*y*q*u - 840*y*q - 168*y + 1600*q^3*u^3 +
    826*q^3*u^2 + 280*q^3*u - 2352*q^2*u^2 + 1015*q^2*u + 140*q^2 + 840*q*u + 364*q - 88)/630

set_option maxHeartbeats 3000000 in
private theorem reduce4 {y q u : ℚ} (he : y^2 = q*u) : E4 y q = red4 y q u := by
  calc
    E4 y q = red4 y q u + (y^2-q*u)*
      ((1600*y^4 - 672*y^3 + 1600*y^2*q*u + 826*y^2*q - 2352*y^2 - 672*y*q*u - 1365*y*q + 840*y +
       1600*q^2*u^2 + 826*q^2*u + 280*q^2 - 2352*q*u + 1015*q + 840)/630) := by
        unfold E4 red4
        ring
    _ = red4 y q u := by rw [he, sub_self, zero_mul, add_zero]

private def red5 (y q u : ℚ) : ℚ :=
  (29040*y*q^3*u^3 + 36435*y*q^3*u^2 + 21000*y*q^3*u - 21420*y*q^2*u^2 + 25725*y*q^2*u -
    2100*y*q^2 - 11340*y*q*u - 5460*y*q + 3720*y - 12768*q^4*u^4 - 12510*q^4*u^3 -
    13440*q^4*u^2 - 7640*q^3*u^3 - 44100*q^3*u^2 - 6300*q^3*u + 22596*q^2*u^2 - 1890*q^2*u +
    840*q^2 - 1260*q*u + 1800*q - 928)/9450

set_option maxHeartbeats 3000000 in
private theorem reduce5 {y q u : ℚ} (he : y^2 = q*u) : E5 y q = red5 y q u := by
  calc
    E5 y q = red5 y q u + (y^2-q*u)*
      ((-12768*y^6 + 29040*y^5 - 12768*y^4*q*u - 12510*y^4*q - 7640*y^4 + 29040*y^3*q*u +
       36435*y^3*q - 21420*y^3 - 12768*y^2*q^2*u^2 - 12510*y^2*q^2*u - 13440*y^2*q^2 -
       7640*y^2*q*u - 44100*y^2*q + 22596*y^2 + 29040*y*q^2*u^2 + 36435*y*q^2*u +
       21000*y*q^2 - 21420*y*q*u + 25725*y*q - 11340*y - 12768*q^3*u^3 - 12510*q^3*u^2 -
       13440*q^3*u - 7640*q^2*u^2 - 44100*q^2*u - 6300*q^2 + 22596*q*u - 1890*q - 1260)/9450) := by
        unfold E5 red5
        ring
    _ = red5 y q u := by rw [he, sub_self, zero_mul, add_zero]

private def red6 (y q u : ℚ) : ℚ :=
  (-4599936*y*q^4*u^4 - 8635110*y*q^4*u^3 - 4804800*y*q^4*u^2 - 646800*y*q^4*u -
    2022240*y*q^3*u^3 - 963270*y*q^3*u^2 - 5913600*y*q^3*u - 184800*y*q^3 +
    9469152*y*q^2*u^2 - 9896040*y*q^2*u - 924000*y*q^2 - 3072960*y*q*u - 1087680*y*q +
    225984*y - 3339520*q^5*u^5 + 6339960*q^5*u^4 + 2053920*q^5*u^3 + 283360*q^5*u^2 +
    16467968*q^4*u^4 + 49445*q^4*u^3 + 6107640*q^4*u^2 + 523600*q^4*u - 15893680*q^3*u^3 +
    9467535*q^3*u^2 + 3391080*q^3*u + 24640*q^3 + 2521024*q^2*u^2 + 4618680*q^2*u +
    89760*q^2 + 286000*q*u + 106480*q - 41792)/1247400

set_option maxHeartbeats 3000000 in
private theorem reduce6 {y q u : ℚ} (he : y^2 = q*u) : E6 y q = red6 y q u := by
  calc
    E6 y q = red6 y q u + (y^2-q*u)*
      ((-3339520*y^8 - 4599936*y^7 - 3339520*y^6*q*u + 6339960*y^6*q + 16467968*y^6 -
       4599936*y^5*q*u - 8635110*y^5*q - 2022240*y^5 - 3339520*y^4*q^2*u^2 +
       6339960*y^4*q^2*u + 2053920*y^4*q^2 + 16467968*y^4*q*u + 49445*y^4*q - 15893680*y^4 -
       4599936*y^3*q^2*u^2 - 8635110*y^3*q^2*u - 4804800*y^3*q^2 - 2022240*y^3*q*u -
       963270*y^3*q + 9469152*y^3 - 3339520*y^2*q^3*u^3 + 6339960*y^2*q^3*u^2 +
       2053920*y^2*q^3*u + 283360*y^2*q^3 + 16467968*y^2*q^2*u^2 + 49445*y^2*q^2*u +
       6107640*y^2*q^2 - 15893680*y^2*q*u + 9467535*y^2*q + 2521024*y^2 - 4599936*y*q^3*u^3 -
       8635110*y*q^3*u^2 - 4804800*y*q^3*u - 646800*y*q^3 - 2022240*y*q^2*u^2 -
       963270*y*q^2*u - 5913600*y*q^2 + 9469152*y*q*u - 9896040*y*q - 3072960*y -
       3339520*q^4*u^4 + 6339960*q^4*u^3 + 2053920*q^4*u^2 + 283360*q^4*u + 16467968*q^3*u^3 +
       49445*q^3*u^2 + 6107640*q^3*u + 523600*q^3 - 15893680*q^2*u^2 + 9467535*q^2*u +
       3391080*q^2 + 2521024*q*u + 4618680*q + 286000)/1247400) := by
        unfold E6 red6
        ring
    _ = red6 y q u := by rw [he, sub_self, zero_mul, add_zero]

private def residue (y q u : ℚ) : ℚ :=
  ((((((90292955368281960448 + 15010811743803617280*q) +
     (74462562691379838976*u + (5260505388754370191360*q*u + 89984799869644832768*u^2))) +
     ((4171742602128952238080*q^2*u + 73746404303417168400*q^4) +
     (2775744317105171843200*q^3*u + (18092650965852180196864*q^2*u^2 + 337442999511168122880*y*q*u^2)))) +
     (((225676043206550244000*q^5 + 3994025651632084622400*q^4*u) +
     (26563708730800909015040*q^3*u^2 + (2483101230959299084288*q^2*u^3 + 203520035123493165000*q^6))) +
     ((2763547279778982312000*q^5*u + (13062941347700164067840*q^4*u^2 + 18559987628720525335040*q^3*u^3)) +
     (2535836709579509202944*q^2*u^4 + (77593088041397775000*q^7 + 658010632591848690000*q^6*u))))) +
     ((((292246530341371020800*q^5*u^2 + 124709268968818380000*y*q^5*u) +
     (2487535292989325779200*y*q^4*u^2 + (57396813748804124672*q^3*u^4 + 10897691182516265625*q^8))) +
     ((138104322232338000000*y*q^6*u + (1262698439390838912000*y*q^5*u^2 + 4477708394082313420800*y*q^4*u^3)) +
     (536656336571978219520*y*q^3*u^4 + (3865870826000483041280*q^5*u^4 + 1843864721722590887936*q^4*u^5)))) +
     (((93948518525400000000*q^8*u^2 + 1057178519848281600000*q^7*u^3) +
     (3930541494349384499200*q^6*u^4 + (66143961945600000000*y*q^6*u^3 + 4732790747329485209600*q^5*u^5))) +
     ((414854929322803200000*y*q^5*u^4 + (650492529178155417600*y*q^4*u^5 + 22497946240000000000*q^8*u^4)) +
     (211660678225920000000*q^7*u^5 + (663767886916485120000*q^6*u^6 + 693858697790032445440*q^5*u^7)))))) -
     (((((1026789521376740352000*y + 13087501907578461440*q^2) + (344788171033947970560*y*q + 22894172421736492800*q^3)) +
     ((486393601824317510400*y*q^2 + 937267159039675498496*q*u^2) +
     (13354185596300679567360*y*q*u + (1264106312322570763200*y*q^3 + 17251838583588976012800*y*q^2*u)))) +
     (((856481830084571299840*q*u^3 + 924737028351901380000*y*q^4) + (9515466659928875184000*y*q^3*u + 18634079049463629480960*y*q^2*u^2)) +
     ((295313075706816090000*y*q^5 + 2557225312954882416000*y*q^4*u) +
     (10627325937030479255040*y*q^3*u^2 + (1524591865261301760000*y*q^2*u^3 + 38404659737661525000*y*q^6))))) +
     ((((7602250354149955553280*q^4*u^3 + 5573552286292544547840*y*q^3*u^3) + (105291734540540625000*q^7*u + 2220036827331774528000*q^6*u^2)) +
     ((9520161450157753472000*q^5*u^3 + 4733319907363197939712*q^4*u^4) +
     (2168308430593851392000*q^3*u^5 + (52251237738315000000*q^8*u + 413189252071706880000*q^7*u^2)))) +
     (((222369297160595200000*q^6*u^3 + 165542445018720000000*y*q^6*u^2) + (1530232141289026560000*y*q^5*u^3 + 3170781481715565527040*y*q^4*u^4)) +
     ((294889946560763789312*q^4*u^6 + 75075938784000000000*q^8*u^3) +
     (828958509051904000000*q^7*u^4 + (2984225709771063296000*q^6*u^5 + 3521558170082398437376*q^5*u^6)))))))/1680862531450585190400

set_option maxHeartbeats 6000000 in
private theorem residue_le {y q u : ℚ} (my : |y| ≤ 1/40) (mq : |q| ≤ 1/1600) (mu : |u| ≤ 1) :
    |residue y q u| ≤ 9/50 := by
  unfold residue
  exact le_trans (bd (bs (ba (ba (ba (ba (ba (bn 90292955368281960448)
     (bm (bn 15010811743803617280) mq))
     (ba (bm (bn 74462562691379838976) mu)
     (ba (bm (bm (bn 5260505388754370191360) mq) mu)
     (bm (bn 89984799869644832768) (bp mu 2)))))
     (ba (ba (bm (bm (bn 4171742602128952238080) (bp mq 2)) mu)
     (bm (bn 73746404303417168400) (bp mq 4)))
     (ba (bm (bm (bn 2775744317105171843200) (bp mq 3)) mu)
     (ba (bm (bm (bn 18092650965852180196864) (bp mq 2)) (bp mu 2))
     (bm (bm (bm (bn 337442999511168122880) my) mq) (bp mu 2))))))
     (ba (ba (ba (bm (bn 225676043206550244000) (bp mq 5))
     (bm (bm (bn 3994025651632084622400) (bp mq 4)) mu))
     (ba (bm (bm (bn 26563708730800909015040) (bp mq 3)) (bp mu 2))
     (ba (bm (bm (bn 2483101230959299084288) (bp mq 2)) (bp mu 3))
     (bm (bn 203520035123493165000) (bp mq 6)))))
     (ba (ba (bm (bm (bn 2763547279778982312000) (bp mq 5)) mu)
     (ba (bm (bm (bn 13062941347700164067840) (bp mq 4)) (bp mu 2))
     (bm (bm (bn 18559987628720525335040) (bp mq 3)) (bp mu 3))))
     (ba (bm (bm (bn 2535836709579509202944) (bp mq 2)) (bp mu 4))
     (ba (bm (bn 77593088041397775000) (bp mq 7))
     (bm (bm (bn 658010632591848690000) (bp mq 6)) mu))))))
     (ba (ba (ba (ba (bm (bm (bn 292246530341371020800) (bp mq 5)) (bp mu 2))
     (bm (bm (bm (bn 124709268968818380000) my) (bp mq 5)) mu))
     (ba (bm (bm (bm (bn 2487535292989325779200) my) (bp mq 4)) (bp mu 2))
     (ba (bm (bm (bn 57396813748804124672) (bp mq 3)) (bp mu 4))
     (bm (bn 10897691182516265625) (bp mq 8)))))
     (ba (ba (bm (bm (bm (bn 138104322232338000000) my) (bp mq 6)) mu)
     (ba (bm (bm (bm (bn 1262698439390838912000) my) (bp mq 5)) (bp mu 2))
     (bm (bm (bm (bn 4477708394082313420800) my) (bp mq 4)) (bp mu 3))))
     (ba (bm (bm (bm (bn 536656336571978219520) my) (bp mq 3)) (bp mu 4))
     (ba (bm (bm (bn 3865870826000483041280) (bp mq 5)) (bp mu 4))
     (bm (bm (bn 1843864721722590887936) (bp mq 4)) (bp mu 5))))))
     (ba (ba (ba (bm (bm (bn 93948518525400000000) (bp mq 8)) (bp mu 2))
     (bm (bm (bn 1057178519848281600000) (bp mq 7)) (bp mu 3)))
     (ba (bm (bm (bn 3930541494349384499200) (bp mq 6)) (bp mu 4))
     (ba (bm (bm (bm (bn 66143961945600000000) my) (bp mq 6)) (bp mu 3))
     (bm (bm (bn 4732790747329485209600) (bp mq 5)) (bp mu 5)))))
     (ba (ba (bm (bm (bm (bn 414854929322803200000) my) (bp mq 5)) (bp mu 4))
     (ba (bm (bm (bm (bn 650492529178155417600) my) (bp mq 4)) (bp mu 5))
     (bm (bm (bn 22497946240000000000) (bp mq 8)) (bp mu 4))))
     (ba (bm (bm (bn 211660678225920000000) (bp mq 7)) (bp mu 5))
     (ba (bm (bm (bn 663767886916485120000) (bp mq 6)) (bp mu 6))
     (bm (bm (bn 693858697790032445440) (bp mq 5)) (bp mu 7))))))))
     (ba (ba (ba (ba (ba (bm (bn 1026789521376740352000) my)
     (bm (bn 13087501907578461440) (bp mq 2)))
     (ba (bm (bm (bn 344788171033947970560) my) mq)
     (bm (bn 22894172421736492800) (bp mq 3))))
     (ba (ba (bm (bm (bn 486393601824317510400) my) (bp mq 2))
     (bm (bm (bn 937267159039675498496) mq) (bp mu 2)))
     (ba (bm (bm (bm (bn 13354185596300679567360) my) mq) mu)
     (ba (bm (bm (bn 1264106312322570763200) my) (bp mq 3))
     (bm (bm (bm (bn 17251838583588976012800) my) (bp mq 2)) mu)))))
     (ba (ba (ba (bm (bm (bn 856481830084571299840) mq) (bp mu 3))
     (bm (bm (bn 924737028351901380000) my) (bp mq 4)))
     (ba (bm (bm (bm (bn 9515466659928875184000) my) (bp mq 3)) mu)
     (bm (bm (bm (bn 18634079049463629480960) my) (bp mq 2)) (bp mu 2))))
     (ba (ba (bm (bm (bn 295313075706816090000) my) (bp mq 5))
     (bm (bm (bm (bn 2557225312954882416000) my) (bp mq 4)) mu))
     (ba (bm (bm (bm (bn 10627325937030479255040) my) (bp mq 3)) (bp mu 2))
     (ba (bm (bm (bm (bn 1524591865261301760000) my) (bp mq 2)) (bp mu 3))
     (bm (bm (bn 38404659737661525000) my) (bp mq 6)))))))
     (ba (ba (ba (ba (bm (bm (bn 7602250354149955553280) (bp mq 4)) (bp mu 3))
     (bm (bm (bm (bn 5573552286292544547840) my) (bp mq 3)) (bp mu 3)))
     (ba (bm (bm (bn 105291734540540625000) (bp mq 7)) mu)
     (bm (bm (bn 2220036827331774528000) (bp mq 6)) (bp mu 2))))
     (ba (ba (bm (bm (bn 9520161450157753472000) (bp mq 5)) (bp mu 3))
     (bm (bm (bn 4733319907363197939712) (bp mq 4)) (bp mu 4)))
     (ba (bm (bm (bn 2168308430593851392000) (bp mq 3)) (bp mu 5))
     (ba (bm (bm (bn 52251237738315000000) (bp mq 8)) mu)
     (bm (bm (bn 413189252071706880000) (bp mq 7)) (bp mu 2))))))
     (ba (ba (ba (bm (bm (bn 222369297160595200000) (bp mq 6)) (bp mu 3))
     (bm (bm (bm (bn 165542445018720000000) my) (bp mq 6)) (bp mu 2)))
     (ba (bm (bm (bm (bn 1530232141289026560000) my) (bp mq 5)) (bp mu 3))
     (bm (bm (bm (bn 3170781481715565527040) my) (bp mq 4)) (bp mu 4))))
     (ba (ba (bm (bm (bn 294889946560763789312) (bp mq 4)) (bp mu 6))
     (bm (bm (bn 75075938784000000000) (bp mq 8)) (bp mu 3)))
     (ba (bm (bm (bn 828958509051904000000) (bp mq 7)) (bp mu 4))
     (ba (bm (bm (bn 2984225709771063296000) (bp mq 6)) (bp mu 5))
     (bm (bm (bn 3521558170082398437376) (bp mq 5)) (bp mu 6))))))))) (by decide : 0 ≤ (1680862531450585190400 : ℚ)))
    (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
private theorem remainder {y q u : ℚ} (he : y^2 = q*u) :
    (bstar q u)^4 + E3 y q*(bstar q u)^3 + E4 y q*q*(bstar q u)^2 +
      E5 y q*q^2*bstar q u + E6 y q*q^3 = q^4*residue y q u := by
  rw [reduce3 he,reduce4 he,reduce5 he,reduce6 he]
  unfold bstar red3 red4 red5 red6 residue
  ring

theorem bstar_ok {y q u : ℚ} (hy : 0 ≤ y) (hy' : y ≤ 1/40)
    (hq : 0 ≤ q) (hq' : q ≤ 1/1600) (hu : 0 ≤ u) (hu' : u ≤ 1) (he : y^2 = q*u) :
    13/50 ≤ bstar q u ∧ bstar q u ≤ 27/100 ∧
    |(bstar q u)^4 + E3 y q*(bstar q u)^3 + E4 y q*q*(bstar q u)^2 +
      E5 y q*q^2*bstar q u + E6 y q*q^3| ≤ 7/1000*(13/50)^3*q^3 := by
  have my : |y| ≤ 1/40 := by rwa [abs_of_nonneg hy]
  have mq : |q| ≤ 1/1600 := by rwa [abs_of_nonneg hq]
  have mu : |u| ≤ 1 := by rwa [abs_of_nonneg hu]
  obtain ⟨hl,hr⟩ := abs_le.mp (bstar_close mq mu)
  refine ⟨by linarith,by linarith,?_⟩
  rw [remainder he,abs_mul,abs_of_nonneg (show 0 ≤ q^4 by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left (residue_le my mq mu) (show 0 ≤ q^4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hq' (show 0 ≤ q^3 by positivity)
  linarith only [h₁,h₂,show 0 ≤ q^3 by positivity]

end PascalExpansion

namespace PascalExpansion

private def mA (a y s : ℚ) : ℚ :=
  1 + |6*y^2| + |4*y^2*(s-4*a*(a+y))|

private def mU (y s : ℚ) : ℚ :=
  |8/5*y| + |16/5*y*(s+y^2)| + |32/5*s*y^3|

private def mV (y : ℚ) : ℚ := |5*y| + |10*y^3|

private def mC (a y s : ℚ) : ℚ :=
  1 + |(8*a+6*y)*y| + |4*y^2*(4*(a+y)^2-s)|

/-- Absolute row sums for the recurrence with the odd coordinate scaled by 5y/2. -/
private theorem row_bound {a y s : ℚ} (ha : 0 ≤ a) (hb : a+y ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1/4) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    mA a y s + mU y s ≤ (1+4*y)^2 ∧ mV y + mA a y s ≤ (1+4*y)^2 ∧
    mC a y s ≤ (1+4*y)^2 := by
  have haa : 0 ≤ a+y := by positivity
  have hmul := mul_le_mul (show a ≤ 1 by linarith) hb haa (show (0:ℚ) ≤ 1 by decide)
  have hsq := mul_le_mul hb hb haa (show (0:ℚ) ≤ 1 by decide)
  have hA : |s-4*a*(a+y)| ≤ 4 := by
    rw [abs_le]
    constructor
    · linarith only [hs,hmul]
    · linarith only [hs',mul_nonneg ha haa]
  have hC : |4*(a+y)^2-s| ≤ 4 := by
    rw [abs_le]
    constructor
    · linarith only [hs',sq_nonneg (a+y)]
    · linarith only [hs,hsq]
  have eA : mA a y s ≤ 1+22*y^2 := by
    unfold mA
    rw [abs_of_nonneg (show 0 ≤ 6*y^2 by positivity), abs_mul,
      abs_of_nonneg (show 0 ≤ 4*y^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 4*y^2 by positivity)]
  have eU : mU y s ≤ 5*y+10*y^3 := by
    unfold mU
    rw [abs_of_nonneg (show 0 ≤ 8/5*y by positivity),
      abs_of_nonneg (show 0 ≤ 16/5*y*(s+y^2) by positivity),
      abs_of_nonneg (show 0 ≤ 32/5*s*y^3 by positivity)]
    linarith only [hy,show 0 ≤ y^3 by positivity,mul_le_mul_of_nonneg_left hs' hy,
      mul_le_mul_of_nonneg_right hs' (show 0 ≤ y^3 by positivity)]
  have eV : mV y = 5*y+10*y^3 := by
    unfold mV
    rw [abs_of_nonneg (show 0 ≤ 5*y by positivity),
      abs_of_nonneg (show 0 ≤ 10*y^3 by positivity)]
  have hcomb : 1+22*y^2+(5*y+10*y^3) ≤ (1+4*y)^2 := by
    linarith only [hy,mul_le_mul_of_nonneg_right hy' hy,
      mul_le_mul_of_nonneg_right hy' (sq_nonneg y)]
  refine ⟨(add_le_add eA eU).trans hcomb,by linarith only [eA,eV,hcomb],?_⟩
  unfold mC
  rw [abs_of_nonneg (show 0 ≤ (8*a+6*y)*y by positivity), abs_mul,
    abs_of_nonneg (show 0 ≤ 4*y^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hC (show 0 ≤ 4*y^2 by positivity),
    mul_le_mul_of_nonneg_right hb hy,sq_nonneg y]

private theorem Jet.tracks.move {p : Jet} {ρ x z M N : ℚ} (h : p.tracks ρ x M)
    (he : x = z) (hle : M ≤ N) : p.tracks ρ z N := he ▸ h.mono hle

private theorem mono_step {a y s ρ M P O Q : ℚ}
    (ha : 0 ≤ a) (hb : a+y ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hm : 0 ≤ M)
    (hp : (jp a y s).tracks ρ P M) (ho : (jo a y s).tracks ρ O M)
    (hq : (jq a y s).tracks ρ Q M) :
    (jp (a+y) y s).tracks ρ
      ((1+6*y^2*ρ+4*y^2*(s-4*a*(a+y))*ρ^2)*P +
        (8/5*y*ρ+16/5*y*(s+y^2)*ρ^2+32/5*s*y^3*ρ^3)*O) ((1+4*y)^2*M) ∧
    (jo (a+y) y s).tracks ρ
      ((5*y+10*y^3*ρ)*P + (1+6*y^2*ρ+4*y^2*(s-4*a*(a+y))*ρ^2)*O) ((1+4*y)^2*M) ∧
    (jq (a+y) y s).tracks ρ
      ((1+(8*a+6*y)*y*ρ+4*y^2*(4*(a+y)^2-s)*ρ^2)*Q) ((1+4*y)^2*M) := by
  obtain ⟨hpu,hov,hqc⟩ := row_bound ha hb hy hy' hs hs'
  have a₁ := (hp.plus ((hp.tick hr hr').mul (6*y^2))).plus
    (((hp.tick hr hr').tick hr hr').mul (4*y^2*(s-4*a*(a+y))))
  have a₂ := (ho.plus ((ho.tick hr hr').mul (6*y^2))).plus
    (((ho.tick hr hr').tick hr hr').mul (4*y^2*(s-4*a*(a+y))))
  have u := (((ho.tick hr hr').mul (8/5*y)).plus
    (((ho.tick hr hr').tick hr hr').mul (16/5*y*(s+y^2)))).plus
    ((((ho.tick hr hr').tick hr hr').tick hr hr').mul (32/5*s*y^3))
  have v := (hp.mul (5*y)).plus ((hp.tick hr hr').mul (10*y^3))
  have c := (hq.plus ((hq.tick hr hr').mul ((8*a+6*y)*y))).plus
    (((hq.tick hr hr').tick hr hr').mul (4*y^2*(4*(a+y)^2-s)))
  rw [jp_succ,jo_succ,jq_succ]
  refine ⟨(a₁.plus u).move (by ring) ?_, (v.plus a₂).move (by ring) ?_, c.move (by ring) ?_⟩
  · unfold mA mU at hpu
    linarith only [mul_le_mul_of_nonneg_right hpu hm]
  · unfold mA mV at hov
    linarith only [mul_le_mul_of_nonneg_right hov hm]
  · unfold mC at hqc
    linarith only [mul_le_mul_of_nonneg_right hqc hm]


private theorem track_all {y s ρ z v : ℚ}
    (hy : 0 ≤ y) (hy' : y ≤ 1/4) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hz : z = 2*y^2*ρ) (hv : v = 2*y^2*ρ*(1+2*s*ρ))
    (i : ℕ) (hi : i*y ≤ 1) :
    (jp (i*y) y s).tracks ρ (pq z v i).1 (((1+4*y)^2)^i) ∧
    (jo (i*y) y s).tracks ρ (5/2*y*(pq z v i).2.1) (((1+4*y)^2)^i) ∧
    (jq (i*y) y s).tracks ρ (pq z v i).2.2 (((1+4*y)^2)^i) := by
  subst z
  subst v
  induction i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, jp_zero, jo_zero, jq_zero, pq, mul_zero, pow_zero]
    have ht : (Jet.const 1).tracks ρ 1 1 := by simpa using Jet.track_const 1 ρ
    exact ⟨ht,(Jet.track_const 0 ρ).mono (by simp),ht⟩
  | succ i ih =>
    have he : (↑(i+1):ℚ)*y = i*y+y := by push_cast; ring
    rw [he] at hi ⊢
    obtain ⟨p,o,q⟩ := ih (by linarith)
    obtain ⟨p',o',q'⟩ := mono_step (a := i*y) (by positivity) hi hy hy' hs hs' hr hr'
      (by positivity) p o q
    simp only [pq, aa, bb, pow_succ _ i]
    exact ⟨p'.move (by ring) (le_of_eq (mul_comm _ _)),
      o'.move (by ring) (le_of_eq (mul_comm _ _)),q'.move (by ring) (le_of_eq (mul_comm _ _))⟩

private theorem power_lower (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    1+n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by positivity),
      mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (sq_nonneg x)]

private theorem power_upper (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    (1-(n:ℚ)*x)*(1+x)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have h : (1-((n:ℚ)+1)*x)*(1+x) ≤ 1-(n:ℚ)*x := by
      linarith only [mul_nonneg (show 0 ≤ (n:ℚ)+1 by positivity) (sq_nonneg x)]
    linarith only [ih,mul_le_mul_of_nonneg_right h (show 0 ≤ (1+x)^n by positivity)]

private theorem major_power {d : ℕ} {y : ℚ} (hy : 0 ≤ y) (hd : d*y = 1) :
    ((1+4*y)^2)^d ≤ 6561 := by
  have hu : (1+y/8)^d ≤ 8/7 := by
    have h : 1-(d:ℚ)*(y/8) = 7/8 := by linarith
    have := power_upper (y/8) (by positivity) d
    rw [h] at this
    linarith
  have hk : (1+y)^d ≤ 3 := by
    calc
      _ ≤ ((1+y/8)^8)^d := by
        apply pow_le_pow_left₀ (by positivity)
        have := power_lower (y/8) (by positivity) 8
        norm_num at this
        linarith
      _ = ((1+y/8)^d)^8 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (8/7:ℚ)^8 := pow_le_pow_left₀ (by positivity) hu _
      _ ≤ 3 := by norm_num
  have hh : (1+4*y)^2 ≤ (1+y)^8 := by
    have h := power_lower y hy 4
    norm_num at h
    rw [show (8:ℕ) = 4*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h 2
  calc
    _ ≤ ((1+y)^8)^d := pow_le_pow_left₀ (by positivity) hh _
    _ = ((1+y)^d)^8 := by rw [← pow_mul,Nat.mul_comm,pow_mul]
    _ ≤ (3:ℚ)^8 := pow_le_pow_left₀ (by positivity) hk _
    _ = 6561 := by norm_num

theorem final_tracks {d : ℕ} {y s ρ z v : ℚ} (hd : d*y = 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1/4) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hz : z = 2*y^2*ρ) (hv : v = 2*y^2*ρ*(1+2*s*ρ)) :
    |(pq z v d).1 - (jp 1 y s).ev ρ| ≤ ρ^8*6561 ∧
    |(pq z v d).2.2 - (jq 1 y s).ev ρ| ≤ ρ^8*6561 := by
  obtain ⟨hp,_,hq⟩ := track_all hy hy' hs hs' hr hr' hz hv d hd.le
  rw [hd] at hp hq
  have := major_power hy hd
  exact ⟨(hp.mono this).bound,(hq.mono this).bound⟩

end PascalExpansion

namespace PascalExpansion

/-- The main polynomial uses P-Q directly. Its leading coefficient is q. -/
def mainTerm (y q t : ℚ) : ℚ :=
  q/t + E3 y q + E4 y q*t + E5 y q*t^2 + E6 y q*t^3 + E7 y q*t^4

structure Enclosure (y q t G : ℚ) : Prop where
  hy : 0 ≤ y
  hy' : y ≤ 1/4
  hq : 0 ≤ q
  hq' : q ≤ 1/2
  ht : 0 < t
  ht' : t ≤ 1/500
  tail : |G-mainTerm y q t| ≤ 39*t^5

private theorem gap_estimate {d : ℕ} {z v y q t : ℚ}
    (hd : d*y = 1) (hy : 0 ≤ y) (hy' : y ≤ 1/4) (hq : 0 ≤ q)
    (hs : q+2*y^2 ≤ 1/2) (ht : 0 < t) (ht' : t ≤ 1/500)
    (hz : z = y^2*t) (hv : v = y^2*t*(1+2*(1+2*y^2+q)/3*t)) :
    |3*gap z v d/(4*t^3) - mainTerm y q t| ≤ 39*t^5 := by
  obtain ⟨hp,hQ⟩ := final_tracks (z:=z) (v:=v) (ρ:=t/2) (s:=2*(1+2*y^2+q)/3)
    hd hy hy' (by positivity) (by linarith) (by positivity) (by linarith)
    (by linarith only [hz]) (by linarith only [hv])
  let poly := q*t^2+E3 y q*t^3+E4 y q*t^4+E5 y q*t^5+E6 y q*t^6+E7 y q*t^7
  have ha : |3/4*gap z v d - poly| ≤ 39*t^8 := by
    unfold poly gap
    rw [← jet_end]
    obtain ⟨hpl,hpu⟩ := abs_le.mp hp
    obtain ⟨hql,hqu⟩ := abs_le.mp hQ
    rw [abs_le]
    constructor <;> linarith only [hpl,hpu,hql,hqu,show 0 ≤ t^8 by positivity]
  have he : (3*gap z v d/(4*t^3)-mainTerm y q t)*t^3 = 3/4*gap z v d-poly := by
    unfold mainTerm poly
    field_simp
  rw [← he, abs_mul, abs_of_nonneg (show 0 ≤ t^3 by positivity)] at ha
  by_contra! h
  linarith only [ha, mul_lt_mul_of_pos_right h (show 0 < t^3 by positivity)]

theorem scale_enclosure {d : ℕ} {z w : ℚ} (hd : 4 ≤ d) (hz : 0 < z)
    (hzt : 500*(d:ℚ)^2*z ≤ 1) (hw : 0 ≤ w) (hb : w ≤ (d:ℚ)^2/2-2) :
    Enclosure (1/(d:ℚ)) (w/(d:ℚ)^2) ((d:ℚ)^2*z)
      (3*gap z (z+2*((d:ℚ)^2+2+w)/3*z^2) d / (4*((d:ℚ)^2*z)^3)) := by
  have hd4 : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℚ) < d := by linarith
  have hD : (0:ℚ) < (d:ℚ)^2 := by positivity
  have hy : (0:ℚ) ≤ 1/(d:ℚ) := by positivity
  have hy' : (1:ℚ)/(d:ℚ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  have hq : 0 ≤ w/(d:ℚ)^2 := by positivity
  have ht : 0 < (d:ℚ)^2*z := by positivity
  have ht' : (d:ℚ)^2*z ≤ 1/500 := by linarith
  have hs : w/(d:ℚ)^2+2*(1/(d:ℚ))^2 ≤ 1/2 := by
    rw [show w/(d:ℚ)^2+2*(1/(d:ℚ))^2 = (w+2)/(d:ℚ)^2 by field_simp]
    exact (div_le_iff₀ hD).mpr (by linarith)
  refine ⟨hy,hy',hq,(div_le_iff₀ hD).mpr (by linarith),ht,ht',?_⟩
  apply gap_estimate (by field_simp) hy hy' hq hs ht ht'
  · field_simp
  · field_simp

theorem Enclosure.near {y q t G : ℚ} (h : Enclosure y q t G) :
    |G-(q/t+E3 y q)| ≤ 1/400 := by
  obtain ⟨h4,h5,h6,h7⟩ := coarse h.hy h.hy' h.hq h.hq'
  have ht : |t| ≤ 1/500 := by rw [abs_of_pos h.ht]; exact h.ht'
  obtain ⟨l₄,r₄⟩ := abs_le.mp (Maj.bm h4 ht)
  obtain ⟨l₅,r₅⟩ := abs_le.mp (Maj.bm h5 (Maj.bp ht 2))
  obtain ⟨l₆,r₆⟩ := abs_le.mp (Maj.bm h6 (Maj.bp ht 3))
  obtain ⟨l₇,r₇⟩ := abs_le.mp (Maj.bm h7 (Maj.bp ht 4))
  obtain ⟨l,r⟩ := abs_le.mp h.tail
  unfold mainTerm at l r
  have hs := pow_le_pow_left₀ h.ht.le h.ht' 5
  rw [abs_le]
  constructor <;> linarith only [l,r,l₄,r₄,l₅,r₅,l₆,r₆,l₇,r₇,hs]

theorem Enclosure.first {y q t G : ℚ} (h : Enclosure y q t G) :
    -4/15 ≤ E3 y q ∧ E3 y q ≤ -4/15+q+4*y^2/3 := by
  have hy := h.hy
  have hq := h.hq
  have h₁ : 0 ≤ 4/3-5*q/3-16*y^2/15 := by
    linarith only [h.hq',pow_le_pow_left₀ hy h.hy' 2]
  have h₂ : 4/3-5*q/3-16*y^2/15 ≤ 4/3 := by linarith only [hq,sq_nonneg y]
  have h₃ : 2/3+y ≤ 1 := by linarith only [h.hy']
  unfold E3
  constructor
  · linarith only [mul_nonneg h₁ (sq_nonneg y),show 0 ≤ (2/3+y)*q by positivity]
  · linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg y),
      mul_le_mul_of_nonneg_right h₃ hq]

end PascalExpansion

namespace PascalExpansion

theorem gap_left {d : ℕ} {z : ℚ} (hd : 4 ≤ d) (hz : 0 < z)
    (hzt : 500*(d:ℚ)^2*z ≤ 1) :
    gap z (z+2*((d:ℚ)^2+2)/3*z^2) d < 0 := by
  have hd4 : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hh : (0:ℚ) ≤ (d:ℚ)^2/2-2 := by nlinarith
  have h := scale_enclosure hd hz hzt (show (0:ℚ) ≤ 0 by exact le_rfl) hh
  simp only [zero_div,add_zero] at h
  obtain ⟨_,hr⟩ := abs_le.mp h.near
  rw [zero_div] at hr
  by_contra! he
  have hp : 0 ≤ 3*gap z (z+2*((d:ℚ)^2+2)/3*z^2) d / (4*((d:ℚ)^2*z)^3) :=
    div_nonneg (by linarith) (by positivity)
  linarith only [hr, hp, h.first.2, pow_le_pow_left₀ h.hy h.hy' 2]

theorem gap_right {d : ℕ} {z : ℚ} (hd : 4 ≤ d) (hz : 0 < z)
    (hzt : 500*(d:ℚ)^2*z ≤ 1) :
    0 < gap z (z+(d:ℚ)^2*z^2) d := by
  have hd4 : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℚ) < d := by linarith
  have hD : (0:ℚ) < (d:ℚ)^2 := by positivity
  have hh : (0:ℚ) ≤ (d:ℚ)^2/2-2 := by nlinarith
  have h := scale_enclosure hd hz hzt hh le_rfl
  rw [show 2*((d:ℚ)^2+2+((d:ℚ)^2/2-2))/3 = (d:ℚ)^2 by ring] at h
  have hq : 3/8 ≤ ((d:ℚ)^2/2-2)/(d:ℚ)^2 := (le_div_iff₀ hD).mpr (by nlinarith)
  have hb : 1 ≤ ((d:ℚ)^2/2-2)/(d:ℚ)^2/((d:ℚ)^2*z) :=
    (le_div_iff₀ h.ht).mpr (by linarith only [hq,h.ht'])
  obtain ⟨hl,_⟩ := abs_le.mp h.near
  by_contra! he
  have hg : 3*gap z (z+(d:ℚ)^2*z^2) d / (4*((d:ℚ)^2*z)^3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith only [hl,hb,hg,h.first.1]

/-- Bounds for the rescaled root B=q/t. -/
theorem Enclosure.pin {y q t : ℚ} (h : Enclosure y q t 0) (he : y^2 ≤ q) :
    13/50 ≤ q/t ∧ q/t ≤ 27/100 ∧ q ≤ 1/1600 ∧ y ≤ 1/40 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h.near
  have hb : q/t ≤ 27/100 := by linarith only [hl,h.first.1]
  have hq : q ≤ 1/1600 := by linarith only [(div_le_iff₀ h.ht).mp hb,h.ht']
  have hy : y ≤ 1/40 := by linarith only [he,hq,sq_nonneg (y-1/40)]
  exact ⟨by linarith only [he,hq,hr,h.first.2],hb,hq,hy⟩

/-- Once the root is localized, the terms omitted after degree six are small. -/
theorem Enclosure.sharp {y q t : ℚ} (h : Enclosure y q t 0)
    (hy : y ≤ 1/40) (hq : q ≤ 1/1600) :
    |q/t + E3 y q + E4 y q*t + E5 y q*t^2 + E6 y q*t^3| ≤ t^4/10 := by
  have hf := fine h.hy hy h.hq hq
  have hm := mul_le_mul_of_nonneg_right h.ht' (show 0 ≤ t^4 by positivity)
  have ht := mul_le_mul_of_nonneg_right hf (show 0 ≤ t^4 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ t^4 by positivity)] at ht
  rw [← abs_mul,abs_of_nonneg (show 0 ≤ t^4 by positivity)] at ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.tail
  obtain ⟨h₃,h₄⟩ := abs_le.mp ht
  unfold mainTerm at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hm,show 0 ≤ t^4 by positivity]

end PascalExpansion

namespace PascalExpansion

/- The ratios t=q/B and p=q/b differ by (b-B)*t/b.
   Factoring the differences of powers avoids a mean value theorem. -/
private theorem displacement {q t B b f g h : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1/1600)
    (ht : 0 < t) (ht' : t ≤ 1/500) (hb : 13/50 ≤ b) (he : B*t = q)
    (hf : |f| ≤ 1) (hg : |g| ≤ 1) (hh : |h| ≤ 1) :
    |(f*t+g*t^2+h*t^3) - (f*(q/b)+g*(q/b)^2+h*(q/b)^3)| ≤ |B-b|/100 := by
  let p := q/b
  have hb0 : 0 < b := by linarith
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hp : p ≤ 1/100 := (div_le_iff₀ hb0).mpr (by linarith)
  have htabs : |t| ≤ 1/100 := by rw [abs_of_pos ht]; linarith
  have hpabs : |p| ≤ 1/100 := by rwa [abs_of_nonneg hp0]
  have h₂ := Maj.ba (Maj.ba (Maj.bp htabs 2) (Maj.bm htabs hpabs)) (Maj.bp hpabs 2)
  have hK : |f+g*(t+p)+h*(t^2+t*p+p^2)| ≤ 13/10 := by
    exact (Maj.ba (Maj.ba hf (Maj.bm hg (Maj.ba htabs hpabs))) (Maj.bm hh h₂)).trans
      (by norm_num)
  have hid : b*(t-p) = (b-B)*t := by
    have hp' : b*p=q := by unfold p; field_simp
    linarith only [he,hp']
  have hδ : b*|t-p| ≤ |B-b| * (1/500) := by
    calc
      _ = |b*(t-p)| := by rw [abs_mul,abs_of_pos hb0]
      _ = |B-b| * t := by rw [hid,abs_mul,abs_of_pos ht,abs_sub_comm b B]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
  have hsub := mul_le_mul_of_nonneg_right hb (abs_nonneg (t-p))
  change |(f*t+g*t^2+h*t^3) - (f*p+g*p^2+h*p^3)| ≤ _
  rw [show (f*t+g*t^2+h*t^3)-(f*p+g*p^2+h*p^3) =
    (t-p)*(f+g*(t+p)+h*(t^2+t*p+p^2)) by ring,abs_mul]
  linarith only [hδ,hsub,mul_le_mul_of_nonneg_left hK (abs_nonneg (t-p))]

private theorem residual_divide {b q a f g h : ℚ} (hb : 13/50 ≤ b) (hq : 0 ≤ q)
    (hm : |b^4+a*b^3+f*q*b^2+g*q^2*b+h*q^3| ≤ 7/1000*(13/50)^3*q^3) :
    |b+a+f*(q/b)+g*(q/b)^2+h*(q/b)^3| ≤ 7/1000*q^3 := by
  have hp : 0 < b := by linarith
  have he : b^3*(b+a+f*(q/b)+g*(q/b)^2+h*(q/b)^3) =
      b^4+a*b^3+f*q*b^2+g*q^2*b+h*q^3 := by
    field_simp
  rw [← he,abs_mul,abs_of_pos (show 0 < b^3 by positivity)] at hm
  have hk := pow_le_pow_left₀ (show (0:ℚ) ≤ 13/50 by norm_num) hb 3
  by_contra! hbad
  linarith only [hm, mul_lt_mul_of_pos_left hbad (show 0 < b^3 by positivity),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ q^3 by positivity)]

private theorem window {q t : ℚ} (ht : 0 < t) (ht' : t ≤ 1/500)
    (hl : 13/50 ≤ q/t) : t^4/10 ≤ 12/1000*q^3 := by
  have hh := (le_div_iff₀ ht).mp hl
  have hc := pow_le_pow_left₀ (show 0 ≤ 13/50*t by positivity) hh 3
  have he := mul_le_mul_of_nonneg_right ht' (show 0 ≤ t^3 by positivity)
  linarith only [hc,he,show 0 ≤ t^3 by positivity]

theorem Enclosure.inverse {y q t u : ℚ} (h : Enclosure y q t 0)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (he : y^2 = q*u) :
    13/50 ≤ q/t ∧ q/t ≤ 27/100 ∧ |q/t-bstar q u| ≤ q^3/50 := by
  have hyq : y^2 ≤ q := by linarith only [he,mul_le_mul_of_nonneg_left hu' h.hq]
  obtain ⟨hl,hr,hq,hy⟩ := h.pin hyq
  obtain ⟨hb,_,hm⟩ := bstar_ok h.hy hy h.hq hq hu hu' he
  obtain ⟨hf,hg,hh,_⟩ := coarse h.hy h.hy' h.hq h.hq'
  have h₁ := (h.sharp hy hq).trans (window h.ht h.ht' hl)
  have h₂ := residual_divide hb h.hq hm
  have h₃ := displacement h.hq hq h.ht h.ht' hb (div_mul_cancel₀ q h.ht.ne') hf hg hh
  have h₄ := Maj.bs (Maj.bs h₁ h₂) h₃
  let b := bstar q u
  have ident :
      (q/t+E3 y q+E4 y q*t+E5 y q*t^2+E6 y q*t^3) -
      (b+E3 y q+E4 y q*(q/b)+E5 y q*(q/b)^2+E6 y q*(q/b)^3) -
      ((E4 y q*t+E5 y q*t^2+E6 y q*t^3) -
        (E4 y q*(q/b)+E5 y q*(q/b)^2+E6 y q*(q/b)^3)) = q/t-b := by ring
  unfold b at ident
  rw [ident] at h₄
  refine ⟨hl,hr,?_⟩
  have hq₃ := pow_nonneg h.hq 3
  linarith only [h₄,hq₃]

theorem root_estimate {d : ℕ} {z w : ℚ} (hd : 4 ≤ d) (hz : 0 < z)
    (hzt : 500*(d:ℚ)^2*z ≤ 1) (hw : 1 ≤ w) (hb : w ≤ (d:ℚ)^2/2-2)
    (he : gap z (z+2*((d:ℚ)^2+2+w)/3*z^2) d = 0) :
    let q := w/(d:ℚ)^2
    let B := w/(((d:ℚ)^2)^2*z)
    13/50 ≤ B ∧ B ≤ 27/100 ∧ |B-bstar q (1/w)| ≤ q^3/50 := by
  have hd4 : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℚ) < d := by linarith
  have hw0 : 0 < w := by linarith
  have h := scale_enclosure hd hz hzt hw0.le hb
  rw [he,mul_zero,zero_div] at h
  have hu : 1/w ≤ 1 := (div_le_iff₀ hw0).mpr (by linarith)
  have heq : ((1:ℚ)/(d:ℚ))^2 = w/(d:ℚ)^2*(1/w) := by field_simp
  have hres := h.inverse (by positivity) hu heq
  rw [show w/(d:ℚ)^2/((d:ℚ)^2*z) = w/(((d:ℚ)^2)^2*z) by field_simp] at hres
  exact hres

end PascalExpansion

namespace PascalExpansion

private theorem cast_distance (a b : ℕ) :
    (Nat.dist a b : ℚ) = |(a:ℚ)-b| := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr
      (show (a:ℚ) ≤ b by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr
      (show (b:ℚ) ≤ a by exact_mod_cast h))]

/-- The cubic term is positive at w=1 and negative at every integer w≥2.
    Neither sign can be changed by the error term. -/
private theorem separated {N U M δ : ℚ} (hm : 0 < M) (hu : 0 ≤ U)
    (hd : U=1 ∨ U ≤ 1/2) (he : |δ| ≤ M/50)
    (hid : N = 2940*M*(-8565/30184+50*U/147) + 2940*δ) :
    0 < |N| ∧ |N| ≤ 900*M := by
  obtain ⟨hl,hr⟩ := abs_le.mp he
  have hu' : U ≤ 1 := by rcases hd with h|h <;> linarith
  have hm₁ := mul_nonneg hm.le hu
  have hm₂ := mul_le_mul_of_nonneg_left hu' hm.le
  have hn : N ≠ 0 := by
    rcases hd with h|h
    · rw [h] at hid
      exact ne_of_gt (show 0 < N by linarith only [hl,hid,hm])
    · exact ne_of_lt (show N < 0 by
        linarith only [hr,hid,hm,mul_le_mul_of_nonneg_left h hm.le])
  refine ⟨abs_pos.mpr hn,abs_le.mpr ?_⟩
  constructor <;> linarith only [hm,hm₁,hm₂,hl,hr,hid]

private theorem defect_identity {D W R X : ℚ} (hD : 0 < D) (hW : 0 < W)
    (hc : 3*X = 3*R+2*(D+2+W)) :
    ((2940*W*X+3920*D) - (784*D^2+1540*D*W+475*W^2+1820*W+3136))*D =
      2940*W^3*(-8565/30184+50*(1/W)/147) +
        2940*(D^3*(W*R/D^2-bstar (W/D) (1/W))) := by
  rw [show X = R+2*(D+2+W)/3 by linarith only [hc]]
  unfold bstar
  field_simp
  ring

private theorem defect_bound {D W R X : ℚ} (hD : 0 < D) (hW : 0 < W)
    (hd : W = 1 ∨ 2 ≤ W) (hc : 3*X = 3*R+2*(D+2+W))
    (he : |W*R/D^2-bstar (W/D) (1/W)| ≤ (W/D)^3/50) :
    let e := |(2940*W*X+3920*D) - (784*D^2+1540*D*W+475*W^2+1820*W+3136)|
    0 < e*D ∧ e*D ≤ 900*W^3 := by
  have hu : 1/W=1 ∨ 1/W ≤ 1/2 := by
    rcases hd with h|h
    · left; rw [h,div_one]
    · right; exact (div_le_iff₀ hW).mpr (by linarith)
  have hδ : |D^3*(W*R/D^2-bstar (W/D) (1/W))| ≤ W^3/50 := by
    rw [abs_mul,abs_of_pos (show 0 < D^3 by positivity)]
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ D^3 by positivity)
    rw [show D^3*((W/D)^3/50) = W^3/50 by field_simp] at h
    exact h
  have h := separated (by positivity) (by positivity) hu hδ (defect_identity hD hW hc)
  rw [abs_mul,abs_of_pos hD] at h
  exact h

theorem finish_bounds {r d w x : ℕ} (hd : 4 ≤ d) (hr : 500*d^2 ≤ r)
    (hw : 1 ≤ w) (hb : (w:ℚ) ≤ (d:ℚ)^2/2-2)
    (hc : 3*x^2 = 3*r+2*(d^2+2+w))
    (hg : gap (1/(r:ℚ)) (((x:ℚ)*(1/(r:ℚ)))^2) d = 0) :
    10*r*w ≤ 3*(d^2)^2 ∧
      (let e := Nat.dist (2940*w*x^2+3920*d^2)
        (784*(d^2)^2+1540*d^2*w+475*w^2+1820*w+3136)
       0 < e ∧ e*d^2 ≤ 900*w^3) := by
  have hd₀ : 0 < d := by omega
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hdq : (0:ℚ) < d := by exact_mod_cast hd₀
  have hrq : (0:ℚ) < r := by exact_mod_cast hr₀
  have hwq : (1:ℚ) ≤ w := by exact_mod_cast hw
  have hr' : 500*(d:ℚ)^2 ≤ r := by exact_mod_cast hr
  have ht : 500*(d:ℚ)^2*(1/(r:ℚ)) ≤ 1 := by
    rw [← div_eq_mul_one_div]
    exact (div_le_iff₀ hrq).mpr (by linarith)
  have hc' : 3*(x:ℚ)^2=3*r+2*((d:ℚ)^2+2+w) := by exact_mod_cast hc
  have hv : ((x:ℚ)*(1/(r:ℚ)))^2 =
      1/(r:ℚ)+2*((d:ℚ)^2+2+w)/3*(1/(r:ℚ))^2 := by
    field_simp
    linarith only [hc']
  rw [hv] at hg
  have he := root_estimate hd (by positivity) ht hwq hb hg
  dsimp only at he
  rw [show (w:ℚ)/(((d:ℚ)^2)^2*(1/(r:ℚ))) = (w:ℚ)*r/((d:ℚ)^2)^2 by field_simp] at he
  constructor
  · have h : 10*(r:ℚ)*w ≤ 3*((d:ℚ)^2)^2 := by
      have hh := (div_le_iff₀ (show 0 < ((d:ℚ)^2)^2 by positivity)).mp he.2.1
      linarith only [hh,show 0 ≤ ((d:ℚ)^2)^2 by positivity]
    exact_mod_cast h
  · let A := 2940*w*x^2+3920*d^2
    let Z := 784*(d^2)^2+1540*d^2*w+475*w^2+1820*w+3136
    have hu : (w:ℚ) = 1 ∨ (2:ℚ) ≤ w := by
      rcases (show w=1 ∨ 2 ≤ w by omega) with h|h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have hh : 0 < (Nat.dist A Z : ℚ)*(d:ℚ)^2 ∧
        (Nat.dist A Z : ℚ)*(d:ℚ)^2 ≤ 900*(w:ℚ)^3 := by
      rw [cast_distance]
      unfold A Z
      push_cast
      exact defect_bound (by positivity) (by linarith) hu hc' he.2.2
    have hn : 0 < Nat.dist A Z*d^2 ∧ Nat.dist A Z*d^2 ≤ 900*w^3 := by exact_mod_cast hh
    exact ⟨Nat.pos_of_mul_pos_right hn.1,hn.2⟩

end PascalExpansion

namespace PascalExpansion

lemma trap {r d x : ℕ} {z : ℚ} (hd : 4 ≤ d) (hr : 500*d^2 ≤ r)
    (hx : x ≤ r) (hz : 0 < z) (he : (r : ℚ)*z = 1)
    (hg : gap z (((x:ℚ)*z)^2) d = 0) :
    x^2 < r+d^2 ∧ 3*r+2*(d^2+2) < 3*x^2 := by
  have hd' : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hr' : 500*(d:ℚ)^2 ≤ r := by exact_mod_cast hr
  have small : 500*(d:ℚ)^2*z ≤ 1 := (mul_le_mul_of_nonneg_right hr' hz.le).trans_eq he
  have mx : 2*(d:ℚ)*z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 2*(d:ℚ) ≤ 500*(d:ℚ)^2) hz.le).trans small
  have xz : (x:ℚ)*z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (x:ℚ) ≤ r by exact_mod_cast hx) hz.le).trans_eq he
  have v1 : ((x:ℚ)*z)^2 ≤ 1 := by nlinarith [show 0 ≤ (x:ℚ)*z by positivity]
  have up : ((x:ℚ)*z)^2 < z+(d:ℚ)^2*z^2 := by
    by_contra! bad
    have h := gap_mono hz.le (by positivity) bad v1 mx
    rw [hg] at h
    exact (gap_right hd hz small).not_ge h
  have R1 : z+(d:ℚ)^2*z^2 ≤ 1 := by
    have a : z ≤ 1/500 := by
      have b := mul_le_mul_of_nonneg_right (show 1 ≤ (d:ℚ)^2 by nlinarith) hz.le
      linarith
    linarith [mul_le_mul_of_nonneg_right small hz.le]
  have L1 : z+2*((d:ℚ)^2+2)/3*z^2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 2*((d:ℚ)^2+2)/3 ≤ (d:ℚ)^2 by nlinarith)
      (sq_nonneg z)
    linarith
  have lo : z+2*((d:ℚ)^2+2)/3*z^2 < ((x:ℚ)*z)^2 := by
    by_contra! bad
    have h := gap_mono hz.le (sq_nonneg _) bad L1 mx
    rw [hg] at h
    exact (gap_left hd hz small).not_ge h
  have rz : (r:ℚ)*z^2 = z := by rw [sq,← mul_assoc,he,one_mul]
  have xx : (x:ℚ)^2 < r+(d:ℚ)^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg z)
    linarith only [up,rz]
  have xx' : 3*(r:ℚ)+2*((d:ℚ)^2+2) < 3*(x:ℚ)^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg z)
    linarith only [lo,rz]
  exact ⟨by exact_mod_cast xx, by exact_mod_cast xx'⟩

lemma defect {j d x : ℕ} (h : x^2 < 2*j+x+d^2)
    (hl : 3*(2*j+x)+2*(d^2+2) < 3*x^2) :
    ∃ w : ℕ, 1 ≤ w ∧ (w:ℚ) ≤ (d:ℚ)^2/2-2 ∧
      3*x^2 = 3*(2*j+x)+2*(d^2+2+w) := by
  have hp : x^2 % 2 = x % 2 := by
    rw [sq, Nat.mul_mod]
    have := Nat.mod_two_eq_zero_or_one x
    rcases this with e|e <;> rw [e]
  let w := (3*x^2-(3*(2*j+x)+2*(d^2+2)))/2
  have he : 3*x^2 = 3*(2*j+x)+2*(d^2+2+w) := by unfold w; omega
  have hb : 2*w+4 ≤ d^2 := by omega
  have hf : 2*(w:ℚ)+4 ≤ (d:ℚ)^2 := by exact_mod_cast hb
  exact ⟨w,by omega,by linarith,he⟩

end PascalExpansion

namespace PascalExpansion

open OMA.R_oeis_a062730_R2_H1_R2

theorem complete : H2 := by
  intro j d x hd hj hx hr choose_eq
  have hr0 : 0 < 2*j+x := by omega
  have hq : (0:ℚ) < ↑(2*j+x : ℕ) := by exact_mod_cast hr0
  have hz : (0:ℚ) < 1/↑(2*j+x : ℕ) := by positivity
  have he : (↑(2*j+x : ℕ):ℚ)*(1/↑(2*j+x : ℕ)) = 1 := by field_simp
  have hg := gap_zero hj he choose_eq
  obtain ⟨h,hl⟩ := trap hd hr (by omega : x ≤ 2*j+x) hz he hg
  obtain ⟨w,hw,hb,hc⟩ := defect h hl
  exact ⟨h.le,w,hw,finish_bounds hd hr hw hb hc hg⟩

end PascalExpansion

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R2.H2 := PascalExpansion.complete
