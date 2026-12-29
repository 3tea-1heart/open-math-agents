import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H2.R1.H1.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1_H1_R1

open Mathoverflow75792
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1 hiding H1 H2
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1 hiding H1 H2

/-
We first prove n ≥ 751 using only divisibility, the offset budget and
the equation. If Q divides y*w and Q divides B*y, put y*B=Q*Y.
Writing N=Q*T+R and c+r*w=R+Q*L gives

             Y*(R+Q*L)+B*r*L = c*Y + r*B*T.

For each short interval of L, multiply this identity by a carefully
chosen integer and reduce modulo Q. The two sides are forced into
disjoint subintervals. The kernel checks the multipliers. No assertion
about convergence of their search is needed.

For arbitrary n use P=3^(n/27). If x+1+r*w is at least P, then w is
large compared with x+1. Hence the first offset is read from 2^n
modulo w. If P divides y as well, the quotient gives the second
offset. Otherwise a long block of ternary zeros is forced. Similar
zero blocks occur for a small total offset. Three further certificates
exclude both exceptional configurations through 10989.
-/

/-- Two divisions recover the whole candidate from n and w. -/
def H1 : Prop :=
  ∀ n w : ℕ, 751 ≤ n → n%2=1 → 2 ≤ w →
    let m := n/27
    let x := 2^n%w-1
    let r := (2^n/w)%3^m
    let y := (2^n/w)/3^m*3^m
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    let C := complexity x+complexity r+complexity y+complexity w
    0 < x → 0 < r → (x+1)*3^((Nat.sqrt n-4)/3) < w →
    3^m ≤ x+1+r*w → 3*m ≤ complexity y →
    730 ≤ r+y → x^17 < (r+y)*w → r^14 < y →
    (∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y) →
    2^(127*(complexity r+complexity y)) < (r+y)^256 →
    complexity (2^n-1)=C → complexity (r+y)=complexity r+complexity y →
    14*complexity r < complexity y → 485*(A+1) ≤ 52*n+7 →
    700*2^n ≤ 701*(y*w) → 3^k ∣ y*w →
    (∀ j : ℕ, j < n → (x+1+r*w)%3^k ≠ 2^j%3^k) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ x+1+r*w) →
    (∀ j : ℕ, x+1=2^j → (2^n%3^k)*3^k ≤ (x+1)*3^k + r*(3*n)*(2^n)) →
    2*n ≤ C + Nat.sqrt n

/-- A small total offset is the exact low ternary digit block.
The following block is zero up to the cost-dependent exponent k. -/
def H2 : Prop :=
  ∀ n w r : ℕ, 10991 ≤ n → n%2=1 → 2 ≤ w → 0 < r →
    let m := n/27
    let R := 2^n%3^m
    let x := R-1-r*w
    let y := (2^n-R)/w
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    let t := k+1-m
    let C := complexity x+complexity r+complexity y+complexity w
    1+r*w < R → w ∣ 2^n-R → 2^n%3^k=R → 2^n%3^(n/26+1)=R →
    3^t ∣ y → 3*t ≤ complexity y →
    730 ≤ r+y → x^17 < (r+y)*w → r^14 < y →
    (∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y) →
    2^(127*(complexity r+complexity y)) < (r+y)^256 →
    complexity (2^n-1)=C → complexity (r+y)=complexity r+complexity y →
    14*complexity r < complexity y → 485*(A+1) ≤ 52*n+7 →
    700*2^n ≤ 701*(y*w) → 3^k ∣ y*w →
    (∀ j : ℕ, j < n → (x+1+r*w)%3^k ≠ 2^j%3^k) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ x+1+r*w) →
    (∀ j : ℕ, x+1=2^j → (2^n%3^k)*3^k ≤ (x+1)*3^k + r*(3*n)*(2^n)) →
    2*n ≤ C + Nat.sqrt n

/-- The large total offset with missing ternary digits in y.
Here the high power must occur in w, forcing an even smaller residue. -/
def H3 : Prop :=
  ∀ n w r : ℕ, 10991 ≤ n → n%2=1 → 2 ≤ w → 0 < r →
    let m := n/27
    let x := 2^n%w-1
    let y := 2^n/w-r
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    let t := k+1-m
    let C := complexity x+complexity r+complexity y+complexity w
    0 < x → r < 3^m → (x+1)*3^((Nat.sqrt n-4)/3) < w →
    3^m ≤ x+1+r*w → ¬3^m ∣ y → 3^t ∣ w → 3*t ≤ complexity w →
    n < 702*t → 2^n%3^t=x+1 → (x+1)^14 < 3^t →
    (∀ j : ℕ, j < n → x+1 ≠ 2^j%3^t) →
    730 ≤ r+y → x^17 < (r+y)*w → r^14 < y →
    (∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y) →
    2^(127*(complexity r+complexity y)) < (r+y)^256 →
    complexity (2^n-1)=C → complexity (r+y)=complexity r+complexity y →
    14*complexity r < complexity y → 485*(A+1) ≤ 52*n+7 →
    700*2^n ≤ 701*(y*w) → 3^k ∣ y*w →
    (∀ j : ℕ, j < n → (x+1+r*w)%3^k ≠ 2^j%3^k) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ x+1+r*w) →
    (∀ j : ℕ, x+1=2^j → (2^n%3^k)*3^k ≤ (x+1)*3^k + r*(3*n)*(2^n)) →
    2*n ≤ C + Nat.sqrt n

lemma digits {N c r y w Q B : ℕ} (he : c+(r+y)*w=N) (hy : 0<y)
    (hq : 0<Q) (hb : 0<B) (hd : Q ∣ y*w) (hyb : Q ∣ B*y) :
    ∃ Y L : ℕ, 0 < Y ∧ B*y=Q*Y ∧ c+r*w=N%Q + Q*L ∧
      Y*w+B*L=B*(N/Q) := by
  obtain ⟨Y,hY⟩ := hyb
  obtain ⟨z,hz⟩ := hd
  have ht : N=c+r*w+Q*z := by rw [← he, ← hz]; ring
  have hu : (c+r*w)%Q=N%Q := by rw [ht,Nat.add_mul_mod_self_left]
  let L := (c+r*w)/Q
  have hl : c+r*w=N%Q+Q*L := by rw [← hu]; exact (Nat.mod_add_div _ _).symm
  have hv : L+z=N/Q := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [mul_add]
    have hf := Nat.mod_add_div N Q
    omega
  have hh : Y*w=B*z := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [← mul_assoc, ← hY, mul_assoc, hz]
    ring
  refine ⟨Y,L,?_,hY,hl,?_⟩
  · exact Nat.pos_of_dvd_of_pos (show Y ∣ B*y from ⟨Q,by rw [hY,mul_comm]⟩)
      (Nat.mul_pos hb hy)
  rw [hh, ← hv, mul_add, add_comm]

lemma balance {c r w Q B Y L T R : ℕ} (h : c+r*w=R+Q*L)
    (h' : Y*w+B*L=B*T) :
    Y*(R+Q*L)+B*r*L=c*Y+r*B*T := by
  rw [← h, mul_assoc r B T, ← h']
  ring

lemma separation {c r w Q B Y L T R X U D H a : ℕ} (h : c+r*w=R+Q*L)
    (h' : Y*w+B*L=B*T) (hx : c ≤ X) (hr : 0 < r) (hr' : r ≤ U)
    (hd : Y ≤ r*D) (hl : L ≤ H) (hs : D*(a*R%Q) + a*B*H < a*(B*T)%Q ∧
      U*(a*X*D + a*(B*T)%Q) < Q) : False := by
  let s := a*R%Q
  let v := a*(B*T)%Q
  have e : Y*s+r*(a*B*L) ≡ a*c*Y+r*v [MOD Q] := by
    have e1 := ((Nat.mod_modEq (a*R) Q).mul_left Y).add_right (r*(a*B*L))
    have e2 := ((Nat.mod_modEq (a*(B*T)) Q).mul_left r).add_left (a*c*Y)
    apply e1.trans
    apply Nat.ModEq.trans _ e2.symm
    have eq : Y*(a*R)+r*(a*B*L)+Q*(a*Y*L)=a*c*Y+r*(a*(B*T)) := by
      calc
        _ = a*(Y*(R+Q*L)+B*r*L) := by ring
        _ = _ := by rw [balance h h']; ring
    rw [← eq]
    exact Nat.modEq_iff_dvd' (Nat.le_add_right _ _) |>.mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)
  have eu : a*c*Y+r*v < Q := by
    calc
      _ ≤ a*X*(r*D)+r*v := Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hd) _
      _ = r*(a*X*D+v) := by ring
      _ ≤ U*(a*X*D+v) := Nat.mul_le_mul_right _ hr'
      _ < _ := hs.2
  have el : Y*s+r*(a*B*L) < a*c*Y+r*v := by
    calc
      _ ≤ r*D*s+r*(a*B*H) := Nat.add_le_add (Nat.mul_le_mul_right _ hd)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
      _ = r*(D*s+a*B*H) := by ring
      _ < r*v := Nat.mul_lt_mul_of_pos_left hs.1 hr
      _ ≤ _ := Nat.le_add_left _ _
  rw [Nat.ModEq, Nat.mod_eq_of_lt eu, Nat.mod_eq_of_lt (el.trans eu)] at e
  exact el.ne e

lemma digit_bounds {c r w Q B Y L T R X U j : ℕ} (h : c+r*w=R+Q*L)
    (h' : Y*w+B*L=B*T) (hy : 0 < Y) (hx : c ≤ X) (hr : 0 < r) (hr' : r ≤ U)
    (hq : 0 < Q) (hg : X < R) (hj : j ≤ L) :
    R ≤ X+U*(B*T) ∧ L ≤ (X+U*(B*T))/Q ∧
    Y ≤ r*(B*T/(R-X+Q*j)+1) := by
  have hw := (Nat.le_mul_of_pos_left w hy).trans (show Y*w ≤ B*T by omega)
  have h0 := Nat.add_le_add hx (Nat.mul_le_mul hr' hw)
  have h1 : R-X+Q*j+c ≤ c+r*w := by
    have := Nat.mul_le_mul_left Q hj
    omega
  refine ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr ?_, ?_⟩
  · rw [mul_comm]
    omega
  have h2 : Y*(R-X+Q*j) ≤ r*(B*T) := by
    calc
      _ ≤ Y*(r*w) := Nat.mul_le_mul_left _ (by omega)
      _ = r*(Y*w) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have h3 : 0 < R-X+Q*j := by omega
  apply le_of_lt
  apply Nat.lt_of_mul_lt_mul_right (a:=R-X+Q*j)
  apply h2.trans_lt
  rw [mul_assoc r,mul_comm _ (R-X+Q*j)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ _ h3) hr

lemma shifted_split {N c r y w k d : ℕ} (he : c+(r+y)*w=N) (hk : d ≤ k)
    (hd : 3^k ∣ y*w) (hz : c < N%3^(d+1)) : 3^k ∣ 3^d*y := by
  have hd' : 3^(k-d+d) ∣ y*w := by rwa [Nat.sub_add_cancel hk]
  rcases power_split hd' with h|h
  · rw [show k=d+(k-d) by omega,pow_add]
    exact Nat.mul_dvd_mul_left _ h
  have hu : 3^(d+1) ∣ (r+y)*w := dvd_mul_of_dvd_right h _
  rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hu,Nat.add_zero,Nat.mod_mod] at hz
  exact (not_lt.mpr (Nat.mod_le _ _)) hz |>.elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem finite_barrier {n x r y w a b : ℕ} (hn : 421 ≤ n) (ho : n%2=1)
    (hx : Reachable x a) (hr : Reachable r b) (hy : 0 < y) (he : x+1+(r+y)*w=2^n)
    (hb : 485*(a+b+Nat.sqrt n+1) ≤ 52*n+7)
    (hd : 3^(max ((128*(a+b+Nat.sqrt n)+125)/22)
      ((n+126*(a+b+Nat.sqrt n)+125)/26)+1) ∣ y*w) : 751 ≤ n := by
  by_contra! hl
  let level (m j : ℕ) : ℕ :=
    let A := j+Nat.sqrt m
    max ((128*A+125)/22) ((m+126*A+125)/26)+1
  let multiples (Q B T X U D H s a : ℕ) :=
    Nat.rec (motive:=fun _ => ℕ) 0 (fun i rest =>
      let b := (i+1)*a
      let v := b*(B*T)%Q
      if D*(i+1)*s + b*B*H < v ∧ U*(b*X*D + v) < Q then b else rest)
      (if X=0 then 1 else 12)
  let seek (Q R B T X U D H : ℕ) :=
    Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ => 0)
      (fun _ rest z s p a =>
        let j := if D*s < Q then multiples Q B T X U D H s a else 0
        if j ≠ 0 then j else
        let t := z%s
        let b := p+(z/s)*a
        rest t (s%t) b (a+(s/t)*b)) 90 Q R 0 1
  let splitDepth (N X : ℕ) :=
    Nat.rec (motive:=fun _ => ℕ → ℕ) id (fun _ rest d =>
      if X < N%3^(d+1) then d else rest (d+1)) 25 0
  let box (Q R B T X U j H : ℕ) : Prop :=
    let D := B*T/(R-X+Q*j)+1
    let a := seek Q R B T X U D H
    D*(a*R%Q) + a*B*H < a*(B*T)%Q ∧ U*(a*X*D + a*(B*T)%Q) < Q
  let cover (Q R B T X U : ℕ) : Prop :=
    let Z := (X+U*(B*T))/Q
    let M := Nat.sqrt Z
    let P := Nat.sqrt M
    let W := Z/(P+1)
    X+U*(B*T) < R ∨ box Q R B T X U 0 Z ∨
      (box Q R B T X U 0 M ∧ box Q R B T X U (M+1) Z) ∨
      (box Q R B T X U 0 P ∧ box Q R B T X U (P+1) M ∧
       box Q R B T X U (M+1) W ∧ box Q R B T X U (W+1) Z)
  let excludes (N k X U : ℕ) : Prop :=
    let d := splitDepth N X
    let Q := 3^k
    d ≤ k ∧ X < N%3^(d+1) ∧ X < N%Q ∧ cover Q (N%Q) (3^d) (N/Q) X U

  have cover_forbids {c r w Q B Y L T R X U : ℕ} (h : c+r*w=R+Q*L)
      (h' : Y*w+B*L=B*T) (hy : 0 < Y) (hx : c ≤ X) (hr : 0 < r) (hr' : r ≤ U)
      (hq : 0 < Q) (hg : X < R) (ht : cover Q R B T X U) : False := by
    have avoid : ∀ j H : ℕ, j ≤ L → L ≤ H → box Q R B T X U j H → False := by
      intro j H hj hH hs
      have hd := (digit_bounds h h' hy hx hr hr' hq hg hj).2.2
      exact separation (a:=seek Q R B T X U (B*T/(R-X+Q*j)+1) H) h h' hx hr hr' hd hH hs
    obtain ⟨hR,hL,_⟩ := digit_bounds h h' hy hx hr hr' hq hg (Nat.zero_le _)
    let M := Nat.sqrt ((X+U*(B*T))/Q)
    let P := Nat.sqrt M
    let W := ((X+U*(B*T))/Q)/(P+1)
    rcases ht with h0|h1|⟨h2,h3⟩|⟨h4,h5,h6,h7⟩
    · exact h0.not_ge hR
    · exact avoid _ _ (Nat.zero_le _) hL h1
    · rcases le_or_gt L M with hl|hl
      · exact avoid _ _ (Nat.zero_le _) hl h2
      exact avoid _ _ hl hL h3
    rcases le_or_gt L P with hp|hp
    · exact avoid _ _ (Nat.zero_le _) hp h4
    rcases le_or_gt L M with hm|hm
    · exact avoid _ _ hp hm h5
    rcases le_or_gt L W with hw|hw
    · exact avoid _ _ hm hw h6
    exact avoid _ _ hw hL h7

  have exclusion {N c r y w k X U : ℕ} (he : c+(r+y)*w=N) (hy : 0 < y)
      (hx : c ≤ X) (hr : 0 < r) (hr' : r ≤ U) (hd : 3^k ∣ y*w)
      (ht : excludes N k X U) : False := by
    obtain ⟨hk,hz,hg,hc⟩ := ht
    have hb := shifted_split he hk hd (hx.trans_lt hz)
    obtain ⟨Y,L,hY,_,h,h'⟩ := digits he hy (by positivity) (by positivity) hd hb
    exact cover_forbids h h' hY hx hr hr' (by positivity) hg hc

  have level_le {n i j : ℕ} (h : i ≤ j) : level n i ≤ level n j := by
    dsimp only [level]
    omega

  have bound_offsets {x a m : ℕ} (hx : Reachable x a) (h : 3^a < (m+1)^3) : x ≤ m := by
    have hh := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp ((cube_bound hx).trans_lt h)
    omega

  have table2x2 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n-2) (level n 2) 0 1 := by decide +kernel

  have table3x2 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n-2) (level n 3) 0 2 := by decide +kernel

  have table3x3 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n-3) (level n 3) 0 2 := by decide +kernel

  have table4x2 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n-2) (level n 4) 0 3 := by decide +kernel

  have table4x3 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n-3) (level n 4) 0 3 := by decide +kernel

  have table4x4 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n-4) (level n 4) 0 3 := by decide +kernel

  have table5x0 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n) (level n 5) 5 4 := by decide +kernel

  have table6x0 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n) (level n 6) 10 9 := by decide +kernel

  have table8x0 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n) (level n 8) 28 27 := by decide +kernel

  have table11x0 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n) (level n 11) 82 81 := by decide +kernel

  have table14x0 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n) (level n 14) 2188 2187 := by decide +kernel

  have table23x0 : ∀ i : Fin 165,
      let n := 421+2*i.val
      excludes (2^n) (level n 23) 387420490 387420489 := by decide +kernel

  let i : Fin 165 := ⟨(n-421)/2,by omega⟩
  have hi : 421+2*i.val=n := by dsimp only [i]; omega
  obtain ⟨_,_,hx1,ha⟩ := hx.dec
  obtain ⟨_,_,hr1,hb1⟩ := hr.dec
  have hp : 0<r := by omega
  have hd' : ∀ j, j ≤ a+b → 3^(level n j) ∣ y*w :=
    fun j hj => (pow_dvd_pow _ (level_le hj)).trans hd
  have short : ∀ t m, a+b ≤ t+1 → 3^t < (m+1)^3 → x ≤ m ∧ r ≤ m := by
    intro t m h h3
    exact ⟨bound_offsets hx ((Nat.pow_le_pow_right (by decide) (by omega : a ≤ t)).trans_lt h3),
      bound_offsets hr ((Nat.pow_le_pow_right (by decide) (by omega : b ≤ t)).trans_lt h3)⟩
  have exactTest : ∀ j c U, j ≤ a+b → x+1=c → r ≤ U →
      excludes (2^(421+2*i.val)-c) (level (421+2*i.val) j) 0 U → False := by
    intro j c U hj hc hu ht
    rw [hi] at ht
    exact exclusion (c:=0) (w:=w) (y:=y) (by omega) hy le_rfl hp hu (hd' j hj) ht
  have broadTest : ∀ j X U, j ≤ a+b → x+1 ≤ X → r ≤ U →
      excludes (2^(421+2*i.val)) (level (421+2*i.val) j) X U → False := by
    intro j X U hj hc hu ht
    rw [hi] at ht
    exact exclusion he hy hc hp hu (hd' j hj) ht
  by_cases h : a+b ≤ 2
  · obtain ⟨hx',hr'⟩ := short 1 1 h (by decide)
    exact exactTest 2 2 1 (by omega) (by omega) hr' (table2x2 i)
  by_cases h : a+b ≤ 3
  · obtain ⟨hx',hr'⟩ := short 2 2 h (by decide)
    by_cases hc : x+1=2
    · exact exactTest 3 2 2 (by omega) hc hr' (table3x2 i)
    exact exactTest 3 3 2 (by omega) (by omega) hr' (table3x3 i)
  by_cases h : a+b ≤ 4
  · obtain ⟨hx',hr'⟩ := short 3 3 h (by decide)
    by_cases hc : x+1=2
    · exact exactTest 4 2 3 (by omega) hc hr' (table4x2 i)
    by_cases hc : x+1=3
    · exact exactTest 4 3 3 (by omega) hc hr' (table4x3 i)
    exact exactTest 4 4 3 (by omega) (by omega) hr' (table4x4 i)
  by_cases h : a+b ≤ 5
  · obtain ⟨hx',hr'⟩ := short 4 4 h (by decide +kernel)
    exact broadTest 5 5 4 (by omega) (by omega) hr' (table5x0 i)
  by_cases h : a+b ≤ 7
  · obtain ⟨hx',hr'⟩ := short 6 9 h (by decide +kernel)
    exact broadTest 6 10 9 (by omega) (by omega) hr' (table6x0 i)
  by_cases h : a+b ≤ 10
  · obtain ⟨hx',hr'⟩ := short 9 27 h (by decide +kernel)
    exact broadTest 8 28 27 (by omega) (by omega) hr' (table8x0 i)
  by_cases h : a+b ≤ 13
  · obtain ⟨hx',hr'⟩ := short 12 81 h (by decide +kernel)
    exact broadTest 11 82 81 (by omega) (by omega) hr' (table11x0 i)
  by_cases h : a+b ≤ 22
  · obtain ⟨hx',hr'⟩ := short 21 2187 h (by decide +kernel)
    exact broadTest 14 2188 2187 (by omega) (by omega) hr' (table14x0 i)
  have h : a+b ≤ 55 := by
    by_cases hm : n < 676
    · have hh := Nat.sqrt_le_sqrt hn
      rw [show Nat.sqrt 421=20 by decide +kernel] at hh
      omega
    have hh := Nat.sqrt_le_sqrt (by omega : 676 ≤ n)
    rw [show Nat.sqrt 676=26 by decide +kernel] at hh
    omega
  obtain ⟨hx',hr'⟩ := short 54 387420489 h (by decide +kernel)
  exact broadTest 23 387420490 387420489 (by omega) (by omega) hr' (table23x0 i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
lemma gap751 : ∀ i : Fin 1024, 3^103 < 2^(751+2*i.val)%3^140 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
lemma gap2799 : ∀ i : Fin 2048, 3^255 < 2^(2799+2*i.val)%3^270 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
lemma gap6895 : ∀ i : Fin 2048, 3^407 < 2^(6895+2*i.val)%3^420 := by decide +kernel

lemma increment_cube {x a : ℕ} (h : Reachable x a) : (x+1)^3 ≤ 3^(a+2) := by
  obtain ⟨_,_,hx,_⟩ := h.dec
  calc
    _ ≤ (x*2)^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 3^a*3^2 := by rw [mul_pow]; exact Nat.mul_le_mul (cube_bound h) (by decide)
    _ = _ := (pow_add _ _ _).symm

lemma cutoff {n a b k : ℕ} (hn : 751 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hk : k=max ((128*(a+b+Nat.sqrt n)+125)/22) ((n+126*(a+b+Nat.sqrt n)+125)/26)+1)
    (hbud : 485*(a+b+Nat.sqrt n+1) ≤ 52*n+7) :
    let m := n/27
    let t := k+1-m
    m ≤ k ∧ 120 ≤ t ∧ n < 702*t ∧ a+b+4+3*((Nat.sqrt n-4)/3)<3*m ∧
      14*(a+2)<3*t ∧ a+2<3*m ∧ b<3*m ∧ 0 < m := by
  intro m t
  have hh := Nat.sqrt_le_sqrt hn
  rw [show Nat.sqrt 751=27 by decide +kernel] at hh
  unfold t m
  omega

lemma remote_segment {n t R D E : ℕ} (h : R ≡ 2^n [MOD 3^t]) (hr : R < 3^(n/27))
    (ht : D ≤ t) (hb : n/27 ≤ E) (hmin : 3^E < 2^n%3^D) : False := by
  have hh := Nat.ModEq.of_dvd (pow_dvd_pow _ ht) h
  have hR := hr.le.trans (Nat.pow_le_pow_right (by decide) hb)
  change R%3^D = 2^n%3^D at hh
  rw [← hh] at hmin
  exact hmin.not_ge ((Nat.mod_le _ _).trans hR)

lemma remote {n a b t R : ℕ} (hn : 751 ≤ n) (ho : n%2=1)
    (ha : 0 < a) (hb : 0 < b)
    (ht : n+126*(a+b+Nat.sqrt n)+125 < 26*(t+n/27))
    (h : R ≡ 2^n [MOD 3^t]) (hr : R < 3^(n/27)) : 10991 ≤ n := by
  by_contra! hmax
  by_cases h1 : n < 2799
  · have hh := Nat.sqrt_le_sqrt hn
    rw [show Nat.sqrt 751=27 by decide +kernel] at hh
    have hu := gap751 ⟨(n-751)/2,by omega⟩
    dsimp only at hu
    rw [show 751+2*((n-751)/2)=n by omega] at hu
    exact remote_segment h hr (by omega) (by omega) hu
  by_cases h2 : n < 6895
  · have hh := Nat.sqrt_le_sqrt (show 2799 ≤ n by omega)
    rw [show Nat.sqrt 2799=52 by decide +kernel] at hh
    have hu := gap2799 ⟨(n-2799)/2,by omega⟩
    dsimp only at hu
    rw [show 2799+2*((n-2799)/2)=n by omega] at hu
    exact remote_segment h hr (by omega) (by omega) hu
  have hh := Nat.sqrt_le_sqrt (show 6895 ≤ n by omega)
  rw [show Nat.sqrt 6895=83 by decide +kernel] at hh
  have hu := gap6895 ⟨(n-6895)/2,by omega⟩
  dsimp only at hu
  rw [show 6895+2*((n-6895)/2)=n by omega] at hu
  exact remote_segment h hr (by omega) (by omega) hu

lemma tiny_digit {R b t s : ℕ} (hr : R^3 ≤ 3^b) (hs : b*s < 3*t) :
    R^s < 3^t := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [← pow_mul, mul_comm s, pow_mul, ← pow_mul 3 t, mul_comm t]
  exact (Nat.pow_le_pow_left hr s).trans_lt
    (by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) hs)

lemma three_price {x a d : ℕ} (h : Reachable x a) (hd : 3^d ∣ x) : 3*d ≤ a := by
  obtain ⟨_,_,hx,_⟩ := h.dec
  have hh := (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < x) hd) 3).trans (cube_bound h)
  rw [← pow_mul,mul_comm d] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hh

lemma large_position {x a r b w u m : ℕ} (hx : Reachable x a) (hr : Reachable r b)
    (hg : a+b+4+3*u < 3*m) (hd : 3^m ≤ x+1+r*w) : (x+1)*3^u < w := by
  by_contra! hw
  have h1 : x+1+r*w ≤ (x+1)*(r+1)*3^u := by
    calc
      _ ≤ (x+1)*3^u+r*((x+1)*3^u) := Nat.add_le_add
        (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ hw)
      _ = _ := by ring
  have h2 := Nat.pow_le_pow_left (hd.trans h1) 3
  rw [mul_pow,mul_pow] at h2
  have h3 := h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (increment_cube hx) (increment_cube hr)))
  rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add] at h3
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h3
  omega

lemma digits_of_position {N x r y w p : ℕ} (he : x+1+(r+y)*w=N)
    (hc : x+1 < w) (hr : r < p) (hd : p ∣ y) :
    N%w=x+1 ∧ N/w=r+y ∧ (N/w)%p=r ∧ (N/w)/p*p=y := by
  have hn : N/w=r+y := Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul]; omega)
  have hr' : (N/w)%p=r := by
    rw [hn,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hr]
  refine ⟨?_,hn,hr',?_⟩
  · rw [← he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
  have hh := Nat.mod_add_div (N/w) p
  rw [hr', hn] at hh
  rw [mul_comm,hn]
  omega

lemma high_first {n t c : ℕ} (ht : 120 ≤ t) (hn : n < 702*t)
    (h : c ≡ 2^n [MOD 3^t]) : ∀ j : ℕ, j < n → c%3^t ≠ 2^j%3^t := by
  intro j hj he
  have hg : ∀ i : ℕ, 120 ≤ i → 2106*i < 3^i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => decide +kernel
    | succ i hi ih => rw [pow_succ]; omega
  have hh : 2^j ≡ 2^n [MOD 3^t] := Nat.ModEq.trans (Nat.ModEq.symm he) h
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide) hj.le)).mp hh
  have hh' := three_part hj hd
  have := hg t ht
  omega

set_option maxHeartbeats 1600000 in
lemma unbounded (one : H1) (two : H2) (three : H3) {n x r y w : ℕ}
    (hn : 751 ≤ n) (ho : n%2=1) (hx : 0 < x) (hr : 0 < r) (hw : 2 ≤ w)
    (he : x+1+(r+y)*w=2^n) :
    let A := complexity x+complexity r+Nat.sqrt n
    let k := max ((128*A+125)/22) ((n+126*A+125)/26)+1
    let C := complexity x+complexity r+complexity y+complexity w
    730 ≤ r+y → x^17 < (r+y)*w → r^14 < y →
    (∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u*v=y ∧ complexity u+complexity v=complexity y) →
    2^(127*(complexity r+complexity y)) < (r+y)^256 →
    complexity (2^n-1)=C → complexity (r+y)=complexity r+complexity y →
    14*complexity r < complexity y → 485*(A+1) ≤ 52*n+7 →
    700*2^n ≤ 701*(y*w) → 3^k ∣ y*w →
    (∀ j : ℕ, j < n → (x+1+r*w)%3^k ≠ 2^j%3^k) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ x+1+r*w) →
    (∀ j : ℕ, x+1=2^j → (2^n%3^k)*3^k ≤ (x+1)*3^k + r*(3*n)*(2^n)) →
    2*n ≤ C + Nat.sqrt n := by
  intro A k C hu hxs hrs hprod hcost hc hsum hgap hbud hnear hd hfirst hp hwin
  have hX := Reachable.complexity hx
  have hR := Reachable.complexity hr
  have hy : 0 < y := by omega
  have hY := Reachable.complexity hy
  have hw0 : 0 < w := by omega
  obtain ⟨_,_,_,ha⟩ := hX.dec
  obtain ⟨_,_,_,hb⟩ := hR.dec
  have ha' : 0 < complexity x := by omega
  have hb' : 0 < complexity r := by omega
  let m := n/27
  let t := k+1-m
  have hk : k=max ((128*(complexity x+complexity r+Nat.sqrt n)+125)/22)
      ((n+126*(complexity x+complexity r+Nat.sqrt n)+125)/26)+1 := rfl
  obtain ⟨hkm,ht,hn',hwid,h14,hcm,hrm,hm⟩ := cutoff hn ha' hb' hk hbud
  have ht' : n+126*(complexity x+complexity r+Nat.sqrt n)+125 < 26*k := by omega
  have hRlt : r < 3^m := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul,mul_comm m]
    exact (cube_bound hR).trans_lt (Nat.pow_lt_pow_right (by decide) hrm)
  have hsplit : x+1+r*w+y*w=2^n := by rw [← he]; ring
  have hlow : x+1+r*w ≡ 2^n [MOD 3^k] := by
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    rwa [← hsplit,Nat.add_sub_cancel_left]
  by_cases hs : x+1+r*w < 3^m

  · have hn11 := remote hn ho ha' hb' (by omega) hlow hs
    have hmod : ∀ j : ℕ, m ≤ j → j ≤ k → 2^n%3^j=x+1+r*w := by
      intro j hj hj'
      have hl := Nat.ModEq.of_dvd (pow_dvd_pow _ hj') hlow
      have ht0 := hs.trans_le (Nat.pow_le_pow_right (by decide) hj)
      exact Eq.trans hl.symm (Nat.mod_eq_of_lt ht0)
    have hR0 := hmod m le_rfl hkm
    have hRk := hmod k hkm le_rfl
    have hRu := hmod (n/26+1) (by unfold m; omega) (by omega)
    have hd' : 3^(t+(m-1)) ∣ y*w := by
      rwa [show t+(m-1)=k by unfold t m; omega]
    have htY : 3^t ∣ y := by
      rcases power_split hd' with h|h
      · exact h
      rw [Nat.sub_add_cancel (show 1 ≤ m from hm)] at h
      have hh := Nat.le_of_dvd hw0 h
      have := Nat.le_mul_of_pos_left w hr
      omega
    have hsub : 2^n-(x+1+r*w)=y*w := by omega
    have hdiv : w ∣ 2^n-(x+1+r*w) := by rw [hsub]; exact dvd_mul_left _ _
    have hsol := two n w r hn11 ho hw hr
    dsimp only at hsol
    rw [hR0,show x+1+r*w-1-r*w=x by omega,
      show (2^n-(x+1+r*w))/w=y by rw [hsub,Nat.mul_div_cancel _ hw0]] at hsol
    exact hsol (by omega) hdiv hRk hRu htY (three_price hY htY)
      hu hxs hrs hprod hcost hc hsum hgap hbud hnear hd hfirst hp hwin

  have hs' := le_of_not_gt hs
  have hpos := large_position hX hR hwid hs'
  have hxw : x+1 < w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hpos
  by_cases hYm : 3^m ∣ y
  · obtain ⟨he1,_,he2,he3⟩ := digits_of_position he hxw hRlt hYm
    have hsol := one n w hn ho hw
    dsimp only at hsol
    rw [he1,Nat.add_sub_cancel,he2,he3] at hsol
    exact hsol hx hr hpos hs' (three_price hY hYm)
      hu hxs hrs hprod hcost hc hsum hgap hbud hnear hd hfirst hp hwin

  have hd' : 3^(m+(k-m)) ∣ y*w := by rwa [Nat.add_sub_of_le hkm]
  have htw : 3^t ∣ w := by
    rw [show t=k-m+1 by unfold t m; omega]
    exact (power_split hd').resolve_left hYm
  have hx3 := increment_cube hX
  have hxt : (x+1)^14 < 3^t := tiny_digit hx3 (by unfold t m; omega)
  have hxlt : x+1 < 3^t := (Nat.le_self_pow (by decide : 14 ≠ 0) _).trans_lt hxt
  have hxm : x+1 < 3^m := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul,mul_comm m]
    exact hx3.trans_lt (Nat.pow_lt_pow_right (by decide) hcm)
  have hxx : x+1 ≡ 2^n [MOD 3^t] := by
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    rw [← he,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right htw _
  have hn11 := remote hn ho ha' hb' (t:=t) (by unfold t m; omega) hxx hxm
  have hhit := high_first ht hn' hxx
  rw [Nat.mod_eq_of_lt hxlt] at hhit
  have he1 : 2^n%w=x+1 := by
    rw [← he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hxw]
  have he2 : 2^n/w=r+y := Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul]; omega)
  have hsol := three n w r hn11 ho hw hr
  dsimp only at hsol
  rw [he1,Nat.add_sub_cancel,he2,Nat.add_sub_cancel_left] at hsol
  exact hsol hx hRlt hpos hs' hYm htw (three_price (Reachable.complexity hw0) htw)
    hn' (Eq.trans hxx.symm (Nat.mod_eq_of_lt hxlt)) hxt hhit
    hu hxs hrs hprod hcost hc hsum hgap hbud hnear hd hfirst hp hwin

theorem main : H1 → H2 → H3 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1.H1 := by
  intro one two three n x r y w hn ho hx hr hw hu he hxs hrs hprod hcost
    A k C hc hsum hgap hbud hnear hd hfirst hp hwin
  have hn' := finite_barrier hn ho (Reachable.complexity hx) (Reachable.complexity hr)
    (by omega : 0 < y) he hbud hd
  exact unbounded one two three hn' ho hx hr hw he hu hxs hrs hprod hcost
    hc hsum hgap hbud hnear hd hfirst hp hwin

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H2_R1_H1_R1
