import OMAReductions.R_oeis_a306471_R1_H2_R2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
# Three separate solutions in the interval 2,951..33,554,431

Credit: @retiredrats
Source: https://oeis.org/A306471
Mark w(2w+1) by a binary tree, then form the Minkowski sums
with the increasing cubic and quartic shifts. Use separate masks
for each of the three residue classes of z. Only the implication
from marked bits to actual representations is necessary here.
-/
namespace BinomialCover
open OMA.S_oeis_a306471 OMA.R_oeis_a306471_R1_H2_R2

def T (w : ℕ) := w*(2*w+1)
def X (x : ℕ) := x*(x+1)*(x+2)/6
def Y (y : ℕ) := y*(y+1)*(y+2)*(y+3)/24
def Z (z : ℕ) := z*(z+1)*(z+2)*(z+3)*(z+4)/120
def base : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun h recu a =>
    let b := a+2^h
    recu a ||| (recu b <<< (T b-T a)))
def shift (f : ℕ → ℕ) (bits : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i s => s ||| (bits <<< f i))
def M := (1 <<< 33554432)-1
def S := shift X (base 12 0) 126 &&& M
def R := shift Y S 120 &&& M
def L (r : ℕ) := shift (fun i => Z (3*i+r)) R 22
def window := ((1 <<< 33551481)-1) <<< 2951

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem checked : L 0 &&& L 1 &&& L 2 &&& window = window := by decide +kernel

theorem base_sound (h a n : ℕ) (bit : (base h a).testBit n = true) :
    ∃ w : ℕ, a ≤ w ∧ T w = T a+n := by
  induction h generalizing a n with
  | zero =>
    change ((2:ℕ)^0).testBit n = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨a,le_rfl,by omega⟩
  | succ h ih =>
    let b := a+2^h
    change (base h a ||| (base h b <<< (T b-T a))).testBit n = true at bit
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with old|⟨l,v⟩
    · exact ih a n old
    · obtain ⟨w,hw,e⟩ := ih b _ v
      have ab : a ≤ b := Nat.le_add_right _ _
      have t : T a ≤ T b := Nat.mul_le_mul ab (by omega : 2*a+1 ≤ 2*b+1)
      exact ⟨w,ab.trans hw,by omega⟩



theorem read_shift (f : ℕ → ℕ) (v k n : ℕ) (h : (shift f v k).testBit n = true) :
    ∃ i m : ℕ, v.testBit m=true ∧ m+f i=n := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at h;simp at h
  | succ k ih =>
    change (shift f v k ||| (v <<< f k)).testBit n = true at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with p|⟨l,b⟩
    · exact ih p
    · exact ⟨k,n-f k,b,by omega⟩

theorem decode (n r : ℕ) (small : r < 3) (h : (L r).testBit n = true) :
    ∃ w x y z : ℕ, z%3=r ∧ P n w x y z := by
  obtain ⟨k,b,e,g⟩ := read_shift (fun i => Z (3*i+r)) R 22 _ h
  unfold R at e
  rw [Nat.testBit_land,Bool.and_eq_true] at e
  obtain ⟨y,c,f,i⟩ := read_shift Y S 120 _ e.1
  unfold S at f
  rw [Nat.testBit_land,Bool.and_eq_true] at f
  obtain ⟨x,d,j,l⟩ := read_shift X (base 12 0) 126 _ f.1
  obtain ⟨w,_,m⟩ := base_sound 12 0 _ j
  have hx : X x = (x+2).choose 3 := by unfold X;rw [← C,Nat.mul_div_cancel_left _ (by decide)]
  have hy : Y y = (y+3).choose 4 := by unfold Y;rw [← Q,Nat.mul_div_cancel_left _ (by decide)]
  have hz (u : ℕ) : Z u = (u+4).choose 5 := by unfold Z;rw [← F,Nat.mul_div_cancel_left _ (by decide)]
  change w*(2*w+1)=0+d at m
  refine ⟨w,x,y,3*k+r,by omega,?_⟩
  unfold P
  rw [W,← hx,← hy,← hz]
  omega

theorem band (a b n : ℕ) (l : a ≤ n) (h : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

theorem cover (n r : ℕ) (a : 2950 < n) (b : n < 33554432) (c : r < 3) :
    (L r).testBit n = true := by
  have v : window.testBit n = true := band 2951 33551481 n a b
  have d : (L 0 &&& L 1 &&& L 2 &&& window).testBit n = true :=
    (congrArg (fun j => Nat.testBit j n) checked).trans v
  simp only [Nat.testBit_land,Bool.and_eq_true] at d
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact d.1.1.1
  · exact d.1.1.2
  · exact d.1.2

end BinomialCover

theorem OMA.solution : OMA.R_oeis_a306471_R1_H2_R2.H1 :=
  fun n a b r c => BinomialCover.decode n r c (BinomialCover.cover n r a b c)
