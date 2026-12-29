import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

/-! ### The claim -/

/-- The number of `b` in `B` with a `c` in `C` such that `(a,b,c)` is a solution. -/
def solCount (T : ℝ → ℝ → ℝ → Prop) (B C : Finset ℝ) (a : ℝ) : ℕ := (B.filter fun b => ∃ c ∈ C, T a b c).card

/-- The sum over `A` of `max(0, 6 + p - r)`: `r` is the number of solutions with `a`, and `p` is 1 if the shift
takes an element of `A` to `a`, otherwise 0. The subtraction is that of natural numbers. -/
def arithDefect (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : ℕ :=
  ∑ a ∈ A, (6+(if ∃ x ∈ A, Sh x a then 1 else 0)-solCount T B C a)

/-- Three sets of seven numbers; each number is in at least three solutions; each defect is at most 9. -/
structure CarrierNumbers (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : Prop where
  seven : A.card = 7 ∧ B.card = 7 ∧ C.card = 7
  three : (∀ a ∈ A, 3 ≤ solCount T B C a) ∧ (∀ b ∈ B, 3 ≤ solCount T C A b) ∧ ∀ c ∈ C, 3 ≤ solCount T A B c
  nine : arithDefect T Sh A B C ≤ 9 ∧ arithDefect T Sh B C A ≤ 9 ∧ arithDefect T Sh C A B ≤ 9

/-- The claim for `a + b + c = 0`. The shift subtracts the sum of all 21 numbers. The line of a solution passes
through the point `p` when `b - a p.1 + p.2 = 0`. At most three points are on five such lines. -/
def AddClaim : Prop := ∀ A B C : Finset ℝ, (∑ a ∈ A, a)+(∑ b ∈ B, b)+(∑ c ∈ C, c) ≠ 0 →
  CarrierNumbers (fun a b c => a+b+c = 0) (fun x y => y+((∑ a ∈ A, a)+(∑ b ∈ B, b)+∑ c ∈ C, c) = x) A B C →
  ∀ Q : Finset (ℝ × ℝ), (∀ p ∈ Q, p.1 ≠ 0 ∧ p.1 ≠ -1 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
    (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2-t.1*p.1+p.2 = 0).card) → Q.card ≤ 3

end
end OMA.S_g_gasca_maeztu_7

/-!
# The claim for `a + b + c = 0`: the tables

Three increasing lists of seven numbers. A solution of `a i + b j + c m = 0` is a cell `(i,j,m)`. Two different
solutions are not comparable. So the known solutions restrict the cells of the others, and the longest chain of cells
in a row bounds the number of solutions with one number. The kernel checks the tables.
-/
namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven

/-- Two solutions with increasing `a, b, c`: equal, or not comparable. -/
def fit (s t : ℕ × ℕ × ℕ) : Bool :=
  (Nat.beq s.1 t.1 && Nat.beq s.2.1 t.2.1 && Nat.beq s.2.2 t.2.2) ||
  !((Nat.ble s.1 t.1 && Nat.ble s.2.1 t.2.1 && Nat.ble s.2.2 t.2.2) ||
    (Nat.ble t.1 s.1 && Nat.ble t.2.1 s.2.1 && Nat.ble t.2.2 s.2.2))

def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits f n + bif f n then 2^n else 0

/-- The cells that can be solutions beside `t`, as a number with 343 bits. -/
def mask (t : ℕ × ℕ × ℕ) : ℕ := bits (fun p => fit t (p/49,p/7%7,p%7)) 343

/-- The cells `(i,j,m)` with `i ≤ x`, `j ≤ y`, `m ≤ z`, as a number. -/
def box (x y z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.div (2^(49*(x+1))-1) (2^49-1)) (Nat.div (2^(7*(y+1))-1) 127)) (2^(z+1)-1)

/-- `mask t`, in closed form. -/
def fast (t : ℕ × ℕ × ℕ) : ℕ :=
  2^343-1+2^(49*t.1+7*t.2.1+t.2.2+1)-box t.1 t.2.1 t.2.2-
    Nat.mul (box (6-t.1) (6-t.2.1) (6-t.2.2)) (2^(49*t.1+7*t.2.1+t.2.2))

def masks : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 2^343-1
  | t :: l => Nat.land (fast t) (masks l)

/-- One step of the longest chain: `s` is the set of labels of the new cell. The zeros of `v` count the chain. -/
def step (v s : ℕ) : ℕ := Nat.mod (Nat.lor (v+Nat.land v s) (Nat.land v (127-s))) 128

def bit (v k : ℕ) : ℕ := Nat.mod (Nat.shiftRight v k) 2

def zeros (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => zeros v k+(1-bit v k)

def stepOk (v s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, y => Nat.ble (x+(1-bit v (6-n))) (y+(1-bit (step v s) (6-n))) &&
      (Nat.beq (bit s (6-n)) 0 || Nat.ble (x+1) (y+(1-bit (step v s) (6-n)))) &&
      stepOk v s n (x+(1-bit v (6-n))) (y+(1-bit (step v s) (6-n)))

def upTo (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

def lab (M i j : ℕ) : ℕ := Nat.mod (Nat.shiftRight M (49*i+7*j)) 128
def row (M i : ℕ) : ℕ :=
  zeros (step (step (step (step (step (step (step 127 (lab M i 6)) (lab M i 5)) (lab M i 4)) (lab M i 3)) (lab M i 2))
    (lab M i 1)) (lab M i 0)) 7

def okRow (r : ℕ → ℕ) : Bool :=
  Nat.ble 3 (r 0) && Nat.ble 3 (r 1) && Nat.ble 3 (r 2) && Nat.ble 3 (r 3) && Nat.ble 3 (r 4) && Nat.ble 3 (r 5) &&
  Nat.ble 3 (r 6) && Nat.ble ((6-r 0)+(6-r 1)+(6-r 2)+(6-r 3)+(6-r 4)+(6-r 5)+(6-r 6)) 9

/-- The third set of positions: 6, 5, x, 1, 0. -/
def out (x : ℕ) : ℕ → ℕ
  | 0 => 6 | 1 => 5 | 2 => x | 3 => 1 | _ => 0

/-- The 27 patterns: type `q/9`, middle position `q/3%3+2`, first position `q%3`. -/
def cell (q n : ℕ) : ℕ × ℕ × ℕ :=
  match q/9 with
  | 0 => (out (q/3%3+2) n,q%3+n,2-q%3+n)
  | 1 => (2-q%3+n,out (q/3%3+2) n,q%3+n)
  | _ => (q%3+n,2-q%3+n,out (q/3%3+2) n)

def turn (r : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match r with
  | 0 => t | 1 => (t.2.1,t.2.2,t.1) | _ => (t.2.2,t.1,t.2.1)

def cells (r q : ℕ) : List (ℕ × ℕ × ℕ) :=
  [turn r (cell q 0),turn r (cell q 1),turn r (cell q 2),turn r (cell q 3),turn r (cell q 4)]
def pm (r q : ℕ) : ℕ := masks (cells r q)

/-- Two patterns can occur together, on different lines. -/
def pair (q r : ℕ) : Bool := !(Nat.beq (q/9) (r/9) && Nat.beq (q%3) (r%3)) &&
  okRow (row (Nat.land (pm 0 q) (pm 0 r))) && okRow (row (Nat.land (pm 1 q) (pm 1 r))) &&
  okRow (row (Nat.land (pm 2 q) (pm 2 r)))

def ok4 (p q r s : ℕ) : Bool :=
  okRow (row (Nat.land (Nat.land (pm 0 p) (pm 0 q)) (Nat.land (pm 0 r) (pm 0 s)))) &&
  okRow (row (Nat.land (Nat.land (pm 1 p) (pm 1 q)) (Nat.land (pm 1 r) (pm 1 s)))) &&
  okRow (row (Nat.land (Nat.land (pm 2 p) (pm 2 q)) (Nat.land (pm 2 r) (pm 2 s))))

/-- The sets of four patterns that the counts do not exclude. -/
def rest : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3,4,5,13),(4,5,12,13),(3,4,13,14),(4,12,13,14),(3,4,5,22),(3,4,13,22),(4,5,13,22),(4,12,13,22),(4,13,14,22),
    (12,13,14,22),(4,5,21,22),(4,13,21,22),(13,14,21,22),(3,4,22,23),(4,13,22,23),(12,13,22,23),(4,21,22,23),(13,21,22,23)]

def inRest (p q r s : ℕ) : Bool :=
  rest.any fun t => Nat.beq p t.1 && Nat.beq q t.2.1 && Nat.beq r t.2.2.1 && Nat.beq s t.2.2.2

abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ
def fives : List Five :=
  [(0,1,2,3,4),(0,1,2,3,5),(0,1,2,3,6),(0,1,2,4,5),(0,1,2,4,6),(0,1,2,5,6),(0,1,3,4,5),(0,1,3,4,6),(0,1,3,5,6),
    (0,1,4,5,6),(0,2,3,4,5),(0,2,3,4,6),(0,2,3,5,6),(0,2,4,5,6),(0,3,4,5,6),(1,2,3,4,5),(1,2,3,4,6),(1,2,3,5,6),
    (1,2,4,5,6),(1,3,4,5,6),(2,3,4,5,6)]

def far (x y : ℕ) : ℕ := (x+y-6)+(6-(x+y))-1

/-- A necessary condition that is quick to test. -/
def cheap (x y : Five) : Bool :=
  Nat.ble (far x.1 y.1+far x.2.1 y.2.1+far x.2.2.1 y.2.2.1+far x.2.2.2.1 y.2.2.2.1+far x.2.2.2.2 y.2.2.2.2) 9

def list5 (x y z : Five) : List (ℕ × ℕ × ℕ) :=
  [(x.1,y.1,z.1),(x.2.1,y.2.1,z.2.1),(x.2.2.1,y.2.2.1,z.2.2.1),(x.2.2.2.1,y.2.2.2.1,z.2.2.2.1),
    (x.2.2.2.2,y.2.2.2.2,z.2.2.2.2)]

def run (y : Five) : Bool :=
  Nat.beq y.2.1 (y.1+1) && Nat.beq y.2.2.1 (y.1+2) && Nat.beq y.2.2.2.1 (y.1+3) && Nat.beq y.2.2.2.2 (y.1+4)

def rev (x : Five) : Five := (x.2.2.2.2,x.2.2.2.1,x.2.2.1,x.2.1,x.1)

def isPat (x y z : Five) : Bool :=
  Nat.beq x.1 0 && Nat.beq x.2.1 1 && Nat.ble 2 x.2.2.1 && Nat.ble x.2.2.1 4 && Nat.beq x.2.2.2.1 5 &&
  Nat.beq x.2.2.2.2 6 && run y && run z && Nat.beq (y.1+z.1) 2

def upTo2 (i : ℕ) : Bool := (List.range 7).all fun j => (List.range 7).all fun m => Nat.beq (fast (i,j,m)) (mask (i,j,m))

set_option maxRecDepth 100000 in
theorem fast0 : upTo2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast1 : upTo2 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast2 : upTo2 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast3 : upTo2 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast4 : upTo2 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast5 : upTo2 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fast6 : upTo2 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem step_table : (upTo 128 fun v => upTo 128 fun s => stepOk v s 7 0 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem four_table : (upTo 27 fun s => upTo s fun r => !pair r s || upTo r fun q => !(pair q r && pair q s) ||
    upTo q fun p => !(pair p q && pair p r && pair p s) || !ok4 p q r s || inRest p q r s) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem line_table : (fives.all fun y => fives.all fun z => !cheap y z || fives.all fun x =>
    !(cheap z (rev x) && cheap (rev x) y) || isPat x y z || !(okRow (row (masks (list5 (rev x) y z))) &&
      okRow (row (masks (list5 y z (rev x)))) && okRow (row (masks (list5 z (rev x) y))))) = true := by decide +kernel
end AddSeven
end OMA.S_g_gasca_maeztu_7


/-!
# The claim for `a + b + c = 0`

`addClaim : AddClaim`. Five solutions in a line are in one of 27 patterns (`pattern`, `line`). Four lines would give one
of 18 sets of four patterns. In 12 of them the linear equations contradict the order. In the other 6 two lines of
each of two types give geometric progressions that do not exist (`clash`).
-/
namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
open Finset

theorem upTo_iff {n : ℕ} {f : ℕ → Bool} (h : upTo n f = true) {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem five_table : (upTo 7 fun p => upTo 7 fun q => !Nat.ble (p+1) q || upTo 7 fun r => !Nat.ble (q+1) r ||
    upTo 7 fun s => !Nat.ble (r+1) s || upTo 7 fun t => !Nat.ble (s+1) t || fives.any fun f => Nat.beq f.1 p &&
      Nat.beq f.2.1 q && Nat.beq f.2.2.1 r && Nat.beq f.2.2.2.1 s && Nat.beq f.2.2.2.2 t) = true := by decide +kernel

theorem mem_fives (p) (hp : p < 7) (q) (hq : q < 7) (h1 : p < q) (r) (hr : r < 7) (h2 : q < r) (s) (hs : s < 7)
    (h3 : r < s) (t) (ht : t < 7) (h4 : s < t) : (p,q,r,s,t) ∈ fives := by
  have T := upTo_iff (upTo_iff five_table hp) hq
  rw [Nat.ble_eq_true_of_le h1,Bool.not_true,Bool.false_or] at T
  have T := upTo_iff T hr
  rw [Nat.ble_eq_true_of_le h2,Bool.not_true,Bool.false_or] at T
  have T := upTo_iff T hs
  rw [Nat.ble_eq_true_of_le h3,Bool.not_true,Bool.false_or] at T
  have T := upTo_iff T ht
  rw [Nat.ble_eq_true_of_le h4,Bool.not_true,Bool.false_or] at T
  obtain ⟨f,hf,e⟩ := List.any_eq_true.mp T
  simp only [Bool.and_eq_true,Nat.beq_eq] at e
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := e
  exact hf

open scoped Classical

theorem bit_ne {v k : ℕ} : bit v k ≠ 0 ↔ v.testBit k = true := by
  have e : bit v k = v/2^k%2 := by rw [← Nat.shiftRight_eq_div_pow]; rfl
  rw [e,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]; omega

theorem bits_spec (f : ℕ → Bool) : ∀ n, bits f n < 2^n ∧ ∀ p < n, (bits f n).testBit p = f p := by
  intro n
  induction n with
  | zero => exact ⟨by simp [bits],fun p hp => absurd hp (by omega)⟩
  | succ n ih =>
    have e : bits f (n+1) = bits f n+bif f n then 2^n else 0 := rfl
    refine ⟨?_,fun p hp => ?_⟩
    · rw [e,pow_succ]; have := ih.1; cases f n <;> simp <;> omega
    · rcases (Nat.lt_succ_iff_lt_or_eq.mp hp) with hp | rfl
      · rw [e]; cases h : f n
        · simpa using ih.2 p hp
        · rw [cond_true,add_comm,Nat.testBit_two_pow_add_gt hp]; exact ih.2 p hp
      · rw [e]; cases h : f p
        · simpa using Nat.testBit_lt_two_pow ih.1
        · rw [cond_true,add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ih.1]; rfl

theorem fast_eq {t : ℕ × ℕ × ℕ} (h : t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7) : fast t = mask t := by
  obtain ⟨i,j,m⟩ := t
  obtain ⟨hi,hj,hm⟩ := h
  have k : upTo2 i = true := by
    simp only at hi
    interval_cases i
    exacts [fast0,fast1,fast2,fast3,fast4,fast5,fast6]
  exact Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp k j (List.mem_range.mpr hj)) m (List.mem_range.mpr hm))

theorem masks_spec {l : List (ℕ × ℕ × ℕ)} {i j m : ℕ} (hi : i < 7) (hj : j < 7) (hm : m < 7)
    (b : ∀ t ∈ l, t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7) (h : ∀ t ∈ l, fit t (i,j,m) = true) : (masks l).testBit (49*i+7*j+m) = true := by
  have hp : 49*i+7*j+m < 343 := by omega
  induction l with
  | nil => change (2^343-1).testBit _ = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hp
  | cons t l ih =>
    change (fast t &&& masks l).testBit _ = true
    rw [Nat.testBit_land,ih (fun t ht => b t (by simp [ht])) fun t ht => h t (by simp [ht]),Bool.and_true,
      fast_eq (b t (by simp))]
    refine ((bits_spec _ 343).2 _ hp).trans ?_
    have e : ((49*i+7*j+m)/49,(49*i+7*j+m)/7%7,(49*i+7*j+m)%7) = (i,j,m) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
    change fit t _ = true
    rw [e]; exact h t (by simp)

/-! ### The longest chain -/

theorem step_spec {v s : ℕ} (hv : v < 128) (hs : s < 128) : ∀ k < 7, zeros v (k+1) ≤ zeros (step v s) (k+1) ∧
    (bit s k ≠ 0 → zeros v k+1 ≤ zeros (step v s) (k+1)) := by
  have h := upTo_iff (upTo_iff step_table hv) hs
  simp only [stepOk,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨a0,b0⟩,⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩,⟨a5,b5⟩,⟨a6,b6⟩,-⟩ := h
  intro k hk
  interval_cases k <;> simp only [zeros] <;> refine ⟨by assumption,fun n => ?_⟩
  · exact b0.resolve_left n
  · exact b1.resolve_left n
  · exact b2.resolve_left n
  · exact b3.resolve_left n
  · exact b4.resolve_left n
  · exact b5.resolve_left n
  · exact b6.resolve_left n

theorem zeros_mono (v : ℕ) : Monotone (zeros v) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

def Holds (L : ℕ → ℕ → Prop) (v n : ℕ) : Prop := v < 128 ∧ ∀ k ≤ 7, ∀ (S : Finset ℕ) (l : ℕ → ℕ),
  (∀ j ∈ S, n ≤ j ∧ j < 7 ∧ l j < k ∧ L j (l j)) → (∀ i ∈ S, ∀ j ∈ S, i < j → l j < l i) → S.card ≤ zeros v k

theorem Holds.start (L : ℕ → ℕ → Prop) : Holds L 127 7 := by
  refine ⟨by norm_num,fun k _ S l h _ => ?_⟩
  have : S = ∅ := eq_empty_of_forall_notMem fun j hj => by have := h j hj; omega
  simp [this]

theorem Holds.next {L : ℕ → ℕ → Prop} {v n s : ℕ} (h : Holds L v (n+1)) (hs : s < 128)
    (hL : ∀ m < 7, L n m → bit s m ≠ 0) : Holds L (step v s) n := by
  refine ⟨Nat.mod_lt _ (by norm_num),fun k hk S l hS hl => ?_⟩
  by_cases hn : n ∈ S
  · obtain ⟨-,-,q,r⟩ := hS n hn
    have c := h.2 (l n) (by omega) (S.erase n) l (fun j hj => by
      obtain ⟨x,y⟩ := mem_erase.mp hj
      obtain ⟨p,p',-,p''⟩ := hS j y
      exact ⟨by omega,p',hl n hn j y (by omega),p''⟩) fun i hi j hj =>
        hl i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
    rw [card_erase_of_mem hn] at c
    have := (step_spec h.1 hs (l n) (by omega)).2 (hL _ (by omega) r)
    have := zeros_mono (step v s) (show l n+1 ≤ k by omega)
    omega
  · have c := h.2 k hk S l (fun j hj => by
      obtain ⟨p,p'⟩ := hS j hj
      exact ⟨by have : j ≠ n := fun e => hn (e ▸ hj)
                omega,p'⟩) hl
    rcases k with _ | k
    · exact c
    · exact c.trans (step_spec h.1 hs k (by omega)).1

theorem lab_spec {M i j m : ℕ} (hm : m < 7) (h : M.testBit (49*i+7*j+m) = true) : bit (lab M i j) m ≠ 0 := by
  rw [bit_ne]
  change ((M >>> (49*i+7*j))%2^7).testBit m = true
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,h]; simp [hm]

/-! ### SevenEach numbers in each set -/

variable {a b c : ℕ → ℝ}

/-- The numbers `a i` and `b j` are in a solution. -/
def Has (a b c : ℕ → ℝ) (i j : ℕ) : Prop := ∃ m < 7, a i+b j+c m = 0

/-- The number of solutions with the number `a i`. -/
noncomputable def cnt (a b c : ℕ → ℝ) (i : ℕ) : ℕ := ((range 7).filter (Has a b c i)).card

/-- Three increasing lists of seven numbers with at least three solutions each and small defects. -/
structure SevenEach (a b c : ℕ → ℝ) : Prop where
  ma : ∀ i j, i < j → j < 7 → a i < a j
  mb : ∀ i j, i < j → j < 7 → b i < b j
  mc : ∀ i j, i < j → j < 7 → c i < c j
  ra : (∀ i < 7, 3 ≤ cnt a b c i) ∧ ∑ i ∈ range 7, (6-cnt a b c i) ≤ 9
  rb : (∀ i < 7, 3 ≤ cnt b c a i) ∧ ∑ i ∈ range 7, (6-cnt b c a i) ≤ 9
  rc : (∀ i < 7, 3 ≤ cnt c a b i) ∧ ∑ i ∈ range 7, (6-cnt c a b i) ≤ 9

theorem SevenEach.turn (h : SevenEach a b c) : SevenEach b c a := ⟨h.mb,h.mc,h.ma,h.rb,h.rc,h.ra⟩

theorem lt_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (e : a i < a j) : i < j := by
  by_contra n
  rcases Nat.lt_or_eq_of_le (not_lt.mp n) with n | rfl
  · exact absurd (h _ _ n hi) (not_lt.mpr e.le)
  · exact lt_irrefl _ e

theorem le_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hj : j < 7) (e : i ≤ j) : a i ≤ a j := by
  rcases Nat.lt_or_eq_of_le e with n | rfl
  · exact (h _ _ n hj).le
  · exact le_rfl

theorem inj_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i = a j) : i = j := by
  rcases lt_trichotomy i j with n | n | n
  · exact absurd e (h _ _ n hj).ne
  · exact n
  · exact absurd e (h _ _ n hi).ne'

/-- A cell `(i,j,m)` that is a solution. -/
def Sol (a b c : ℕ → ℝ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7 ∧ a t.1+b t.2.1+c t.2.2 = 0

theorem SevenEach.eq_of_le (h : SevenEach a b c) {s t : ℕ × ℕ × ℕ} (hs : Sol a b c s) (ht : Sol a b c t)
    (x : s.1 ≤ t.1) (y : s.2.1 ≤ t.2.1) (z : s.2.2 ≤ t.2.2) : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ s.2.2 = t.2.2 := by
  obtain ⟨s1,s2,s3,s4⟩ := hs
  obtain ⟨t1,t2,t3,t4⟩ := ht
  have p := le_of h.ma t1 x
  have q := le_of h.mb t2 y
  have r := le_of h.mc t3 z
  exact ⟨inj_of h.ma s1 t1 (by linarith),inj_of h.mb s2 t2 (by linarith),inj_of h.mc s3 t3 (by linarith)⟩

theorem SevenEach.fits (h : SevenEach a b c) {s t : ℕ × ℕ × ℕ} (hs : Sol a b c s) (ht : Sol a b c t) : fit s t = true := by
  by_cases e : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ s.2.2 = t.2.2
  · simp [AddSeven.fit,e.1,e.2.1,e.2.2]
  · have x : ¬(s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2) := fun n => e (h.eq_of_le hs ht n.1 n.2.1 n.2.2)
    have y : ¬(t.1 ≤ s.1 ∧ t.2.1 ≤ s.2.1 ∧ t.2.2 ≤ s.2.2) := fun n => e (by
      obtain ⟨p,q,r⟩ := h.eq_of_le ht hs n.1 n.2.1 n.2.2; exact ⟨p.symm,q.symm,r.symm⟩)
    simp only [AddSeven.fit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      Nat.beq_eq,Nat.ble_eq,← Bool.not_eq_true]
    exact Or.inr fun n => n.elim (fun k => x ⟨k.1.1,k.1.2,k.2⟩) fun k => y ⟨k.1.1,k.1.2,k.2⟩

/-- `M` contains all solutions. -/
def Good (a b c : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ i j m, i < 7 → j < 7 → m < 7 → a i+b j+c m = 0 → M.testBit (49*i+7*j+m) = true

theorem Good.land {M N : ℕ} (h : Good a b c M) (k : Good a b c N) : Good a b c (Nat.land M N) := by
  intro i j m hi hj hm e
  change (M &&& N).testBit _ = true
  rw [Nat.testBit_land,h i j m hi hj hm e,k i j m hi hj hm e]; rfl

theorem SevenEach.good (h : SevenEach a b c) {l : List (ℕ × ℕ × ℕ)} (hl : ∀ t ∈ l, Sol a b c t) : Good a b c (masks l) :=
  fun i j m hi hj hm e => masks_spec hi hj hm (fun t ht => ⟨(hl t ht).1,(hl t ht).2.1,(hl t ht).2.2.1⟩) fun t ht => h.fits (hl t ht) (t := (i,j,m)) ⟨hi,hj,hm,e⟩

theorem SevenEach.cnt_le (h : SevenEach a b c) {M i : ℕ} (hM : Good a b c M) (hi : i < 7) : cnt a b c i ≤ row M i := by
  have hs : ∀ j, lab M i j < 128 := fun j => Nat.mod_lt _ (by norm_num)
  have n : ∀ j < 7, ∀ m < 7, a i+b j+c m = 0 → bit (lab M i j) m ≠ 0 := fun j hj m hm e =>
    lab_spec hm (hM i j m hi hj hm e)
  have H := ((((((((Holds.start fun j m => a i+b j+c m = 0).next (hs 6) (n 6 (by omega))).next (hs 5)
    (n 5 (by omega))).next (hs 4) (n 4 (by omega))).next (hs 3) (n 3 (by omega))).next (hs 2) (n 2 (by omega))).next
    (hs 1) (n 1 (by omega))).next (hs 0) (n 0 (by omega))).2 7 le_rfl
  let l : ℕ → ℕ := fun j => if x : Has a b c i j then x.choose else 0
  have hl : ∀ j ∈ (range 7).filter (Has a b c i), l j < 7 ∧ a i+b j+c (l j) = 0 := by
    intro j hj
    have x := (mem_filter.mp hj).2
    simp only [l,dif_pos x]; exact x.choose_spec
  refine H _ l (fun j hj => ⟨Nat.zero_le _,mem_range.mp (mem_filter.mp hj).1,hl j hj⟩) fun j hj k hk e => ?_
  refine lt_of h.mc (hl k hk).1 ?_
  have := h.mb j k e (mem_range.mp (mem_filter.mp hk).1)
  linarith [(hl j hj).2,(hl k hk).2]

theorem okRow_of {f r : ℕ → ℕ} (h : ∀ i < 7, f i ≤ r i) (h3 : ∀ i < 7, 3 ≤ f i)
    (h9 : ∑ i ∈ range 7, (6-f i) ≤ 9) : okRow r = true := by
  simp only [sum_range_succ,sum_range_zero,zero_add] at h9
  have a0 := h 0 (by omega); have a1 := h 1 (by omega); have a2 := h 2 (by omega); have a3 := h 3 (by omega)
  have a4 := h 4 (by omega); have a5 := h 5 (by omega); have a6 := h 6 (by omega)
  have b0 := h3 0 (by omega); have b1 := h3 1 (by omega); have b2 := h3 2 (by omega); have b3 := h3 3 (by omega)
  have b4 := h3 4 (by omega); have b5 := h3 5 (by omega); have b6 := h3 6 (by omega)
  simp only [okRow,Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;> omega

theorem SevenEach.ok (h : SevenEach a b c) {M : ℕ} (hM : Good a b c M) : okRow (row M) = true :=
  okRow_of (fun _ hi => h.cnt_le hM hi) h.ra.1 h.ra.2

/-! ### The quick test -/

/-- A solution at distance `d` from the long diagonal: at most `7-d` solutions with this number. -/
theorem SevenEach.cnt_far (h : SevenEach a b c) {i j m : ℕ} (hs : Sol a b c (i,j,m)) :
    cnt a b c i+((j+m-6)+(6-(j+m))) ≤ 7 := by
  obtain ⟨hi,hj,hm,e⟩ := hs
  simp only at hi hj hm e
  let l : ℕ → ℕ := fun j => if x : Has a b c i j then x.choose else 0
  set S := (range 7).filter (Has a b c i) with hS
  have hl : ∀ j ∈ S, j < 7 ∧ l j < 7 ∧ a i+b j+c (l j) = 0 := by
    intro j hj
    have x := (mem_filter.mp hj).2
    refine ⟨mem_range.mp (mem_filter.mp hj).1,?_⟩
    simp only [l,dif_pos x]; exact x.choose_spec
  have inj : ∀ s ∈ S, ∀ t ∈ S, l s = l t → s = t := fun s hs t ht n => by
    have p := (hl s hs).2.2
    have q := (hl t ht).2.2
    rw [n] at p
    exact inj_of h.mb (hl s hs).1 (hl t ht).1 (by linarith)
  have dec : ∀ s ∈ S, (s ≤ j → m ≤ l s) ∧ (j < s → l s < m) := fun s hs => by
    have p := (hl s hs).2.2
    refine ⟨fun n => ?_,fun n => ?_⟩
    · by_contra k
      have := h.mc _ _ (not_le.mp k) hm
      have := le_of h.mb hj n
      linarith
    · exact lt_of h.mc (hl s hs).2.1 (by have := h.mb _ _ n (hl s hs).1; linarith)
  have c1 : (S.filter (· ≤ j)).card ≤ j+1 := by
    have := card_le_card (s := S.filter (· ≤ j)) (t := range (j+1)) fun s hs => by
      rw [mem_range]; have := (mem_filter.mp hs).2; omega
    simpa using this
  have c2 : (S.filter (· ≤ j)).card ≤ 7-m := by
    have := card_le_card_of_injOn (s := S.filter (· ≤ j)) (t := Ico m 7) l (fun s hs => by
      obtain ⟨x,y⟩ := mem_filter.mp hs
      exact mem_coe.mpr (mem_Ico.mpr ⟨(dec s x).1 y,(hl s x).2.1⟩)) fun s hs t ht n =>
        inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 n
    simpa using this
  have c3 : (S.filter (¬ · ≤ j)).card ≤ 6-j := by
    have := card_le_card (s := S.filter (¬ · ≤ j)) (t := Ico (j+1) 7) fun s hs => by
      obtain ⟨x,y⟩ := mem_filter.mp hs
      have := (hl s x).1
      exact mem_Ico.mpr ⟨by omega,this⟩
    simpa using this
  have c4 : (S.filter (¬ · ≤ j)).card ≤ m := by
    have := card_le_card_of_injOn (s := S.filter (¬ · ≤ j)) (t := range m) l (fun s hs => by
      obtain ⟨x,y⟩ := mem_filter.mp hs
      exact mem_coe.mpr (mem_range.mpr ((dec s x).2 (not_le.mp y)))) fun s hs t ht n =>
        inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 n
    simpa using this
  have := card_filter_add_card_filter_not (s := S) (· ≤ j)
  change S.card+_ ≤ 7
  omega

theorem sum_five (f : ℕ → ℕ) {I : ℕ → ℕ} (h : ∀ n < 5, I n < 7) (hI : ∀ n < 5, ∀ k < 5, I n = I k → n = k) :
    f (I 0)+f (I 1)+f (I 2)+f (I 3)+f (I 4) ≤ ∑ i ∈ range 7, f i := by
  have x : ∑ n ∈ range 5, f (I n) ≤ ∑ i ∈ range 7, f i := by
    rw [← sum_image (s := range 5) (g := I) (f := f) fun n hn k hk e =>
      hI n (mem_range.mp hn) k (mem_range.mp hk) e]
    refine sum_le_sum_of_subset fun i hi => ?_
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (h n (mem_range.mp hn))
  simpa only [sum_range_succ,sum_range_zero,zero_add] using x

theorem cheap_of {f : ℕ → ℕ} {I J K : ℕ → ℕ} (h : f (I 0)+f (I 1)+f (I 2)+f (I 3)+f (I 4) ≤ 9)
    (k : ∀ n < 5, far (J n) (K n) ≤ f (I n)) : cheap (J 0,J 1,J 2,J 3,J 4) (K 0,K 1,K 2,K 3,K 4) = true := by
  have a0 := k 0 (by omega); have a1 := k 1 (by omega); have a2 := k 2 (by omega); have a3 := k 3 (by omega)
  have a4 := k 4 (by omega)
  refine Nat.ble_eq_true_of_le ?_
  change far (J 0) (K 0)+far (J 1) (K 1)+far (J 2) (K 2)+far (J 3) (K 3)+far (J 4) (K 4) ≤ 9
  omega

theorem SevenEach.quick (h : SevenEach a b c) {I J K : ℕ → ℕ} (hs : ∀ n < 5, Sol a b c (I n,J n,K n))
    (hI : ∀ n < 5, ∀ k < 5, I n = I k → n = k) :
    cheap (J 0,J 1,J 2,J 3,J 4) (K 0,K 1,K 2,K 3,K 4) = true := by
  refine cheap_of (I := I) (f := fun i => 6-cnt a b c i)
    ((sum_five (fun i => 6-cnt a b c i) (fun n hn => (hs n hn).1) hI).trans h.ra.2) fun n hn => ?_
  have := h.cnt_far (hs n hn)
  change (J n+K n-6)+(6-(J n+K n))-1 ≤ 6-cnt a b c (I n)
  omega

/-- **Five solutions in a line**: the positions are 6, 5, x, 1, 0 in one set and consecutive in the two others. -/
theorem SevenEach.pattern (h : SevenEach a b c) {I J K : ℕ → ℕ} (hs : ∀ n < 5, Sol a b c (I n,J n,K n))
    (hI : ∀ n k, n < k → k < 5 → I k < I n) (hJ : ∀ n k, n < k → k < 5 → J n < J k)
    (hK : ∀ n k, n < k → k < 5 → K n < K k) :
    ∃ x < 3, ∃ k < 3, ∀ n < 5, I n = out (x+2) n ∧ J n = k+n ∧ K n = 2-k+n := by
  have ne : ∀ {f : ℕ → ℕ}, (∀ n k, n < k → k < 5 → f n < f k) → ∀ n < 5, ∀ k < 5, f n = f k → n = k := by
    intro f hf n hn k hk e
    rcases lt_trichotomy n k with g | g | g
    · have := hf _ _ g hk; omega
    · exact g
    · have := hf _ _ g hn; omega
  have neI : ∀ n < 5, ∀ k < 5, I n = I k → n = k := by
    intro n hn k hk e
    rcases lt_trichotomy n k with g | g | g
    · have := hI _ _ g hk; omega
    · exact g
    · have := hI _ _ g hn; omega
  have s1 : ∀ n < 5, Sol b c a (J n,K n,I n) := fun n hn => by
    obtain ⟨p,q,r,e⟩ := hs n hn; exact ⟨q,r,p,by simp only at e ⊢; linarith⟩
  have s2 : ∀ n < 5, Sol c a b (K n,I n,J n) := fun n hn => by
    obtain ⟨p,q,r,e⟩ := hs n hn; exact ⟨r,p,q,by simp only at e ⊢; linarith⟩
  have t1 := h.quick hs neI
  have t2 := h.turn.quick s1 (ne hJ)
  have t3 := h.turn.turn.quick s2 (ne hK)
  have mJ := mem_fives _ (s1 0 (by omega)).1 _ (s1 1 (by omega)).1 (hJ 0 1 (by omega) (by omega)) _ (s1 2 (by omega)).1
    (hJ 1 2 (by omega) (by omega)) _ (s1 3 (by omega)).1 (hJ 2 3 (by omega) (by omega)) _ (s1 4 (by omega)).1
    (hJ 3 4 (by omega) (by omega))
  have mK := mem_fives _ (s2 0 (by omega)).1 _ (s2 1 (by omega)).1 (hK 0 1 (by omega) (by omega)) _ (s2 2 (by omega)).1
    (hK 1 2 (by omega) (by omega)) _ (s2 3 (by omega)).1 (hK 2 3 (by omega) (by omega)) _ (s2 4 (by omega)).1
    (hK 3 4 (by omega) (by omega))
  have mI := mem_fives _ (hs 4 (by omega)).1 _ (hs 3 (by omega)).1 (hI 3 4 (by omega) (by omega)) _ (hs 2 (by omega)).1
    (hI 2 3 (by omega) (by omega)) _ (hs 1 (by omega)).1 (hI 1 2 (by omega) (by omega)) _ (hs 0 (by omega)).1
    (hI 0 1 (by omega) (by omega))
  have five : ∀ {P : ℕ × ℕ × ℕ → Prop} {f : ℕ → ℕ × ℕ × ℕ}, (∀ n < 5, P (f n)) →
      ∀ t ∈ [f 0,f 1,f 2,f 3,f 4], P t := by
    intro P f hf t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact hf _ (by omega)
  have o1 := h.ok (h.good (five hs))
  have o2 := h.turn.ok (h.turn.good (five s1))
  have o3 := h.turn.turn.ok (h.turn.turn.good (five s2))
  have T := List.all_eq_true.mp (List.all_eq_true.mp line_table _ mJ) _ mK
  rw [t1,Bool.not_true,Bool.false_or] at T
  have T := List.all_eq_true.mp T _ mI
  simp only [rev,list5] at T
  rw [t2,t3,o1,o2,o3] at T
  simp only [Bool.and_true,Bool.not_true,Bool.false_or,Bool.or_false,isPat,run,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq]
    at T
  refine ⟨I 2-2,by omega,J 0,by omega,fun n hn => ?_⟩
  interval_cases n <;> simp only [out] <;> omega

/-! ### The pattern of a line -/

/-- The solutions at the cells of pattern `q` are on the line `b = μ a - ν`. -/
def On (a b c : ℕ → ℝ) (μ ν : ℝ) (q : ℕ) : Prop :=
  ∀ n < 5, Sol a b c (cell q n) ∧ b (cell q n).2.1 = μ*a (cell q n).1-ν

theorem cell_zero : ∀ x < 3, ∀ k < 3, ∀ n < 5, cell (3*x+k) n = (out (x+2) n,k+n,2-k+n) := by decide
theorem cell_one : ∀ x < 3, ∀ k < 3, ∀ n < 5, cell (9+(3*x+k)) n = (2-k+n,out (x+2) n,k+n) := by decide
theorem cell_two : ∀ x < 3, ∀ k < 3, ∀ n < 5, cell (18+(3*x+k)) n = (k+n,2-k+n,out (x+2) n) := by decide

theorem SevenEach.line (h : SevenEach a b c) {μ ν : ℝ} (h0 : μ ≠ 0) (h1 : μ ≠ -1) {P : Finset ℕ} (h5 : 5 ≤ P.card)
    (hP : ∀ i ∈ P, i < 7 ∧ ∃ j < 7, ∃ m < 7, a i+b j+c m = 0 ∧ b j = μ*a i-ν) : ∃ q < 27, On a b c μ ν q := by
  obtain ⟨P',sub,card⟩ := exists_subset_card_eq h5
  let I : ℕ → ℕ := fun n => if x : n < 5 then P'.orderEmbOfFin card ⟨n,x⟩ else 0
  have hI : ∀ n < 5, I n ∈ P := fun n hn => by
    simp only [I,dif_pos hn]; exact sub (orderEmbOfFin_mem _ _ _)
  have mono : ∀ n k, n < k → k < 5 → I n < I k := fun n k e hk => by
    simp only [I,dif_pos hk,dif_pos (e.trans hk)]
    exact (P'.orderEmbOfFin card).strictMono (by simpa using e)
  have ex : ∀ n, ∃ j m, n < 5 → Sol a b c (I n,j,m) ∧ b j = μ*a (I n)-ν := fun n => by
    by_cases hn : n < 5
    · obtain ⟨x,j,hj,m,hm,e,f⟩ := hP _ (hI n hn)
      exact ⟨j,m,fun _ => ⟨⟨x,hj,hm,e⟩,f⟩⟩
    · exact ⟨0,0,fun k => absurd k hn⟩
  choose J K hJK using ex
  have hs := fun n hn => (hJK n hn).1
  have hl := fun n hn => (hJK n hn).2
  have da : ∀ n k, n < k → k < 5 → a (I n) < a (I k) := fun n k e hk => h.ma _ _ (mono n k e hk) (hs k hk).1
  have hc : ∀ n < 5, c (K n) = -(1+μ)*a (I n)+ν := fun n hn => by
    have := (hs n hn).2.2.2; have := hl n hn; simp only at *; linarith
  have bup : 0 < μ → ∀ n k, n < k → k < 5 → J n < J k := fun p n k e hk =>
    lt_of h.mb (hs n (e.trans hk)).2.1 (by
      rw [hl n (e.trans hk),hl k hk]; have := mul_lt_mul_of_pos_left (da n k e hk) p; linarith)
  have bdn : μ < 0 → ∀ n k, n < k → k < 5 → J k < J n := fun p n k e hk =>
    lt_of h.mb (hs k hk).2.1 (by
      rw [hl n (e.trans hk),hl k hk]; have := mul_lt_mul_of_neg_left (da n k e hk) p; linarith)
  have cup : 1+μ < 0 → ∀ n k, n < k → k < 5 → K n < K k := fun p n k e hk =>
    lt_of h.mc (hs n (e.trans hk)).2.2.1 (by
      rw [hc n (e.trans hk),hc k hk]; have := mul_lt_mul_of_neg_left (da n k e hk) p; linarith)
  have cdn : 0 < 1+μ → ∀ n k, n < k → k < 5 → K k < K n := fun p n k e hk =>
    lt_of h.mc (hs k hk).2.2.1 (by
      rw [hc n (e.trans hk),hc k hk]; have := mul_lt_mul_of_pos_left (da n k e hk) p; linarith)
  rcases lt_or_gt_of_ne h0 with neg | pos
  · rcases lt_or_gt_of_ne h1 with low | high
    · obtain ⟨x,hx,k,hk,H⟩ := h.turn.pattern (I := J) (J := K) (K := I) (fun n hn => by
        obtain ⟨p,q,r,e⟩ := hs n hn; exact ⟨q,r,p,by simp only at e ⊢; linarith⟩) (bdn neg) (cup (by linarith)) mono
      refine ⟨9+(3*x+k),by omega,fun n hn => ?_⟩
      obtain ⟨p,q,r⟩ := H n hn
      rw [cell_one x hx k hk n hn,← p,← q,← r]; exact hJK n hn
    · obtain ⟨x,hx,k,hk,H⟩ := h.pattern (I := fun n => I (4-n)) (J := fun n => J (4-n)) (K := fun n => K (4-n))
        (fun n hn => hs _ (by omega)) (fun n k e hk => mono _ _ (by omega) (by omega))
        (fun n k e hk => bdn neg _ _ (by omega) (by omega)) (fun n k e hk => cdn (by linarith) _ _ (by omega) (by omega))
      refine ⟨3*x+k,by omega,fun n hn => ?_⟩
      obtain ⟨p,q,r⟩ := H n hn
      rw [cell_zero x hx k hk n hn,← p,← q,← r]; exact hJK (4-n) (by omega)
  · obtain ⟨x,hx,k,hk,H⟩ := h.turn.turn.pattern (I := K) (J := I) (K := J) (fun n hn => by
      obtain ⟨p,q,r,e⟩ := hs n hn; exact ⟨r,p,q,by simp only at e ⊢; linarith⟩) (cdn (by linarith)) mono (bup pos)
    refine ⟨18+(3*x+k),by omega,fun n hn => ?_⟩
    obtain ⟨p,q,r⟩ := H n hn
    rw [cell_two x hx k hk n hn,← p,← q,← r]; exact hJK n hn

/-! ### Two lines -/

theorem cell_same : ∀ q < 27, ∀ r < 27, q/9 = r/9 → q%3 = r%3 → cell q 0 = cell r 0 ∧ cell q 1 = cell r 1 := by
  intro q _ r _ h k
  simp only [cell,h,k,out,and_self]
theorem cell_ne : ∀ q < 27, (cell q 0).1 ≠ (cell q 1).1 := by decide

theorem mem_cells {P : ℕ × ℕ × ℕ → Prop} {t q : ℕ} (h : ∀ n < 5, P (turn t (cell q n))) : ∀ s ∈ cells t q, P s := by
  intro s hs
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact h _ (by omega)

theorem SevenEach.goods (h : SevenEach a b c) {μ ν : ℝ} {q : ℕ} (o : On a b c μ ν q) :
    Good a b c (pm 0 q) ∧ Good b c a (pm 1 q) ∧ Good c a b (pm 2 q) := by
  refine ⟨h.good (mem_cells fun n hn => (o n hn).1),h.turn.good (mem_cells fun n hn => ?_),
    h.turn.turn.good (mem_cells fun n hn => ?_)⟩
  · obtain ⟨x,y,z,e⟩ := (o n hn).1; exact ⟨y,z,x,by simp only [AddSeven.turn]; linarith⟩
  · obtain ⟨x,y,z,e⟩ := (o n hn).1; exact ⟨z,x,y,by simp only [AddSeven.turn]; linarith⟩

theorem SevenEach.pairs (h : SevenEach a b c) {μ ν μ' ν' : ℝ} {q r : ℕ} (hq : q < 27) (hr : r < 27) (o : On a b c μ ν q)
    (o' : On a b c μ' ν' r) (ne : (μ,ν) ≠ (μ',ν')) : pair q r = true := by
  obtain ⟨x,y,z⟩ := h.goods o
  obtain ⟨x',y',z'⟩ := h.goods o'
  have k : ¬(q/9 = r/9 ∧ q%3 = r%3) := fun n => ne (by
    obtain ⟨e0,e1⟩ := cell_same q hq r hr n.1 n.2
    have p0 := (o 0 (by omega)).2
    have p1 := (o 1 (by omega)).2
    have q0 := (o' 0 (by omega)).2
    have q1 := (o' 1 (by omega)).2
    rw [← e0] at q0; rw [← e1] at q1
    have d : a (cell q 0).1-a (cell q 1).1 ≠ 0 := fun n => cell_ne q hq
      (inj_of h.ma (o 0 (by omega)).1.1 (o 1 (by omega)).1.1 (by linarith))
    have m : μ = μ' := mul_right_cancel₀ d (by linarith)
    subst m
    exact Prod.ext rfl (by simp only; linarith))
  have k' : (Nat.beq (q/9) (r/9) && Nat.beq (q%3) (r%3)) = false := by
    rw [← Bool.not_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq]; exact k
  simp only [AddSeven.pair,k',h.ok (x.land x'),h.turn.ok (y.land y'),h.turn.turn.ok (z.land z')]; rfl

/-! ### The remaining sets of four lines -/

/-- `x₁, …, x₅` in geometric progression, and `x₁, x₂+x₃, x₄+x₅` too: impossible. -/
theorem no_geo {x₁ x₂ x₃ x₄ x₅ : ℝ} (h1 : 0 < x₁) (h2 : 0 < x₂) (h3 : 0 < x₃) (e1 : x₂^2 = x₁*x₃) (e2 : x₃^2 = x₂*x₄)
    (e3 : x₄^2 = x₃*x₅) (e : (x₂+x₃)^2 = x₁*(x₄+x₅)) : False := by
  obtain ⟨u,hu⟩ : ∃ u, u = x₂/x₁ := ⟨_,rfl⟩
  have hu0 : 0 < u := hu ▸ div_pos h2 h1
  have f2 : x₂ = u*x₁ := by rw [hu]; field_simp
  have f3 : x₃ = u^2*x₁ := mul_left_cancel₀ h1.ne' (by rw [← e1,f2]; ring)
  have f4 : x₄ = u^3*x₁ := mul_left_cancel₀ h2.ne' (by rw [← e2,f2,f3]; ring)
  have f5 : x₅ = u^4*x₁ := mul_left_cancel₀ h3.ne' (by rw [← e3,f3,f4]; ring)
  rw [f2,f3,f4,f5] at e
  have : 0 < x₁^2*(u^2+u^3) := by positivity
  nlinarith

theorem ratio {x y z A B : ℝ} (hA : A ≠ 0) (e : A*y = B*x) (f : A*z = B*y) : y^2 = x*z :=
  mul_left_cancel₀ hA (by linear_combination y*e-x*f)

/-- In two lines with the odd set `o`, and next to them two lines with `o` consecutive. -/
theorem clash {o u w : ℕ → ℝ} (mo : ∀ i j, i < j → j < 7 → o i < o j) {k l : ℕ} (hl : l < 2)
    {D₁ E₁ D₂ E₂ D₃ E₃ D₄ E₄ : ℝ} (nz : D₁ ≠ 0 ∧ E₂ ≠ 0 ∧ D₃ ≠ 0 ∧ E₄ ≠ 0)
    (h1 : ∀ n < 4, D₁*(o (out 3 n)-o (out 3 (n+1))) = E₁*(u (k+n)-u (k+n+1)))
    (h2 : ∀ n < 4, D₂*(o (out 3 n)-o (out 3 (n+1))) = E₂*(u (k+1+n)-u (k+1+n+1)))
    (h3 : ∀ n < 4, D₃*(w (out 3 n)-w (out 3 (n+1))) = E₃*(o (l+n)-o (l+n+1)))
    (h4 : ∀ n < 4, D₄*(w (out 3 n)-w (out 3 (n+1))) = E₄*(o (l+1+n)-o (l+1+n+1))) : False := by
  have A : D₁*E₂ ≠ 0 := mul_ne_zero nz.1 nz.2.1
  have B : D₃*E₄ ≠ 0 := mul_ne_zero nz.2.2.1 nz.2.2.2
  have g : ∀ n < 3, D₁*E₂*(o (out 3 (n+1))-o (out 3 (n+1+1))) = E₁*D₂*(o (out 3 n)-o (out 3 (n+1))) := fun n hn => by
    have x := h1 (n+1) (by omega)
    have y := h2 n (by omega)
    rw [show k+(n+1) = k+1+n by omega] at x
    linear_combination E₂*x-E₁*y
  have g' : ∀ n < 4, D₃*E₄*(o (l+n+1)-o (l+n+2)) = E₃*D₄*(o (l+n)-o (l+n+1)) := fun n hn => by
    have x := h3 n hn
    have y := h4 n hn
    rw [show l+1+n+1 = l+n+2 by omega,show l+1+n = l+n+1 by omega] at y
    linear_combination D₄*x-D₃*y
  have r1 := ratio A (g 0 (by omega)) (g 1 (by omega))
  have r2 := ratio A (g 1 (by omega)) (g 2 (by omega))
  have s1 := ratio B (g' 0 (by omega)) (g' 1 (by omega))
  have s2 := ratio B (g' 1 (by omega)) (g' 2 (by omega))
  have s3 := ratio B (g' 2 (by omega)) (g' 3 (by omega))
  have m0 := mo 0 1 (by omega) (by omega); have m1 := mo 1 2 (by omega) (by omega)
  have m2 := mo 2 3 (by omega) (by omega); have m3 := mo 3 4 (by omega) (by omega)
  have m4 := mo 4 5 (by omega) (by omega); have m5 := mo 5 6 (by omega) (by omega)
  interval_cases l
  · simp only [out,Nat.reduceAdd] at r1 r2 s1 s2 s3
    exact no_geo (x₄ := o 4-o 3) (x₅ := o 5-o 4) (sub_pos.mpr m0) (sub_pos.mpr m1) (sub_pos.mpr m2) (by linear_combination s1) (by linear_combination s2)
      (by linear_combination s3) (by linear_combination r2)
  · simp only [out,Nat.reduceAdd] at r1 r2 s1 s2 s3
    exact no_geo (x₄ := o 3-o 2) (x₅ := o 2-o 1) (sub_pos.mpr m5) (sub_pos.mpr m4) (sub_pos.mpr m3) (by linear_combination s3) (by linear_combination s2)
      (by linear_combination s1) (by linear_combination r1)
/-- The equations between two neighbouring cells of a line. -/
theorem On.gaps {μ ν : ℝ} {q : ℕ} (o : On a b c μ ν q) : ∀ n < 4,
    (b (cell q n).2.1-b (cell q (n+1)).2.1 = μ*(a (cell q n).1-a (cell q (n+1)).1)) ∧
    (c (cell q n).2.2-c (cell q (n+1)).2.2 = -(1+μ)*(a (cell q n).1-a (cell q (n+1)).1)) ∧
    μ*(c (cell q n).2.2-c (cell q (n+1)).2.2) = -(1+μ)*(b (cell q n).2.1-b (cell q (n+1)).2.1) := by
  intro n hn
  have x := o n (by omega)
  have y := o (n+1) (by omega)
  have e := x.1.2.2.2
  have f := y.1.2.2.2
  have r := x.2
  have s := y.2
  have t : c (cell q n).2.2-c (cell q (n+1)).2.2 = -(1+μ)*(a (cell q n).1-a (cell q (n+1)).1) := by linarith
  refine ⟨by linarith,t,?_⟩
  rw [t]; linear_combination (1+μ)*(r-s)

/-- **No four lines.** -/
theorem SevenEach.no_four (h : SevenEach a b c) {μ ν : ℕ → ℝ} {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs : s < 27) (o : ∀ t ∈ ({p,q,r,s} : Finset ℕ), μ t ≠ 0 ∧ μ t ≠ -1 ∧ On a b c (μ t) (ν t) t)
    (ne : ∀ t ∈ ({p,q,r,s} : Finset ℕ), ∀ u ∈ ({p,q,r,s} : Finset ℕ), t ≠ u → (μ t,ν t) ≠ (μ u,ν u)) : False := by
  obtain ⟨zp,vp,op⟩ := o p (by simp)
  obtain ⟨zq,vq,oq⟩ := o q (by simp)
  obtain ⟨zr,vr,or⟩ := o r (by simp)
  obtain ⟨zs,vs,os⟩ := o s (by simp)
  have T := upTo_iff (upTo_iff four_table hs) hrs
  rw [h.pairs (by omega) hs or os (ne r (by simp) s (by simp) (by omega)),Bool.not_true,Bool.false_or] at T
  have T := upTo_iff T hqr
  rw [h.pairs (by omega) (by omega) oq or (ne q (by simp) r (by simp) (by omega)),
    h.pairs (by omega) hs oq os (ne q (by simp) s (by simp) (by omega)),Bool.and_true,Bool.not_true,Bool.false_or] at T
  have T := upTo_iff T hpq
  have k4 : ok4 p q r s = true := by
    obtain ⟨p0,p1,p2⟩ := h.goods op
    obtain ⟨q0,q1,q2⟩ := h.goods oq
    obtain ⟨r0,r1,r2⟩ := h.goods or
    obtain ⟨s0,s1,s2⟩ := h.goods os
    simp only [ok4,h.ok ((p0.land q0).land (r0.land s0)),h.turn.ok ((p1.land q1).land (r1.land s1)),
      h.turn.turn.ok ((p2.land q2).land (r2.land s2))]; rfl
  rw [h.pairs (by omega) (by omega) op oq (ne p (by simp) q (by simp) (by omega)),
    h.pairs (by omega) (by omega) op or (ne p (by simp) r (by simp) (by omega)),
    h.pairs (by omega) hs op os (ne p (by simp) s (by simp) (by omega)),k4] at T
  simp only [Bool.and_true,Bool.not_true,Bool.false_or,inRest,rest,List.any_cons,List.any_nil,Bool.or_false,
    Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at T
  have np : -(1+μ p) ≠ 0 := fun e => vp (by linarith)
  have nq : -(1+μ q) ≠ 0 := fun e => vq (by linarith)
  have nr : -(1+μ r) ≠ 0 := fun e => vr (by linarith)
  have ns : -(1+μ s) ≠ 0 := fun e => vs (by linarith)
  have gp := op.gaps
  have gq := oq.gaps
  have gr := or.gaps
  have gs := os.gaps
  have a0 := h.ma 0 1 (by omega) (by omega); have a1 := h.ma 1 2 (by omega) (by omega)
  have a2 := h.ma 2 3 (by omega) (by omega); have a3 := h.ma 3 4 (by omega) (by omega)
  have a4 := h.ma 4 5 (by omega) (by omega); have a5 := h.ma 5 6 (by omega) (by omega)
  have b0 := h.mb 0 1 (by omega) (by omega); have b1 := h.mb 1 2 (by omega) (by omega)
  have b2 := h.mb 2 3 (by omega) (by omega); have b3 := h.mb 3 4 (by omega) (by omega)
  have b4 := h.mb 4 5 (by omega) (by omega); have b5 := h.mb 5 6 (by omega) (by omega)
  have c0 := h.mc 0 1 (by omega) (by omega); have c1 := h.mc 1 2 (by omega) (by omega)
  have c2 := h.mc 2 3 (by omega) (by omega); have c3 := h.mc 3 4 (by omega) (by omega)
  have c4 := h.mc 4 5 (by omega) (by omega); have c5 := h.mc 5 6 (by omega) (by omega)
  have cells : ∀ {μ ν : ℝ} {q : ℕ}, On a b c μ ν q → ∀ n < 5,
      a (cell q n).1+b (cell q n).2.1+c (cell q n).2.2 = 0 := fun o n hn => (o n hn).1.2.2.2
  have ep := cells op
  have eq := cells oq
  have er := cells or
  have es := cells os
  rcases T with T | T | T | T | T | T | T | T | T | T | T | T | T | T | T | T | T | T <;> obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := T
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · exact clash h.ma (u := b) (w := b) (k := 1) (l := 1) (by omega) (D₁ := μ 4) (E₁ := 1) (D₂ := μ 5) (E₂ := 1)
      (D₃ := 1) (E₃ := μ 13) (D₄ := 1) (E₄ := μ 12) ⟨zp,one_ne_zero,one_ne_zero,zr⟩
      (fun n hn => by have e := (gp n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gq n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gs n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gr n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
  · exact clash h.ma (u := b) (w := b) (k := 0) (l := 0) (by omega) (D₁ := μ 3) (E₁ := 1) (D₂ := μ 4) (E₂ := 1)
      (D₃ := 1) (E₃ := μ 14) (D₄ := 1) (E₄ := μ 13) ⟨zp,one_ne_zero,one_ne_zero,zr⟩
      (fun n hn => by have e := (gp n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gq n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gs n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gr n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · exact clash h.ma (u := b) (w := c) (k := 1) (l := 0) (by omega) (D₁ := μ 4) (E₁ := 1) (D₂ := μ 5) (E₂ := 1)
      (D₃ := 1) (E₃ := -(1+μ 21)) (D₄ := 1) (E₄ := -(1+μ 22)) ⟨zp,one_ne_zero,one_ne_zero,ns⟩
      (fun n hn => by have e := (gp n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gq n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gr n hn).2.1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gs n hn).2.1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · exact clash h.mb (u := c) (w := c) (k := 1) (l := 1) (by omega) (D₁ := -(1+μ 13)) (E₁ := μ 13) (D₂ := -(1+μ 14)) (E₂ := μ 14)
      (D₃ := μ 22) (E₃ := -(1+μ 22)) (D₄ := μ 21) (E₄ := -(1+μ 21)) ⟨np,zq,zs,nr⟩
      (fun n hn => by have e := (gp n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gq n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gs n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gr n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
  · exact clash h.ma (u := b) (w := c) (k := 0) (l := 1) (by omega) (D₁ := μ 3) (E₁ := 1) (D₂ := μ 4) (E₂ := 1)
      (D₃ := 1) (E₃ := -(1+μ 22)) (D₄ := 1) (E₄ := -(1+μ 23)) ⟨zp,one_ne_zero,one_ne_zero,ns⟩
      (fun n hn => by have e := (gp n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gq n hn).1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gr n hn).2.1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gs n hn).2.1; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · exact clash h.mb (u := c) (w := c) (k := 0) (l := 0) (by omega) (D₁ := -(1+μ 12)) (E₁ := μ 12) (D₂ := -(1+μ 13)) (E₂ := μ 13)
      (D₃ := μ 23) (E₃ := -(1+μ 23)) (D₄ := μ 22) (E₄ := -(1+μ 22)) ⟨np,zq,zs,nr⟩
      (fun n hn => by have e := (gp n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gq n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gs n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
      (fun n hn => by have e := (gr n hn).2.2; interval_cases n <;> simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at e ⊢ <;> linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)
  · (have p0 := ep 0 (by omega); have p1 := ep 1 (by omega); have p2 := ep 2 (by omega); have p3 := ep 3 (by omega); have p4 := ep 4 (by omega)
     have q0 := eq 0 (by omega); have q1 := eq 1 (by omega); have q2 := eq 2 (by omega); have q3 := eq 3 (by omega); have q4 := eq 4 (by omega)
     have r0 := er 0 (by omega); have r1 := er 1 (by omega); have r2 := er 2 (by omega); have r3 := er 3 (by omega); have r4 := er 4 (by omega)
     have s0 := es 0 (by omega); have s1 := es 1 (by omega); have s2 := es 2 (by omega); have s3 := es 3 (by omega); have s4 := es 4 (by omega)
     clear ep eq er es gp gq gr gs cells op oq or os o ne zp zq zr zs vp vq vr vs np nq nr ns k4
     simp only [cell,out,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.reduceSub] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4
     linarith)

/-! ### The claim -/

theorem count_eq {B C : Finset ℝ} {f g k : ℕ → ℝ}
    (eB : ∀ x, x ∈ B ↔ ∃ j < 7, g j = x) (eC : ∀ x, x ∈ C ↔ ∃ m < 7, k m = x) (ig : ∀ i < 7, ∀ j < 7, g i = g j → i = j)
    (i : ℕ) : solCount (fun a b c => a+b+c = 0) B C (f i) = cnt f g k i := by
  symm
  refine card_bij (fun j _ => g j) (fun j hj => ?_) (fun i hi j hj e => ?_) fun x hx => ?_
  · obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(eB _).mpr ⟨j,mem_range.mp x,rfl⟩,k m,(eC _).mpr ⟨m,hm,rfl⟩,e⟩
  · exact ig i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e
  · obtain ⟨x,y,hy,e⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := (eB _).mp x
    obtain ⟨m,hm,rfl⟩ := (eC _).mp hy
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,m,hm,e⟩,rfl⟩

/-- SevenEach numbers in increasing order. -/
theorem sorted_seven {A : Finset ℝ} (h : A.card = 7) : ∃ f : ℕ → ℝ, (∀ i j, i < j → j < 7 → f i < f j) ∧
    (∀ x, x ∈ A ↔ ∃ j < 7, f j = x) ∧ ∀ F : ℝ → ℕ, ∑ x ∈ A, F x = ∑ i ∈ range 7, F (f i) := by
  let f : ℕ → ℝ := fun n => if x : n < 7 then A.orderEmbOfFin h ⟨n,x⟩ else 0
  have mono : ∀ i j, i < j → j < 7 → f i < f j := fun i j e hj => by
    simp only [f,dif_pos hj,dif_pos (e.trans hj)]
    exact (A.orderEmbOfFin h).strictMono (by simpa using e)
  have mem : ∀ x, x ∈ A ↔ ∃ j < 7, f j = x := fun x => by
    constructor
    · intro hx
      have : x ∈ Set.range (A.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hx
      obtain ⟨⟨j,hj⟩,e⟩ := this
      exact ⟨j,hj,by simp only [f,dif_pos hj]; exact e⟩
    · rintro ⟨j,hj,rfl⟩
      simp only [f,dif_pos hj]; exact orderEmbOfFin_mem _ _ _
  refine ⟨f,mono,mem,fun F => ?_⟩
  symm
  refine sum_bij (fun i _ => f i) (fun i hi => (mem _).mpr ⟨i,mem_range.mp hi,rfl⟩) (fun i hi j hj e =>
    inj_of mono (mem_range.mp hi) (mem_range.mp hj) e) (fun x hx => ?_) fun _ _ => rfl
  obtain ⟨j,hj,e⟩ := (mem x).mp hx
  exact ⟨j,mem_range.mpr hj,e⟩

end AddSeven

/-- The number `a i` is in a solution on the line `b = μ a - ν`. -/
def AddSeven.PtOn (a b c : ℕ → ℝ) (μ ν : ℝ) (i : ℕ) : Prop := ∃ j < 7, ∃ m < 7, a i+b j+c m = 0 ∧ b j = μ*a i-ν

open AddSeven Finset in
open scoped Classical in
/-- **The claim for `a + b + c = 0` is true.** The sum of the 21 numbers is not needed. -/
theorem addClaim : AddClaim := by
  intro A B C _ H Q hQ
  by_contra n
  obtain ⟨a,ma,eA,sA⟩ := sorted_seven H.seven.1
  obtain ⟨b,mb,eB,sB⟩ := sorted_seven H.seven.2.1
  obtain ⟨c,mc,eC,sC⟩ := sorted_seven H.seven.2.2
  have ia : ∀ i < 7, ∀ j < 7, a i = a j → i = j := fun i hi j hj => inj_of ma hi hj
  have ib : ∀ i < 7, ∀ j < 7, b i = b j → i = j := fun i hi j hj => inj_of mb hi hj
  have ic : ∀ i < 7, ∀ j < 7, c i = c j → i = j := fun i hi j hj => inj_of mc hi hj
  have na := count_eq (f := a) eB eC ib
  have nb := count_eq (f := b) eC eA ic
  have nc := count_eq (f := c) eA eB ia
  have h : SevenEach a b c := by
    refine ⟨ma,mb,mc,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩⟩
    · rw [← na]; exact H.three.1 _ ((eA _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.1
      rw [arithDefect,sA] at this
      refine (sum_le_sum fun i _ => ?_).trans this
      rw [← na]; omega
    · rw [← nb]; exact H.three.2.1 _ ((eB _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.1
      rw [arithDefect,sB] at this
      refine (sum_le_sum fun i _ => ?_).trans this
      rw [← nb]; omega
    · rw [← nc]; exact H.three.2.2 _ ((eC _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.2
      rw [arithDefect,sC] at this
      refine (sum_le_sum fun i _ => ?_).trans this
      rw [← nc]; omega
  have L : ∀ p ∈ Q, ∃ q < 27, On a b c p.1 p.2 q := by
    intro p hp
    obtain ⟨h0,h1,h5⟩ := hQ p hp
    refine h.line h0 h1 (P := (range 7).filter (PtOn a b c p.1 p.2)) ?_
      fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    refine h5.trans ((card_le_card_of_injOn Prod.fst (t := ((range 7).filter (PtOn a b c p.1 p.2)).image a) (fun t ht => ?_) fun t ht u hu e => ?_).trans card_image_le)
    · obtain ⟨x,⟨z,hz,y⟩,w⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨i,hi,e⟩ := (eA _).mp (mem_product.mp x).1
      obtain ⟨j,hj,f⟩ := (eB _).mp (mem_product.mp x).2
      obtain ⟨m,hm,g⟩ := (eC _).mp hz
      exact mem_coe.mpr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,j,hj,m,hm,by rw [e,f,g]; exact y,
        by rw [e,f]; linarith⟩,e⟩)
    · have x := (mem_filter.mp (mem_coe.mp ht)).2.2
      have y := (mem_filter.mp (mem_coe.mp hu)).2.2
      refine Prod.ext e ?_
      rw [← e] at y; linarith
  choose! φ hφ using L
  have inj : Set.InjOn φ Q := fun p hp q hq e => by
    by_contra k
    have := h.pairs (hφ p hp).1 (hφ q hq).1 (hφ p hp).2 (hφ q hq).2 k
    rw [e] at this; simp [AddSeven.pair] at this
  obtain ⟨S,hS,cS⟩ := exists_subset_card_eq (s := Q.image φ) (n := 4) (by rw [card_image_of_injOn inj]; omega)
  have back : ∀ t, ∃ p, t ∈ S → p ∈ Q ∧ φ p = t := fun t => by
    by_cases ht : t ∈ S
    · obtain ⟨p,hp,e⟩ := mem_image.mp (hS ht); exact ⟨p,fun _ => ⟨hp,e⟩⟩
    · exact ⟨0,fun k => absurd k ht⟩
  choose ψ hψ using back
  let e := S.orderEmbOfFin cS
  have lt : ∀ i j : Fin 4, i < j → e i < e j := fun i j k => e.strictMono k
  have me : ∀ i, e i ∈ S := fun i => orderEmbOfFin_mem _ _ _
  have sub : ∀ t ∈ ({e 0,e 1,e 2,e 3} : Finset ℕ), t ∈ S := fun t ht => by
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact me _
  have w : ∀ t ∈ S, t < 27 ∧ On a b c (ψ t).1 (ψ t).2 t := fun t ht => by
    have := hφ _ (hψ t ht).1; rwa [(hψ t ht).2] at this
  refine h.no_four (μ := fun t => (ψ t).1) (ν := fun t => (ψ t).2) (lt 0 1 (by decide)) (lt 1 2 (by decide))
    (lt 2 3 (by decide)) (w _ (me 3)).1 (fun t ht => ?_) fun t ht u hu ne k => ?_
  · have x := hψ t (sub t ht)
    exact ⟨(hQ _ x.1).1,(hQ _ x.1).2.1,(w t (sub t ht)).2⟩
  · exact ne (by rw [← (hψ t (sub t ht)).2,← (hψ u (sub u hu)).2]; exact congrArg φ k)

end OMA.S_g_gasca_maeztu_7


/-!
# The equation `a + b + c = 0`: two lines with five solutions have no solution in common

`five_lines_apart`: three sets of seven numbers with the counts of `AddClaim`. A solution is not on two different lines
that contain five solutions each.

By `GasAddClaim`, five solutions on a line are in one of 27 patterns. If two patterns have a common cell, symmetry
leaves two cases. In both, the numbers are geometric progressions with one ratio `g > 1`. The counts of the solutions
with one number then exclude the first case except for `g = 2` and `g = 3`, where the defect is more than nine, and the
second case for every `g`.
-/
namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
open Finset
open scoped Classical

variable {a b c : ℕ → ℝ} {μ ν : ℝ}

/-- The solutions `l` are on the line with slope `μ` through the solution `o`. -/
def Ln (a b c : ℕ → ℝ) (μ : ℝ) (o : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  Sol a b c o ∧ ∀ t ∈ l, Sol a b c t ∧ b t.2.1-b o.2.1 = μ*(a t.1-a o.1)

theorem Ln.turn {o : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Ln a b c μ o l) (h0 : μ ≠ 0) :
    Ln b c a (-(1+μ)/μ) (turn 1 o) (l.map (turn 1)) := by
  have rot {t} (s : Sol a b c t) : Sol b c a (AddSeven.turn 1 t) := by
    obtain ⟨x,y,z,e⟩ := s; exact ⟨y,z,x,by simp only [AddSeven.turn]; linarith⟩
  refine ⟨rot h.1,fun t ht => ?_⟩
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  obtain ⟨k,e⟩ := h.2 s hs
  refine ⟨rot k,?_⟩
  have e1 := k.2.2.2
  have e2 := h.1.2.2.2
  simp only [AddSeven.turn]
  rw [e]
  field_simp
  linarith

theorem Ln.mono {o : ℕ × ℕ × ℕ} {l l' : List (ℕ × ℕ × ℕ)} (h : Ln a b c μ o l) (s : ∀ t ∈ l', t ∈ l) : Ln a b c μ o l' :=
  ⟨h.1,fun t ht => h.2 t (s t ht)⟩

/-- The numbers with the opposite sign, in increasing order. -/
def rev7 (a : ℕ → ℝ) (i : ℕ) : ℝ := -a (6-i)
def opp (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (6-t.1,6-t.2.1,6-t.2.2)

theorem rev7_rev {i : ℕ} (h : i < 7) (a : ℕ → ℝ) : rev7 a (6-i) = -a i := by
  rw [rev7,show 6-(6-i) = i by omega]

theorem Ln.opp {o : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Ln a b c μ o l) :
    Ln (rev7 a) (rev7 b) (rev7 c) μ (opp o) (l.map opp) := by
  have rot {t} (s : Sol a b c t) : Sol (rev7 a) (rev7 b) (rev7 c) (AddSeven.opp t) := by
    obtain ⟨x,y,z,e⟩ := s
    refine ⟨by simp only [AddSeven.opp]; omega,by simp only [AddSeven.opp]; omega,by simp only [AddSeven.opp]; omega,?_⟩
    simp only [AddSeven.opp]; rw [rev7_rev x,rev7_rev y,rev7_rev z]; linarith
  refine ⟨rot h.1,fun t ht => ?_⟩
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  obtain ⟨k,e⟩ := h.2 s hs
  refine ⟨rot k,?_⟩
  simp only [AddSeven.opp]
  rw [rev7_rev k.1,rev7_rev k.2.1,rev7_rev h.1.1,rev7_rev h.1.2.1]; linarith

theorem cnt_rev {i : ℕ} (_ : i < 7) : cnt (rev7 a) (rev7 b) (rev7 c) i = cnt a b c (6-i) := by
  refine card_bij (fun j _ => 6-j) (fun j hj => ?_) (fun j hj k hk e => ?_) fun j hj => ?_
  · obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
    have x := mem_range.mp x
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),6-m,by omega,?_⟩
    simp only [rev7] at e; linarith
  · have := mem_range.mp (mem_filter.mp hj).1; have := mem_range.mp (mem_filter.mp hk).1; omega
  · obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
    have x := mem_range.mp x
    refine ⟨6-j,mem_filter.mpr ⟨mem_range.mpr (by omega),6-m,by omega,?_⟩,by omega⟩
    rw [rev7_rev x,rev7_rev hm,rev7]; linarith

theorem SevenEach.opp (h : SevenEach a b c) : SevenEach (rev7 a) (rev7 b) (rev7 c) := by
  have mo {f : ℕ → ℝ} (m : ∀ i j, i < j → j < 7 → f i < f j) : ∀ i j, i < j → j < 7 → rev7 f i < rev7 f j :=
    fun i j x y => by have := m (6-j) (6-i) (by omega) (by omega); simp only [rev7]; linarith
  have ro {a b c : ℕ → ℝ} (r : (∀ i < 7, 3 ≤ cnt a b c i) ∧ ∑ i ∈ range 7, (6-cnt a b c i) ≤ 9) :
      (∀ i < 7, 3 ≤ cnt (rev7 a) (rev7 b) (rev7 c) i) ∧ ∑ i ∈ range 7, (6-cnt (rev7 a) (rev7 b) (rev7 c) i) ≤ 9 := by
    refine ⟨fun i hi => by rw [cnt_rev hi]; exact r.1 _ (by omega),?_⟩
    rw [sum_congr rfl fun i hi => by rw [cnt_rev (mem_range.mp hi)]]
    rw [sum_range_reflect (fun i => 6-cnt a b c i) 7]
    exact r.2
  exact ⟨mo h.ma,mo h.mb,mo h.mc,ro h.ra,ro h.rb,ro h.rc⟩

/-- A number with three solutions has one outside two given ones. -/
theorem third {i : ℕ} (h : 3 ≤ cnt a b c i) (x y : ℕ) : ∃ j < 7, j ≠ x ∧ j ≠ y ∧ ∃ m < 7, a i+b j+c m = 0 := by
  by_contra! n
  have s : (range 7).filter (Has a b c i) ⊆ {x,y} := fun j hj => by
    obtain ⟨u,m,hm,e⟩ := mem_filter.mp hj
    by_contra k
    simp only [mem_insert,mem_singleton,not_or] at k
    exact n j (mem_range.mp u) k.1 k.2 m hm e
  have := (card_le_card s).trans card_le_two
  unfold cnt at h; omega

/-- The two slopes are `-1/g` and `-g`. -/
theorem slopes {P A R : ℝ} (hP : 0 < P) (m1 : 0 < 1+μ) (n1 : 1+ν < 0) (e1 : (1+μ)*R = (1+ν)*A)
    (e2 : (1+μ)*A = (1+ν)*P) (e3 : μ*R = ν*P) : ∃ g, 1 < g ∧ μ*g = -1 ∧ ν = -g := by
  have m1' := m1.ne'
  let g := -(1+ν)/(1+μ)
  have g0 : 0 < g := div_pos (by linarith) m1
  have hg : 1+ν = -g*(1+μ) := by simp only [g]; field_simp
  have A1 : A = -g*P := mul_left_cancel₀ m1' (by rw [e2,hg]; ring)
  have R1 : R = g^2*P := mul_left_cancel₀ m1' (by rw [e1,hg,A1]; ring)
  have n : ν = μ*g^2 := mul_right_cancel₀ hP.ne' (by rw [← e3,R1]; ring)
  have k : (g+1)*(μ*g+1) = 0 := by linear_combination (-1:ℝ)*n+hg
  have k' : μ*g = -1 := by
    rcases mul_eq_zero.mp k with x | x
    · linarith
    · linarith
  have n' : ν = -g := by rw [n]; linear_combination g*k'
  exact ⟨g,by linarith,k',n'⟩

theorem step_g {g x y : ℝ} (hg : 1 < g) (m : μ*g = -1) (n : ν = -g) (e : (1+μ)*y = (1+ν)*x) : y = -g*x := by
  have : (g-1)*y = (g-1)*(-g*x) := by rw [n] at e; linear_combination g*e-y*m
  exact mul_left_cancel₀ (by linarith) this

/-- The numbers of solutions, if the numbers are integers times `p`. -/
theorem cnt_int {p : ℝ} (hp : p ≠ 0) {u : ℕ → ℤ} {A B C : ℝ} (o : A+B+C = 0) (ha : ∀ i < 7, a i-A = p*u i)
    (hb : ∀ i < 7, b i-B = p*u i) {m : ℕ} {z : ℤ} (hc : c m-C = p*z) :
    cnt c a b m ≤ ((range 7).filter fun i => ∃ j ∈ range 7, z+u i+u j = 0).card := by
  refine card_le_card fun i hi => ?_
  obtain ⟨x,j,hj,e⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨x,j,mem_range.mpr hj,?_⟩
  have := ha i (mem_range.mp x)
  have := hb j hj
  have k : p*((z:ℝ)+u i+u j) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.mp k).resolve_left hp

/-- A number that has a solution is an integer times `p`. -/
theorem int_of {p : ℝ} {u : ℕ → ℤ} {A B C : ℝ} (o : A+B+C = 0) (ha : ∀ i < 7, a i-A = p*u i)
    (hb : ∀ i < 7, b i-B = p*u i) {m : ℕ} (h : 3 ≤ cnt c a b m) :
    ∃ i < 7, ∃ j < 7, c m-C = p*((-(u i+u j) : ℤ) : ℝ) := by
  obtain ⟨i,hi,-,-,j,hj,e⟩ := third h 0 0
  refine ⟨i,hi,j,hj,?_⟩
  have := ha i hi
  have := hb j hj
  push_cast; linarith

def two (i : ℕ) : ℤ := match i with | 0 => -4 | 1 => -2 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 4
def thr (i : ℕ) : ℤ := match i with | 0 => -9 | 1 => -3 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => 3 | _ => 9

theorem two_table : ∀ i ∈ range 7, ∀ j ∈ range 7, (2 < -(two i+two j) ∨ -(two i+two j) < -2) →
    ((range 7).filter fun k => ∃ l ∈ range 7, -(two i+two j)+two k+two l = 0).card ≤ 4 := by decide +kernel

/-- The numbers of the first case, and of the second. -/
def one (g p q : ℝ) (i : ℕ) : ℝ :=
  match i with | 0 => -g^2*q | 1 => -g*p | 2 => -q | 3 => 0 | 4 => p | 5 => g*q | _ => g^2*p
def sec (g p q : ℝ) (i : ℕ) : ℝ :=
  match i with | 0 => -g*q | 1 => -g*p | 2 => 0 | 3 => p | 4 => q | 5 => g^2*p | _ => g^2*q

theorem one_same {g p q : ℝ} (hg : 1 < g) (p0 : 0 < p) (q0 : 0 < q) (pq : p < g*q) (qp : q < g*p) {i j : ℕ} (hi : i < 7)
    (hj : j < 7) (ne : i ≠ 3) (E : one g p q i+one g p q j = 0) : q = p := by
  have g0 : 0 < g := by linarith
  have x1 : p < g*p := by nlinarith
  have x2 : q < g*q := by nlinarith
  have x3 : g*p < g^2*p := by nlinarith
  have x4 : g*q < g^2*q := by nlinarith
  have x5 : g*p < g^2*q := by nlinarith
  have x6 : g*q < g^2*p := by nlinarith
  interval_cases i <;> first | exact absurd rfl ne | skip
  all_goals
    interval_cases j <;> simp only [one] at E <;>
      first
      | (exfalso; linarith)
      | linarith
      | exact mul_left_cancel₀ g0.ne' (by linarith)
      | exact mul_left_cancel₀ (pow_pos g0 2).ne' (by linarith)

theorem sec_same {g p q : ℝ} (hg : 1 < g) (p0 : 0 < p) (pq : p < q) (qp : q < g^2*p) {i j : ℕ} (hi : i < 7)
    (hj : j < 7) (ne : i ≠ 2) (E : sec g p q i+sec g p q j = 0) : q = g*p := by
  have g0 : 0 < g := by linarith
  have q0 : 0 < q := by linarith
  have x1 : p < g*p := by nlinarith
  have x2 : q < g*q := by nlinarith
  have x3 : g*p < g^2*p := by nlinarith
  have x4 : g*q < g^2*q := by nlinarith
  have x5 : g*p < g*q := by nlinarith
  interval_cases i <;> first | exact absurd rfl ne | skip
  all_goals
    interval_cases j <;> simp only [sec] at E <;>
      first
      | (exfalso; linarith)
      | linarith
      | exact mul_left_cancel₀ g0.ne' (by linarith)

theorem one_ratio {g : ℝ} (hg : 1 < g) {i j : ℕ} (hi : i < 7) (hj : j < 7) (n1 : i ≠ 1) (n4 : i ≠ 4)
    (E : one g 1 1 i+one g 1 1 j+(g-1) = 0) : g = 2 ∨ g = 3 := by
  have u : 0 < g-1 := by linarith
  have u2 := mul_pos u u
  interval_cases i <;> first | exact absurd rfl n1 | exact absurd rfl n4 | skip
  all_goals
    interval_cases j <;> simp only [one] at E <;>
      first
      | (exfalso; linarith)
      | (left; linarith)
      | (right; linarith)

theorem sec_none {g : ℝ} (hg : 1 < g) {i j : ℕ} (hi : i < 7) (hj : j < 7) (n1 : i ≠ 1) (n3 : i ≠ 3)
    (E : sec g 1 g i+sec g 1 g j+(g-1) = 0) : False := by
  have u : 0 < g-1 := by linarith
  have u2 := mul_pos u u
  have u3 := mul_pos u2 u
  interval_cases i <;> first | exact absurd rfl n1 | exact absurd rfl n3 | skip
  all_goals
    interval_cases j <;> simp only [sec] at E <;>
      linarith

theorem one_scale (g q : ℝ) {i : ℕ} (hi : i < 7) : one g q q i = q*one g 1 1 i := by
  interval_cases i <;> simp only [one] <;> ring
theorem sec_scale (g p : ℝ) {i : ℕ} (hi : i < 7) : sec g p (g*p) i = p*sec g 1 g i := by
  interval_cases i <;> simp only [sec] <;> ring

/-- The first case: the patterns 4 and 13. -/
theorem SevenEach.no_first (h : SevenEach a b c) (l1 : Ln a b c μ (3,3,3) [(6,1,1),(5,2,2),(1,4,4),(0,5,5)])
    (l2 : Ln a b c ν (3,3,3) [(1,6,1),(2,5,2),(4,1,4),(5,0,5)]) : False := by
  obtain ⟨⟨-,-,-,o⟩,l1⟩ := l1
  replace l2 := l2.2
  simp only [List.forall_mem_cons,Sol] at l1 l2 o
  obtain ⟨⟨⟨-,-,-,s1⟩,t1⟩,⟨⟨-,-,-,s2⟩,t2⟩,⟨⟨-,-,-,s3⟩,t3⟩,⟨⟨-,-,-,s4⟩,t4⟩,-⟩ := l1
  obtain ⟨⟨⟨-,-,-,s5⟩,t5⟩,⟨⟨-,-,-,s6⟩,t6⟩,⟨⟨-,-,-,s7⟩,t7⟩,⟨⟨-,-,-,s8⟩,t8⟩,-⟩ := l2
  have a01 := h.ma 0 1 (by omega) (by omega); have a12 := h.ma 1 2 (by omega) (by omega)
  have a23 := h.ma 2 3 (by omega) (by omega); have a34 := h.ma 3 4 (by omega) (by omega)
  have a45 := h.ma 4 5 (by omega) (by omega); have a56 := h.ma 5 6 (by omega) (by omega)
  have c01 := h.mc 0 1 (by omega) (by omega); have c12 := h.mc 1 2 (by omega) (by omega)
  have c23 := h.mc 2 3 (by omega) (by omega)
  have m1 : 0 < 1+μ := by
    by_contra n
    have := mul_nonneg (show 0 ≤ -(1+μ) by linarith) (show 0 ≤ a 6-a 3 by linarith)
    linarith
  have n1 : 1+ν < 0 := by
    by_contra n
    have := mul_nonneg (show 0 ≤ 1+ν by linarith) (show 0 ≤ -(a 1-a 3) by linarith)
    linarith
  obtain ⟨g,hg,hm,hn⟩ := slopes (P := a 4-a 3) (A := a 1-a 3) (R := a 6-a 3) (by linarith) m1 n1
    (by linarith) (by linarith) (by linarith)
  have e1 := step_g (x := a 4-a 3) (y := a 1-a 3) hg hm hn (by linarith)
  have e6 := step_g (x := a 1-a 3) (y := a 6-a 3) hg hm hn (by linarith)
  have e5 := step_g (x := a 2-a 3) (y := a 5-a 3) hg hm hn (by linarith)
  have e0 := step_g (x := a 5-a 3) (y := a 0-a 3) hg hm hn (by linarith)
  obtain ⟨p,hp⟩ : ∃ p, a 4-a 3 = p := ⟨_,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q, a 2-a 3 = -q := ⟨-(a 2-a 3),by ring⟩
  rw [hp] at e1; rw [e1] at e6; rw [hq] at e5; rw [e5] at e0
  rw [e6] at t1; rw [e5] at t2 t8; rw [e1] at t3 t5; rw [e0] at t4; rw [hq] at t6; rw [hp] at t7
  subst hn
  have f1 : b 1-b 3 = -g*p := by rw [t7]
  have f2 : b 2-b 3 = -q := by rw [t2]; linear_combination q*hm
  have f4 : b 4-b 3 = p := by rw [t3]; linear_combination (-p)*hm
  have f5 : b 5-b 3 = g*q := by rw [t6]; ring
  have f6 : b 6-b 3 = g^2*p := by rw [t5]; ring
  have f0 : b 0-b 3 = -g^2*q := by rw [t8]; ring
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have pq : p < g*q := by linarith
  have qp : q < g*p := by linarith
  clear t1 t2 t3 t4 t5 t6 t7 t8 m1 n1 hm
  have e6 : a 6-a 3 = g^2*p := by rw [e6]; ring
  have e5 : a 5-a 3 = g*q := by rw [e5]; ring
  have e0 : a 0-a 3 = -g^2*q := by rw [e0]; ring
  have va : ∀ i < 7, a i-a 3 = one g p q i := by
    intro i hi; interval_cases i <;> simp only [one,sub_self] <;> assumption
  have vb : ∀ i < 7, b i-b 3 = one g p q i := by
    intro i hi; interval_cases i <;> simp only [one,sub_self] <;> assumption
  have same : q = p := by
    obtain ⟨i,hi,ne,-,j,hj,e⟩ := third (h.rc.1 3 (by omega)) 3 3
    exact one_same hg p0 q0 pq qp hi hj ne (by rw [← va i hi,← vb j hj]; linarith)
  subst same
  have k4 : c 4-c 3 = (g-1)*q := by linarith
  have k2 : c 2-c 3 = -(g-1)*q := by linarith
  have k1 : c 1-c 3 = -(g^2-g)*q := by linarith
  have k5 : c 5-c 3 = (g^2-g)*q := by linarith
  have cases : g = 2 ∨ g = 3 := by
    obtain ⟨i,hi,n1,n4,j,hj,e⟩ := third (h.rc.1 4 (by omega)) 1 4
    refine one_ratio hg hi hj n1 n4 ((mul_eq_zero.mp (?_ : q*_ = 0)).resolve_left q0.ne')
    rw [mul_add,mul_add,← one_scale g q hi,← one_scale g q hj,← va i hi,← vb j hj]; linarith
  have c56 := h.mc 5 6 (by omega) (by omega)
  clear s1 s2 s3 s4 s5 s6 s7 s8 a01 a12 a23 a34 a45 a56 c12 c23 e0 e1 e5 e6 hq hp f0 f1 f2 f4 f5 f6 pq qp
  have S := h.rc.2
  simp only [sum_range_succ,sum_range_zero,zero_add] at S
  rcases cases with rfl | rfl
  · have ha : ∀ i < 7, a i-a 3 = q*(two i:ℝ) := by
      intro i hi; rw [va i hi]; interval_cases i <;> simp only [one,two] <;> push_cast <;> ring
    have hb : ∀ i < 7, b i-b 3 = q*(two i:ℝ) := by
      intro i hi; rw [vb i hi]; interval_cases i <;> simp only [one,two] <;> push_cast <;> ring
    have r1 := cnt_int (c := c) q0.ne' (m := 1) (z := -2) o ha hb (by push_cast; linarith)
    have r2 := cnt_int (c := c) q0.ne' (m := 2) (z := -1) o ha hb (by push_cast; linarith)
    have r4 := cnt_int (c := c) q0.ne' (m := 4) (z := 1) o ha hb (by push_cast; linarith)
    have r5 := cnt_int (c := c) q0.ne' (m := 5) (z := 2) o ha hb (by push_cast; linarith)
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (-2:ℤ)+two i+two j = 0).card = 5 by decide +kernel] at r1
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (-1:ℤ)+two i+two j = 0).card = 4 by decide +kernel] at r2
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (1:ℤ)+two i+two j = 0).card = 4 by decide +kernel] at r4
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (2:ℤ)+two i+two j = 0).card = 5 by decide +kernel] at r5
    have r0 : cnt c a b 0 ≤ 4 := by
      obtain ⟨i,hi,j,hj,e⟩ := int_of o ha hb (h.rc.1 0 (by omega))
      refine (cnt_int q0.ne' o ha hb e).trans (two_table i (mem_range.mpr hi) j (mem_range.mpr hj) (Or.inr ?_))
      have : q*((-(two i+two j) : ℤ) : ℝ) < q*(-2) := by linarith
      exact_mod_cast lt_of_mul_lt_mul_left this q0.le
    have r6 : cnt c a b 6 ≤ 4 := by
      obtain ⟨i,hi,j,hj,e⟩ := int_of o ha hb (h.rc.1 6 (by omega))
      refine (cnt_int q0.ne' o ha hb e).trans (two_table i (mem_range.mpr hi) j (mem_range.mpr hj) (Or.inl ?_))
      have : q*2 < q*((-(two i+two j) : ℤ) : ℝ) := by linarith
      exact_mod_cast lt_of_mul_lt_mul_left this q0.le
    omega
  · have ha : ∀ i < 7, a i-a 3 = q*(thr i:ℝ) := by
      intro i hi; rw [va i hi]; interval_cases i <;> simp only [one,thr] <;> push_cast <;> ring
    have hb : ∀ i < 7, b i-b 3 = q*(thr i:ℝ) := by
      intro i hi; rw [vb i hi]; interval_cases i <;> simp only [one,thr] <;> push_cast <;> ring
    have r1 := cnt_int (c := c) q0.ne' (m := 1) (z := -6) o ha hb (by push_cast; linarith)
    have r2 := cnt_int (c := c) q0.ne' (m := 2) (z := -2) o ha hb (by push_cast; linarith)
    have r4 := cnt_int (c := c) q0.ne' (m := 4) (z := 2) o ha hb (by push_cast; linarith)
    have r5 := cnt_int (c := c) q0.ne' (m := 5) (z := 6) o ha hb (by push_cast; linarith)
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (-6:ℤ)+thr i+thr j = 0).card = 3 by decide +kernel] at r1
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (-2:ℤ)+thr i+thr j = 0).card = 3 by decide +kernel] at r2
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (2:ℤ)+thr i+thr j = 0).card = 3 by decide +kernel] at r4
    rw [show ((range 7).filter fun i => ∃ j ∈ range 7, (6:ℤ)+thr i+thr j = 0).card = 3 by decide +kernel] at r5
    omega

/-- The second case: the patterns 0 and 11. -/
theorem SevenEach.no_second (h : SevenEach a b c) (l1 : Ln a b c μ (2,2,4) [(6,0,2),(5,1,3),(1,3,5),(0,4,6)])
    (l2 : Ln a b c ν (2,2,4) [(0,6,2),(1,5,3),(3,1,5),(4,0,6)]) : False := by
  obtain ⟨⟨-,-,-,o⟩,l1⟩ := l1
  replace l2 := l2.2
  simp only [List.forall_mem_cons,Sol] at l1 l2 o
  obtain ⟨⟨⟨-,-,-,s1⟩,t1⟩,⟨⟨-,-,-,s2⟩,t2⟩,⟨⟨-,-,-,s3⟩,t3⟩,⟨⟨-,-,-,s4⟩,t4⟩,-⟩ := l1
  obtain ⟨⟨⟨-,-,-,s5⟩,t5⟩,⟨⟨-,-,-,s6⟩,t6⟩,⟨⟨-,-,-,s7⟩,t7⟩,⟨⟨-,-,-,s8⟩,t8⟩,-⟩ := l2
  have a01 := h.ma 0 1 (by omega) (by omega); have a12 := h.ma 1 2 (by omega) (by omega)
  have a23 := h.ma 2 3 (by omega) (by omega); have a34 := h.ma 3 4 (by omega) (by omega)
  have a45 := h.ma 4 5 (by omega) (by omega); have a56 := h.ma 5 6 (by omega) (by omega)
  have c23 := h.mc 2 3 (by omega) (by omega); have c34 := h.mc 3 4 (by omega) (by omega)
  have m1 : 0 < 1+μ := by
    by_contra n
    have := mul_nonneg (show 0 ≤ -(1+μ) by linarith) (show 0 ≤ a 6-a 2 by linarith)
    linarith
  have n1 : 1+ν < 0 := by
    by_contra n
    have := mul_nonneg (show 0 ≤ 1+ν by linarith) (show 0 ≤ -(a 0-a 2) by linarith)
    linarith
  obtain ⟨g,hg,hm,hn⟩ := slopes (P := a 4-a 2) (A := a 0-a 2) (R := a 6-a 2) (by linarith) m1 n1
    (by linarith) (by linarith) (by linarith)
  have e0 := step_g (x := a 4-a 2) (y := a 0-a 2) hg hm hn (by linarith)
  have e6 := step_g (x := a 0-a 2) (y := a 6-a 2) hg hm hn (by linarith)
  have e1 := step_g (x := a 3-a 2) (y := a 1-a 2) hg hm hn (by linarith)
  have e5 := step_g (x := a 1-a 2) (y := a 5-a 2) hg hm hn (by linarith)
  obtain ⟨p,hp⟩ : ∃ p, a 3-a 2 = p := ⟨_,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q, a 4-a 2 = q := ⟨_,rfl⟩
  rw [hq] at e0; rw [e0] at e6; rw [hp] at e1; rw [e1] at e5
  rw [e1] at t3 t6; rw [e0] at t4 t5; rw [hp] at t7; rw [hq] at t8
  subst hn
  have f0 : b 0-b 2 = -g*q := t8
  have f1 : b 1-b 2 = -g*p := t7
  have f3 : b 3-b 2 = p := by rw [t3]; linear_combination (-p)*hm
  have f4 : b 4-b 2 = q := by rw [t4]; linear_combination (-q)*hm
  have f5 : b 5-b 2 = g^2*p := by rw [t6]; ring
  have f6 : b 6-b 2 = g^2*q := by rw [t5]; ring
  have e6 : a 6-a 2 = g^2*q := by rw [e6]; ring
  have e5 : a 5-a 2 = g^2*p := by rw [e5]; ring
  have p0 : 0 < p := by linarith
  have pq : p < q := by linarith
  have qp : q < g^2*p := by linarith
  clear t1 t2 t3 t4 t5 t6 t7 t8 m1 n1 hm
  have va : ∀ i < 7, a i-a 2 = sec g p q i := by
    intro i hi; interval_cases i <;> simp only [sec,sub_self] <;> assumption
  have vb : ∀ i < 7, b i-b 2 = sec g p q i := by
    intro i hi; interval_cases i <;> simp only [sec,sub_self] <;> assumption
  have same : q = g*p := by
    obtain ⟨i,hi,ne,-,j,hj,e⟩ := third (h.rc.1 4 (by omega)) 2 2
    exact sec_same hg p0 pq qp hi hj ne (by rw [← va i hi,← vb j hj]; linarith)
  subst same
  have k5 : c 5-c 4 = (g-1)*p := by linarith
  obtain ⟨i,hi,n1,n3,j,hj,e⟩ := third (h.rc.1 5 (by omega)) 1 3
  refine sec_none hg hi hj n1 n3 ((mul_eq_zero.mp (?_ : p*_ = 0)).resolve_left p0.ne')
  rw [mul_add,mul_add,← sec_scale g p hi,← sec_scale g p hj,← va i hi,← vb j hj]; linarith

/-! ### The common cell of two patterns -/

/-- From the cell `n`, the cell `t` lies in the direction from cell 0 to cell 1 of the pattern `q`. -/
def ahead (q : ℕ) (n t : ℕ × ℕ × ℕ) : Bool :=
  (if (cell q 0).1 < (cell q 1).1 then decide (n.1 < t.1) else decide (t.1 < n.1)) &&
  (if (cell q 0).2.1 < (cell q 1).2.1 then decide (n.2.1 < t.2.1) else decide (t.2.1 < n.2.1)) &&
  (if (cell q 0).2.2 < (cell q 1).2.2 then decide (n.2.2 < t.2.2) else decide (t.2.2 < n.2.2))

theorem on_table : (upTo 27 fun q => upTo 7 fun i => upTo 7 fun j => upTo 7 fun m =>
    (cells 0 q).contains (i,j,m) || !(cells 0 q).all fun n => ahead q n (i,j,m) || ahead q (i,j,m) n) = true := by
  decide +kernel

theorem mono_iff (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (hj : j < 7) : a i < a j ↔ i < j :=
  ⟨lt_of h hi,fun e => h i j e hj⟩

theorem cell_lt : ∀ q < 27, ∀ n < 5, (cell q n).1 < 7 ∧ (cell q n).2.1 < 7 ∧ (cell q n).2.2 < 7 := by decide
theorem cell_ne' : ∀ q < 27, (cell q 0).1 ≠ (cell q 1).1 ∧ (cell q 0).2.1 ≠ (cell q 1).2.1 ∧
    (cell q 0).2.2 ≠ (cell q 1).2.2 := by decide

/-- The same direction in the numbers gives the same direction in the indices. -/
theorem dir_index (h : ∀ i j, i < j → j < 7 → a i < a j) {i j k l : ℕ} (hi : i < 7) (hj : j < 7) (hk : k < 7) (hl : l < 7)
    (ne : k ≠ l) {x : ℝ} (hx : 0 < x) (e : a j-a i = x*(a l-a k)) :
    (if k < l then decide (i < j) else decide (j < i)) = true := by
  split_ifs with s
  · rw [decide_eq_true_eq,← mono_iff h hi hj]
    have := mul_pos hx (sub_pos.mpr (h k l s hl)); linarith
  · rw [decide_eq_true_eq,← mono_iff h hj hi]
    have := mul_pos hx (sub_pos.mpr (h l k (by omega) hk)); linarith

/-- All solutions on the line of a pattern are in its five cells. -/
theorem SevenEach.on_cells (h : SevenEach a b c) {q : ℕ} (hq : q < 27) (o : On a b c μ ν q)
    {t : ℕ × ℕ × ℕ} (ht : Sol a b c t) (l : b t.2.1 = μ*a t.1-ν) : t ∈ cells 0 q := by
  obtain ⟨i,j,m⟩ := t
  obtain ⟨hi,hj,hm,e⟩ := ht
  simp only at hi hj hm e l
  have T := upTo_iff (upTo_iff (upTo_iff (upTo_iff on_table hq) hi) hj) hm
  rcases Bool.or_eq_true _ _ ▸ T with T | T
  · exact List.contains_iff_mem.mp T
  by_contra out
  refine absurd ?_ (Bool.not_eq_true _ ▸ (Bool.not_eq_true' _ ▸ T : _ = false) : ¬ _ = true)
  refine List.all_eq_true.mpr fun n hn => ?_
  have key : ∀ k < 5, n = cell q k → (ahead q n (i,j,m) || ahead q (i,j,m) n) = true := by
    rintro k hk rfl
    obtain ⟨n1,n2,n3⟩ := cell_lt q hq k hk
    obtain ⟨z1,z2,z3⟩ := cell_lt q hq 0 (by omega)
    obtain ⟨w1,w2,w3⟩ := cell_lt q hq 1 (by omega)
    obtain ⟨d1,d2,d3⟩ := cell_ne' q hq
    obtain ⟨⟨-,-,-,s⟩,sl⟩ := o k hk
    obtain ⟨⟨-,-,-,u⟩,ul⟩ := o 0 (by omega)
    obtain ⟨⟨-,-,-,v⟩,vl⟩ := o 1 (by omega)
    have da : a (cell q 1).1-a (cell q 0).1 ≠ 0 := fun e => d1 (inj_of h.ma z1 w1 (by linarith))
    obtain ⟨x,hx⟩ : ∃ x, a i-a (cell q k).1 = x*(a (cell q 1).1-a (cell q 0).1) :=
      ⟨_,(div_mul_cancel₀ _ da).symm⟩
    have hy : b j-b (cell q k).2.1 = x*(b (cell q 1).2.1-b (cell q 0).2.1) := by
      rw [l,sl,vl,ul]; linear_combination μ*hx
    have hz : c m-c (cell q k).2.2 = x*(c (cell q 1).2.2-c (cell q 0).2.2) := by linear_combination e-s-x*v+x*u-hx-hy
    rcases lt_trichotomy x 0 with x0 | rfl | x0
    · refine Bool.or_eq_true _ _ ▸ Or.inr ?_
      simp only [ahead,Bool.and_eq_true]
      exact ⟨⟨dir_index h.ma hi n1 z1 w1 d1 (neg_pos.mpr x0) (by linarith),
        dir_index h.mb hj n2 z2 w2 d2 (neg_pos.mpr x0) (by linarith)⟩,
        dir_index h.mc hm n3 z3 w3 d3 (neg_pos.mpr x0) (by linarith)⟩
    · refine absurd ?_ out
      have e1 := inj_of h.ma hi n1 (by linarith)
      have e2 := inj_of h.mb hj n2 (by linarith)
      have e3 := inj_of h.mc hm n3 (by linarith)
      rw [show (i,j,m) = cell q k from Prod.ext e1 (Prod.ext e2 e3)]; exact hn
    · refine Bool.or_eq_true _ _ ▸ Or.inl ?_
      simp only [ahead,Bool.and_eq_true]
      exact ⟨⟨dir_index h.ma n1 hi z1 w1 d1 x0 hx,dir_index h.mb n2 hj z2 w2 d2 x0 hy⟩,
        dir_index h.mc n3 hm z3 w3 d3 x0 hz⟩
  simp only [cells,AddSeven.turn,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with x | x | x | x | x <;> exact key _ (by omega) x

/-- The pairs of patterns that have a common cell and are not excluded by the counts. -/
def meets : List (ℕ × ℕ) := [(4,13),(13,22),(22,4),(0,11),(9,20),(18,2),(26,6),(8,15),(17,24)]

set_option maxRecDepth 100000 in
theorem meet_table : (upTo 27 fun q => upTo 27 fun r => !(cells 0 q).any (cells 0 r).contains || !pair q r ||
    meets.contains (q,r) || meets.contains (r,q)) = true := by decide +kernel

theorem On.ln {q : ℕ} (o : On a b c μ ν q) {t : ℕ × ℕ × ℕ} (ht : t ∈ cells 0 q) : Ln a b c μ t (cells 0 q) := by
  have H : ∀ s ∈ cells 0 q, Sol a b c s ∧ b s.2.1 = μ*a s.1-ν := mem_cells fun n hn => o n hn
  exact ⟨(H t ht).1,fun s hs => ⟨(H s hs).1,by rw [(H s hs).2,(H t ht).2]; ring⟩⟩

theorem SevenEach.no_meets (h : SevenEach a b c) {μ' ν' : ℝ} (h0 : μ ≠ 0) (h1 : μ ≠ -1) (h0' : μ' ≠ 0) (h1' : μ' ≠ -1)
    {q r : ℕ} (m : (q,r) ∈ meets) (o : On a b c μ ν q) (o' : On a b c μ' ν' r) : False := by
  have k {x : ℝ} (x0 : x ≠ 0) (x1 : x ≠ -1) : -(1+x)/x ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr fun e => x1 (by linarith)) x0
  simp only [meets,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with m | m | m | m | m | m | m | m | m <;> obtain ⟨rfl,rfl⟩ := m
  · exact h.no_first ((o.ln (t := (3,3,3)) (by decide)).mono (by decide)) ((o'.ln (t := (3,3,3)) (by decide)).mono (by decide))
  · exact h.turn.no_first (((o.ln (t := (3,3,3)) (by decide)).turn h0).mono (by decide))
      (((o'.ln (t := (3,3,3)) (by decide)).turn h0').mono (by decide))
  · exact h.turn.turn.no_first ((((o.ln (t := (3,3,3)) (by decide)).turn h0).turn (k h0 h1)).mono (by decide))
      ((((o'.ln (t := (3,3,3)) (by decide)).turn h0').turn (k h0' h1')).mono (by decide))
  · exact h.no_second ((o.ln (t := (2,2,4)) (by decide)).mono (by decide)) ((o'.ln (t := (2,2,4)) (by decide)).mono (by decide))
  · exact h.turn.no_second (((o.ln (t := (4,2,2)) (by decide)).turn h0).mono (by decide))
      (((o'.ln (t := (4,2,2)) (by decide)).turn h0').mono (by decide))
  · exact h.turn.turn.no_second ((((o.ln (t := (2,4,2)) (by decide)).turn h0).turn (k h0 h1)).mono (by decide))
      ((((o'.ln (t := (2,4,2)) (by decide)).turn h0').turn (k h0' h1')).mono (by decide))
  · exact h.turn.turn.opp.no_second ((((o.ln (t := (4,2,4)) (by decide)).turn h0).turn (k h0 h1)).opp.mono (by decide))
      ((((o'.ln (t := (4,2,4)) (by decide)).turn h0').turn (k h0' h1')).opp.mono (by decide))
  · exact h.opp.no_second ((o.ln (t := (4,4,2)) (by decide)).opp.mono (by decide))
      ((o'.ln (t := (4,4,2)) (by decide)).opp.mono (by decide))
  · exact h.turn.opp.no_second (((o.ln (t := (2,4,4)) (by decide)).turn h0).opp.mono (by decide))
      (((o'.ln (t := (2,4,4)) (by decide)).turn h0').opp.mono (by decide))

theorem SevenEach.apart (h : SevenEach a b c) {μ' ν' : ℝ} (h0 : μ ≠ 0) (h1 : μ ≠ -1) (h0' : μ' ≠ 0) (h1' : μ' ≠ -1)
    (ne : (μ,ν) ≠ (μ',ν')) {q r : ℕ} (hq : q < 27) (hr : r < 27) (o : On a b c μ ν q) (o' : On a b c μ' ν' r)
    {t : ℕ × ℕ × ℕ} (ht : Sol a b c t) (l : b t.2.1 = μ*a t.1-ν) (l' : b t.2.1 = μ'*a t.1-ν') : False := by
  have m := h.on_cells hq o ht l
  have m' := h.on_cells hr o' ht l'
  have T := upTo_iff (upTo_iff meet_table hq) hr
  rw [show (cells 0 q).any (cells 0 r).contains = true from List.any_eq_true.mpr ⟨t,m,List.contains_iff_mem.mpr m'⟩,
    h.pairs hq hr o o' ne] at T
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at T
  rcases T with T | T
  · exact h.no_meets h0 h1 h0' h1' T o o'
  · exact h.no_meets h0' h1' h0 h1 T o' o

end AddSeven

open AddSeven Finset in
open scoped Classical in
/-- **Two different lines with at least five solutions of `a + b + c = 0` each have no solution in common.** -/
theorem five_lines_apart {A B C : Finset ℝ} {S : ℝ → ℝ → Prop} (H : CarrierNumbers (fun a b c => a+b+c = 0) S A B C)
    {p q : ℝ × ℝ} (hp : p.1 ≠ 0 ∧ p.1 ≠ -1) (hq : q.1 ≠ 0 ∧ q.1 ≠ -1) (ne : p ≠ q)
    (p5 : 5 ≤ ((A ×ˢ B).filter fun t => (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2-t.1*p.1+p.2 = 0).card)
    (q5 : 5 ≤ ((A ×ˢ B).filter fun t => (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2-t.1*q.1+q.2 = 0).card) {t : ℝ × ℝ}
    (tA : t.1 ∈ A) (tB : t.2 ∈ B) (tC : ∃ c ∈ C, t.1+t.2+c = 0) (tp : t.2-t.1*p.1+p.2 = 0)
    (tq : t.2-t.1*q.1+q.2 = 0) : False := by
  obtain ⟨a,ma,eA,sA⟩ := sorted_seven H.seven.1
  obtain ⟨b,mb,eB,sB⟩ := sorted_seven H.seven.2.1
  obtain ⟨c,mc,eC,sC⟩ := sorted_seven H.seven.2.2
  have ia : ∀ i < 7, ∀ j < 7, a i = a j → i = j := fun i hi j hj => inj_of ma hi hj
  have ib : ∀ i < 7, ∀ j < 7, b i = b j → i = j := fun i hi j hj => inj_of mb hi hj
  have ic : ∀ i < 7, ∀ j < 7, c i = c j → i = j := fun i hi j hj => inj_of mc hi hj
  have na := count_eq (f := a) eB eC ib
  have nb := count_eq (f := b) eC eA ic
  have nc := count_eq (f := c) eA eB ia
  have h : SevenEach a b c := by
    refine ⟨ma,mb,mc,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩⟩
    · rw [← na]; exact H.three.1 _ ((eA _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.1
      rw [arithDefect,sA] at this
      refine (sum_le_sum fun i _ => ?_).trans this
      rw [← na]; omega
    · rw [← nb]; exact H.three.2.1 _ ((eB _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.1
      rw [arithDefect,sB] at this
      refine (sum_le_sum fun i _ => ?_).trans this
      rw [← nb]; omega
    · rw [← nc]; exact H.three.2.2 _ ((eC _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.2
      rw [arithDefect,sC] at this
      refine (sum_le_sum fun i _ => ?_).trans this
      rw [← nc]; omega
  have L {p : ℝ × ℝ} (hp : p.1 ≠ 0 ∧ p.1 ≠ -1)
      (h5 : 5 ≤ ((A ×ˢ B).filter fun t => (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2-t.1*p.1+p.2 = 0).card) :
      ∃ q < 27, On a b c p.1 p.2 q := by
    refine h.line hp.1 hp.2 (P := (range 7).filter (PtOn a b c p.1 p.2)) ?_
      fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    refine h5.trans ((card_le_card_of_injOn Prod.fst (t := ((range 7).filter (PtOn a b c p.1 p.2)).image a)
      (fun t ht => ?_) fun t ht u hu e => ?_).trans card_image_le)
    · obtain ⟨x,⟨z,hz,y⟩,w⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨i,hi,e⟩ := (eA _).mp (mem_product.mp x).1
      obtain ⟨j,hj,f⟩ := (eB _).mp (mem_product.mp x).2
      obtain ⟨m,hm,g⟩ := (eC _).mp hz
      exact mem_coe.mpr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,j,hj,m,hm,by rw [e,f,g]; exact y,
        by rw [e,f]; linarith⟩,e⟩)
    · have x := (mem_filter.mp (mem_coe.mp ht)).2.2
      have y := (mem_filter.mp (mem_coe.mp hu)).2.2
      refine Prod.ext e ?_
      rw [← e] at y; linarith
  obtain ⟨x,hx,ox⟩ := L hp p5
  obtain ⟨y,hy,oy⟩ := L hq q5
  obtain ⟨i,hi,ei⟩ := (eA _).mp tA
  obtain ⟨j,hj,ej⟩ := (eB _).mp tB
  obtain ⟨z,hz,e⟩ := tC
  obtain ⟨m,hm,em⟩ := (eC _).mp hz
  exact h.apart hp.1 hp.2 hq.1 hq.2 (fun e => ne (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)) hx hy ox oy
    (t := (i,j,m)) ⟨hi,hj,hm,by simp only; rw [ei,ej,em]; exact e⟩ (by simp only; rw [ei,ej]; linarith)
    (by simp only; rw [ei,ej]; linarith)

end OMA.S_g_gasca_maeztu_7


open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro A B C u d U P ne x y z bad
  have h : CarrierNumbers (fun a b c => a+b+c = 0) (fun x y => y+u = x) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  rcases bad with ⟨Q,n,hQ⟩ | ⟨p,q,v,pq,_,_,hp,hq,_,p5,q5,_,t,tp,tq,_⟩
  · have upper := addClaim A B C ne h Q (fun p ep =>
      ⟨(hQ p ep).1.1,(hQ p ep).1.2,(hQ p ep).2⟩)
    omega
  · obtain ⟨a,b,e⟩ := mem_filter.mp tp
    exact five_lines_apart h hp hq pq p5 q5 (mem_product.mp a).1 (mem_product.mp a).2 b e (mem_filter.mp tq).2.2
