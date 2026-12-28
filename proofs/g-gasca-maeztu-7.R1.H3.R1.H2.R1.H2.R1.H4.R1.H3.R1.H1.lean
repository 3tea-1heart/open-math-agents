import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# The three-line bound for (5,4,3)

This handles step H1 of the sign reduction of the line bound.
There are also cases in which all the numbers are positive.
The counts are for the positive numbers in the three sets. The
certificate branches on the equation a*b*c = 1, checking the row
bounds and exact relations on logarithms. At a complete table it
suffices to test centers at singleton intersections of five-cell sets.
The numerical data are rechecked in the kernel.

The original statement was adapted by @thatoneguy006.
-/

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def solCount (T : ℝ → ℝ → ℝ → Prop) (B C : Finset ℝ) (a : ℝ) : ℕ := (B.filter fun b => ∃ c ∈ C, T a b c).card
def arithDefect (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : ℕ :=
  ∑ a ∈ A, (6+(if ∃ x ∈ A, Sh x a then 1 else 0)-solCount T B C a)
structure CarrierNumbers (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : Prop where
  seven : A.card = 7 ∧ B.card = 7 ∧ C.card = 7
  three : (∀ a ∈ A, 3 ≤ solCount T B C a) ∧ (∀ b ∈ B, 3 ≤ solCount T C A b) ∧ ∀ c ∈ C, 3 ≤ solCount T A B c
  nine : arithDefect T Sh A B C ≤ 9 ∧ arithDefect T Sh B C A ≤ 9 ∧ arithDefect T Sh C A B ≤ 9
end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
def fit (s t : ℕ × ℕ × ℕ) : Bool :=
  (Nat.beq s.1 t.1 && Nat.beq s.2.1 t.2.1 && Nat.beq s.2.2 t.2.2) ||
  !((Nat.ble s.1 t.1 && Nat.ble s.2.1 t.2.1 && Nat.ble s.2.2 t.2.2) ||
    (Nat.ble t.1 s.1 && Nat.ble t.2.1 s.2.1 && Nat.ble t.2.2 s.2.2))
def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits f n + bif f n then 2^n else 0
def mask (t : ℕ × ℕ × ℕ) : ℕ := bits (fun p => fit t (p/49,p/7%7,p%7)) 343
def box (x y z : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.div (2^(49*(x+1))-1) (2^49-1)) (Nat.div (2^(7*(y+1))-1) 127)) (2^(z+1)-1)
def fast (t : ℕ × ℕ × ℕ) : ℕ :=
  2^343-1+2^(49*t.1+7*t.2.1+t.2.2+1)-box t.1 t.2.1 t.2.2-
    Nat.mul (box (6-t.1) (6-t.2.1) (6-t.2.2)) (2^(49*t.1+7*t.2.1+t.2.2))
def masks : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 2^343-1
  | t :: l => Nat.land (fast t) (masks l)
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
def out (x : ℕ) : ℕ → ℕ
  | 0 => 6 | 1 => 5 | 2 => x | 3 => 1 | _ => 0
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
def pair (q r : ℕ) : Bool := !(Nat.beq (q/9) (r/9) && Nat.beq (q%3) (r%3)) &&
  okRow (row (Nat.land (pm 0 q) (pm 0 r))) && okRow (row (Nat.land (pm 1 q) (pm 1 r))) &&
  okRow (row (Nat.land (pm 2 q) (pm 2 r)))
abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ
def fives : List Five :=
  [(0,1,2,3,4),(0,1,2,3,5),(0,1,2,3,6),(0,1,2,4,5),(0,1,2,4,6),(0,1,2,5,6),(0,1,3,4,5),(0,1,3,4,6),(0,1,3,5,6),
    (0,1,4,5,6),(0,2,3,4,5),(0,2,3,4,6),(0,2,3,5,6),(0,2,4,5,6),(0,3,4,5,6),(1,2,3,4,5),(1,2,3,4,6),(1,2,3,5,6),
    (1,2,4,5,6),(1,3,4,5,6),(2,3,4,5,6)]
def far (x y : ℕ) : ℕ := (x+y-6)+(6-(x+y))-1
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
theorem line_table : (fives.all fun y => fives.all fun z => !cheap y z || fives.all fun x =>
    !(cheap z (rev x) && cheap (rev x) y) || isPat x y z || !(okRow (row (masks (list5 (rev x) y z))) &&
      okRow (row (masks (list5 y z (rev x)))) && okRow (row (masks (list5 z (rev x) y))))) = true := by decide +kernel
end AddSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
open Finset
theorem upTo_iff {n : ℕ} {f : ℕ → Bool} (h : upTo n f = true) {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)
set_option maxRecDepth 100000 in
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
variable {a b c : ℕ → ℝ}
def Has (a b c : ℕ → ℝ) (i j : ℕ) : Prop := ∃ m < 7, a i+b j+c m = 0
noncomputable def cnt (a b c : ℕ → ℝ) (i : ℕ) : ℕ := ((range 7).filter (Has a b c i)).card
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
theorem cell_zero : ∀ x < 3, ∀ k < 3, ∀ n < 5, cell (3*x+k) n = (out (x+2) n,k+n,2-k+n) := by decide
theorem cell_one : ∀ x < 3, ∀ k < 3, ∀ n < 5, cell (9+(3*x+k)) n = (2-k+n,out (x+2) n,k+n) := by decide
theorem cell_two : ∀ x < 3, ∀ k < 3, ∀ n < 5, cell (18+(3*x+k)) n = (k+n,2-k+n,out (x+2) n) := by decide
theorem cell_same : ∀ q < 27, ∀ r < 27, q/9 = r/9 → q%3 = r%3 → cell q 0 = cell r 0 ∧ cell q 1 = cell r 1 := by
  intro q _ r _ h k
  simp only [cell,h,k,out,and_self]
theorem cell_ne : ∀ q < 27, (cell q 0).1 ≠ (cell q 1).1 := by decide
theorem mem_cells {P : ℕ × ℕ × ℕ → Prop} {t q : ℕ} (h : ∀ n < 5, P (turn t (cell q n))) : ∀ s ∈ cells t q, P s := by
  intro s hs
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact h _ (by omega)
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
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
open Finset
open scoped Classical
variable {a b c : ℕ → ℝ}
def Sols (a b c : ℕ → ℝ) (q : ℕ) : Prop := ∀ n < 5, Sol a b c (cell q n)
theorem SevenEach.goodsS (h : SevenEach a b c) {q : ℕ} (o : Sols a b c q) :
    Good a b c (pm 0 q) ∧ Good b c a (pm 1 q) ∧ Good c a b (pm 2 q) := by
  refine ⟨h.good (mem_cells o),h.turn.good (mem_cells fun n hn => ?_),h.turn.turn.good (mem_cells fun n hn => ?_)⟩
  · obtain ⟨x,y,z,e⟩ := o n hn; exact ⟨y,z,x,by simp only [AddSeven.turn]; linarith⟩
  · obtain ⟨x,y,z,e⟩ := o n hn; exact ⟨z,x,y,by simp only [AddSeven.turn]; linarith⟩
theorem SevenEach.pairS (h : SevenEach a b c) {q r : ℕ} (o : Sols a b c q) (o' : Sols a b c r)
    (k : ¬(q/9 = r/9 ∧ q%3 = r%3)) : pair q r = true := by
  obtain ⟨x,y,z⟩ := h.goodsS o
  obtain ⟨x',y',z'⟩ := h.goodsS o'
  have k' : (Nat.beq (q/9) (r/9) && Nat.beq (q%3) (r%3)) = false := by
    rw [← Bool.not_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq]; exact k
  simp only [AddSeven.pair,k',h.ok (x.land x'),h.turn.ok (y.land y'),h.turn.turn.ok (z.land z')]; rfl
variable {x y z : ℕ → ℝ}
structure PosEach (x y z : ℕ → ℝ) : Prop where
  px : ∀ i < 7, 0 < x i
  py : ∀ i < 7, 0 < y i
  pz : ∀ i < 7, 0 < z i
  mx : ∀ i j, i < j → j < 7 → x i < x j
  my : ∀ i j, i < j → j < 7 → y i < y j
  mz : ∀ i j, i < j → j < 7 → z i < z j
  each : SevenEach (fun i => Real.log (x i)) (fun i => Real.log (y i)) (fun i => Real.log (z i))
theorem log_sol {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    Real.log p+Real.log q+Real.log r = 0 ↔ p*q*r = 1 := by
  rw [← Real.log_mul hp.ne' hq.ne',← Real.log_mul (mul_pos hp hq).ne' hr.ne']
  constructor
  · intro h; exact Real.eq_one_of_pos_of_log_eq_zero (mul_pos (mul_pos hp hq) hr) h
  · intro h; rw [h,Real.log_one]
def OnMul (x y z : ℕ → ℝ) (u v : ℝ) (q : ℕ) : Prop := ∀ n < 5, (cell q n).1 < 7 ∧ (cell q n).2.1 < 7 ∧
  (cell q n).2.2 < 7 ∧ x (cell q n).1*y (cell q n).2.1*z (cell q n).2.2 = 1 ∧
  x (cell q n).1*y (cell q n).2.1+x (cell q n).1*v+u = 0
theorem PosEach.sols (h : PosEach x y z) {u v : ℝ} {q : ℕ} (o : OnMul x y z u v q) :
    Sols (fun i => Real.log (x i)) (fun i => Real.log (y i)) (fun i => Real.log (z i)) q := fun n hn => by
  obtain ⟨p,q,r,e,-⟩ := o n hn
  exact ⟨p,q,r,(log_sol (h.px _ p) (h.py _ q) (h.pz _ r)).mpr e⟩
theorem PosEach.line (h : PosEach x y z) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {P : Finset ℕ} (h5 : 5 ≤ P.card)
    (hP : ∀ i ∈ P, i < 7 ∧ ∃ j < 7, ∃ m < 7, x i*y j*z m = 1 ∧ x i*y j+x i*v+u = 0) :
    ∃ q < 27, OnMul x y z u v q := by
  obtain ⟨P',sub,card⟩ := exists_subset_card_eq h5
  let I : ℕ → ℕ := fun n => if x : n < 5 then P'.orderEmbOfFin card ⟨n,x⟩ else 0
  have hI : ∀ n < 5, I n ∈ P := fun n hn => by
    simp only [I,dif_pos hn]; exact sub (orderEmbOfFin_mem _ _ _)
  have mono : ∀ n k, n < k → k < 5 → I n < I k := fun n k e hk => by
    simp only [I,dif_pos hk,dif_pos (e.trans hk)]
    exact (P'.orderEmbOfFin card).strictMono (by simpa using e)
  have ex : ∀ n, ∃ j m, n < 5 → I n < 7 ∧ j < 7 ∧ m < 7 ∧ x (I n)*y j*z m = 1 ∧ x (I n)*y j+x (I n)*v+u = 0 :=
    fun n => by
      by_cases hn : n < 5
      · obtain ⟨p,j,hj,m,hm,e,f⟩ := hP _ (hI n hn)
        exact ⟨j,m,fun _ => ⟨p,hj,hm,e,f⟩⟩
      · exact ⟨0,0,fun k => absurd k hn⟩
  choose J K H using ex
  have hs : ∀ n < 5, Sol (fun i => Real.log (x i)) (fun i => Real.log (y i)) (fun i => Real.log (z i)) (I n,J n,K n) :=
    fun n hn => by
      obtain ⟨p,q,r,e,-⟩ := H n hn
      exact ⟨p,q,r,(log_sol (h.px _ p) (h.py _ q) (h.pz _ r)).mpr e⟩
  have X : ∀ n < 5, 0 < x (I n) := fun n hn => h.px _ (H n hn).1
  have Y : ∀ n < 5, 0 < y (J n) := fun n hn => h.py _ (H n hn).2.1
  have Z : ∀ n < 5, 0 < z (K n) := fun n hn => h.pz _ (H n hn).2.2.1
  have dx : ∀ n k, n < k → k < 5 → x (I n) < x (I k) := fun n k e hk => h.mx _ _ (mono n k e hk) (H k hk).1
  -- `x x' (y' - y) = u (x' - x)`
  have dy : ∀ n < 5, ∀ k < 5, x (I n)*x (I k)*(y (J k)-y (J n)) = u*(x (I k)-x (I n)) := fun n hn k hk => by
    linear_combination x (I n)*(H k hk).2.2.2.2-x (I k)*(H n hn).2.2.2.2
  -- `z' - z = v z z' (x' - x)`
  have dz : ∀ n < 5, ∀ k < 5, z (K k)-z (K n) = v*(z (K n)*z (K k)*(x (I k)-x (I n))) := fun n hn k hk => by
    obtain ⟨-,-,-,e,f⟩ := H n hn
    obtain ⟨-,-,-,e',f'⟩ := H k hk
    linear_combination z (K n)*e'-z (K k)*e-z (K n)*z (K k)*(f'-f)
  have jup : 0 < u → ∀ n k, n < k → k < 5 → J n < J k := fun p n k e hk => by
    have hn := e.trans hk
    refine lt_of h.my (H n hn).2.1 (sub_pos.mp ?_)
    have := dy n hn k hk
    exact (mul_pos_iff_of_pos_left (mul_pos (X n hn) (X k hk))).mp (this ▸ mul_pos p (sub_pos.mpr (dx n k e hk)))
  have jdn : u < 0 → ∀ n k, n < k → k < 5 → J k < J n := fun p n k e hk => by
    have hn := e.trans hk
    refine lt_of h.my (H k hk).2.1 (sub_pos.mp ?_)
    have := dy k hk n hn
    exact (mul_pos_iff_of_pos_left (mul_pos (X k hk) (X n hn))).mp
      (this ▸ mul_pos_of_neg_of_neg p (sub_neg.mpr (dx n k e hk)))
  have kup : 0 < v → ∀ n k, n < k → k < 5 → K n < K k := fun p n k e hk => by
    have hn := e.trans hk
    refine lt_of h.mz (H n hn).2.2.1 (sub_pos.mp ?_)
    rw [dz n hn k hk]
    exact mul_pos p (mul_pos (mul_pos (Z n hn) (Z k hk)) (sub_pos.mpr (dx n k e hk)))
  have kdn : v < 0 → ∀ n k, n < k → k < 5 → K k < K n := fun p n k e hk => by
    have hn := e.trans hk
    refine lt_of h.mz (H k hk).2.2.1 (sub_pos.mp ?_)
    rw [dz k hk n hn]
    exact mul_pos_of_neg_of_neg p (mul_neg_of_pos_of_neg (mul_pos (Z k hk) (Z n hn)) (sub_neg.mpr (dx n k e hk)))
  rcases lt_or_gt_of_ne hu with neg | pos
  · rcases lt_or_gt_of_ne hv with low | high
    · obtain ⟨t,ht,k,hk,G⟩ := h.each.pattern (I := fun n => I (4-n)) (J := fun n => J (4-n)) (K := fun n => K (4-n))
        (fun n hn => hs _ (by omega)) (fun n k e hk => mono _ _ (by omega) (by omega))
        (fun n k e hk => jdn neg _ _ (by omega) (by omega)) (fun n k e hk => kdn low _ _ (by omega) (by omega))
      refine ⟨3*t+k,by omega,fun n hn => ?_⟩
      obtain ⟨p,q,r⟩ := G n hn
      rw [cell_zero t ht k hk n hn,← p,← q,← r]; exact H (4-n) (by omega)
    · obtain ⟨t,ht,k,hk,G⟩ := h.each.turn.pattern (I := J) (J := K) (K := I) (fun n hn => by
        obtain ⟨p,q,r,e⟩ := hs n hn; exact ⟨q,r,p,by simp only at e ⊢; linarith⟩) (jdn neg) (kup high) mono
      refine ⟨9+(3*t+k),by omega,fun n hn => ?_⟩
      obtain ⟨p,q,r⟩ := G n hn
      rw [cell_one t ht k hk n hn,← p,← q,← r]; exact H n hn
  · have low : v < 0 := by
      by_contra n
      have g := (H 0 (by omega)).2.2.2.2
      have := mul_pos (X 0 (by omega)) (Y 0 (by omega))
      have := mul_nonneg (X 0 (by omega)).le (not_lt.mp n)
      linarith
    obtain ⟨t,ht,k,hk,G⟩ := h.each.turn.turn.pattern (I := K) (J := I) (K := J) (fun n hn => by
      obtain ⟨p,q,r,e⟩ := hs n hn; exact ⟨r,p,q,by simp only at e ⊢; linarith⟩) (kdn low) mono (jup pos)
    refine ⟨18+(3*t+k),by omega,fun n hn => ?_⟩
    obtain ⟨p,q,r⟩ := G n hn
    rw [cell_two t ht k hk n hn,← p,← q,← r]; exact H n hn
theorem OnMul.unique (mx : ∀ i j, i < j → j < 7 → x i < x j) {u v u' v' : ℝ} {q r : ℕ}
    (hq : q < 27) (hr : r < 27) (o : OnMul x y z u v q) (o' : OnMul x y z u' v' r) (k : q/9 = r/9 ∧ q%3 = r%3) :
    (u,v) = (u',v') := by
  obtain ⟨e0,e1⟩ := cell_same q hq r hr k.1 k.2
  obtain ⟨i0,-,-,-,p0⟩ := o 0 (by omega)
  obtain ⟨i1,-,-,-,p1⟩ := o 1 (by omega)
  have q0 := (o' 0 (by omega)).2.2.2.2
  have q1 := (o' 1 (by omega)).2.2.2.2
  rw [← e0] at q0; rw [← e1] at q1
  have d : x (cell q 0).1-x (cell q 1).1 ≠ 0 := fun n => cell_ne q hq (inj_of mx i0 i1 (by linarith))
  have m : v = v' := mul_left_cancel₀ d (by linear_combination p0-p1-q0+q1)
  subst m
  exact Prod.ext (by simp only; linarith) rfl
theorem count_mul {B C : Finset ℝ} {f g k : ℕ → ℝ} (eB : ∀ x, x ∈ B ↔ ∃ j < 7, g j = x)
    (eC : ∀ x, x ∈ C ↔ ∃ m < 7, k m = x) (ig : ∀ i < 7, ∀ j < 7, g i = g j → i = j) (pf : ∀ i < 7, 0 < f i)
    (pg : ∀ i < 7, 0 < g i) (pk : ∀ i < 7, 0 < k i) {i : ℕ} (hi : i < 7) : solCount (fun a b c => a*b*c = 1) B C (f i) =
      cnt (fun i => Real.log (f i)) (fun i => Real.log (g i)) (fun i => Real.log (k i)) i := by
  symm
  refine card_bij (fun j _ => g j) (fun j hj => ?_) (fun i hi j hj e => ?_) fun x hx => ?_
  · obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
    have hj := mem_range.mp x
    exact mem_filter.mpr ⟨(eB _).mpr ⟨j,hj,rfl⟩,k m,(eC _).mpr ⟨m,hm,rfl⟩,(log_sol (pf i hi) (pg j hj) (pk m hm)).mp e⟩
  · exact ig i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e
  · obtain ⟨x,y,hy,e⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := (eB _).mp x
    obtain ⟨m,hm,rfl⟩ := (eC _).mp hy
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,m,hm,(log_sol (pf i hi) (pg j hj) (pk m hm)).mpr e⟩,rfl⟩
def PtMul (x y z : ℕ → ℝ) (u v : ℝ) (i : ℕ) : Prop := ∃ j < 7, ∃ m < 7, x i*y j*z m = 1 ∧ x i*y j+x i*v+u = 0
end AddSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable def posPart (A : Finset ℝ) : Finset ℝ := A.filter (0 < ·)
theorem sol_signs {a b c : ℝ} (h : a*b*c = 1) : (0 < a ∧ 0 < b ∧ 0 < c) ∨ (0 < a ∧ b < 0 ∧ c < 0) ∨
    (a < 0 ∧ 0 < b ∧ c < 0) ∨ (a < 0 ∧ b < 0 ∧ 0 < c) := by
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have b0 : b ≠ 0 := by rintro rfl; simp at h
  have c0 : c ≠ 0 := by rintro rfl; simp at h
  rcases lt_or_gt_of_ne a0 with x | x <;> rcases lt_or_gt_of_ne b0 with y | y <;> rcases lt_or_gt_of_ne c0 with z | z
  · have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg x y) z; linarith
  · simp [x,y,z]
  · simp [x,y,z]
  · have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos x y) z; linarith
  · simp [x,y,z]
  · have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg x y) z; linarith
  · have := mul_neg_of_pos_of_neg (mul_pos x y) z; linarith
  · simp [x,y,z]
abbrev PlainNumbers (A B C : Finset ℝ) : Prop :=
  CarrierNumbers (fun a b c => a*b*c = 1) (fun _ _ => False) A B C
theorem CarrierNumbers.plain {T : ℝ → ℝ → ℝ → Prop} {Sh : ℝ → ℝ → Prop} {A B C : Finset ℝ}
    (H : CarrierNumbers T Sh A B C) : CarrierNumbers T (fun _ _ => False) A B C := by
  have w : ∀ X Y Z : Finset ℝ, arithDefect T (fun _ _ => False) X Y Z ≤ arithDefect T Sh X Y Z := fun X Y Z =>
    sum_le_sum fun a _ => by simp only [and_false,exists_false,if_false]; omega
  exact ⟨H.seven,H.three,(w _ _ _).trans H.nine.1,(w _ _ _).trans H.nine.2.1,(w _ _ _).trans H.nine.2.2⟩
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven
def cls (p i : ℕ) : Bool := Nat.blt i p
def ra (p i : ℕ) : ℕ := bif cls p i then 7-p+i else 6-i
def ka (p i : ℕ) : ℕ := bif cls p i then i else p+(6-i)
structure Dat where
  p : ℕ
  q : ℕ
  r : ℕ
  nb : List ℕ
  hf : List ℕ
  bs : List ℕ
  tb : List ℕ
def Dat.fst (D : Dat) : ℕ → ℕ | 0 => D.p | 1 => D.q | _ => D.r
def Dat.snd (D : Dat) : ℕ → ℕ | 0 => D.q | 1 => D.r | _ => D.p
def Dat.thd (D : Dat) : ℕ → ℕ | 0 => D.r | 1 => D.p | _ => D.q
def nbS (p q : ℕ) (x y : Bool) (n : ℕ) : Bool := !((cls p (n/49) == x) && (cls q (n/7%7) == y))
def hfS (q : ℕ) (x : Bool) (n : ℕ) : Bool := cls q (n/7%7) == x
def bsS (p q r n : ℕ) : Bool := (cls p (n/49) ^^ (cls q (n/7%7) ^^ cls r (n%7)))
def upS (f c : ℕ → ℕ) (i n : ℕ) : Bool := Nat.blt (f i) (f (c n))
def dnS (f c : ℕ → ℕ) (i n : ℕ) : Bool := Nat.blt (f (c n)) (f i)
def Dat.nbT (D : Dat) : List ℕ := (List.range 12).map fun k =>
  bits (nbS (D.fst (k/4)) (D.snd (k/4)) (Nat.beq (k/2%2) 1) (Nat.beq (k%2) 1)) 343
def Dat.hfT (D : Dat) : List ℕ := (List.range 6).map fun k => bits (hfS (D.snd (k/2)) (Nat.beq (k%2) 1)) 343
def Dat.bsT (D : Dat) : List ℕ := (List.range 3).map fun o => bits (bsS (D.fst o) (D.snd o) (D.thd o)) 343
def Dat.tbF (D : Dat) (k i : ℕ) : ℕ → Bool :=
  match k with
  | 0 => upS (ka D.p) (·/49) i | 1 => dnS (ka D.p) (·/49) i
  | 2 => upS (ra D.q) (·/7%7) i | 3 => dnS (ra D.q) (·/7%7) i
  | 4 => upS (ra D.p) (·/49) i | 5 => dnS (ra D.p) (·/49) i
  | 6 => upS (ka D.r) (·%7) i | _ => dnS (ka D.r) (·%7) i
def Dat.tbT (D : Dat) : List ℕ := (List.range 56).map fun k => bits (D.tbF (k/7) (k%7)) 343
def Dat.mk1 (D : Dat) (o i j m : ℕ) : ℕ := Nat.lor (fast (i,j,m))
  (D.nb.getD (4*o+2*(bif cls (D.fst o) i then 1 else 0)+(bif cls (D.snd o) j then 1 else 0)) 0)
def Dat.okS (D : Dat) (o M : ℕ) : Bool := okRow fun i =>
  row (Nat.land M (D.hf.getD (2*o) 0)) i+row (Nat.land M (D.hf.getD (2*o+1) 0)) i
def del (M i j m : ℕ) : ℕ := Nat.land M (Nat.sub (2^343) (Nat.add (2^(49*i+7*j+m)) 1))
def Dat.nbr (D : Dat) (s t : ℕ) (n : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.land (D.tb.getD (n/49) 0) (D.tb.getD (14+7*s+n/7%7) 0))
      (Nat.land (D.tb.getD (7+n/49) 0) (D.tb.getD (21-7*s+n/7%7) 0)))
    (Nat.lor (Nat.land (D.tb.getD (28+n/49) 0) (D.tb.getD (42+7*t+n%7) 0))
      (Nat.land (D.tb.getD (35+n/49) 0) (D.tb.getD (49-7*t+n%7) 0)))
def Dat.yes (D : Dat) (i j m : ℕ) (M : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (Nat.land M.1 (D.mk1 0 i j m),Nat.land M.2.1 (D.mk1 1 j m i),Nat.land M.2.2 (D.mk1 2 m i j))
def no (i j m : ℕ) (M : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (del M.1 i j m,del M.2.1 j m i,del M.2.2 m i j)
def Dat.ok (D : Dat) (o : ℕ) (M : ℕ × ℕ × ℕ) : Bool :=
  match o with | 0 => D.okS 0 M.1 | 1 => D.okS 1 M.2.1 | _ => D.okS 2 M.2.2
def same (M N : ℕ × ℕ × ℕ) : Bool := Nat.beq M.1 N.1 && Nat.beq M.2.1 N.2.1 && Nat.beq M.2.2 N.2.2
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
open scoped Classical
structure Ord (p : ℕ) (a : ℕ → ℝ) : Prop where
  pos : ∀ i < 7, i < p → 0 < a i
  neg : ∀ i < 7, p ≤ i → a i < 0
  mono : ∀ i j, i < j → j < 7 → (j < p ∨ p ≤ i) → |a i| < |a j|
variable {p q r : ℕ} {a b c : ℕ → ℝ}
theorem cls_iff {p i : ℕ} : cls p i = true ↔ i < p := by simp [cls,Nat.blt_eq]
theorem Ord.ne (h : Ord p a) {i : ℕ} (hi : i < 7) : a i ≠ 0 := by
  rcases lt_or_ge i p with x | x
  · exact (h.pos i hi x).ne'
  · exact (h.neg i hi x).ne
theorem Ord.lt (h : Ord p a) {i j : ℕ} (hi : i < 7) (k : i < p ↔ j < p) (e : |a i| < |a j|) : i < j := by
  by_contra n
  rcases Nat.lt_or_eq_of_le (not_lt.mp n) with n | rfl
  · have := h.mono j i n hi (by omega); linarith
  · exact lt_irrefl _ e
theorem Ord.le (h : Ord p a) {i j : ℕ} (hj : j < 7) (k : i < p ↔ j < p) (e : i ≤ j) : |a i| ≤ |a j| := by
  rcases Nat.lt_or_eq_of_le e with n | rfl
  · exact (h.mono i j n hj (by omega)).le
  · exact le_rfl
theorem Ord.same (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : 0 < a i ↔ 0 < a j) : i < p ↔ j < p := by
  constructor <;> intro k <;> by_contra n
  · have := h.neg j hj (by omega); have := e.mp (h.pos i hi k); linarith
  · have := h.neg i hi (by omega); have := e.mpr (h.pos j hj k); linarith
theorem Ord.inj (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i = a j) : i = j := by
  have s := h.same hi hj (by rw [e])
  rcases lt_trichotomy i j with n | n | n
  · have := h.mono i j n hj (by omega); rw [e] at this; exact absurd this (lt_irrefl _)
  · exact n
  · have := h.mono j i n hi (by omega); rw [e] at this; exact absurd this (lt_irrefl _)
theorem Ord.ra_lt (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i < a j) : ra p i < ra p j := by
  have ci : cls p i = decide (i < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  have cj : cls p j = decide (j < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  unfold ra; rw [ci,cj]
  by_cases x : i < p <;> by_cases y : j < p <;> simp only [x,y,decide_true,decide_false,cond_true,cond_false]
  · have := h.lt (j := j) hi (by tauto) (by rwa [abs_of_pos (h.pos i hi x),abs_of_pos (h.pos j hj y)]); omega
  · have := h.pos i hi x; have := h.neg j hj (by omega); linarith
  · omega
  · have := h.lt hj (by tauto) (show |a j| < |a i| by
      rw [abs_of_neg (h.neg i hi (by omega)),abs_of_neg (h.neg j hj (by omega))]; linarith)
    omega
theorem Ord.ka_lt (h : Ord p a) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : (a j)⁻¹ < (a i)⁻¹) : ka p i < ka p j := by
  have ci : cls p i = decide (i < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  have cj : cls p j = decide (j < p) := by rw [Bool.eq_iff_iff,cls_iff,decide_eq_true_eq]
  unfold ka; rw [ci,cj]
  by_cases x : i < p <;> by_cases y : j < p <;> simp only [x,y,decide_true,decide_false,cond_true,cond_false]
  · refine h.lt hi (by tauto) ?_
    rw [abs_of_pos (h.pos i hi x),abs_of_pos (h.pos j hj y)]
    exact (inv_lt_inv₀ (h.pos j hj y) (h.pos i hi x)).mp e
  · omega
  · have := inv_pos.mpr (h.pos j hj y); have := inv_lt_zero.mpr (h.neg i hi (by omega)); linarith
  · have := h.lt hj (by tauto) (show |a j| < |a i| by
      rw [abs_of_neg (h.neg i hi (by omega)),abs_of_neg (h.neg j hj (by omega))]
      have := (inv_lt_inv_of_neg (h.neg j hj (by omega)) (h.neg i hi (by omega))).mp e
      linarith)
    omega
def HasM (a b c : ℕ → ℝ) (i j : ℕ) : Prop := ∃ m < 7, a i*b j*c m = 1
noncomputable def cntM (a b c : ℕ → ℝ) (i : ℕ) : ℕ := ((range 7).filter (HasM a b c i)).card
structure Mix (p q r : ℕ) (a b c : ℕ → ℝ) : Prop where
  oa : Ord p a
  ob : Ord q b
  oc : Ord r c
  ra : (∀ i < 7, 3 ≤ cntM a b c i) ∧ ∑ i ∈ range 7, (6-cntM a b c i) ≤ 9
  rb : (∀ i < 7, 3 ≤ cntM b c a i) ∧ ∑ i ∈ range 7, (6-cntM b c a i) ≤ 9
  rc : (∀ i < 7, 3 ≤ cntM c a b i) ∧ ∑ i ∈ range 7, (6-cntM c a b i) ≤ 9
theorem Mix.turn (h : Mix p q r a b c) : Mix q r p b c a := ⟨h.ob,h.oc,h.oa,h.rb,h.rc,h.ra⟩
def GoodM (a b c : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ i j m, i < 7 → j < 7 → m < 7 → a i*b j*c m = 1 → M.testBit (49*i+7*j+m) = true
def HasP (P : ℕ → ℕ → Prop) (j : ℕ) : Prop := ∃ m < 7, P j m
theorem chain {M i : ℕ} {P : ℕ → ℕ → Prop} (hP : ∀ j < 7, ∀ m < 7, P j m → M.testBit (49*i+7*j+m) = true)
    (anti : ∀ j < 7, ∀ m < 7, ∀ j' < 7, ∀ m' < 7, P j m → P j' m' → j < j' → m' < m) :
    ((range 7).filter (HasP P)).card ≤ row M i := by
  have hs : ∀ j, lab M i j < 128 := fun j => Nat.mod_lt _ (by norm_num)
  have n : ∀ j < 7, ∀ m < 7, P j m → bit (lab M i j) m ≠ 0 := fun j hj m hm e => lab_spec hm (hP j hj m hm e)
  have H := ((((((((Holds.start fun j m => P j m).next (hs 6) (n 6 (by omega))).next (hs 5)
    (n 5 (by omega))).next (hs 4) (n 4 (by omega))).next (hs 3) (n 3 (by omega))).next (hs 2) (n 2 (by omega))).next
    (hs 1) (n 1 (by omega))).next (hs 0) (n 0 (by omega))).2 7 le_rfl
  let l : ℕ → ℕ := fun j => if x : HasP P j then x.choose else 0
  have hl : ∀ j ∈ (range 7).filter (HasP P), l j < 7 ∧ P j (l j) := by
    intro j hj
    have x := (mem_filter.mp hj).2
    simp only [l,dif_pos x]; exact x.choose_spec
  refine H _ l (fun j hj => ⟨Nat.zero_le _,mem_range.mp (mem_filter.mp hj).1,hl j hj⟩) fun j hj k hk e => ?_
  exact anti j (mem_range.mp (mem_filter.mp hj).1) _ (hl j hj).1 k (mem_range.mp (mem_filter.mp hk).1) _
    (hl k hk).1 (hl j hj).2 (hl k hk).2 e
theorem getD_map (f : ℕ → ℕ) {n k : ℕ} (h : k < n) : ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD,h]
theorem cell_parts {i j m : ℕ} (hj : j < 7) (hm : m < 7) :
    (49*i+7*j+m)/49 = i ∧ (49*i+7*j+m)/7%7 = j ∧ (49*i+7*j+m)%7 = m := by omega
structure Dat.Right (D : Dat) : Prop where
  nb : D.nb = D.nbT
  hf : D.hf = D.hfT
  bs : D.bs = D.bsT
  tb : D.tb = D.tbT
  le : D.p ≤ 7 ∧ D.q ≤ 7 ∧ D.r ≤ 7
theorem okS_of {D : Dat} (R : D.Right) {o M : ℕ} (ho : o < 3) (h : Mix (D.fst o) (D.snd o) (D.thd o) a b c)
    (hM : GoodM a b c M) : D.okS o M = true := by
  refine okRow_of (f := cntM a b c) (fun i hi => ?_) h.ra.1 h.ra.2
  have half : ∀ x : Bool, ∀ k < 6, D.snd (k/2) = D.snd o → Nat.beq (k%2) 1 = x →
      ((range 7).filter (HasP fun j m => cls (D.snd o) j = x ∧ a i*b j*c m = 1)).card ≤
        row (Nat.land M (D.hf.getD k 0)) i := by
    intro x k hk e f
    refine chain (fun j hj m hm t => ?_) fun j hj m hm j' hj' m' hm' s t l => ?_
    · change (M &&& _).testBit _ = true
      rw [Nat.testBit_land,hM i j m hi hj hm t.2,R.hf,Dat.hfT,getD_map _ hk,(bits_spec _ 343).2 _ (by omega),e,f]
      simp only [hfS,(cell_parts hj hm).2.1,t.1]; simp
    · have cl : j < D.snd o ↔ j' < D.snd o := by rw [← cls_iff,← cls_iff,s.1,t.1]
      have B := h.ob.mono j j' l hj' (by omega)
      have ea := abs_pos.mpr (h.oa.ne hi)
      have pb := abs_pos.mpr (h.ob.ne hj)
      have pc := abs_pos.mpr (h.oc.ne hm')
      have e1 : |a i| * |b j| * |c m| = 1 := by rw [← abs_mul,← abs_mul,s.2,abs_one]
      have e2 : |a i| * |b j'| * |c m'| = 1 := by rw [← abs_mul,← abs_mul,t.2,abs_one]
      have C : |c m'| < |c m| := by
        by_contra n
        have h1 := mul_le_mul_of_nonneg_left (not_lt.mp n) (mul_pos ea pb).le
        have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left B ea) pc
        linarith
      refine h.oc.lt hm' (h.oc.same hm' hm ?_) C
      -- the signs of the last numbers agree
      have sb : 0 < b j ↔ 0 < b j' := by
        by_cases k : j < D.snd o
        · exact ⟨fun _ => h.ob.pos j' hj' (cl.mp k),fun _ => h.ob.pos j hj k⟩
        · have x := h.ob.neg j hj (by omega); have y := h.ob.neg j' hj' (by omega)
          exact ⟨fun z => by linarith,fun z => by linarith⟩
      have g1 := sol_signs s.2; have g2 := sol_signs t.2
      constructor <;> intro z
      · rcases g1 with ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ <;> rcases g2 with ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ <;>
          first | exact w | linarith | (have := sb.mp y; linarith) | (have := sb.mpr y'; linarith)
      · rcases g1 with ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ <;> rcases g2 with ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ | ⟨x',y',w'⟩ <;>
          first | exact w' | linarith | (have := sb.mp y; linarith) | (have := sb.mpr y'; linarith)
  have h0 := half false (2*o) (by omega) (by congr 1; omega) (by rw [Nat.mul_mod_right]; rfl)
  have h1 := half true (2*o+1) (by omega) (by congr 1; omega) (by rw [Nat.mul_add_mod]; rfl)
  refine le_trans ?_ (add_le_add h0 h1)
  refine (card_le_card fun j hj => ?_).trans (card_union_le _ _)
  obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
  cases k : cls (D.snd o) j
  · exact mem_union_left _ (mem_filter.mpr ⟨x,m,hm,k,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨x,m,hm,k,e⟩)
theorem GoodM.land {M N : ℕ} (h : GoodM a b c M) (k : GoodM a b c N) : GoodM a b c (Nat.land M N) := by
  intro i j m hi hj hm e
  change (M &&& N).testBit _ = true
  rw [Nat.testBit_land,h i j m hi hj hm e,k i j m hi hj hm e]; rfl
theorem Mix.fits (h : Mix p q r a b c) {i j m i' j' m' : ℕ} (hi : i < 7) (hj : j < 7) (hm : m < 7) (hi' : i' < 7)
    (hj' : j' < 7) (hm' : m' < 7) (e : a i*b j*c m = 1) (e' : a i'*b j'*c m' = 1) (ci : i < p ↔ i' < p)
    (cj : j < q ↔ j' < q) : fit (i,j,m) (i',j',m') = true := by
  have sg : ∀ {t : ℕ} {f : ℕ → ℝ} {x y : ℕ}, Ord t f → x < 7 → y < 7 → (x < t ↔ y < t) → (0 < f x ↔ 0 < f y) := by
    intro t f x y o hx hy k
    by_cases z : x < t
    · exact ⟨fun _ => o.pos y hy (k.mp z),fun _ => o.pos x hx z⟩
    · have := o.neg x hx (by omega); have := o.neg y hy (by omega)
      exact ⟨fun _ => by linarith,fun _ => by linarith⟩
  have sa := sg h.oa hi hi' ci
  have sb := sg h.ob hj hj' cj
  have sc : 0 < c m ↔ 0 < c m' := by
    have x : 0 < a i*b j ↔ 0 < c m := ⟨fun k => (mul_pos_iff_of_pos_left k).mp (by rw [e]; norm_num),
      fun k => (mul_pos_iff_of_pos_right k).mp (by rw [e]; norm_num)⟩
    have y : 0 < a i'*b j' ↔ 0 < c m' := ⟨fun k => (mul_pos_iff_of_pos_left k).mp (by rw [e']; norm_num),
      fun k => (mul_pos_iff_of_pos_right k).mp (by rw [e']; norm_num)⟩
    rw [← x,← y,mul_pos_iff,mul_pos_iff]
    have n1 := h.oa.ne hi; have n2 := h.ob.ne hj; have n3 := h.oa.ne hi'; have n4 := h.ob.ne hj'
    have t1 : a i < 0 ↔ ¬0 < a i := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n1⟩
    have t2 : b j < 0 ↔ ¬0 < b j := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n2⟩
    have t3 : a i' < 0 ↔ ¬0 < a i' := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n3⟩
    have t4 : b j' < 0 ↔ ¬0 < b j' := ⟨fun k => not_lt.mpr k.le,fun k => lt_of_le_of_ne (not_lt.mp k) n4⟩
    rw [t1,t2,t3,t4,sa,sb]
  have cm := h.oc.same hm hm' sc
  have E : |a i| * |b j| * |c m| = 1 := by rw [← abs_mul,← abs_mul,e,abs_one]
  have E' : |a i'| * |b j'| * |c m'| = 1 := by rw [← abs_mul,← abs_mul,e',abs_one]
  have pa := abs_pos.mpr (h.oa.ne hi); have pb := abs_pos.mpr (h.ob.ne hj); have pc := abs_pos.mpr (h.oc.ne hm)
  have pa' := abs_pos.mpr (h.oa.ne hi'); have pb' := abs_pos.mpr (h.ob.ne hj'); have pc' := abs_pos.mpr (h.oc.ne hm')
  -- comparable solutions are equal
  have key : ∀ {x y z x' y' z' : ℝ}, 0 < x → 0 < y → 0 < z → 0 < x' → 0 < y' → 0 < z' → x*y*z = 1 → x'*y'*z' = 1 →
      x ≤ x' → y ≤ y' → z ≤ z' → ¬(x < x' ∨ y < y' ∨ z < z') := by
    intro x y z x' y' z' px py pz px' py' pz' e e' h1 h2 h3 n
    have m1 : x*y ≤ x'*y' := mul_le_mul h1 h2 py.le px'.le
    rcases n with n | n | n
    · have := mul_lt_mul_of_pos_right (lt_of_lt_of_le (mul_lt_mul_of_pos_right n py) (mul_le_mul_of_nonneg_left h2 px'.le)) pz
      have := mul_le_mul_of_nonneg_left h3 (mul_pos px' py').le
      linarith
    · have := mul_lt_mul_of_pos_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 py.le) (mul_lt_mul_of_pos_left n px')) pz
      have := mul_le_mul_of_nonneg_left h3 (mul_pos px' py').le
      linarith
    · have := mul_le_mul_of_nonneg_right m1 pz.le
      have := mul_lt_mul_of_pos_left n (mul_pos px' py')
      linarith
  have strict : ∀ {t : ℕ} {f : ℕ → ℝ} {x y : ℕ}, Ord t f → y < 7 → (x < t ↔ y < t) → x ≤ y → x ≠ y → |f x| < |f y| :=
    fun {t f x y} o hy k l n => o.mono x y (lt_of_le_of_ne l n) hy (by omega)
  by_cases eq : i = i' ∧ j = j' ∧ m = m'
  · obtain ⟨rfl,rfl,rfl⟩ := eq; simp [AddSeven.fit]
  have x : ¬(i ≤ i' ∧ j ≤ j' ∧ m ≤ m') := fun ⟨u,v,w⟩ =>
    key pa pb pc pa' pb' pc' E E' (h.oa.le hi' ci u) (h.ob.le hj' cj v) (h.oc.le hm' cm w) (by
      by_cases n1 : i = i'
      · by_cases n2 : j = j'
        · exact Or.inr (Or.inr (strict h.oc hm' cm w fun n3 => eq ⟨n1,n2,n3⟩))
        · exact Or.inr (Or.inl (strict h.ob hj' cj v n2))
      · exact Or.inl (strict h.oa hi' ci u n1))
  have y : ¬(i' ≤ i ∧ j' ≤ j ∧ m' ≤ m) := fun ⟨u,v,w⟩ =>
    key pa' pb' pc' pa pb pc E' E (h.oa.le hi ci.symm u) (h.ob.le hj cj.symm v) (h.oc.le hm cm.symm w) (by
      by_cases n1 : i' = i
      · by_cases n2 : j' = j
        · exact Or.inr (Or.inr (strict h.oc hm cm.symm w fun n3 => eq ⟨n1.symm,n2.symm,n3.symm⟩))
        · exact Or.inr (Or.inl (strict h.ob hj cj.symm v n2))
      · exact Or.inl (strict h.oa hi ci.symm u n1))
  simp only [AddSeven.fit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,← Bool.not_eq_true]
  exact Or.inr fun n => n.elim (fun k => x ⟨k.1.1,k.1.2,k.2⟩) fun k => y ⟨k.1.1,k.1.2,k.2⟩
theorem mk1_good {D : Dat} (R : D.Right) {o i j m : ℕ} (ho : o < 3) (h : Mix (D.fst o) (D.snd o) (D.thd o) a b c)
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m = 1) : GoodM a b c (D.mk1 o i j m) := by
  intro i' j' m' hi' hj' hm' e'
  change (fast (i,j,m) ||| _).testBit _ = true
  rw [Nat.testBit_lor,Bool.or_eq_true]
  have hp : 49*i'+7*j'+m' < 343 := by omega
  obtain ⟨p1,p2,p3⟩ := cell_parts (i := i') hj' hm'
  by_cases k : (i < D.fst o ↔ i' < D.fst o) ∧ (j < D.snd o ↔ j' < D.snd o)
  · left
    rw [fast_eq ⟨hi,hj,hm⟩]
    refine ((bits_spec _ 343).2 _ hp).trans ?_
    simp only [p1,p2,p3]
    exact h.fits hi hj hm hi' hj' hm' e e' k.1 k.2
  · right
    have b1 : ∀ x : Bool, (bif x then 1 else 0) < 2 := fun x => by cases x <;> decide
    have b2 : ∀ x : Bool, Nat.beq (bif x then 1 else 0) 1 = x := fun x => by cases x <;> decide
    generalize u : (bif cls (D.fst o) i then 1 else 0) = s
    generalize v : (bif cls (D.snd o) j then 1 else 0) = t
    have hs : s < 2 := u ▸ b1 _
    have ht : t < 2 := v ▸ b1 _
    have es : Nat.beq s 1 = cls (D.fst o) i := u ▸ b2 _
    have et : Nat.beq t 1 = cls (D.snd o) j := v ▸ b2 _
    rw [R.nb,Dat.nbT,getD_map _ (by omega),(bits_spec _ 343).2 _ hp,show (4*o+2*s+t)/4 = o by omega,
      show (4*o+2*s+t)/2%2 = s by omega,show (4*o+2*s+t)%2 = t by omega,es,et]
    simp only [nbS,p1,p2,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨x,y⟩
    exact k ⟨by rw [← cls_iff,← cls_iff,x],by rw [← cls_iff,← cls_iff,y]⟩
theorem del_good {M i j m : ℕ} (hM : GoodM a b c M) (hi : i < 7) (hj : j < 7) (hm : m < 7) (n : a i*b j*c m ≠ 1) :
    GoodM a b c (del M i j m) := by
  refine hM.land fun i' j' m' hi' hj' hm' e' => ?_
  have hp : 49*i'+7*j'+m' < 343 := by omega
  change (2^343-(2^(49*i+7*j+m)+1)).testBit _ = true
  rw [Nat.testBit_two_pow_sub_succ (Nat.pow_lt_pow_right (by norm_num) (by omega)),Nat.testBit_two_pow]
  simp only [hp,decide_true,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
  intro f
  obtain ⟨rfl,rfl,rfl⟩ : i = i' ∧ j = j' ∧ m = m' := by omega
  exact n e'
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
open scoped Classical
variable {p q r : ℕ} {a b c : ℕ → ℝ}
def OnL (a b c : ℕ → ℝ) (u v : ℝ) (n : ℕ) : Prop :=
  a (n/49)*b (n/7%7)*c (n%7) = 1 ∧ a (n/49)*b (n/7%7)+a (n/49)*v+u = 0
theorem tb_get {D : Dat} (R : D.Right) {k i e n : ℕ} (hk : k < 8) (hi : i < 7) (he : e = 7*k+i) (hn : n < 343)
    (h : D.tbF k i n = true) : (D.tb.getD e 0).testBit n = true := by
  rw [R.tb,Dat.tbT,getD_map _ (by omega),(bits_spec _ 343).2 _ hn,show e/7 = k by omega,show e%7 = i by omega,h]
theorem nbr_of {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {u v : ℝ} (u0 : u ≠ 0) (v0 : v ≠ 0) {n n' : ℕ}
    (hn : n < 343) (hn' : n' < 343) (o : OnL a b c u v n) (o' : OnL a b c u v n') (ne : n ≠ n') :
    (D.nbr (if 0 < u then 0 else 1) (if 0 < v then 0 else 1) n).testBit n' = true := by
  obtain ⟨e,l⟩ := o
  obtain ⟨e',l'⟩ := o'
  have hi : n/49 < 7 := by omega
  have hj : n/7%7 < 7 := by omega
  have hm : n%7 < 7 := by omega
  have hi' : n'/49 < 7 := by omega
  have hj' : n'/7%7 < 7 := by omega
  have hm' : n'%7 < 7 := by omega
  have a0 := h.oa.ne hi; have a0' := h.oa.ne hi'
  have c0 := h.oc.ne hm; have c0' := h.oc.ne hm'
  have B : b (n'/7%7)-b (n/7%7) = u*((a (n/49))⁻¹-(a (n'/49))⁻¹) := by
    have x : b (n/7%7) = -v-u*(a (n/49))⁻¹ := by field_simp; linarith
    have y : b (n'/7%7) = -v-u*(a (n'/49))⁻¹ := by field_simp; linarith
    rw [x,y]; ring
  have C : (c (n%7))⁻¹-(c (n'%7))⁻¹ = v*(a (n'/49)-a (n/49)) := by
    have x : (c (n%7))⁻¹ = a (n/49)*b (n/7%7) := inv_eq_of_mul_eq_one_left e
    have y : (c (n'%7))⁻¹ = a (n'/49)*b (n'/7%7) := inv_eq_of_mul_eq_one_left e'
    rw [x,y]; linarith
  have na : a (n/49) ≠ a (n'/49) := fun k => by
    have i1 := h.oa.inj hi hi' k
    rw [k,sub_self,mul_zero,sub_eq_zero] at B
    have i2 := h.ob.inj hj' hj B
    rw [k,sub_self,mul_zero,sub_eq_zero] at C
    have i3 := h.oc.inj hm hm' (inv_injective C)
    omega
  have T : ∀ {k i e : ℕ}, k < 8 → i < 7 → e = 7*k+i → D.tbF k i n' = true → (D.tb.getD e 0).testBit n' = true :=
    fun hk hi he => tb_get R hk hi he hn'
  change Nat.testBit (((_ &&& _) ||| (_ &&& _)) &&& ((_ &&& _) ||| (_ &&& _))) n' = true
  simp only [Nat.testBit_land,Nat.testBit_lor,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · rcases lt_or_gt_of_ne (fun k => na (inv_injective k)) with k | k
    · right
      refine ⟨T (k := 1) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ka_lt hi' hi k)),?_⟩
      split_ifs with s
      · have : b (n'/7%7) < b (n/7%7) := by nlinarith
        exact T (k := 3) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj' hj this))
      · have s := lt_of_le_of_ne (not_lt.mp s) u0
        have : b (n/7%7) < b (n'/7%7) := by nlinarith
        exact T (k := 2) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj hj' this))
    · left
      refine ⟨T (k := 0) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ka_lt hi hi' k)),?_⟩
      split_ifs with s
      · have : b (n/7%7) < b (n'/7%7) := by nlinarith
        exact T (k := 2) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj hj' this))
      · have s := lt_of_le_of_ne (not_lt.mp s) u0
        have : b (n'/7%7) < b (n/7%7) := by nlinarith
        exact T (k := 3) (by omega) hj (by omega) (Nat.blt_eq.mpr (h.ob.ra_lt hj' hj this))
  · rcases lt_or_gt_of_ne na with k | k
    · left
      refine ⟨T (k := 4) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ra_lt hi hi' k)),?_⟩
      split_ifs with s
      · have : (c (n'%7))⁻¹ < (c (n%7))⁻¹ := by nlinarith
        exact T (k := 6) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm hm' this))
      · have s := lt_of_le_of_ne (not_lt.mp s) v0
        have : (c (n%7))⁻¹ < (c (n'%7))⁻¹ := by nlinarith
        exact T (k := 7) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm' hm this))
    · right
      refine ⟨T (k := 5) (by omega) hi (by omega) (Nat.blt_eq.mpr (h.oa.ra_lt hi' hi k)),?_⟩
      split_ifs with s
      · have : (c (n%7))⁻¹ < (c (n'%7))⁻¹ := by nlinarith
        exact T (k := 7) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm' hm this))
      · have s := lt_of_le_of_ne (not_lt.mp s) v0
        have : (c (n'%7))⁻¹ < (c (n%7))⁻¹ := by nlinarith
        exact T (k := 6) (by omega) hm (by omega) (Nat.blt_eq.mpr (h.oc.ka_lt hm hm' this))
theorem OnL.eq (h : Mix p q r a b c) {u v u' v' : ℝ} (ne : (u,v) ≠ (u',v')) {n n' : ℕ} (hn : n < 343) (hn' : n' < 343)
    (o1 : OnL a b c u v n) (o2 : OnL a b c u' v' n) (o3 : OnL a b c u v n') (o4 : OnL a b c u' v' n') : n = n' := by
  have hi : n/49 < 7 := by omega
  have hi' : n'/49 < 7 := by omega
  have x : (a (n/49)-a (n'/49))*(v-v') = 0 := by linear_combination o1.2-o2.2-o3.2+o4.2
  have a0 := h.oa.ne hi
  rcases mul_eq_zero.mp x with x | x
  · have x := sub_eq_zero.mp x
    have i1 := h.oa.inj hi hi' x
    have b1 : b (n/7%7) = b (n'/7%7) := mul_left_cancel₀ a0 (by
      have := o1.2; have := o3.2; rw [← x] at this; linarith)
    have i2 := h.ob.inj (show n/7%7 < 7 by omega) (show n'/7%7 < 7 by omega) b1
    have c1 : c (n%7) = c (n'%7) := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one o1.1) (by
      rw [o1.1,x,b1,o3.1])
    have i3 := h.oc.inj (show n%7 < 7 by omega) (show n'%7 < 7 by omega) c1
    omega
  · have x := sub_eq_zero.mp x
    exact absurd (Prod.ext (by have := o1.2; have := o2.2; rw [← x] at this; simp only; linarith) x) ne
def GoodT (a b c : ℕ → ℝ) (M : ℕ × ℕ × ℕ) : Prop :=
  M.1 < 2^343 ∧ GoodM a b c M.1 ∧ GoodM b c a M.2.1 ∧ GoodM c a b M.2.2
theorem ok_of {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {M : ℕ × ℕ × ℕ} (g : GoodT a b c M) {o : ℕ}
    (ho : o < 3) : D.ok o M = true := by
  obtain ⟨-,g0,g1,g2⟩ := g
  interval_cases o
  · exact okS_of R (o := 0) (by omega) h g0
  · exact okS_of R (o := 1) (by omega) h.turn g1
  · exact okS_of R (o := 2) (by omega) h.turn.turn g2
theorem yes_good {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {M : ℕ × ℕ × ℕ} (g : GoodT a b c M) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m = 1) : GoodT a b c (D.yes i j m M) :=
  ⟨lt_of_le_of_lt Nat.and_le_left g.1,g.2.1.land (mk1_good R (o := 0) (by omega) h hi hj hm e),
    g.2.2.1.land (mk1_good R (o := 1) (by omega) h.turn hj hm hi (by linarith)),
    g.2.2.2.land (mk1_good R (o := 2) (by omega) h.turn.turn hm hi hj (by linarith))⟩
theorem no_good {M : ℕ × ℕ × ℕ} (g : GoodT a b c M) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m ≠ 1) : GoodT a b c (no i j m M) :=
  ⟨lt_of_le_of_lt Nat.and_le_left g.1,del_good g.2.1 hi hj hm e,
    del_good g.2.2.1 hj hm hi fun k => e (by linarith),del_good g.2.2.2 hm hi hj fun k => e (by linarith)⟩
theorem same_eq {M N : ℕ × ℕ × ℕ} (h : same M N = true) : M = N := by
  simp only [same,Bool.and_eq_true,Nat.beq_eq] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
theorem base_good {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) :
    GoodT a b c (D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0) := by
  have one : ∀ {o : ℕ} {a b c : ℕ → ℝ}, o < 3 → Mix (D.fst o) (D.snd o) (D.thd o) a b c →
      GoodM a b c (D.bs.getD o 0) := by
    intro o a b c ho h i j m hi hj hm e
    rw [R.bs,Dat.bsT,getD_map _ ho,(bits_spec _ 343).2 _ (by omega)]
    obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
    simp only [bsS,p1,p2,p3]
    have pa : ∀ {t : ℕ} {f : ℕ → ℝ} {x : ℕ}, Ord t f → x < 7 → 0 < f x → cls t x = true := fun {t f x} o hx k =>
      cls_iff.mpr (by by_contra n; have := o.neg x hx (by omega); linarith)
    have pn : ∀ {t : ℕ} {f : ℕ → ℝ} {x : ℕ}, Ord t f → x < 7 → f x < 0 → cls t x = false := fun {t f x} o hx k => by
      rw [← Bool.not_eq_true,cls_iff]; intro n; have := o.pos x hx n; linarith
    rcases sol_signs e with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩
    · rw [pa h.oa hi x,pa h.ob hj y,pa h.oc hm z]; rfl
    · rw [pa h.oa hi x,pn h.ob hj y,pn h.oc hm z]; rfl
    all_goals first
      | (rw [pn h.oa hi x,pa h.ob hj y,pn h.oc hm z]; rfl)
      | (rw [pn h.oa hi x,pn h.ob hj y,pa h.oc hm z]; rfl)
  refine ⟨?_,one (o := 0) (by omega) h,one (o := 1) (by omega) h.turn,one (o := 2) (by omega) h.turn.turn⟩
  change D.bs.getD 0 0 < _
  rw [R.bs,Dat.bsT,getD_map _ (by omega)]
  exact (bits_spec _ 343).1
theorem initial {S : Finset ℕ} (h : ∀ i j, i < j → j ∈ S → i ∈ S) (i : ℕ) : i ∈ S ↔ i < S.card := by
  constructor
  · intro hi
    have : range (i+1) ⊆ S := fun j hj => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj)) with k | rfl
      · exact h j i k hi
      · exact hi
    have := card_le_card this; rw [card_range] at this; omega
  · intro hi
    by_contra n
    have : S ⊆ range i := fun j hj => mem_range.mpr (by
      by_contra k
      rcases Nat.lt_or_eq_of_le (not_lt.mp k) with k | rfl
      · exact n (h i j k hj)
      · exact n hj)
    have := card_le_card this; rw [card_range] at this; omega
theorem sorted_signs {A : Finset ℝ} (h : A.card = 7) (h0 : 0 ∉ A) : ∃ f : ℕ → ℝ, Ord (posPart A).card f ∧
    (∀ x, x ∈ A ↔ ∃ j < 7, f j = x) ∧ ∀ F : ℝ → ℕ, ∑ x ∈ A, F x = ∑ i ∈ range 7, F (f i) := by
  let κ : ℝ → ℝ := fun x => if 0 < x then -x⁻¹ else -x
  let ι : ℝ → ℝ := fun y => if y < 0 then -y⁻¹ else -y
  have ne : ∀ x ∈ A, x ≠ 0 := fun x hx k => h0 (k ▸ hx)
  have back : ∀ x ∈ A, ι (κ x) = x := fun x hx => by
    rcases lt_or_gt_of_ne (ne x hx) with k | k
    · have k' : ¬0 < x := not_lt.mpr k.le
      simp only [κ,ι,if_neg k',if_neg (show ¬-x < 0 by linarith),neg_neg]
    · have : -x⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr k)
      simp only [κ,ι,if_pos k,if_pos this,inv_neg,inv_inv,neg_neg]
  have inj : Set.InjOn κ A := fun x hx y hy e => by rw [← back x hx,← back y hy,e]
  obtain ⟨g,mg,eg,sg⟩ := sorted_seven (A := A.image κ) (by rw [card_image_of_injOn inj,h])
  have mem : ∀ i < 7, ∃ x ∈ A, κ x = g i := fun i hi => mem_image.mp ((eg _).mpr ⟨i,hi,rfl⟩)
  have val : ∀ i < 7, ι (g i) ∈ A ∧ κ (ι (g i)) = g i := fun i hi => by
    obtain ⟨x,hx,e⟩ := mem i hi; rw [← e,back x hx]; exact ⟨hx,rfl⟩
  have eA : ∀ x, x ∈ A ↔ ∃ j < 7, ι (g j) = x := fun x => by
    constructor
    · intro hx
      obtain ⟨j,hj,e⟩ := (eg _).mp (mem_image_of_mem κ hx)
      exact ⟨j,hj,by rw [e,back x hx]⟩
    · rintro ⟨j,hj,rfl⟩; exact (val j hj).1
  have g0 : ∀ i < 7, g i ≠ 0 := fun i hi => by
    obtain ⟨x,hx,e⟩ := mem i hi
    rw [← e]; simp only [κ]
    split_ifs with k
    · exact neg_ne_zero.mpr (inv_ne_zero k.ne')
    · exact neg_ne_zero.mpr (ne x hx)
  have sgn : ∀ i < 7, (0 < ι (g i) ↔ g i < 0) := fun i hi => by
    simp only [ι]
    split_ifs with k
    · exact ⟨fun _ => k,fun _ => neg_pos.mpr (inv_lt_zero.mpr k)⟩
    · exact ⟨fun n => by linarith,fun n => absurd n k⟩
  have cnt : (posPart A).card = ((range 7).filter fun i => g i < 0).card := by
    symm
    refine card_bij (fun i _ => ι (g i)) (fun i hi => ?_) (fun i hi j hj e => ?_) fun x hx => ?_
    · obtain ⟨x,y⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(val i (mem_range.mp x)).1,(sgn i (mem_range.mp x)).mpr y⟩
    · have hi := mem_range.mp (mem_filter.mp hi).1
      have hj := mem_range.mp (mem_filter.mp hj).1
      have e : ι (g i) = ι (g j) := e
      exact inj_of mg hi hj (by rw [← (val i hi).2,← (val j hj).2,e])
    · obtain ⟨u,w⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := (eA _).mp u
      exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,(sgn j hj).mp w⟩,rfl⟩
  have pos : ∀ i < 7, (i < (posPart A).card ↔ g i < 0) := fun i hi => by
    rw [cnt,← initial (S := (range 7).filter fun i => g i < 0) (fun i j e hj => ?_) i,mem_filter,mem_range]
    · exact ⟨fun k => k.2,fun k => ⟨hi,k⟩⟩
    · obtain ⟨u,w⟩ := mem_filter.mp hj
      have u := mem_range.mp u
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mg i j e u).trans w⟩
  refine ⟨fun i => ι (g i),⟨fun i hi k => (sgn i hi).mpr ((pos i hi).mp k),fun i hi k => ?_,fun i j e hj k => ?_⟩,eA,
    fun F => ?_⟩
  · have : ¬0 < ι (g i) := fun n => by have := (pos i hi).mpr ((sgn i hi).mp n); omega
    exact lt_of_le_of_ne (not_lt.mp this) (ne _ (val i hi).1)
  · have hi := e.trans hj
    have m := mg i j e hj
    rcases k with k | k
    · have gj := (pos j hj).mp k
      have gi := m.trans gj
      simp only [ι,if_pos gi,if_pos gj,abs_neg,abs_inv]
      rw [abs_of_neg gi,abs_of_neg gj]
      exact inv_strictAnti₀ (by linarith) (by linarith)
    · have gi : ¬g i < 0 := fun n => by have := (pos i hi).mpr n; omega
      have gj : ¬g j < 0 := fun n => gi (m.trans n)
      simp only [ι,if_neg gi,if_neg gj,abs_neg]
      rw [abs_of_nonneg (not_lt.mp gi),abs_of_nonneg (not_lt.mp gj)]; exact m
  · have : ∑ x ∈ A, F x = ∑ y ∈ A.image κ, F (ι y) := by
      rw [sum_image inj]; exact sum_congr rfl fun x hx => by rw [back x hx]
    rw [this,sg fun y => F (ι y)]
theorem count_signs {B C : Finset ℝ} {f g k : ℕ → ℝ}
    (eB : ∀ x, x ∈ B ↔ ∃ j < 7, g j = x) (eC : ∀ x, x ∈ C ↔ ∃ m < 7, k m = x) (ig : ∀ i < 7, ∀ j < 7, g i = g j → i = j)
    (i : ℕ) : solCount (fun a b c => a*b*c = 1) B C (f i) = cntM f g k i := by
  symm
  refine card_bij (fun j _ => g j) (fun j hj => ?_) (fun i hi j hj e => ?_) fun x hx => ?_
  · obtain ⟨x,m,hm,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(eB _).mpr ⟨j,mem_range.mp x,rfl⟩,k m,(eC _).mpr ⟨m,hm,rfl⟩,e⟩
  · exact ig i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e
  · obtain ⟨x,y,hy,e⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := (eB _).mp x
    obtain ⟨m,hm,rfl⟩ := (eC _).mp hy
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,m,hm,e⟩,rfl⟩
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
open scoped Classical
def join : List ℕ → ℕ
  | [] => 0
  | r :: l => Nat.lor r (Nat.shiftLeft (join l) 343)
theorem join_get : ∀ (l : List ℕ), (∀ x ∈ l, x < 2^343) → ∀ k n, n < 343 →
    (Nat.shiftRight (join l) (343*k)).testBit n = (l.getD k 0).testBit n
  | [], _, k, n, _ => by
    change ((0 : ℕ) >>> (343*k)).testBit n = _
    simp
  | r :: l, h, k, n, hn => by
    have ih := join_get l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change ((r ||| (join l <<< 343)) >>> (343*k)).testBit n = _
    rw [Nat.testBit_shiftRight,Nat.testBit_lor,Nat.testBit_shiftLeft]
    cases k with
    | zero => simp [show ¬343 ≤ n by omega]
    | succ k =>
      have := ih k n hn
      change ((join l) >>> (343*k)).testBit n = _ at this
      rw [Nat.testBit_shiftRight] at this
      have z : r.testBit (343*(k+1)+n) = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (h r List.mem_cons_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [z,show 343*(k+1)+n-343 = 343*k+n by omega,this]
      simp [show 343 ≤ 343*(k+1)+n by omega]
theorem tb_lt {D : Dat} (R : D.Right) (e : ℕ) : D.tb.getD e 0 < 2^343 := by
  rw [R.tb,Dat.tbT]
  by_cases h : e < 56
  · rw [getD_map _ h]; exact (bits_spec _ 343).1
  · rw [List.getD_eq_default _ _ (by simp; omega)]; positivity
theorem row_lt {D : Dat} (R : D.Right) {w x y z : ℕ} : Nat.lor (Nat.land (D.tb.getD w 0) (D.tb.getD x 0))
    (Nat.land (D.tb.getD y 0) (D.tb.getD z 0)) < 2^343 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_left (tb_lt R _)) (lt_of_le_of_lt Nat.and_le_left (tb_lt R _))
def cq (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, d, acc, l => bif Nat.beq d 0 then acc :: l else l
  | n+1, N, d, acc, l => bif Nat.beq d 0 then acc :: l else bif Nat.beq N 0 then l else
      bif Nat.ble d (Nat.log2 N/49+1) then
        cq f n (Nat.sub N (2^Nat.log2 N)) d acc
          (cq f n (f (Nat.log2 N) (Nat.sub N (2^Nat.log2 N))) (d-1) (Nat.lor acc (2^Nat.log2 N)) l)
      else l
theorem cq_mono (f : ℕ → ℕ → ℕ) : ∀ n N d acc l, ∀ K ∈ l, K ∈ cq f n N d acc l
  | 0, N, d, acc, l, K, hK => by
    unfold cq; cases Nat.beq d 0 <;> simp [hK]
  | n+1, N, d, acc, l, K, hK => by
    unfold cq
    cases Nat.beq d 0
    · cases Nat.beq N 0
      · cases Nat.ble d (Nat.log2 N/49+1)
        · exact hK
        · exact cq_mono f n _ _ _ _ K (cq_mono f n _ _ _ _ K hK)
      · exact hK
    · exact List.mem_cons_of_mem _ hK
theorem cq_mem (f : ℕ → ℕ → ℕ) : ∀ (n N d acc : ℕ) (l : List ℕ) (S : Finset ℕ), N < 2^n → S.card = d →
    (∀ x ∈ S, N.testBit x = true) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ N, N.testBit y = true → (f x N).testBit y = true) →
    (∀ x ∈ S, ∀ y ∈ S, x/49 = y/49 → x = y) → (∀ x N, f x N ≤ N) →
    ∃ K ∈ cq f n N d acc l, ∀ x, K.testBit x = true ↔ acc.testBit x = true ∨ x ∈ S := by
  intro n
  induction n with
  | zero =>
    intro N d acc l S hN hS hb hf hr fl
    have : S = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := hb x hx; rw [show N = 0 by simpa using hN] at this; simp at this
    subst this
    obtain rfl : d = 0 := by simpa using hS.symm
    exact ⟨acc,by unfold cq; simp,fun x => by simp⟩
  | succ n ih =>
    intro N d acc l S hN hS hb hf hr fl
    by_cases d0 : d = 0
    · subst d0
      have := card_eq_zero.mp hS
      subst this
      exact ⟨acc,by unfold cq; simp,fun x => by simp⟩
    have db : Nat.beq d 0 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact d0
    have n0 : N ≠ 0 := by
      rintro rfl
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
      have := hb x hx; simp at this
    have nb : Nat.beq N 0 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact n0
    have lo : 2^Nat.log2 N ≤ N := Nat.log2_self_le n0
    have hi : N < 2^(Nat.log2 N+1) := Nat.lt_log2_self
    have hh : Nat.log2 N < n+1 := (Nat.log2_lt n0).mpr hN
    have pw : (2:ℕ)^(Nat.log2 N+1) = 2*2^Nat.log2 N := by rw [pow_succ]; ring
    have rest : N-2^Nat.log2 N < 2^n := lt_of_lt_of_le (by omega : _ < 2^Nat.log2 N)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have le : ∀ x ∈ S, x ≤ Nat.log2 N := fun x hx => by
      have t := hb x hx
      by_contra k
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega)))] at t
      simp at t
    have rows : Nat.ble d (Nat.log2 N/49+1) = true := by
      rw [Nat.ble_eq,← hS,← card_range (Nat.log2 N/49+1)]
      refine card_le_card_of_injOn (·/49) (fun x hx => ?_) fun x hx y hy e => hr x hx y hy e
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right (le x hx))))
    have get : ∀ x ∈ S, x ≠ Nat.log2 N → (N-2^Nat.log2 N).testBit x = true := fun x hx ne => by
      rw [← Nat.testBit_two_pow_add_gt (lt_of_le_of_ne (le x hx) ne),Nat.add_sub_cancel' lo]; exact hb x hx
    have un : cq f (n+1) N d acc l = cq f n (Nat.sub N (2^Nat.log2 N)) d acc
        (cq f n (f (Nat.log2 N) (Nat.sub N (2^Nat.log2 N))) (d-1) (Nat.lor acc (2^Nat.log2 N)) l) := by
      conv_lhs => unfold cq
      rw [db,nb,rows]; rfl
    rw [un]
    by_cases hS' : Nat.log2 N ∈ S
    · obtain ⟨K,hK,e⟩ := ih (f (Nat.log2 N) (Nat.sub N (2^Nat.log2 N))) (d-1) (Nat.lor acc (2^Nat.log2 N)) l
        (S.erase (Nat.log2 N)) (lt_of_le_of_lt (fl _ _) rest) (by rw [card_erase_of_mem hS',hS]) (fun x hx => by
          obtain ⟨u,w⟩ := mem_erase.mp hx
          exact hf _ hS' x w u.symm _ (get x w u))
        (fun x hx y hy => hf x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
        (fun x hx y hy => hr x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) fl
      refine ⟨K,cq_mono f _ _ _ _ _ K hK,fun x => ?_⟩
      rw [e]
      change (acc ||| 2^Nat.log2 N).testBit x = true ∨ _ ↔ _
      rw [Nat.testBit_lor,Nat.testBit_two_pow,mem_erase,Bool.or_eq_true,decide_eq_true_eq]
      constructor
      · rintro ((k | k) | k)
        · exact Or.inl k
        · exact Or.inr (k ▸ hS')
        · exact Or.inr k.2
      · rintro (k | k)
        · exact Or.inl (Or.inl k)
        · by_cases z : Nat.log2 N = x
          · exact Or.inl (Or.inr z)
          · exact Or.inr ⟨fun w => z w.symm,k⟩
    · exact ih _ d acc _ S rest hS (fun x hx => get x hx fun k => hS' (k ▸ hx)) hf hr fl
theorem OnL.row {p q r : ℕ} {a b c : ℕ → ℝ} (h : Mix p q r a b c) {u v : ℝ} {n n' : ℕ} (hn : n < 343) (hn' : n' < 343)
    (o : OnL a b c u v n) (o' : OnL a b c u v n') (e : n/49 = n'/49) : n = n' := by
  have a0 := h.oa.ne (show n/49 < 7 by omega)
  have b1 : b (n/7%7) = b (n'/7%7) := mul_left_cancel₀ a0 (by
    have := o.2; have := o'.2; rw [← e] at this; linarith)
  have i2 := h.ob.inj (show n/7%7 < 7 by omega) (show n'/7%7 < 7 by omega) b1
  have c1 : c (n%7) = c (n'%7) := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one o.1) (by rw [o.1,e,b1,o'.1])
  have i3 := h.oc.inj (show n%7 < 7 by omega) (show n'%7 < 7 by omega) c1
  omega
variable {a b c : ℕ → ℝ}
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
open scoped Classical
abbrev St : Type := (ℕ × ℕ × ℕ) × ℕ
def Dat.yesK (D : Dat) (i j m : ℕ) (S : St) : St := (D.yes i j m S.1,Nat.lor S.2 (2^(49*i+7*j+m)))
def noK (i j m : ℕ) (S : St) : St := (no i j m S.1,S.2)
def occ (n v : ℕ) : ℕ := (bif Nat.beq (n/49) v then 1 else 0)+(bif Nat.beq (7+n/7%7) v then 1 else 0)+
  (bif Nat.beq (14+n%7) v then 1 else 0)
def co (L : List ℕ) (v : ℕ) : ℕ := L.foldr (fun n s => occ n v+s) 0
def inK (K n : ℕ) : Bool := Nat.blt n 343 && Nat.beq (Nat.land (Nat.shiftRight K n) 1) 1
def Dat.sameNum (D : Dat) (S : St) (m x y : ℕ) (P N : List ℕ) : Bool :=
  P.all (inK S.2) && (N.all (inK S.2) && (Nat.blt 0 m && (Nat.blt x 21 && (Nat.blt y 21 && (Nat.beq (x/7) (y/7) &&
    (!Nat.beq x y && ((cls (D.fst (x/7)) (x%7) == cls (D.fst (x/7)) (y%7)) &&
      (List.range 21).all fun v => Nat.beq (co P v+(bif Nat.beq v y then m else 0))
        (co N v+(bif Nat.beq v x then m else 0)))))))))
def Dat.newSol (D : Dat) (S : St) (m n : ℕ) (P N : List ℕ) : Bool :=
  P.all (inK S.2) && (N.all (inK S.2) && (Nat.blt 0 m && (Nat.blt n 343 && (bsS D.p D.q D.r n &&
    (Nat.beq (Nat.land (Nat.shiftRight S.1.1 n) 1) 0 &&
      (List.range 21).all fun v => Nat.beq (co P v) (co N v+m*occ n v))))))
variable {p q r : ℕ} {a b c : ℕ → ℝ}
noncomputable def lg (a b c : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v < 7 then Real.log (a v) else if v < 14 then Real.log (b (v-7)) else Real.log (c (v-14))
theorem lg_a (a b c : ℕ → ℝ) {i : ℕ} (h : i < 7) : lg a b c i = Real.log (a i) := by simp [lg,h]
theorem lg_b (a b c : ℕ → ℝ) {i : ℕ} (h : i < 7) : lg a b c (7+i) = Real.log (b i) := by
  simp [lg,show 7+i < 14 by omega]
theorem lg_c (a b c : ℕ → ℝ) (i : ℕ) : lg a b c (14+i) = Real.log (c i) := by
  simp [lg,show ¬14+i < 7 by omega]
def SolN (a b c : ℕ → ℝ) (n : ℕ) : Prop := n < 343 ∧ a (n/49)*b (n/7%7)*c (n%7) = 1
theorem cell_log (h : Mix p q r a b c) {n : ℕ} (hn : n < 343) : lg a b c (n/49)+lg a b c (7+n/7%7)+lg a b c (14+n%7) =
    Real.log (a (n/49)*b (n/7%7)*c (n%7)) := by
  have x := h.oa.ne (show n/49 < 7 by omega)
  have y := h.ob.ne (show n/7%7 < 7 by omega)
  have z := h.oc.ne (show n%7 < 7 by omega)
  rw [lg_a _ _ _ (by omega),lg_b _ _ _ (by omega),lg_c,Real.log_mul (mul_ne_zero x y) z,Real.log_mul x y]
theorem sol_log (h : Mix p q r a b c) {n : ℕ} (s : SolN a b c n) :
    lg a b c (n/49)+lg a b c (7+n/7%7)+lg a b c (14+n%7) = 0 := by rw [cell_log h s.1,s.2,Real.log_one]
theorem sum_one (f : ℕ → ℝ) {x : ℕ} (hx : x < 21) (m : ℕ) :
    ∑ v ∈ range 21, ((bif Nat.beq v x then m else 0 : ℕ) : ℝ)*f v = m*f x := by
  rw [sum_eq_single x (fun v _ ne => ?_) fun k => absurd (mem_range.mpr hx) k]
  · rw [show Nat.beq x x = true from Nat.beq_refl x]; rfl
  · rw [show Nat.beq v x = false by rw [← Bool.not_eq_true,Nat.beq_eq]; exact ne]; simp
theorem beq_swap (x v : ℕ) : Nat.beq x v = Nat.beq v x := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,Nat.beq_eq]; exact eq_comm
theorem sum_occ (f : ℕ → ℝ) {n : ℕ} (hn : n < 343) :
    ∑ v ∈ range 21, (occ n v : ℝ)*f v = f (n/49)+f (7+n/7%7)+f (14+n%7) := by
  have e : ∀ v, (occ n v : ℝ)*f v = ((bif Nat.beq v (n/49) then 1 else 0 : ℕ) : ℝ)*f v+
      ((bif Nat.beq v (7+n/7%7) then 1 else 0 : ℕ) : ℝ)*f v+((bif Nat.beq v (14+n%7) then 1 else 0 : ℕ) : ℝ)*f v := by
    intro v
    rw [occ,beq_swap (n/49),beq_swap (7+n/7%7),beq_swap (14+n%7)]; push_cast; ring
  rw [sum_congr rfl fun v _ => e v,sum_add_distrib,sum_add_distrib,sum_one f (by omega),sum_one f (by omega),
    sum_one f (by omega)]
  simp
theorem sum_co (h : Mix p q r a b c) : ∀ L : List ℕ, (∀ n ∈ L, SolN a b c n) →
    ∑ v ∈ range 21, (co L v : ℝ)*lg a b c v = 0
  | [], _ => by simp [co]
  | n :: L, k => by
    have e : ∀ v, (co (n :: L) v : ℝ)*lg a b c v = (occ n v : ℝ)*lg a b c v+(co L v : ℝ)*lg a b c v := fun v => by
      change ((occ n v+co L v : ℕ) : ℝ)*_ = _
      push_cast; ring
    have s := k n List.mem_cons_self
    rw [sum_congr rfl fun v _ => e v,sum_add_distrib,sum_occ _ s.1,sol_log h s,
      sum_co h L fun x hx => k x (List.mem_cons_of_mem _ hx),add_zero]
def GoodK (a b c : ℕ → ℝ) (S : St) : Prop := GoodT a b c S.1 ∧ ∀ n, S.2.testBit n = true → SolN a b c n
theorem bit_shift (K n : ℕ) : Nat.land (Nat.shiftRight K n) 1 = if K.testBit n then 1 else 0 := by
  change (K >>> n) &&& 1 = _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (K/2^n)
  rcases this with e | e <;> simp [e]
theorem all_sol {S : St} (g : GoodK a b c S) {L : List ℕ} (h : L.all (inK S.2) = true) : ∀ n ∈ L, SolN a b c n := by
  intro n hn
  have := List.all_eq_true.mp h n hn
  rw [inK,Bool.and_eq_true,Nat.beq_eq,bit_shift] at this
  refine g.2 n ?_
  by_contra k
  rw [if_neg k] at this; exact absurd this.2 (by norm_num)
theorem sameNum_sound {D : Dat} (h : Mix D.p D.q D.r a b c) {S : St} (g : GoodK a b c S) {m x y : ℕ} {P N : List ℕ}
    (k : D.sameNum S m x y P N = true) : False := by
  simp only [Dat.sameNum,Bool.and_eq_true] at k
  obtain ⟨kP,kN,m0,hx,hy,xy,ne,cl,tab⟩ := k
  have m0 : 0 < m := Nat.blt_eq.mp m0
  have hx : x < 21 := Nat.blt_eq.mp hx
  have hy : y < 21 := Nat.blt_eq.mp hy
  have xy : x/7 = y/7 := Nat.eq_of_beq_eq_true xy
  have ne : x ≠ y := fun e => by
    rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at ne; exact ne e
  have cl := beq_iff_eq.mp cl
  have E : lg a b c x = lg a b c y := by
    have t : ∀ v ∈ range 21, (co P v : ℝ)*lg a b c v+((bif Nat.beq v y then m else 0 : ℕ) : ℝ)*lg a b c v =
        (co N v : ℝ)*lg a b c v+((bif Nat.beq v x then m else 0 : ℕ) : ℝ)*lg a b c v := fun v hv => by
      have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp tab v (List.mem_range.mpr (mem_range.mp hv)))
      rw [← add_mul,← add_mul]; exact congrArg (·*lg a b c v) (by exact_mod_cast this)
    have := sum_congr rfl t
    rw [sum_add_distrib,sum_add_distrib,sum_co h P (all_sol g kP),sum_co h N (all_sol g kN),sum_one _ hx,sum_one _ hy,
      zero_add,zero_add] at this
    exact (mul_left_cancel₀ (by exact_mod_cast m0.ne') this).symm
  have key : ∀ {t : ℕ} {f : ℕ → ℝ} {i j : ℕ}, Ord t f → i < 7 → j < 7 → cls t i = cls t j → i ≠ j →
      Real.log (f i) ≠ Real.log (f j) := by
    intro t f i j o hi hj c n e
    have c : i < t ↔ j < t := by rw [← cls_iff,← cls_iff,c]
    have e : |f i| = |f j| := Real.log_injOn_pos (Set.mem_Ioi.mpr (abs_pos.mpr (o.ne hi)))
      (Set.mem_Ioi.mpr (abs_pos.mpr (o.ne hj))) (by simp only [Real.log_abs]; exact e)
    rcases Nat.lt_or_gt_of_ne n with n | n
    · exact absurd e (o.mono i j n hj (by omega)).ne
    · exact absurd e (o.mono j i n hi (by omega)).ne'
  have t3 : x/7 < 3 := by omega
  have ex : x = 7*(x/7)+x%7 := by omega
  have ey : y = 7*(x/7)+y%7 := by omega
  have n' : x%7 ≠ y%7 := by omega
  have mx : x%7 < 7 := by omega
  have my : y%7 < 7 := by omega
  rw [ex,ey] at E
  generalize x/7 = t at *
  interval_cases t
  · rw [mul_zero,zero_add,zero_add,lg_a _ _ _ mx,lg_a _ _ _ my] at E
    exact key h.oa mx my cl n' E
  · rw [mul_one,lg_b _ _ _ mx,lg_b _ _ _ my] at E
    exact key h.ob mx my cl n' E
  · rw [show 7*2 = 14 from rfl,lg_c,lg_c] at E
    exact key h.oc mx my cl n' E
theorem newSol_sound {D : Dat} (h : Mix D.p D.q D.r a b c) {S : St} (g : GoodK a b c S) {m n : ℕ} {P N : List ℕ}
    (k : D.newSol S m n P N = true) : False := by
  simp only [Dat.newSol,Bool.and_eq_true] at k
  obtain ⟨kP,kN,m0,hn,sg,nb,tab⟩ := k
  have m0 : 0 < m := Nat.blt_eq.mp m0
  have hn : n < 343 := Nat.blt_eq.mp hn
  have E : lg a b c (n/49)+lg a b c (7+n/7%7)+lg a b c (14+n%7) = 0 := by
    have t : ∀ v ∈ range 21, (co P v : ℝ)*lg a b c v = (co N v : ℝ)*lg a b c v+m*((occ n v : ℝ)*lg a b c v) :=
      fun v hv => by
        have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp tab v (List.mem_range.mpr (mem_range.mp hv)))
        rw [this]; push_cast; ring
    have := sum_congr rfl t
    rw [sum_add_distrib,sum_co h P (all_sol g kP),sum_co h N (all_sol g kN),← mul_sum,sum_occ _ hn,zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast m0.ne')
  rw [cell_log h hn] at E
  have hi : n/49 < 7 := by omega
  have hj : n/7%7 < 7 := by omega
  have hm : n%7 < 7 := by omega
  have sgn : ∀ {t : ℕ} {f : ℕ → ℝ} {i : ℕ}, Ord t f → i < 7 → (cls t i = true ∧ 0 < f i) ∨ (cls t i = false ∧ f i < 0) := by
    intro t f i o hi
    by_cases k : i < t
    · exact Or.inl ⟨cls_iff.mpr k,o.pos i hi k⟩
    · exact Or.inr ⟨by rw [← Bool.not_eq_true,cls_iff]; exact k,o.neg i hi (by omega)⟩
  have pos : 0 < a (n/49)*b (n/7%7)*c (n%7) := by
    unfold bsS at sg
    rcases sgn h.oa hi with ⟨x,x'⟩ | ⟨x,x'⟩ <;> rcases sgn h.ob hj with ⟨y,y'⟩ | ⟨y,y'⟩ <;>
      rcases sgn h.oc hm with ⟨z,z'⟩ | ⟨z,z'⟩ <;> rw [x,y,z] at sg <;> first
      | exact absurd sg (by decide)
      | exact mul_pos (mul_pos x' y') z'
      | exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg x' y') z'
      | exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos x' y') z'
      | exact mul_pos (mul_pos_of_neg_of_neg x' y') z'
  have one := Real.eq_one_of_pos_of_log_eq_zero pos E
  have := g.1.2.1 _ _ _ hi hj hm one
  rw [show 49*(n/49)+7*(n/7%7)+n%7 = n by omega] at this
  rw [Nat.beq_eq,bit_shift,if_pos this] at nb
  exact absurd nb (by norm_num)
def Dat.runK (D : Dat) (F : ℕ → St → Bool) : List ℕ → List St → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | t :: l, M :: s =>
    match t%5 with
    | 0 => !D.ok (t/5%3) M.1 && D.runK F l s
    | 1 => !D.ok (t/5%3) (D.yes (t/15/49%7) (t/15/7%7) (t/15%7) M.1) && D.runK F l (noK (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | 2 => !D.ok (t/5%3) (no (t/15/49%7) (t/15/7%7) (t/15%7) M.1) && D.runK F l (D.yesK (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | 3 => D.runK F l (D.yesK (t/15/49%7) (t/15/7%7) (t/15%7) M :: noK (t/15/49%7) (t/15/7%7) (t/15%7) M :: s)
    | _ => F (t/5) M && D.runK F l s
theorem yes_goodK {D : Dat} (R : D.Right) (h : Mix D.p D.q D.r a b c) {S : St} (g : GoodK a b c S) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m = 1) : GoodK a b c (D.yesK i j m S) := by
  refine ⟨yes_good R h g.1 hi hj hm e,fun n hn => ?_⟩
  have hn : (S.2 ||| 2^(49*i+7*j+m)).testBit n = true := hn
  rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hn
  rcases hn with k | rfl
  · exact g.2 n k
  · obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
    exact ⟨by omega,by rw [p1,p2,p3]; exact e⟩
theorem no_goodK {S : St} (g : GoodK a b c S) {i j m : ℕ}
    (hi : i < 7) (hj : j < 7) (hm : m < 7) (e : a i*b j*c m ≠ 1) : GoodK a b c (noK i j m S) :=
  ⟨no_good g.1 hi hj hm e,g.2⟩
def sameK (S T : St) : Bool := same S.1 T.1 && Nat.beq S.2 T.2
theorem sameK_eq {S T : St} (h : sameK S T = true) : S = T := by
  rw [sameK,Bool.and_eq_true,Nat.beq_eq] at h; exact Prod.ext (same_eq h.1) h.2
def Dat.cert (D : Dat) (S : St) (z : ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  bif Nat.blt z.2.1 21 then D.sameNum S z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
    else D.newSol S z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
def frc {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.casesOn n (f 0) fun k => f (Nat.succ k)
def ones : ℕ := 31828687130226401637050536789795514059715404495050094614691019248562308626412218127220737
def sevs : ℕ := 4042243265538753007905418172304030285583856370871362016065759444567413195554351702157033599
def stepL (v s : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.add v (Nat.land v s)) (Nat.land v (Nat.xor sevs s))) sevs
def goL (M : ℕ) : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], v, k => k v
  | j :: l, v, k => frc (Nat.land (Nat.shiftRight M (Nat.mul 7 j)) sevs) fun s => frc (stepL v s) fun w => goL M l w k
def cntL (z : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land z ones) (Nat.land (Nat.shiftRight z 1) ones))
    (Nat.land (Nat.shiftRight z 2) ones)) (Nat.land (Nat.shiftRight z 3) ones)) (Nat.land (Nat.shiftRight z 4) ones))
    (Nat.land (Nat.shiftRight z 5) ones)) (Nat.land (Nat.shiftRight z 6) ones)
def chkL : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, c, d => frc (Nat.land c 127) fun x => Nat.ble 3 x && (Nat.ble (Nat.sub 6 x) d &&
      frc (Nat.sub d (Nat.sub 6 x)) fun e => frc (Nat.shiftRight c 49) fun c => chkL n c e)
def cols (q : ℕ) (x : Bool) : List ℕ := [6,5,4,3,2,1,0].filter fun j => cls q j == x
def okL (q M : ℕ) : Bool :=
  goL M (cols q false) sevs fun v => goL M (cols q true) sevs fun w =>
    frc (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) fun c => chkL 7 c 9
def Dat.sel (o : ℕ) (A B C : ℕ) : ℕ := match o with | 0 => A | 1 => B | _ => C
def Dat.runC (D : Dat) (F : ℕ → St → Bool) : List ℕ → List St → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | t :: l, ((A,B,C),K) :: s =>
    frc (t/15) fun n => frc (n/49%7) fun i => frc (n/7%7) fun j => frc (n%7) fun m =>
    match t%5 with
    | 0 => !okL (D.snd (t/5%3)) (Dat.sel (t/5%3) A B C) && D.runC F l s
    | 1 => !(frc (Dat.sel (t/5%3) (Nat.land A (D.mk1 0 i j m)) (Nat.land B (D.mk1 1 j m i)) (Nat.land C (D.mk1 2 m i j)))
        fun X => okL (D.snd (t/5%3)) X) &&
      frc (del A i j m) fun A => frc (del B j m i) fun B => frc (del C m i j) fun C => D.runC F l (((A,B,C),K) :: s)
    | 2 => !(frc (Dat.sel (t/5%3) (del A i j m) (del B j m i) (del C m i j)) fun X => okL (D.snd (t/5%3)) X) &&
      frc (Nat.land A (D.mk1 0 i j m)) fun A => frc (Nat.land B (D.mk1 1 j m i)) fun B =>
      frc (Nat.land C (D.mk1 2 m i j)) fun C => frc (Nat.lor K (2^(49*i+7*j+m))) fun K => D.runC F l (((A,B,C),K) :: s)
    | 3 =>
      frc (Nat.land A (D.mk1 0 i j m)) fun A' => frc (Nat.land B (D.mk1 1 j m i)) fun B' =>
      frc (Nat.land C (D.mk1 2 m i j)) fun C' => frc (Nat.lor K (2^(49*i+7*j+m))) fun K' =>
      frc (del A i j m) fun A => frc (del B j m i) fun B => frc (del C m i j) fun C =>
        D.runC F l (((A',B',C'),K') :: ((A,B,C),K) :: s)
    | _ => F (t/5) ((A,B,C),K) && D.runC F l s
def pkC (n : ℕ) : ℕ := Nat.add (Nat.add (2^(Nat.mul 32 (n/49))) (2^(Nat.mul 32 (7+n/7%7)))) (2^(Nat.mul 32 (14+n%7)))
def pkL : List ℕ → ℕ → (ℕ → Bool) → Bool
  | [], s, k => k s
  | n :: l, s, k => frc (Nat.add s (pkC n)) fun s => pkL l s k
def allK (K : ℕ) : List ℕ → Bool
  | [] => true
  | n :: l => inK K n && allK K l
def Dat.certC (D : Dat) (S : St) (z : ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  match z with
  | (m,x,y,P,N) =>
    allK S.2 P && (allK S.2 N && (Nat.blt 0 m && (Nat.blt (Nat.add m (Nat.add P.length N.length)) 1000 &&
      bif Nat.blt x 21 then
        Nat.blt y 21 && (Nat.beq (x/7) (y/7) && (!Nat.beq x y && ((cls (D.fst (x/7)) (x%7) == cls (D.fst (x/7)) (y%7)) &&
          pkL P (Nat.mul m (2^(Nat.mul 32 y))) fun s => pkL N (Nat.mul m (2^(Nat.mul 32 x))) fun t => Nat.beq s t)))
      else
        Nat.blt y 343 && (bsS D.p D.q D.r y && (Nat.beq (Nat.land (Nat.shiftRight S.1.1 y) 1) 0 &&
          pkL P 0 fun s => pkL N (Nat.mul m (pkC y)) fun t => Nat.beq s t)))))
theorem frc_eq {α : Type} (n : ℕ) (f : ℕ → α) : frc n f = f n := by cases n <;> rfl
def lane (X i : ℕ) : ℕ := X/2^(49*i)%2^49
theorem lane_bit (X i j : ℕ) : (lane X i).testBit j = (decide (j < 49) && X.testBit (49*i+j)) := by
  rw [lane,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.add_comm]
theorem lane_land (X Y i : ℕ) : lane (Nat.land X Y) i = lane X i &&& lane Y i := Nat.eq_of_testBit_eq fun j => by
  change (lane (X &&& Y) i).testBit j = _
  simp only [lane_bit,Nat.testBit_land]; cases decide (j < 49) <;> simp
theorem lane_lor (X Y i : ℕ) : lane (Nat.lor X Y) i = lane X i ||| lane Y i := Nat.eq_of_testBit_eq fun j => by
  change (lane (X ||| Y) i).testBit j = _
  simp only [lane_bit,Nat.testBit_lor]; cases decide (j < 49) <;> simp
theorem lane_xor (X Y i : ℕ) : lane (Nat.xor X Y) i = lane X i ^^^ lane Y i := Nat.eq_of_testBit_eq fun j => by
  change (lane (X ^^^ Y) i).testBit j = _
  simp only [lane_bit,Nat.testBit_xor]; cases decide (j < 49) <;> simp
theorem lane_add {X Y : ℕ} (h : ∀ i < 7, lane X i+lane Y i < 2^49) {i : ℕ} (hi : i < 7) :
    lane (Nat.add X Y) i = lane X i+lane Y i := by
  have key : ∀ k ≤ 7, (X+Y)/2^(49*k) = X/2^(49*k)+Y/2^(49*k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a := h k (by omega)
      have e : 2^(49*(k+1)) = 2^(49*k)*2^49 := by rw [← pow_add]; rfl
      rw [e,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih (by omega)]
      unfold lane at a
      norm_num at a ⊢
      omega
  have a := h i hi
  change (X+Y)/2^(49*i)%2^49 = _
  rw [key i hi.le]
  unfold lane at a ⊢
  exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt a)
set_option maxRecDepth 100000 in
theorem lane_sevs : ∀ i < 7, lane sevs i = 127 := by decide +kernel
set_option maxRecDepth 100000 in
theorem lane_ones : ∀ i < 7, lane ones i = 1 := by decide +kernel
theorem lab_lane {M i j : ℕ} (hi : i < 7) : lane (Nat.land (Nat.shiftRight M (Nat.mul 7 j)) sevs) i = lab M i j := by
  rw [lane_land,lane_sevs i hi]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_land,lane_bit,show (127 : ℕ) = 2^7-1 by norm_num,Nat.testBit_two_pow_sub_one]
  change _ = ((M >>> (49*i+7*j))%2^7).testBit k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  change (decide (k < 49) && (M >>> (7*j)).testBit (49*i+k) && decide (k < 7)) = _
  rw [Nat.testBit_shiftRight,show 7*j+(49*i+k) = 49*i+7*j+k by omega]
  by_cases h : k < 7
  · simp [h,show k < 49 by omega]
  · simp [h]
set_option maxRecDepth 100000 in
theorem xor_sev : ∀ s < 128, 127 ^^^ s = 127-s := by decide +kernel
theorem stepL_lane {v s : ℕ} {f g : ℕ → ℕ} (hv : ∀ i < 7, lane v i = f i ∧ f i < 128)
    (hs : ∀ i < 7, lane s i = g i ∧ g i < 128) {i : ℕ} (hi : i < 7) : lane (stepL v s) i = step (f i) (g i) := by
  have a : ∀ i < 7, lane v i+lane (Nat.land v s) i < 2^49 := fun i hi => by
    have x : lane v i &&& lane s i ≤ lane v i := Nat.and_le_left
    rw [lane_land]; have := (hv i hi).1; have := (hv i hi).2; norm_num; omega
  unfold stepL step
  rw [lane_land,lane_lor,lane_add a hi,lane_land,lane_land,lane_xor,lane_sevs i hi,(hv i hi).1,(hs i hi).1,
    xor_sev _ (hs i hi).2]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7
theorem step_lt (v s : ℕ) : step v s < 128 := Nat.mod_lt _ (by norm_num)
theorem lab_lt (M i j : ℕ) : lab M i j < 128 := Nat.mod_lt _ (by norm_num)
def foldR (M i : ℕ) : List ℕ → ℕ → ℕ
  | [], v => v
  | j :: l, v => foldR M i l (step v (lab M i j))
theorem goL_eq (M : ℕ) (k : ℕ → Bool) : ∀ (l : List ℕ) (v : ℕ) (f : ℕ → ℕ), (∀ i < 7, lane v i = f i ∧ f i < 128) →
    ∃ w, goL M l v k = k w ∧ ∀ i < 7, lane w i = foldR M i l (f i) ∧ foldR M i l (f i) < 128
  | [], v, f, h => ⟨v,rfl,h⟩
  | j :: l, v, f, h => by
    obtain ⟨w,e,x⟩ := goL_eq M k l (stepL v (Nat.land (Nat.shiftRight M (Nat.mul 7 j)) sevs))
      (fun i => step (f i) (lab M i j))
      fun i hi => ⟨stepL_lane h (fun i hi => ⟨lab_lane hi,lab_lt _ _ _⟩) hi,step_lt _ _⟩
    exact ⟨w,by rw [goL,frc_eq,frc_eq]; exact e,x⟩
set_option maxRecDepth 100000 in
theorem step_zero : ∀ v < 128, step v 0 = v := by decide +kernel
theorem foldR_filter {M N i : ℕ} (c : ℕ → Bool) (h : ∀ j < 7, lab N i j = if c j then lab M i j else 0) :
    ∀ (l : List ℕ), (∀ j ∈ l, j < 7) → ∀ v < 128, foldR N i l v = foldR M i (l.filter c) v
  | [], _, v, _ => rfl
  | j :: l, hl, v, hv => by
    have ih := foldR_filter c h l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [foldR,h j (hl j List.mem_cons_self)]
    by_cases k : c j = true
    · rw [if_pos k,ih _ (step_lt _ _),List.filter_cons_of_pos k]; rfl
    · rw [if_neg k,step_zero v hv,ih _ hv,List.filter_cons_of_neg k]
theorem lab_half {D : Dat} (R : D.Right) {o M i j : ℕ} {x : Bool} {k : ℕ} (hk : k < 6) (e : D.snd (k/2) = D.snd o)
    (f : Nat.beq (k%2) 1 = x) (hi : i < 7) (hj : j < 7) :
    lab (Nat.land M (D.hf.getD k 0)) i j = if (cls (D.snd o) j == x) = true then lab M i j else 0 := by
  refine Nat.eq_of_testBit_eq fun m => ?_
  have L : ∀ N, (lab N i j).testBit m = (decide (m < 7) && N.testBit (49*i+7*j+m)) := fun N => by
    change ((N >>> (49*i+7*j))%2^7).testBit m = _
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rw [L]
  change (_ && (M &&& _).testBit _) = _
  rw [Nat.testBit_land,R.hf,Dat.hfT,getD_map _ hk]
  by_cases hm : m < 7
  · rw [(bits_spec _ 343).2 _ (by omega),e,f]
    simp only [hfS,(cell_parts (i := i) hj hm).2.1]
    by_cases z : (cls (D.snd o) j == x) = true
    · rw [if_pos z,L,z]; simp
    · rw [if_neg z,eq_false_of_ne_true z]; simp
  · split_ifs
    · rw [L]; simp [hm]
    · simp [hm]
theorem row_fold (M i : ℕ) : row M i = zeros (foldR M i [6,5,4,3,2,1,0] 127) 7 := rfl
set_option maxRecDepth 100000 in
theorem zeros_xor : ∀ v < 128, zeros v 7 = ((127 ^^^ v) &&& 1)+(((127 ^^^ v) >>> 1) &&& 1)+(((127 ^^^ v) >>> 2) &&& 1)+
    (((127 ^^^ v) >>> 3) &&& 1)+(((127 ^^^ v) >>> 4) &&& 1)+(((127 ^^^ v) >>> 5) &&& 1)+(((127 ^^^ v) >>> 6) &&& 1) := by
  decide +kernel
theorem lane_shift {z b i t : ℕ} (hi : i < 7) (hz : lane z i = t) (hb : b < 7) :
    lane (Nat.land (Nat.shiftRight z b) ones) i = (t >>> b) &&& 1 := by
  rw [lane_land,lane_ones i hi]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_land,Nat.testBit_land,lane_bit,Nat.testBit_shiftRight,← hz,lane_bit]
  change (decide (j < 49) && (z >>> b).testBit (49*i+j) && _) = _
  rw [Nat.testBit_shiftRight,show (1 : ℕ) = 2^1-1 by norm_num,Nat.testBit_two_pow_sub_one]
  by_cases k : j = 0
  · subst k; simp [show b < 49 by omega,Nat.add_comm]
  · simp [k]
theorem cntL_lane {z : ℕ} {f : ℕ → ℕ} (h : ∀ i < 7, lane z i = 127 ^^^ f i ∧ f i < 128) {i : ℕ} (hi : i < 7) :
    lane (cntL z) i = zeros (f i) 7 := by
  have S : ∀ b < 7, ∀ i < 7, lane (Nat.land (Nat.shiftRight z b) ones) i = ((127 ^^^ f i) >>> b) &&& 1 :=
    fun b hb i hi => lane_shift hi (h i hi).1 hb
  have S0 : ∀ i < 7, lane (Nat.land z ones) i = (127 ^^^ f i) &&& 1 := fun i hi => S 0 (by norm_num) i hi
  have o : ∀ x : ℕ, x &&& 1 ≤ 1 := fun x => Nat.and_le_right
  have big : (100 : ℕ) < 2^49 := by norm_num
  have A1 : ∀ i < 7, _ := fun i hi => (lane_add (X := Nat.land z ones) (Y := Nat.land (Nat.shiftRight z 1) ones)
    (fun i hi => by rw [S0 i hi,S 1 (by norm_num) i hi]; have := o (127 ^^^ f i); have := o ((127 ^^^ f i) >>> 1); omega) hi).trans
      (congrArg₂ (·+·) (S0 i hi) (S 1 (by norm_num) i hi))
  have ST : ∀ {X : ℕ} {g : ℕ → ℕ} (b : ℕ), b < 7 → (∀ i < 7, lane X i = g i) → (∀ i < 7, g i ≤ 50) → ∀ i < 7,
      lane (Nat.add X (Nat.land (Nat.shiftRight z b) ones)) i = g i+(((127 ^^^ f i) >>> b) &&& 1) :=
    fun {X g} b hb e l i hi => (lane_add (fun i hi => by
      rw [e i hi,S b hb i hi]; have := l i hi; have := o ((127 ^^^ f i) >>> b); omega) hi).trans
        (congrArg₂ (·+·) (e i hi) (S b hb i hi))
  have B : ∀ i b, ((127 ^^^ f i) >>> b) &&& 1 ≤ 1 := fun i b => o _
  have B0 : ∀ i, (127 ^^^ f i) &&& 1 ≤ 1 := fun i => o _
  have A2 := ST 2 (by norm_num) A1 fun i _ => by have := B0 i; have := B i 1; omega
  have A3 := ST 3 (by norm_num) A2 fun i _ => by have := B0 i; have := B i 1; have := B i 2; omega
  have A4 := ST 4 (by norm_num) A3 fun i _ => by have := B0 i; have := B i 1; have := B i 2; have := B i 3; omega
  have A5 := ST 5 (by norm_num) A4 fun i _ => by
    have := B0 i; have := B i 1; have := B i 2; have := B i 3; have := B i 4; omega
  have A6 := ST 6 (by norm_num) A5 fun i _ => by
    have := B0 i; have := B i 1; have := B i 2; have := B i 3; have := B i 4; have := B i 5; omega
  rw [zeros_xor _ (h i hi).2]
  exact A6 i hi
theorem lane_next (c i : ℕ) : lane (Nat.shiftRight c 49) i = lane c (i+1) := by
  change (c >>> 49)/2^(49*i)%2^49 = c/2^(49*(i+1))%2^49
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]; congr 3; ring
theorem chkL_eq : ∀ (n c d : ℕ), (∀ i < n, lane c i < 128) →
    (chkL n c d = true ↔ (∀ i < n, 3 ≤ lane c i) ∧ ∑ i ∈ range n, (6-lane c i) ≤ d)
  | 0, c, d, _ => by simp [chkL]
  | n+1, c, d, h => by
    have h0 := h 0 (by omega)
    have x : Nat.land c 127 = lane c 0 := by
      have a : lane c 0 = c%2^49 := by simp [lane]
      have b : Nat.land c 127 = c%2^7 := Nat.and_two_pow_sub_one_eq_mod c 7
      rw [b]; rw [a] at h0 ⊢; norm_num at h0 ⊢; omega
    have ih := chkL_eq n (Nat.shiftRight c 49) (d-(6-lane c 0)) fun i hi => by rw [lane_next]; exact h _ (by omega)
    simp only [lane_next] at ih
    rw [chkL,frc_eq,frc_eq,frc_eq,x,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
    change 3 ≤ _ ∧ 6-lane c 0 ≤ d ∧ chkL n (Nat.shiftRight c 49) (d-(6-lane c 0)) = true ↔ _
    rw [ih,sum_range_succ']
    constructor
    · rintro ⟨p1,p2,p3,p4⟩
      refine ⟨fun i hi => ?_,by omega⟩
      cases i with
      | zero => exact p1
      | succ i => exact p3 i (by omega)
    · rintro ⟨p1,p2⟩
      exact ⟨p1 0 (by omega),by omega,fun i hi => p1 _ (by omega),by omega⟩
theorem okRow_iff (r : ℕ → ℕ) : okRow r = true ↔ (∀ i < 7, 3 ≤ r i) ∧ ∑ i ∈ range 7, (6-r i) ≤ 9 := by
  constructor
  · intro h
    simp only [okRow,Bool.and_eq_true,Nat.ble_eq] at h
    simp only [sum_range_succ,sum_range_zero,zero_add]
    refine ⟨fun i hi => ?_,by omega⟩
    interval_cases i <;> omega
  · exact fun h => okRow_of (f := r) (fun _ _ => le_rfl) h.1 h.2
theorem okL_eq {D : Dat} (R : D.Right) {o : ℕ} (ho : o < 3) (M : ℕ) : okL (D.snd o) M = D.okS o M := by
  have s0 : ∀ i < 7, lane sevs i = 127 ∧ 127 < 128 := fun i hi => ⟨lane_sevs i hi,by norm_num⟩
  unfold okL
  obtain ⟨v,e1,h1⟩ := goL_eq M (fun v => goL M (cols (D.snd o) true) sevs fun w =>
    frc (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) fun c => chkL 7 c 9) (cols (D.snd o) false) sevs _ s0
  obtain ⟨w,e2,h2⟩ := goL_eq M (fun w => frc (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) fun c => chkL 7 c 9)
    (cols (D.snd o) true) sevs _ s0
  rw [e1,e2,frc_eq]
  have cx : ∀ {v : ℕ} {l : List ℕ}, (∀ i < 7, lane v i = foldR M i l 127 ∧ foldR M i l 127 < 128) → ∀ i < 7,
      lane (Nat.xor sevs v) i = 127 ^^^ foldR M i l 127 ∧ foldR M i l 127 < 128 := fun h i hi =>
    ⟨by rw [lane_xor,lane_sevs i hi,(h i hi).1],(h i hi).2⟩
  have mem : ∀ j ∈ [6,5,4,3,2,1,0], j < 7 := by decide
  have H : ∀ (x : Bool) (k : ℕ), k < 6 → D.snd (k/2) = D.snd o → Nat.beq (k%2) 1 = x → ∀ i < 7,
      row (Nat.land M (D.hf.getD k 0)) i = zeros (foldR M i (cols (D.snd o) x) 127) 7 := fun x k hk e f i hi => by
    rw [row_fold,foldR_filter (fun j => cls (D.snd o) j == x) (fun j hj => lab_half R hk e f hi hj) _ mem 127 (by norm_num)]
    rfl
  have H0 := H false (2*o) (by omega) (by congr 1; omega) (by rw [Nat.mul_mod_right]; rfl)
  have H1 := H true (2*o+1) (by omega) (by congr 1; omega) (by rw [Nat.mul_add_mod]; rfl)
  have z7 : ∀ v, zeros v 7 ≤ 7 := fun v => by simp only [zeros]; omega
  have C : ∀ i < 7, lane (Nat.add (cntL (Nat.xor sevs v)) (cntL (Nat.xor sevs w))) i =
      row (Nat.land M (D.hf.getD (2*o) 0)) i+row (Nat.land M (D.hf.getD (2*o+1) 0)) i := fun i hi => by
    rw [lane_add (fun i hi => by
      rw [cntL_lane (cx h1) hi,cntL_lane (cx h2) hi]
      have := z7 (foldR M i (cols (D.snd o) false) 127); have := z7 (foldR M i (cols (D.snd o) true) 127); norm_num; omega) hi,
      cntL_lane (cx h1) hi,cntL_lane (cx h2) hi,H0 i hi,H1 i hi]
  have B : ∀ i < 7, row (Nat.land M (D.hf.getD (2*o) 0)) i+row (Nat.land M (D.hf.getD (2*o+1) 0)) i < 128 := fun i hi => by
    rw [H0 i hi,H1 i hi]
    have := z7 (foldR M i (cols (D.snd o) false) 127); have := z7 (foldR M i (cols (D.snd o) true) 127); omega
  rw [Bool.eq_iff_iff,chkL_eq 7 _ 9 fun i hi => by rw [C i hi]; exact B i hi]
  change _ ↔ okRow _ = true
  rw [okRow_iff,sum_congr rfl fun i hi => by rw [C i (mem_range.mp hi)]]
  exact and_congr_left fun _ => forall₂_congr fun i hi => by rw [C i hi]
theorem ok_sel {D : Dat} (R : D.Right) {o : ℕ} (ho : o < 3) (A B C : ℕ) :
    okL (D.snd o) (Dat.sel o A B C) = D.ok o (A,B,C) := by
  rw [okL_eq R ho]; interval_cases o <;> rfl
theorem digits {B : ℕ} : ∀ (n : ℕ) (f g : ℕ → ℕ), (∀ v < n, f v < B ∧ g v < B) →
    ∑ v ∈ range n, f v*B^v = ∑ v ∈ range n, g v*B^v → ∀ v < n, f v = g v
  | 0, _, _, _, _ => fun v hv => absurd hv (by omega)
  | n+1, f, g, h, e => by
    have a := h 0 (by omega)
    have B0 : 0 < B := by omega
    have S : ∀ f : ℕ → ℕ, ∑ v ∈ range (n+1), f v*B^v = f 0+B*∑ v ∈ range n, f (v+1)*B^v := fun f => by
      rw [sum_range_succ',mul_sum,add_comm,pow_zero,mul_one]; congr 1
      exact sum_congr rfl fun v _ => by rw [pow_succ]; ring
    rw [S,S] at e
    have m := congrArg (·%B) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.1,Nat.mod_eq_of_lt a.2] at m
    rw [m] at e
    have ih := digits n (fun v => f (v+1)) (fun v => g (v+1)) (fun v hv => h _ (by omega))
      (Nat.eq_of_mul_eq_mul_left B0 (Nat.add_left_cancel e))
    intro v hv
    cases v with
    | zero => exact m
    | succ v => exact ih v (by omega)
def dig (f : ℕ → ℕ) : ℕ := ∑ v ∈ range 21, f v*(2^32)^v
theorem dig_inj {f g : ℕ → ℕ} (hf : ∀ v, f v ≤ 100000) (hg : ∀ v, g v ≤ 100000) (e : dig f = dig g) :
    ∀ v < 21, f v = g v := by
  have b : 100000 < 2^32 := by norm_num
  unfold dig at e
  generalize (2 : ℕ)^32 = B at b e
  exact digits 21 f g (fun v _ => ⟨by have := hf v; omega,by have := hg v; omega⟩) e
theorem dig_one (m : ℕ) {x : ℕ} (hx : x < 21) : dig (fun v => bif Nat.beq v x then m else 0) = m*2^(32*x) := by
  rw [dig,sum_eq_single x (fun v _ ne => ?_) fun k => absurd (mem_range.mpr hx) k]
  · rw [show Nat.beq x x = true from Nat.beq_refl x,cond_true,← pow_mul]
  · rw [show Nat.beq v x = false by rw [← Bool.not_eq_true,Nat.beq_eq]; exact ne]; simp
theorem dig_add (f g : ℕ → ℕ) : dig (fun v => f v+g v) = dig f+dig g := by
  simp only [dig,add_mul,sum_add_distrib]
theorem dig_mul (m : ℕ) (f : ℕ → ℕ) : m*dig f = dig fun v => m*f v := by
  simp only [dig,mul_sum,mul_assoc]
theorem dig_occ {n : ℕ} (hn : n < 343) : dig (occ n) = pkC n := by
  have e : occ n = fun v => ((bif Nat.beq v (n/49) then 1 else 0)+(bif Nat.beq v (7+n/7%7) then 1 else 0))+
      (bif Nat.beq v (14+n%7) then 1 else 0) := funext fun v => by
    rw [occ,beq_swap (n/49),beq_swap (7+n/7%7),beq_swap (14+n%7)]
  rw [e,dig_add,dig_add,dig_one 1 (by omega),dig_one 1 (by omega),dig_one 1 (by omega),one_mul,one_mul,one_mul]; rfl
theorem pkL_eq (k : ℕ → Bool) : ∀ (L : List ℕ) (s : ℕ), (∀ n ∈ L, n < 343) → pkL L s k = k (s+dig (co L))
  | [], s, _ => by
    have : dig (co []) = 0 := by simp [dig,co]
    rw [this]; rfl
  | n :: L, s, h => by
    have e : co (n :: L) = fun v => occ n v+co L v := rfl
    rw [pkL,frc_eq,pkL_eq k L _ fun x hx => h x (List.mem_cons_of_mem _ hx),e,dig_add,dig_occ (h n List.mem_cons_self)]
    exact congrArg k (Nat.add_assoc _ _ _)
theorem occ_le (n v : ℕ) : occ n v ≤ 3 := by
  unfold occ; cases Nat.beq (n/49) v <;> cases Nat.beq (7+n/7%7) v <;> cases Nat.beq (14+n%7) v <;> simp
theorem co_le : ∀ (L : List ℕ) (v : ℕ), co L v ≤ 3*L.length
  | [], v => le_rfl
  | n :: L, v => by
    change occ n v+co L v ≤ 3*(L.length+1)
    have := occ_le n v; have := co_le L v; omega
theorem allK_eq (K : ℕ) : ∀ L : List ℕ, allK K L = L.all (inK K)
  | [] => rfl
  | n :: L => by rw [allK,allK_eq K L]; rfl
theorem inK_lt {K : ℕ} {L : List ℕ} (h : L.all (inK K) = true) : ∀ n ∈ L, n < 343 := fun n hn => by
  have := List.all_eq_true.mp h n hn
  rw [inK,Bool.and_eq_true] at this; exact Nat.blt_eq.mp this.1
theorem certC_imp {D : Dat} {S : St} {z : ℕ × ℕ × ℕ × List ℕ × List ℕ} (h : D.certC S z = true) : D.cert S z = true := by
  obtain ⟨m,x,y,P,N⟩ := z
  simp only [Dat.certC,Bool.and_eq_true,allK_eq] at h
  obtain ⟨hP,hN,m0,sm,h⟩ := h
  have sm : m+(P.length+N.length) < 1000 := Nat.blt_eq.mp sm
  have lP := inK_lt hP; have lN := inK_lt hN
  have bd : ∀ L v, co L v ≤ 3*L.length := co_le
  have cb : ∀ b : Bool, (bif b then m else 0) ≤ m := fun b => by cases b <;> simp
  cases c : Nat.blt x 21
  · rw [c,cond_false] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hy,sg,nb,eq⟩ := h
    rw [pkL_eq _ _ _ lP,pkL_eq _ _ _ lN,Nat.beq_eq,zero_add] at eq
    have hy' : y < 343 := Nat.blt_eq.mp hy
    have e : dig (co P) = dig fun v => m*occ y v+co N v := by
      rw [eq,dig_add]; refine congrArg (·+dig (co N)) ?_
      change m*pkC y = _
      rw [← dig_occ hy']; exact dig_mul _ _
    have T := dig_inj (fun v => by clear eq e; have := bd P v; omega) (fun v => by
      clear eq e; have := bd N v; have := occ_le y v; have : m*occ y v ≤ m*3 := Nat.mul_le_mul_left m this; omega) e
    have g : D.newSol S m y P N = true := by
      simp only [Dat.newSol,Bool.and_eq_true]
      refine ⟨hP,hN,m0,hy,sg,nb,List.all_eq_true.mpr fun v hv => ?_⟩
      rw [Nat.beq_eq]; have := T v (List.mem_range.mp hv); clear eq e T; omega
    simp only [Dat.cert,c,cond_false]; exact g
  · rw [c,cond_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hy,xy,ne,cl,eq⟩ := h
    have hx' : x < 21 := Nat.blt_eq.mp c
    have hy' : y < 21 := Nat.blt_eq.mp hy
    rw [pkL_eq _ _ _ lP,pkL_eq _ _ _ lN,Nat.beq_eq] at eq
    change m*2^(32*y)+_ = m*2^(32*x)+_ at eq
    rw [← dig_one m hy',← dig_one m hx',← dig_add,← dig_add] at eq
    have T := dig_inj (fun v => by clear eq; have := bd P v; have := cb (Nat.beq v y); omega)
      (fun v => by clear eq; have := bd N v; have := cb (Nat.beq v x); omega) eq
    have g : D.sameNum S m x y P N = true := by
      simp only [Dat.sameNum,Bool.and_eq_true]
      refine ⟨hP,hN,m0,c,hy,xy,ne,cl,List.all_eq_true.mpr fun v hv => ?_⟩
      rw [Nat.beq_eq]; have := T v (List.mem_range.mp hv); clear eq T; omega
    simp only [Dat.cert,c,cond_true]; exact g
theorem runC_eq {D : Dat} (R : D.Right) (F : ℕ → St → Bool) : ∀ (l : List ℕ) (s : List St), D.runC F l s = D.runK F l s
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | t :: l, ((A,B,C),K) :: s => by
    have ih := runC_eq R F l
    have o3 : t/5%3 < 3 := Nat.mod_lt _ (by norm_num)
    have s1 : ∀ A B C A' B' C' : ℕ, Dat.sel (t/5%3) A B C = Dat.sel (t/5%3) A B C := fun _ _ _ _ _ _ => rfl
    unfold Dat.runC Dat.runK
    simp only [frc_eq,ok_sel R o3,ih]
    rfl
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
open scoped Classical
variable {p : ℕ} {a b c : ℕ → ℝ}
def cellT (n : ℕ) : ℕ := 49*(n/7%7)+7*(n%7)+n/49
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
open scoped Classical
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, L => frc (Nat.land L 16383) fun t => frc (Nat.shiftRight L 14) fun L => t :: dec n L
def decC : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, L => frc (Nat.land L 511) fun t => frc (Nat.shiftRight L 9) fun L => t :: decC n L
def relQ (L : ℕ) : ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  frc (Nat.land L 31) fun m => frc (Nat.land (Nat.shiftRight L 5) 31) fun x =>
  frc (Nat.land (Nat.shiftRight L 10) 31) fun p => frc (Nat.land (Nat.shiftRight L 15) 31) fun n =>
  frc (Nat.land (Nat.shiftRight L 20) 511) fun y => frc (Nat.shiftRight L 29) fun R =>
    (m,x,y,decC p R,decC n (Nat.shiftRight R (Nat.mul 9 p)))
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace MixSeven
open AddSeven Finset
open scoped Classical
section
variable {p q r : ℕ} {a b c : ℕ → ℝ}
theorem ratio_ex (h : Mix p q r a b c) (m : ℝ) (hm : 0 < m) (hp : 1 < p) :
    ∃ x : ℝ, 1 < x ∧ Real.log (a 1)-Real.log (a 0) = m*Real.log x := by
  have a0 := h.oa.pos 0 (by norm_num) (by omega)
  have a1 := h.oa.pos 1 (by norm_num) hp
  have lt := h.oa.mono 0 1 (by norm_num) (by norm_num) (Or.inl hp)
  rw [abs_of_pos a0,abs_of_pos a1] at lt
  have l := Real.log_lt_log a0 lt
  refine ⟨Real.exp ((Real.log (a 1)-Real.log (a 0))/m),Real.one_lt_exp_iff.mpr (div_pos (by linarith) hm),?_⟩
  rw [Real.log_exp,mul_div_cancel₀ _ hm.ne']
variable {t i j n : ℕ} {f : ℕ → ℝ} {x α : ℝ}
theorem pw_a (hx : 1 < x) (o : Ord t f) (hi : i < 7) (hj : j < 7) (hα : α = |f j|)
    (e : Real.log (f i) = Real.log (f j)+n*Real.log x) : |f i| = α*x^n := by
  subst hα
  have px : 0 < x := by linarith
  have a1 := abs_pos.mpr (o.ne hi)
  have a2 := abs_pos.mpr (o.ne hj)
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr a1) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [Real.log_mul a2.ne' (by positivity),Real.log_pow,Real.log_abs,Real.log_abs]; exact e
theorem pw_p (hx : 1 < x) (o : Ord t f) (hi : i < 7 ∧ i < t) (hj : j < 7) (hα : α = |f j|)
    (e : Real.log (f i) = Real.log (f j)+n*Real.log x) : f i = α*x^n := by
  rw [← pw_a hx o hi.1 hj hα e,abs_of_pos (o.pos i hi.1 hi.2)]
theorem pw_n (hx : 1 < x) (o : Ord t f) (hi : i < 7 ∧ t ≤ i) (hj : j < 7) (hα : α = |f j|)
    (e : Real.log (f i) = Real.log (f j)+n*Real.log x) : f i = -(α*x^n) := by
  rw [← pw_a hx o hi.1 hj hα e,abs_of_neg (o.neg i hi.1 hi.2),neg_neg]
end
end MixSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
open Finset
open scoped Classical
variable {a b c : ℕ → ℝ} {μ ν : ℝ}
def ahead (q : ℕ) (n t : ℕ × ℕ × ℕ) : Bool :=
  (if (cell q 0).1 < (cell q 1).1 then decide (n.1 < t.1) else decide (t.1 < n.1)) &&
  (if (cell q 0).2.1 < (cell q 1).2.1 then decide (n.2.1 < t.2.1) else decide (t.2.1 < n.2.1)) &&
  (if (cell q 0).2.2 < (cell q 1).2.2 then decide (n.2.2 < t.2.2) else decide (t.2.2 < n.2.2))
set_option maxRecDepth 100000 in
theorem on_table : (upTo 27 fun q => upTo 7 fun i => upTo 7 fun j => upTo 7 fun m =>
    (cells 0 q).contains (i,j,m) || !(cells 0 q).all fun n => ahead q n (i,j,m) || ahead q (i,j,m) n) = true := by
  decide +kernel
theorem mono_iff (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (hj : j < 7) : a i < a j ↔ i < j :=
  ⟨lt_of h hi,fun e => h i j e hj⟩
theorem cell_lt : ∀ q < 27, ∀ n < 5, (cell q n).1 < 7 ∧ (cell q n).2.1 < 7 ∧ (cell q n).2.2 < 7 := by decide
theorem cell_ne' : ∀ q < 27, (cell q 0).1 ≠ (cell q 1).1 ∧ (cell q 0).2.1 ≠ (cell q 1).2.1 ∧
    (cell q 0).2.2 ≠ (cell q 1).2.2 := by decide
theorem dir_index (h : ∀ i j, i < j → j < 7 → a i < a j) {i j k l : ℕ} (hi : i < 7) (hj : j < 7) (hk : k < 7) (hl : l < 7)
    (ne : k ≠ l) {x : ℝ} (hx : 0 < x) (e : a j-a i = x*(a l-a k)) :
    (if k < l then decide (i < j) else decide (j < i)) = true := by
  split_ifs with s
  · rw [decide_eq_true_eq,← mono_iff h hi hj]
    have := mul_pos hx (sub_pos.mpr (h k l s hl)); linarith
  · rw [decide_eq_true_eq,← mono_iff h hj hi]
    have := mul_pos hx (sub_pos.mpr (h l k (by omega) hk)); linarith
def meets : List (ℕ × ℕ) := [(4,13),(13,22),(22,4),(0,11),(9,20),(18,2),(26,6),(8,15),(17,24)]
set_option maxRecDepth 100000 in
theorem meet_table : (upTo 27 fun q => upTo 27 fun r => !(cells 0 q).any (cells 0 r).contains || !pair q r ||
    meets.contains (q,r) || meets.contains (r,q)) = true := by decide +kernel
end AddSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace LineSeven
open MixSeven AddSeven Finset
open scoped Classical
variable {a b c : ℕ → ℝ}
noncomputable def cellsOn (a b c : ℕ → ℝ) (u v : ℝ) : Finset ℕ := (range 343).filter (OnL a b c u v)
def TriN (a b c : ℕ → ℝ) (n : ℕ) : Prop := ∃ s t w : ℝ × ℝ, s ≠ t ∧ s ≠ w ∧ t ≠ w ∧
  (s.1 ≠ 0 ∧ s.2 ≠ 0) ∧ (t.1 ≠ 0 ∧ t.2 ≠ 0) ∧ (w.1 ≠ 0 ∧ w.2 ≠ 0) ∧
  5 ≤ (cellsOn a b c s.1 s.2).card ∧ 5 ≤ (cellsOn a b c t.1 t.2).card ∧ 3 ≤ (cellsOn a b c w.1 w.2).card ∧
  n < 343 ∧ OnL a b c s.1 s.2 n ∧ OnL a b c t.1 t.2 n ∧ OnL a b c w.1 w.2 n
def Tri (a b c : ℕ → ℝ) : Prop := ∃ n, TriN a b c n
def ExclT (D : Dat) (S : St) : Prop := ∀ a b c, Mix D.p D.q D.r a b c → Tri a b c → ¬GoodK a b c S
theorem runG_all {D : Dat} (R : D.Right) {E : ℕ → St → Bool} (h : Mix D.p D.q D.r a b c)
    (hE : ∀ k M, E k M = true → ¬GoodK a b c M) : ∀ (l : List ℕ) (s : List St), D.runK E l s = true →
    ∀ M ∈ s, ¬GoodK a b c M := by
  intro l
  induction l with
  | nil => intro s w M hM; cases s with
    | nil => simp at hM
    | cons _ _ => simp [Dat.runK] at w
  | cons t l ih =>
    intro s w
    cases s with
    | nil => intro M hM; simp at hM
    | cons N s =>
      have o3 : t/5%3 < 3 := Nat.mod_lt _ (by norm_num)
      have hj : t/15/7%7 < 7 := Nat.mod_lt _ (by norm_num)
      have hm : t/15%7 < 7 := Nat.mod_lt _ (by norm_num)
      have key : (∀ M ∈ s, ¬GoodK a b c M) → ¬GoodK a b c N → ∀ M ∈ N :: s, ¬GoodK a b c M := fun x y M hM => by
        rcases List.mem_cons.mp hM with rfl | k
        · exact y
        · exact x M k
      have hi : t/15/49%7 < 7 := Nat.mod_lt _ (by norm_num)
      have bad : ∀ {X}, D.ok (t/5%3) X = false → ¬GoodT a b c X := fun k g => by
        rw [ok_of R h g o3] at k; exact Bool.noConfusion k
      unfold Dat.runK at w
      split at w
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        exact key (ih _ w.2) (fun g => bad w.1 g.1)
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        have x := ih _ w.2
        refine key (fun M hM => x M (List.mem_cons_of_mem _ hM)) fun g => ?_
        exact x _ List.mem_cons_self (no_goodK g hi hj hm fun e => bad w.1 (yes_good R h g.1 hi hj hm e))
      · rw [Bool.and_eq_true,Bool.not_eq_true'] at w
        have x := ih _ w.2
        refine key (fun M hM => x M (List.mem_cons_of_mem _ hM)) fun g => ?_
        refine x _ List.mem_cons_self (yes_goodK R h g hi hj hm ?_)
        by_contra e
        exact bad w.1 (no_good g.1 hi hj hm e)
      · have x := ih _ w
        refine key (fun M hM => x M (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM))) fun g => ?_
        by_cases e : a (t/15/49%7)*b (t/15/7%7)*c (t/15%7) = 1
        · exact x _ List.mem_cons_self (yes_goodK R h g hi hj hm e)
        · exact x _ (List.mem_cons_of_mem _ List.mem_cons_self) (no_goodK g hi hj hm e)
      · rw [Bool.and_eq_true] at w
        exact key (ih _ w.2) (hE _ _ w.1)
def disj (x y : ℕ) : Bool := Nat.beq (Nat.land x y) 0
def noTri (g : ℕ → ℕ → ℕ → Bool) (L2 : List ℕ) : List ℕ → Bool
  | [] => true
  | K :: l => noTri g L2 l && (l.filter (disj K)).all fun K' => (L2.filter (disj K)).all fun E => !disj K' E || g K K' E
theorem disj_comm (x y : ℕ) : disj x y = disj y x := by
  unfold disj; rw [show Nat.land x y = Nat.land y x from Nat.land_comm x y]
theorem noTri_sound {g : ℕ → ℕ → ℕ → Bool} {L2 : List ℕ} : ∀ L4 : List ℕ, noTri g L2 L4 = true →
    ∀ K1 ∈ L4, ∀ K2 ∈ L4, K1 ≠ K2 → ∀ E ∈ L2, disj K1 K2 = true → disj K1 E = true → disj K2 E = true →
    g K1 K2 E = true ∨ g K2 K1 E = true := by
  intro L4
  induction L4 with
  | nil => intro _ K1 h1; simp at h1
  | cons K l ih =>
    intro w K1 h1 K2 h2 ne E hE d12 d1 d2
    rw [noTri,Bool.and_eq_true] at w
    have one : ∀ {X Y : ℕ}, Y ∈ l → disj K Y = true → disj K E = true → disj Y E = true → X = K → g X Y E = true :=
      fun {X Y} hY dY dE dYE e => by
        subst e
        have := List.all_eq_true.mp (List.all_eq_true.mp w.2 Y (List.mem_filter.mpr ⟨hY,dY⟩)) E
          (List.mem_filter.mpr ⟨hE,dE⟩)
        rw [Bool.or_eq_true,dYE] at this
        simpa using this
    rcases List.mem_cons.mp h1 with rfl | m1
    · rcases List.mem_cons.mp h2 with rfl | m2
      · exact absurd rfl ne
      · exact Or.inl (one m2 d12 d1 d2 rfl)
    · rcases List.mem_cons.mp h2 with rfl | m2
      · exact Or.inr (one m1 (by rw [disj_comm]; exact d12) d2 d1 rfl)
      · exact ih w.1 K1 m1 K2 m2 ne E hE d12 d1 d2
def lineRow (D : Dat) (s t x : ℕ) : ℕ := Nat.land (D.nbr s t x) (D.mk1 0 (x/49) (x/7%7) (x%7))
structure TP where
  t00 : ℕ
  t01 : ℕ
  t10 : ℕ
  t11 : ℕ
def lineTab (D : Dat) (s t : ℕ) : ℕ := join ((List.range 343).map (lineRow D s t))
structure TP.Right (P : TP) (D : Dat) : Prop where
  t00 : P.t00 = lineTab D 0 0
  t01 : P.t01 = lineTab D 0 1
  t10 : P.t10 = lineTab D 1 0
  t11 : P.t11 = lineTab D 1 1
def nx (T x N : ℕ) : ℕ := Nat.land N (Nat.shiftRight T (Nat.mul 343 x))
theorem nx_le (T x N : ℕ) : nx T x N ≤ N := Nat.and_le_left
theorem lineRow_lt {D : Dat} (R : D.Right) (s t x : ℕ) : lineRow D s t x < 2^343 :=
  lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left (row_lt R))
theorem nx_get {D : Dat} (R : D.Right) {T s t : ℕ} (hT : T = lineTab D s t) {x y N : ℕ} (hx : x < 343) (hy : y < 343) :
    (nx T x N).testBit y = (N.testBit y && (lineRow D s t x).testBit y) := by
  change (N &&& _).testBit y = _
  rw [Nat.testBit_land,show Nat.mul 343 x = 343*x from rfl,hT,lineTab,
    join_get _ (fun z hz => by obtain ⟨w,-,rfl⟩ := List.mem_map.mp hz; exact lineRow_lt R _ _ _) _ _ hy,
    getD_map _ (by simpa using hx)]
def cqs (P : TP) (n M d : ℕ) : List ℕ :=
  cq (nx P.t00) 343 (nx P.t00 n M) d 0 (cq (nx P.t01) 343 (nx P.t01 n M) d 0
    (cq (nx P.t10) 343 (nx P.t10 n M) d 0 (cq (nx P.t11) 343 (nx P.t11 n M) d 0 [])))
def triN (P : TP) (g : ℕ → ℕ → ℕ → Bool) (n M : ℕ) : Bool := noTri g (cqs P n M 2) (cqs P n M 4)
def GOk (a b c : ℕ → ℝ) (n : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ K K' E, g K K' E = true → ∀ s t w : ℝ × ℝ, s.1 ≠ 0 → s.2 ≠ 0 → t.1 ≠ 0 → t.2 ≠ 0 → w.1 ≠ 0 → w.2 ≠ 0 →
    (∀ x, (Nat.lor K (2^n)).testBit x = true → OnL a b c s.1 s.2 x) →
    (∀ x, (Nat.lor K' (2^n)).testBit x = true → OnL a b c t.1 t.2 x) →
    (∀ x, (Nat.lor E (2^n)).testBit x = true → OnL a b c w.1 w.2 x) → False
theorem sol_bit {M : ℕ} (g : GoodM a b c M) {x : ℕ} (hx : x < 343) (e : a (x/49)*b (x/7%7)*c (x%7) = 1) :
    M.testBit x = true := by
  have k := g (x/49) (x/7%7) (x%7) (by omega) (by omega) (by omega) e
  rwa [show 49*(x/49)+7*(x/7%7)+x%7 = x by omega] at k
theorem cqs_mem {D : Dat} (R : D.Right) {P : TP} (W : P.Right D) (h : Mix D.p D.q D.r a b c) {u v : ℝ}
    (u0 : u ≠ 0) (v0 : v ≠ 0) {M n : ℕ} (hM : M < 2^343) (gM : GoodM a b c M) (hn : n < 343)
    (on : OnL a b c u v n) {S : Finset ℕ} (hS : ∀ x ∈ S, x < 343 ∧ OnL a b c u v x) (nS : n ∉ S) {d : ℕ}
    (cS : S.card = d) : ∃ K ∈ cqs P n M d, ∀ x, K.testBit x = true ↔ x ∈ S := by
  have h0 : Mix (D.fst 0) (D.snd 0) (D.thd 0) a b c := h
  have mk : ∀ {y : ℕ}, y < 343 → OnL a b c u v y → GoodM a b c (D.mk1 0 (y/49) (y/7%7) (y%7)) := fun {y} hy o =>
    mk1_good R (o := 0) (by norm_num) h0 (by omega) (by omega) (by omega) o.1
  have nx' : ∀ x ∈ S, n ≠ x := fun x hx e => nS (e ▸ hx)
  have row : ∀ {s t : ℕ} {y z : ℕ}, y < 343 → z < 343 → OnL a b c u v y → OnL a b c u v z → y ≠ z →
      (D.nbr s t y).testBit z = true → (lineRow D s t y).testBit z = true := fun {s t y z} hy hz oy oz _ k => by
    show ((D.nbr s t y) &&& (D.mk1 0 (y/49) (y/7%7) (y%7))).testBit z = true
    rw [Nat.testBit_land,k,sol_bit (mk hy oy) hz oz.1]; rfl
  have get : ∀ (T : ℕ) {s t : ℕ} (l : List ℕ), T = lineTab D s t → (∀ {y z : ℕ}, y < 343 → z < 343 →
      OnL a b c u v y → OnL a b c u v z → y ≠ z → (D.nbr s t y).testBit z = true) →
      ∃ K ∈ cq (nx T) 343 (nx T n M) d 0 l, ∀ x, K.testBit x = true ↔ x ∈ S := by
    intro T s t l hT nr
    have := cq_mem (nx T) 343 (nx T n M) d 0 l S (lt_of_le_of_lt (nx_le _ _ _) hM) cS
      (fun x hx => by
        rw [nx_get R hT hn (hS x hx).1,sol_bit gM (hS x hx).1 (hS x hx).2.1,
          row hn (hS x hx).1 on (hS x hx).2 (nx' x hx) (nr hn (hS x hx).1 on (hS x hx).2 (nx' x hx))]; rfl)
      (fun x hx y hy ne N0 hN0 => by
        rw [nx_get R hT (hS x hx).1 (hS y hy).1,hN0,
          row (hS x hx).1 (hS y hy).1 (hS x hx).2 (hS y hy).2 ne (nr (hS x hx).1 (hS y hy).1 (hS x hx).2 (hS y hy).2 ne)]; rfl)
      (fun x hx y hy e => OnL.row h (hS x hx).1 (hS y hy).1 (hS x hx).2 (hS y hy).2 e)
      (fun x N0 => nx_le _ _ _)
    simpa using this
  have nb := fun {y z : ℕ} (hy : y < 343) (hz : z < 343) (oy : OnL a b c u v y) (oz : OnL a b c u v z) (ne : y ≠ z) =>
    nbr_of R h u0 v0 hy hz oy oz ne
  unfold cqs
  by_cases s1 : 0 < u <;> by_cases s2 : 0 < v <;> simp only [s1,s2,if_true,if_false] at nb
  · obtain ⟨K,hK,e⟩ := get P.t00 _ W.t00 nb
    exact ⟨K,hK,e⟩
  · obtain ⟨K,hK,e⟩ := get P.t01 _ W.t01 nb
    exact ⟨K,cq_mono _ _ _ _ _ _ _ hK,e⟩
  · obtain ⟨K,hK,e⟩ := get P.t10 _ W.t10 nb
    exact ⟨K,cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ hK),e⟩
  · obtain ⟨K,hK,e⟩ := get P.t11 _ W.t11 nb
    exact ⟨K,cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ hK)),e⟩
theorem others {u v : ℝ} {n : ℕ} (on : OnL a b c u v n) (hn : n < 343) {d : ℕ}
    (h : d+1 ≤ (cellsOn a b c u v).card) : ∃ S : Finset ℕ, S.card = d ∧ n ∉ S ∧ ∀ x ∈ S, x < 343 ∧ OnL a b c u v x := by
  have mem : n ∈ cellsOn a b c u v := mem_filter.mpr ⟨mem_range.mpr hn,on⟩
  obtain ⟨S,hS,cS⟩ := exists_subset_card_eq (s := (cellsOn a b c u v).erase n) (n := d)
    (by rw [card_erase_of_mem mem]; omega)
  refine ⟨S,cS,fun k => (mem_erase.mp (hS k)).1 rfl,fun x hx => ?_⟩
  have := mem_filter.mp (mem_erase.mp (hS hx)).2
  exact ⟨mem_range.mp this.1,this.2⟩
theorem disj_of {K K' : ℕ} {S S' : Finset ℕ} (e : ∀ x, K.testBit x = true ↔ x ∈ S)
    (e' : ∀ x, K'.testBit x = true ↔ x ∈ S') (h : ∀ x ∈ S, x ∉ S') : disj K K' = true := by
  rw [disj,Nat.beq_eq]
  refine Nat.eq_of_testBit_eq fun x => ?_
  change (K &&& K').testBit x = _
  rw [Nat.testBit_land,Nat.zero_testBit]
  cases k : K.testBit x
  · rfl
  · have := (e x).mp k
    cases k' : K'.testBit x
    · rfl
    · exact absurd ((e' x).mp k') (h x this)
theorem lor_on {K n : ℕ} {S : Finset ℕ} (e : ∀ x, K.testBit x = true ↔ x ∈ S) {P : ℕ → Prop} (hn : P n)
    (hS : ∀ x ∈ S, P x) : ∀ x, (Nat.lor K (2^n)).testBit x = true → P x := fun x hx => by
  change (K ||| 2^n).testBit x = true at hx
  rw [Nat.testBit_lor,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hx
  rcases hx with k | rfl
  · exact hS x ((e x).mp k)
  · exact hn
theorem triN_sound {D : Dat} (R : D.Right) {P : TP} (W : P.Right D) (h : Mix D.p D.q D.r a b c) {n : ℕ}
    (F : TriN a b c n) {g : ℕ → ℕ → ℕ → Bool} (hg : GOk a b c n g) {M : ℕ} (hM : M < 2^343) (gM : GoodM a b c M) :
    triN P g n M ≠ true := by
  intro y
  obtain ⟨s,t,l,st,sl,tl,⟨s1,s2⟩,⟨t1,t2⟩,⟨l1,l2⟩,hs,ht,hl,hn,os,ot,ol⟩ := F
  obtain ⟨S1,c1,n1,m1⟩ := others os hn (d := 4) hs
  obtain ⟨S2,c2,n2,m2⟩ := others ot hn (d := 4) ht
  obtain ⟨S3,c3,n3,m3⟩ := others ol hn (d := 2) hl
  obtain ⟨K1,k1,e1⟩ := cqs_mem R W h s1 s2 hM gM hn os m1 n1 c1
  obtain ⟨K2,k2,e2⟩ := cqs_mem R W h t1 t2 hM gM hn ot m2 n2 c2
  obtain ⟨K3,k3,e3⟩ := cqs_mem R W h l1 l2 hM gM hn ol m3 n3 c3
  have apart : ∀ {p q : ℝ × ℝ} {X Y : Finset ℕ}, p ≠ q → OnL a b c p.1 p.2 n → OnL a b c q.1 q.2 n → n ∉ X →
      (∀ x ∈ X, x < 343 ∧ OnL a b c p.1 p.2 x) → (∀ x ∈ Y, x < 343 ∧ OnL a b c q.1 q.2 x) → ∀ x ∈ X, x ∉ Y :=
    fun {p q X Y} ne op oq nX mX mY x hx hy => nX (by
      have := OnL.eq h (fun e => ne (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e))) hn (mX x hx).1 op oq
        (mX x hx).2 (mY x hy).2
      rw [this]; exact hx)
  have d12 := disj_of e1 e2 (apart st os ot n1 m1 m2)
  have d13 := disj_of e1 e3 (apart sl os ol n1 m1 m3)
  have d23 := disj_of e2 e3 (apart tl ot ol n2 m2 m3)
  have ne : K1 ≠ K2 := fun e => by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S1.card)
    exact apart st os ot n1 m1 m2 x hx ((e2 x).mp (e ▸ (e1 x).mpr hx))
  have L1 := lor_on e1 os fun x hx => (m1 x hx).2
  have L2 := lor_on e2 ot fun x hx => (m2 x hx).2
  have L3 := lor_on e3 ol fun x hx => (m3 x hx).2
  rcases noTri_sound _ y K1 k1 K2 k2 ne K3 k3 d12 d13 d23 with z | z
  · exact hg K1 K2 K3 z s t l s1 s2 t1 t2 l1 l2 L1 L2 L3
  · exact hg K2 K1 K3 z t s l t1 t2 s1 s2 l1 l2 L2 L1 L3
theorem cert_false {D : Dat} (h : Mix D.p D.q D.r a b c) {S : St} (g : GoodK a b c S)
    {z : ℕ × ℕ × ℕ × List ℕ × List ℕ} (y : D.cert S z = true) : False := by
  unfold Dat.cert at y
  cases w : Nat.blt z.2.1 21
  · rw [w,cond_false] at y; exact newSol_sound h g y
  · rw [w,cond_true] at y; exact sameNum_sound h g y
def sub (w X : ℕ) : Bool := Nat.beq (Nat.land X w) w
def gB (W : List ℕ) (V : List (ℕ × ℕ)) (n K K' E : ℕ) : Bool :=
  frc (Nat.lor K (2^n)) fun X => frc (Nat.lor K' (2^n)) fun Y => frc (Nat.lor E (2^n)) fun Z =>
  W.any (fun w => sub w X || (sub w Y || sub w Z)) ||
  V.any (fun z => (sub z.1 X || (sub z.1 Y || sub z.1 Z)) && (sub z.2 X || (sub z.2 Y || sub z.2 Z)))
def Bad (a b c : ℕ → ℝ) (w : ℕ) : Prop := ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → ¬∀ x, w.testBit x = true → OnL a b c u v x
def BadP (a b c : ℕ → ℝ) (z : ℕ × ℕ) : Prop := ∀ u v u' v' : ℝ, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 →
  (∀ x, z.1.testBit x = true → OnL a b c u v x) → (∀ x, z.2.testBit x = true → OnL a b c u' v' x) → False
theorem sub_on {w X : ℕ} (h : sub w X = true) {P : ℕ → Prop} (hX : ∀ x, X.testBit x = true → P x) :
    ∀ x, w.testBit x = true → P x := fun x hx => by
  rw [sub,Nat.beq_eq] at h
  refine hX x ?_
  have : (X &&& w).testBit x = true := by rw [show X &&& w = w from h]; exact hx
  rw [Nat.testBit_land,Bool.and_eq_true] at this; exact this.1
theorem gB_ok {W : List ℕ} {V : List (ℕ × ℕ)} {n : ℕ} (hW : ∀ w ∈ W, Bad a b c w) (hV : ∀ z ∈ V, BadP a b c z) :
    GOk a b c n (gB W V n) := by
  intro K K' E y s t l s1 s2 t1 t2 l1 l2 Ls Lt Ll
  unfold gB at y
  simp only [frc_eq,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at y
  have one : ∀ w : ℕ, (sub w (Nat.lor K (2^n)) = true ∨ sub w (Nat.lor K' (2^n)) = true ∨ sub w (Nat.lor E (2^n)) = true) →
      ∃ u v : ℝ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ x, w.testBit x = true → OnL a b c u v x := fun w k => by
    rcases k with k | k | k
    · exact ⟨s.1,s.2,s1,s2,sub_on k Ls⟩
    · exact ⟨t.1,t.2,t1,t2,sub_on k Lt⟩
    · exact ⟨l.1,l.2,l1,l2,sub_on k Ll⟩
  rcases y with ⟨w,hw,k⟩ | ⟨z,hz,k1,k2⟩
  · obtain ⟨u,v,u0,v0,o⟩ := one w k
    exact hW w hw u v u0 v0 o
  · obtain ⟨u,v,u0,v0,o⟩ := one z.1 k1
    obtain ⟨u',v',u0',v0',o'⟩ := one z.2 k2
    exact hV z hz u v u' v' u0 v0 u0' v0' o o'
theorem bad0 : ∀ w ∈ ([] : List ℕ), Bad a b c w := fun w h => by simp at h
theorem bad1 {w : ℕ} {l : List ℕ} (h : Bad a b c w) (k : ∀ w ∈ l, Bad a b c w) : ∀ x ∈ w :: l, Bad a b c x :=
  fun x hx => by
    rcases List.mem_cons.mp hx with rfl | y
    · exact h
    · exact k x y
theorem badP0 : ∀ z ∈ ([] : List (ℕ × ℕ)), BadP a b c z := fun z h => by simp at h
def base (D : Dat) : St := ((D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0),0)
end LineSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
open Finset
open scoped Classical
def OnL (u v a b c : ℝ) : Prop := a*b*c = 1 ∧ a*b+a*v+u = 0
theorem OnL.rot {u v a b c : ℝ} (h : OnL u v a b c) (u0 : u ≠ 0) : OnL (v/u) (1/u) b c a := by
  obtain ⟨e,f⟩ := h
  have a0 : a ≠ 0 := by rintro rfl; simp at e
  refine ⟨by linear_combination e,?_⟩
  field_simp
  exact mul_left_cancel₀ a0 (by linear_combination u*e+f)
theorem OnL.rot2 {u v a b c : ℝ} (h : OnL u v a b c) (u0 : u ≠ 0) (v0 : v ≠ 0) :
    OnL (1/u/(v/u)) (1/(v/u)) c a b := (h.rot u0).rot (div_ne_zero v0 u0)
theorem chain {u v u' v' A B C x β γ m n n' δ y w ρ l k k' ε z p : ℝ} (v0 : v ≠ 0)
    (t : OnL u v A B C) (t' : OnL u' v' A B C)
    (h1 : OnL u v x β γ) (h2 : OnL u' v' m n γ) (h3 : OnL u v m n' δ) (h4 : OnL u' v' y β δ)
    (k1 : OnL u v w ρ ε) (k2 : OnL u' v' l k ε) (k3 : OnL u v l k' z) (k4 : OnL u' v' p ρ z)
    (xw : x ≠ w) (xA : x ≠ A) (wA : w ≠ A) (xy : x ≠ y) : False := by
  have nz {a b c : ℝ} (h : a*b*c = 1) : a ≠ 0 ∧ c ≠ 0 :=
    ⟨by rintro rfl; simp at h,by rintro rfl; simp at h⟩
  have A0 := (nz t.1).1
  have s : A*v+u = A*v'+u' := by linear_combination t.2-t'.2
  -- one chain
  have one {x β γ m n n' δ y : ℝ} (h1 : OnL u v x β γ) (h2 : OnL u' v' m n γ) (h3 : OnL u v m n' δ)
      (h4 : OnL u' v' y β δ) (xA : x ≠ A) :
      v^2*(x-A) = v'^2*(y-A) ∧ u*(v'^2*A+v^2*(x-A)) = u'*v^2*x := by
    have g := (nz h1.1).2
    have d := (nz h3.1).2
    have x0 := (nz h1.1).1
    have y0 := (nz h4.1).1
    have e1 : x*β = m*n := mul_right_cancel₀ g (h1.1.trans h2.1.symm)
    have e2 : m*n' = y*β := mul_right_cancel₀ d (h3.1.trans h4.1.symm)
    have c1 : v*(x-A) = v'*(m-A) := by linear_combination h1.2-h2.2-e1-s
    have c2 : v*(m-A) = v'*(y-A) := by linear_combination h3.2-h4.2-e2-s
    have E : v^2*(x-A) = v'^2*(y-A) := by linear_combination v*c1+v'*c2
    have b : u*(x-A)*y = u'*(y-A)*x := by
      linear_combination (-(A*y))*h1.2+x*y*t.2+A*x*h4.2-x*y*t'.2
    refine ⟨E,mul_left_cancel₀ (sub_ne_zero.mpr xA) ?_⟩
    linear_combination v'^2*b+(u*(x-A)-u'*x)*E
  obtain ⟨E,F⟩ := one h1 h2 h3 h4 xA
  obtain ⟨-,G⟩ := one k1 k2 k3 k4 wA
  have uu : u = u' := by
    have : (u-u')*(v^2*(x-w)) = 0 := by linear_combination F-G
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right
      (mul_ne_zero (pow_ne_zero 2 v0) (sub_ne_zero.mpr xw)))
  have vv : v = v' := mul_left_cancel₀ A0 (by linear_combination s-uu)
  rw [← vv] at E
  exact xy (by linarith [mul_left_cancel₀ (pow_ne_zero 2 v0) E])
variable {x y z : ℕ → ℝ} {u v u' v' : ℝ}
theorem OnMul.at {q : ℕ} (o : OnMul x y z u v q) (n : ℕ) (hn : n < 5) :
    OnL u v (x (cell q n).1) (y (cell q n).2.1) (z (cell q n).2.2) := (o n hn).2.2.2
theorem PosEach.on_cells (h : PosEach x y z) (v0 : v ≠ 0) {q : ℕ} (hq : q < 27) (o : OnMul x y z u v q)
    {t : ℕ × ℕ × ℕ} (ht : t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7) (e : OnL u v (x t.1) (y t.2.1) (z t.2.2)) :
    t ∈ cells 0 q := by
  obtain ⟨i,j,m⟩ := t
  obtain ⟨hi,hj,hm⟩ := ht
  simp only at hi hj hm e
  have T := upTo_iff (upTo_iff (upTo_iff (upTo_iff on_table hq) hi) hj) hm
  rcases Bool.or_eq_true _ _ ▸ T with T | T
  · exact List.contains_iff_mem.mp T
  by_contra out
  refine absurd ?_ (Bool.not_eq_true _ ▸ (Bool.not_eq_true' _ ▸ T : _ = false) : ¬ _ = true)
  refine List.all_eq_true.mpr fun n hn => ?_
  -- the differences on the line
  have dy {a b c a' b' c' : ℝ} (e : OnL u v a b c) (e' : OnL u v a' b' c') : a*a'*(b'-b) = u*(a'-a) := by
    linear_combination a*e'.2-a'*e.2
  have dz {a b c a' b' c' : ℝ} (e : OnL u v a b c) (e' : OnL u v a' b' c') : c'-c = v*(c*c'*(a'-a)) := by
    linear_combination c*e'.1-c'*e.1-c*c'*(e'.2-e.2)
  have key : ∀ k < 5, n = cell q k → (ahead q n (i,j,m) || ahead q (i,j,m) n) = true := by
    rintro k hk rfl
    obtain ⟨n1,n2,n3⟩ := cell_lt q hq k hk
    obtain ⟨z1,z2,z3⟩ := cell_lt q hq 0 (by omega)
    obtain ⟨w1,w2,w3⟩ := cell_lt q hq 1 (by omega)
    obtain ⟨d1,d2,d3⟩ := cell_ne' q hq
    have s := o.at k hk
    have p := o.at 0 (by omega)
    have r := o.at 1 (by omega)
    have da : x (cell q 1).1-x (cell q 0).1 ≠ 0 := fun e => d1 (inj_of h.mx z1 w1 (by linarith))
    obtain ⟨g,hx⟩ : ∃ g, x i-x (cell q k).1 = g*(x (cell q 1).1-x (cell q 0).1) :=
      ⟨_,(div_mul_cancel₀ _ da).symm⟩
    have X := h.px _ hi; have X' := h.px _ n1; have X0 := h.px _ z1; have X1 := h.px _ w1
    have Z := h.pz _ hm; have Z' := h.pz _ n3; have Z0 := h.pz _ z3; have Z1 := h.pz _ w3
    have hy : y j-y (cell q k).2.1 = g*(x (cell q 0).1*x (cell q 1).1/(x (cell q k).1*x i))*
        (y (cell q 1).2.1-y (cell q 0).2.1) := by
      have a := dy s e; have b := dy p r
      field_simp
      linear_combination a+u*hx-g*b
    have hz : z m-z (cell q k).2.2 = g*(z (cell q k).2.2*z m/(z (cell q 0).2.2*z (cell q 1).2.2))*
        (z (cell q 1).2.2-z (cell q 0).2.2) := by
      have a := dz s e; have b := dz p r
      rw [a,b,hx]; field_simp
    have P1 : 0 < x (cell q 0).1*x (cell q 1).1/(x (cell q k).1*x i) := by positivity
    have P2 : 0 < z (cell q k).2.2*z m/(z (cell q 0).2.2*z (cell q 1).2.2) := by positivity
    rcases lt_trichotomy g 0 with x0 | rfl | x0
    · have x0 := neg_pos.mpr x0
      refine Bool.or_eq_true _ _ ▸ Or.inr ?_
      simp only [ahead,Bool.and_eq_true]
      exact ⟨⟨dir_index h.mx hi n1 z1 w1 d1 x0 (by linarith),
        dir_index h.my hj n2 z2 w2 d2 (mul_pos x0 P1) (by linear_combination (-1 : ℝ)*hy)⟩,
        dir_index h.mz hm n3 z3 w3 d3 (mul_pos x0 P2) (by linear_combination (-1 : ℝ)*hz)⟩
    · refine absurd ?_ out
      have e1 := inj_of h.mx hi n1 (by linarith)
      have e2 := inj_of h.my hj n2 (by linarith)
      have e3 := inj_of h.mz hm n3 (by linarith)
      rw [show (i,j,m) = cell q k from Prod.ext e1 (Prod.ext e2 e3)]; exact hn
    · refine Bool.or_eq_true _ _ ▸ Or.inl ?_
      simp only [ahead,Bool.and_eq_true]
      exact ⟨⟨dir_index h.mx n1 hi z1 w1 d1 x0 hx,dir_index h.my n2 hj z2 w2 d2 (mul_pos x0 P1) hy⟩,
        dir_index h.mz n3 hm z3 w3 d3 (mul_pos x0 P2) hz⟩
  simp only [cells,AddSeven.turn,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with x | x | x | x | x <;> exact key _ (by omega) x
theorem PosEach.no_meets (h : PosEach x y z) (u0 : u ≠ 0) (v0 : v ≠ 0) (u0' : u' ≠ 0) (v0' : v' ≠ 0) {q r : ℕ}
    (m : (q,r) ∈ meets) (o : OnMul x y z u v q) (o' : OnMul x y z u' v' r) : False := by
  have df {f : ℕ → ℝ} (mo : ∀ i j, i < j → j < 7 → f i < f j) {i j : ℕ} (hi : i < 7) (hj : j < 7) (ne : i ≠ j) :
      f i ≠ f j := fun e => ne (inj_of mo hi hj e)
  have ne0 {q n k : ℕ} (a : (cell q n).1 < 7) (b : (cell q k).1 < 7) (c : (cell q n).1 ≠ (cell q k).1) := df h.mx a b c
  have ne1 {q n k : ℕ} (a : (cell q n).2.1 < 7) (b : (cell q k).2.1 < 7) (c : (cell q n).2.1 ≠ (cell q k).2.1) :=
    df h.my a b c
  have ne2 {q n k : ℕ} (a : (cell q n).2.2 < 7) (b : (cell q k).2.2 < 7) (c : (cell q n).2.2 ≠ (cell q k).2.2) :=
    df h.mz a b c
  have nf0 {q r n k : ℕ} (a : (cell q n).1 < 7) (b : (cell r k).1 < 7) (c : (cell q n).1 ≠ (cell r k).1) := df h.mx a b c
  have nf1 {q r n k : ℕ} (a : (cell q n).2.1 < 7) (b : (cell r k).2.1 < 7) (c : (cell q n).2.1 ≠ (cell r k).2.1) :=
    df h.my a b c
  have nf2 {q r n k : ℕ} (a : (cell q n).2.2 < 7) (b : (cell r k).2.2 < 7) (c : (cell q n).2.2 ≠ (cell r k).2.2) :=
    df h.mz a b c
  simp only [meets,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with m | m | m | m | m | m | m | m | m <;> obtain ⟨rfl,rfl⟩ := m
  · exact chain v0 ((o.at 2 (by omega))) ((o'.at 2 (by omega))) ((o.at 0 (by omega))) ((o'.at 0 (by omega))) ((o.at 3 (by omega))) ((o'.at 3 (by omega)))
      ((o.at 4 (by omega))) ((o'.at 4 (by omega))) ((o.at 1 (by omega))) ((o'.at 1 (by omega))) (ne0 (q := 4) (n := 0) (k := 4) (by decide) (by decide) (by decide))
      (ne0 (q := 4) (n := 0) (k := 2) (by decide) (by decide) (by decide)) (ne0 (q := 4) (n := 4) (k := 2) (by decide) (by decide) (by decide)) (nf0 (q := 4) (r := 13) (n := 0) (k := 3) (by decide) (by decide) (by decide))
  · exact chain (div_ne_zero one_ne_zero u0) ((o.at 2 (by omega)).rot u0) ((o'.at 2 (by omega)).rot u0') ((o.at 0 (by omega)).rot u0) ((o'.at 0 (by omega)).rot u0') ((o.at 3 (by omega)).rot u0) ((o'.at 3 (by omega)).rot u0')
      ((o.at 4 (by omega)).rot u0) ((o'.at 4 (by omega)).rot u0') ((o.at 1 (by omega)).rot u0) ((o'.at 1 (by omega)).rot u0') (ne1 (q := 13) (n := 0) (k := 4) (by decide) (by decide) (by decide))
      (ne1 (q := 13) (n := 0) (k := 2) (by decide) (by decide) (by decide)) (ne1 (q := 13) (n := 4) (k := 2) (by decide) (by decide) (by decide)) (nf1 (q := 13) (r := 22) (n := 0) (k := 3) (by decide) (by decide) (by decide))
  · exact chain (div_ne_zero one_ne_zero (div_ne_zero v0 u0)) ((o.at 2 (by omega)).rot2 u0 v0) ((o'.at 2 (by omega)).rot2 u0' v0') ((o.at 0 (by omega)).rot2 u0 v0) ((o'.at 0 (by omega)).rot2 u0' v0') ((o.at 3 (by omega)).rot2 u0 v0) ((o'.at 3 (by omega)).rot2 u0' v0')
      ((o.at 4 (by omega)).rot2 u0 v0) ((o'.at 4 (by omega)).rot2 u0' v0') ((o.at 1 (by omega)).rot2 u0 v0) ((o'.at 1 (by omega)).rot2 u0' v0') (ne2 (q := 22) (n := 0) (k := 4) (by decide) (by decide) (by decide))
      (ne2 (q := 22) (n := 0) (k := 2) (by decide) (by decide) (by decide)) (ne2 (q := 22) (n := 4) (k := 2) (by decide) (by decide) (by decide)) (nf2 (q := 22) (r := 4) (n := 0) (k := 3) (by decide) (by decide) (by decide))
  · exact chain v0 ((o.at 2 (by omega))) ((o'.at 2 (by omega))) ((o.at 0 (by omega))) ((o'.at 0 (by omega))) ((o.at 4 (by omega))) ((o'.at 4 (by omega)))
      ((o.at 1 (by omega))) ((o'.at 1 (by omega))) ((o.at 3 (by omega))) ((o'.at 3 (by omega))) (ne0 (q := 0) (n := 0) (k := 1) (by decide) (by decide) (by decide))
      (ne0 (q := 0) (n := 0) (k := 2) (by decide) (by decide) (by decide)) (ne0 (q := 0) (n := 1) (k := 2) (by decide) (by decide) (by decide)) (nf0 (q := 0) (r := 11) (n := 0) (k := 4) (by decide) (by decide) (by decide))
  · exact chain (div_ne_zero one_ne_zero u0) ((o.at 2 (by omega)).rot u0) ((o'.at 2 (by omega)).rot u0') ((o.at 0 (by omega)).rot u0) ((o'.at 0 (by omega)).rot u0') ((o.at 4 (by omega)).rot u0) ((o'.at 4 (by omega)).rot u0')
      ((o.at 1 (by omega)).rot u0) ((o'.at 1 (by omega)).rot u0') ((o.at 3 (by omega)).rot u0) ((o'.at 3 (by omega)).rot u0') (ne1 (q := 9) (n := 0) (k := 1) (by decide) (by decide) (by decide))
      (ne1 (q := 9) (n := 0) (k := 2) (by decide) (by decide) (by decide)) (ne1 (q := 9) (n := 1) (k := 2) (by decide) (by decide) (by decide)) (nf1 (q := 9) (r := 20) (n := 0) (k := 4) (by decide) (by decide) (by decide))
  · exact chain (div_ne_zero one_ne_zero (div_ne_zero v0 u0)) ((o.at 2 (by omega)).rot2 u0 v0) ((o'.at 2 (by omega)).rot2 u0' v0') ((o.at 0 (by omega)).rot2 u0 v0) ((o'.at 0 (by omega)).rot2 u0' v0') ((o.at 4 (by omega)).rot2 u0 v0) ((o'.at 4 (by omega)).rot2 u0' v0')
      ((o.at 1 (by omega)).rot2 u0 v0) ((o'.at 1 (by omega)).rot2 u0' v0') ((o.at 3 (by omega)).rot2 u0 v0) ((o'.at 3 (by omega)).rot2 u0' v0') (ne2 (q := 18) (n := 0) (k := 1) (by decide) (by decide) (by decide))
      (ne2 (q := 18) (n := 0) (k := 2) (by decide) (by decide) (by decide)) (ne2 (q := 18) (n := 1) (k := 2) (by decide) (by decide) (by decide)) (nf2 (q := 18) (r := 2) (n := 0) (k := 4) (by decide) (by decide) (by decide))
  · exact chain (div_ne_zero one_ne_zero (div_ne_zero v0 u0)) ((o.at 2 (by omega)).rot2 u0 v0) ((o'.at 2 (by omega)).rot2 u0' v0') ((o.at 3 (by omega)).rot2 u0 v0) ((o'.at 3 (by omega)).rot2 u0' v0') ((o.at 1 (by omega)).rot2 u0 v0) ((o'.at 1 (by omega)).rot2 u0' v0')
      ((o.at 4 (by omega)).rot2 u0 v0) ((o'.at 4 (by omega)).rot2 u0' v0') ((o.at 0 (by omega)).rot2 u0 v0) ((o'.at 0 (by omega)).rot2 u0' v0') (ne2 (q := 26) (n := 3) (k := 4) (by decide) (by decide) (by decide))
      (ne2 (q := 26) (n := 3) (k := 2) (by decide) (by decide) (by decide)) (ne2 (q := 26) (n := 4) (k := 2) (by decide) (by decide) (by decide)) (nf2 (q := 26) (r := 6) (n := 3) (k := 1) (by decide) (by decide) (by decide))
  · exact chain v0 ((o.at 2 (by omega))) ((o'.at 2 (by omega))) ((o.at 3 (by omega))) ((o'.at 3 (by omega))) ((o.at 1 (by omega))) ((o'.at 1 (by omega)))
      ((o.at 4 (by omega))) ((o'.at 4 (by omega))) ((o.at 0 (by omega))) ((o'.at 0 (by omega))) (ne0 (q := 8) (n := 3) (k := 4) (by decide) (by decide) (by decide))
      (ne0 (q := 8) (n := 3) (k := 2) (by decide) (by decide) (by decide)) (ne0 (q := 8) (n := 4) (k := 2) (by decide) (by decide) (by decide)) (nf0 (q := 8) (r := 15) (n := 3) (k := 1) (by decide) (by decide) (by decide))
  · exact chain (div_ne_zero one_ne_zero u0) ((o.at 2 (by omega)).rot u0) ((o'.at 2 (by omega)).rot u0') ((o.at 3 (by omega)).rot u0) ((o'.at 3 (by omega)).rot u0') ((o.at 1 (by omega)).rot u0) ((o'.at 1 (by omega)).rot u0')
      ((o.at 4 (by omega)).rot u0) ((o'.at 4 (by omega)).rot u0') ((o.at 0 (by omega)).rot u0) ((o'.at 0 (by omega)).rot u0') (ne1 (q := 17) (n := 3) (k := 4) (by decide) (by decide) (by decide))
      (ne1 (q := 17) (n := 3) (k := 2) (by decide) (by decide) (by decide)) (ne1 (q := 17) (n := 4) (k := 2) (by decide) (by decide) (by decide)) (nf1 (q := 17) (r := 24) (n := 3) (k := 1) (by decide) (by decide) (by decide))
theorem PosEach.apart (h : PosEach x y z) (u0 : u ≠ 0) (v0 : v ≠ 0) (u0' : u' ≠ 0) (v0' : v' ≠ 0)
    (ne : (u,v) ≠ (u',v')) {q r : ℕ} (hq : q < 27) (hr : r < 27) (o : OnMul x y z u v q) (o' : OnMul x y z u' v' r)
    {t : ℕ × ℕ × ℕ} (ht : t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7) (e : OnL u v (x t.1) (y t.2.1) (z t.2.2))
    (e' : OnL u' v' (x t.1) (y t.2.1) (z t.2.2)) : False := by
  have m := h.on_cells v0 hq o ht e
  have m' := h.on_cells v0' hr o' ht e'
  have T := upTo_iff (upTo_iff meet_table hq) hr
  rw [show (cells 0 q).any (cells 0 r).contains = true from List.any_eq_true.mpr ⟨t,m,List.contains_iff_mem.mpr m'⟩,
    h.each.pairS (h.sols o) (h.sols o') fun k => ne (o.unique h.mx hq hr o' k)] at T
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at T
  rcases T with T | T
  · exact h.no_meets u0 v0 u0' v0' T o o'
  · exact h.no_meets u0' v0' u0 v0 T o' o
end AddSeven
noncomputable def mulOn (A B C : Finset ℝ) (p : ℝ × ℝ) : Finset (ℝ × ℝ) := by
  classical exact (A ×ˢ B).filter fun t => (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0
def MulApart (A B C : Finset ℝ) : Prop := ∀ p q : ℝ × ℝ, p ≠ q → p.1 ≠ 0 → p.2 ≠ 0 → q.1 ≠ 0 → q.2 ≠ 0 →
  5 ≤ (mulOn A B C p).card → 5 ≤ (mulOn A B C q).card → ∀ t ∈ mulOn A B C p, t ∉ mulOn A B C q
open AddSeven Finset in
open scoped Classical in
theorem mul_pos_apart {A B C : Finset ℝ} {Sh : ℝ → ℝ → Prop} (pA : ∀ a ∈ A, 0 < a) (pB : ∀ b ∈ B, 0 < b)
    (pC : ∀ c ∈ C, 0 < c) (H : CarrierNumbers (fun a b c => a*b*c = 1) Sh A B C) : MulApart A B C := by
  obtain ⟨a,ma,eA,sA⟩ := sorted_seven H.seven.1
  obtain ⟨b,mb,eB,sB⟩ := sorted_seven H.seven.2.1
  obtain ⟨c,mc,eC,sC⟩ := sorted_seven H.seven.2.2
  have ia : ∀ i < 7, ∀ j < 7, a i = a j → i = j := fun i hi j hj => inj_of ma hi hj
  have ib : ∀ i < 7, ∀ j < 7, b i = b j → i = j := fun i hi j hj => inj_of mb hi hj
  have ic : ∀ i < 7, ∀ j < 7, c i = c j → i = j := fun i hi j hj => inj_of mc hi hj
  have qa : ∀ i < 7, 0 < a i := fun i hi => pA _ ((eA _).mpr ⟨i,hi,rfl⟩)
  have qb : ∀ i < 7, 0 < b i := fun i hi => pB _ ((eB _).mpr ⟨i,hi,rfl⟩)
  have qc : ∀ i < 7, 0 < c i := fun i hi => pC _ ((eC _).mpr ⟨i,hi,rfl⟩)
  have na : ∀ i < 7, _ := fun i hi => count_mul (f := a) eB eC ib qa qb qc (i := i) hi
  have nb : ∀ i < 7, _ := fun i hi => count_mul (f := b) eC eA ic qb qc qa (i := i) hi
  have nc : ∀ i < 7, _ := fun i hi => count_mul (f := c) eA eB ia qc qa qb (i := i) hi
  have h : PosEach a b c := by
    refine ⟨qa,qb,qc,ma,mb,mc,fun i j e hj => Real.log_lt_log (qa i (e.trans hj)) (ma i j e hj),
      fun i j e hj => Real.log_lt_log (qb i (e.trans hj)) (mb i j e hj),
      fun i j e hj => Real.log_lt_log (qc i (e.trans hj)) (mc i j e hj),⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩,
      ⟨fun i hi => ?_,?_⟩⟩
    · rw [← na i hi]; exact H.three.1 _ ((eA _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.1
      rw [arithDefect,sA] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← na i (mem_range.mp hi)]; omega
    · rw [← nb i hi]; exact H.three.2.1 _ ((eB _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.1
      rw [arithDefect,sB] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← nb i (mem_range.mp hi)]; omega
    · rw [← nc i hi]; exact H.three.2.2 _ ((eC _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.2
      rw [arithDefect,sC] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← nc i (mem_range.mp hi)]; omega
  have L : ∀ p : ℝ × ℝ, p.1 ≠ 0 → p.2 ≠ 0 → 5 ≤ (mulOn A B C p).card → ∃ q < 27, OnMul a b c p.1 p.2 q := by
    intro p h0 h1 h5
    refine h.line h0 h1 (P := (range 7).filter (PtMul a b c p.1 p.2)) ?_
      fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    refine h5.trans ((card_le_card_of_injOn Prod.fst (t := ((range 7).filter (PtMul a b c p.1 p.2)).image a)
      (fun t ht => ?_) fun t ht u hu e => ?_).trans card_image_le)
    · obtain ⟨x,⟨z,hz,y⟩,w⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨i,hi,e⟩ := (eA _).mp (mem_product.mp x).1
      obtain ⟨j,hj,f⟩ := (eB _).mp (mem_product.mp x).2
      obtain ⟨m,hm,g⟩ := (eC _).mp hz
      exact mem_coe.mpr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,j,hj,m,hm,by rw [e,f,g]; exact y,
        by rw [e,f]; exact w⟩,e⟩)
    · have x := (mem_filter.mp (mem_coe.mp ht)).2.2
      have y := (mem_filter.mp (mem_coe.mp hu)).2.2
      have w := (pA _ (mem_product.mp (mem_filter.mp (mem_coe.mp ht)).1).1).ne'
      refine Prod.ext e (mul_left_cancel₀ w ?_)
      rw [← e] at y; linarith
  intro p q ne p1 p2 q1 q2 p5 q5 t tp tq
  obtain ⟨x,hx,ox⟩ := L p p1 p2 p5
  obtain ⟨y,hy,oy⟩ := L q q1 q2 q5
  obtain ⟨k,⟨z,hz,e⟩,lp⟩ := mem_filter.mp tp
  have lq := (mem_filter.mp tq).2.2
  obtain ⟨i,hi,ei⟩ := (eA _).mp (mem_product.mp k).1
  obtain ⟨j,hj,ej⟩ := (eB _).mp (mem_product.mp k).2
  obtain ⟨m,hm,em⟩ := (eC _).mp hz
  rw [← ei,← ej] at lp lq
  rw [← ei,← ej,← em] at e
  exact h.apart p1 p2 q1 q2 (fun e => ne (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)) hx hy ox oy
    (t := (i,j,m)) ⟨hi,hj,hm⟩ ⟨e,lp⟩ ⟨e,lq⟩
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace LineSeven
open MixSeven AddSeven Finset
open scoped Classical
def LineFor (A B C : Finset ℝ) : Prop := ∀ p q v : ℝ × ℝ, p ≠ q → p ≠ v → q ≠ v → p.1 ≠ 0 → p.2 ≠ 0 →
  q.1 ≠ 0 → q.2 ≠ 0 → v.1 ≠ 0 → v.2 ≠ 0 → 5 ≤ (mulOn A B C p).card → 5 ≤ (mulOn A B C q).card →
  3 ≤ (mulOn A B C v).card → ∀ t ∈ mulOn A B C p, t ∈ mulOn A B C q → t ∉ mulOn A B C v
section
variable {A B C : Finset ℝ} {a b c : ℕ → ℝ}
theorem cell_of (eA : ∀ x, x ∈ A ↔ ∃ j < 7, a j = x) (eB : ∀ x, x ∈ B ↔ ∃ j < 7, b j = x)
    (eC : ∀ x, x ∈ C ↔ ∃ j < 7, c j = x) {p t : ℝ × ℝ} (ht : t ∈ mulOn A B C p) :
    ∃ n < 343, (a (n/49),b (n/7%7)) = t ∧ OnL a b c p.1 p.2 n := by
  obtain ⟨x1,⟨z,hz,y⟩,w⟩ := mem_filter.mp ht
  obtain ⟨i,hi,e⟩ := (eA _).mp (mem_product.mp x1).1
  obtain ⟨j,hj,f⟩ := (eB _).mp (mem_product.mp x1).2
  obtain ⟨m,hm,g⟩ := (eC _).mp hz
  obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
  refine ⟨49*i+7*j+m,by omega,by rw [p1,p2,e,f],?_,?_⟩
  · rw [p1,p2,p3,e,f,g]; exact y
  · rw [p1,p2,e,f]; exact w
theorem card_on (eA : ∀ x, x ∈ A ↔ ∃ j < 7, a j = x) (eB : ∀ x, x ∈ B ↔ ∃ j < 7, b j = x)
    (eC : ∀ x, x ∈ C ↔ ∃ j < 7, c j = x) (p : ℝ × ℝ) :
    (mulOn A B C p).card ≤ (cellsOn a b c p.1 p.2).card := by
  refine (card_le_card fun t ht => ?_).trans (card_image_le (f := fun n => (a (n/49),b (n/7%7))))
  obtain ⟨n,hn,e,o⟩ := cell_of eA eB eC ht
  exact mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr hn,o⟩,e⟩
theorem on_of {p q t : ℝ × ℝ} {n : ℕ} (e : (a (n/49),b (n/7%7)) = t) (o : OnL a b c p.1 p.2 n)
    (ht : t ∈ mulOn A B C q) : OnL a b c q.1 q.2 n := by
  obtain ⟨-,-,w⟩ := mem_filter.mp ht
  subst e
  exact ⟨o.1,w⟩
end
theorem line_claim {D : Dat} (R : D.Right) (X : ExclT D ((D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0),0))
    {A B C : Finset ℝ} (H : PlainNumbers A B C) (hA : 0 ∉ A) (hB : 0 ∉ B) (hC : 0 ∉ C)
    (p : (posPart A).card = D.p) (q : (posPart B).card = D.q) (r : (posPart C).card = D.r) : LineFor A B C := by
  intro P Q V pq pv qv p1 p2 q1 q2 v1 v2 hp hq hv t tp tq tv
  obtain ⟨a,oa,eA,sA⟩ := sorted_signs H.seven.1 hA
  obtain ⟨b,ob,eB,sB⟩ := sorted_signs H.seven.2.1 hB
  obtain ⟨c,oc,eC,sC⟩ := sorted_signs H.seven.2.2 hC
  rw [p] at oa; rw [q] at ob; rw [r] at oc
  have na : ∀ i, _ := fun i => count_signs (f := a) eB eC (fun i hi j hj => ob.inj hi hj) i
  have nb : ∀ i, _ := fun i => count_signs (f := b) eC eA (fun i hi j hj => oc.inj hi hj) i
  have nc : ∀ i, _ := fun i => count_signs (f := c) eA eB (fun i hi j hj => oa.inj hi hj) i
  have h : Mix D.p D.q D.r a b c := by
    refine ⟨oa,ob,oc,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩⟩
    · rw [← na i]; exact H.three.1 _ ((eA _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.1
      rw [arithDefect,sA] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← na i]; omega
    · rw [← nb i]; exact H.three.2.1 _ ((eB _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.1
      rw [arithDefect,sB] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← nb i]; omega
    · rw [← nc i]; exact H.three.2.2 _ ((eC _).mpr ⟨i,hi,rfl⟩)
    · have := H.nine.2.2
      rw [arithDefect,sC] at this
      refine (sum_le_sum fun i hi => ?_).trans this
      rw [← nc i]; omega
  obtain ⟨n,hn,e,o⟩ := cell_of eA eB eC tp
  exact X a b c h ⟨n,P,Q,V,pq,pv,qv,⟨p1,p2⟩,⟨q1,q2⟩,⟨v1,v2⟩,hp.trans (card_on eA eB eC P),
    hq.trans (card_on eA eB eC Q),hv.trans (card_on eA eB eC V),hn,o,on_of e o tq,on_of e o tv⟩
    ⟨base_good R h,fun n hn => by simp at hn⟩
def LineType (s : ℕ × ℕ × ℕ) : Prop := ∀ A B C : Finset ℝ, PlainNumbers A B C → 0 ∉ A → 0 ∉ B → 0 ∉ C →
  (posPart A).card = s.1 → (posPart B).card = s.2.1 → (posPart C).card = s.2.2 → LineFor A B C
end LineSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.LineSeven
open MixSeven AddSeven Finset
open scoped Classical
variable {a b c : ℕ → ℝ} {p : ℕ}
def rotateMask (M : ℕ) : ℕ := bits (fun n => M.testBit (cellT (cellT n))) 343
def sharedState (M K : ℕ) : St := ((M,rotateMask M,rotateMask (rotateMask M)),K)
def fullState (M : ℕ) : St := sharedState M M
def fives (P : TP) (M : ℕ) : List ℕ :=
  cq (nx P.t00) 343 M 5 0 (cq (nx P.t01) 343 M 5 0
    (cq (nx P.t10) 343 M 5 0 (cq (nx P.t11) 343 M 5 0 [])))
theorem fives_mem {D : Dat} (R : D.Right) {P : TP} (W : P.Right D) (h : Mix D.p D.q D.r a b c)
    {u v : ℝ} (u0 : u ≠ 0) (v0 : v ≠ 0) {M : ℕ} (hM : M < 2^343) (gM : GoodM a b c M)
    {S : Finset ℕ} (hS : ∀ x ∈ S, x < 343 ∧ OnL a b c u v x) (cS : S.card = 5) :
    ∃ K ∈ fives P M, ∀ x, K.testBit x = true ↔ x ∈ S := by
  have h0 : Mix (D.fst 0) (D.snd 0) (D.thd 0) a b c := h
  have mk : ∀ {y : ℕ}, y < 343 → OnL a b c u v y → GoodM a b c (D.mk1 0 (y/49) (y/7%7) (y%7)) := fun {y} hy o =>
    mk1_good R (o := 0) (by norm_num) h0 (by omega) (by omega) (by omega) o.1
  have row : ∀ {s t : ℕ} {y z : ℕ}, y < 343 → z < 343 → OnL a b c u v y → OnL a b c u v z → y ≠ z →
      (D.nbr s t y).testBit z = true → (lineRow D s t y).testBit z = true := fun {s t y z} hy hz oy oz _ k => by
    show ((D.nbr s t y) &&& (D.mk1 0 (y/49) (y/7%7) (y%7))).testBit z = true
    rw [Nat.testBit_land,k,sol_bit (mk hy oy) hz oz.1]; rfl
  have get : ∀ (T : ℕ) {s t : ℕ} (l : List ℕ), T = lineTab D s t → (∀ {y z : ℕ}, y < 343 → z < 343 →
      OnL a b c u v y → OnL a b c u v z → y ≠ z → (D.nbr s t y).testBit z = true) →
      ∃ K ∈ cq (nx T) 343 M 5 0 l, ∀ x, K.testBit x = true ↔ x ∈ S := by
    intro T s t l hT nr
    have := cq_mem (nx T) 343 M 5 0 l S hM cS
      (fun x hx => sol_bit gM (hS x hx).1 (hS x hx).2.1)
      (fun x hx y hy ne N0 hN0 => by
        rw [nx_get R hT (hS x hx).1 (hS y hy).1,hN0,
          row (hS x hx).1 (hS y hy).1 (hS x hx).2 (hS y hy).2 ne (nr (hS x hx).1 (hS y hy).1 (hS x hx).2 (hS y hy).2 ne)]; rfl)
      (fun x hx y hy e => OnL.row h (hS x hx).1 (hS y hy).1 (hS x hx).2 (hS y hy).2 e)
      (fun x N0 => nx_le _ _ _)
    simpa using this
  have nb := fun {y z : ℕ} (hy : y < 343) (hz : z < 343) (oy : OnL a b c u v y) (oz : OnL a b c u v z) (ne : y ≠ z) =>
    nbr_of R h u0 v0 hy hz oy oz ne
  unfold fives
  by_cases s1 : 0 < u <;> by_cases s2 : 0 < v <;> simp only [s1,s2,if_true,if_false] at nb
  · obtain ⟨K,hK,e⟩ := get P.t00 _ W.t00 nb
    exact ⟨K,hK,e⟩
  · obtain ⟨K,hK,e⟩ := get P.t01 _ W.t01 nb
    exact ⟨K,cq_mono _ _ _ _ _ _ _ hK,e⟩
  · obtain ⟨K,hK,e⟩ := get P.t10 _ W.t10 nb
    exact ⟨K,cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ hK),e⟩
  · obtain ⟨K,hK,e⟩ := get P.t11 _ W.t11 nb
    exact ⟨K,cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ (cq_mono _ _ _ _ _ _ _ hK)),e⟩
theorem meet_fives {D : Dat} (R : D.Right) {P : TP} (W : P.Right D) (h : Mix D.p D.q D.r a b c)
    {M n : ℕ} (hM : M < 2^343) (gM : GoodM a b c M) (F : TriN a b c n) :
    ∃ X ∈ fives P M, ∃ Y ∈ fives P M, Nat.land X Y = 2^n := by
  obtain ⟨s,t,_,st,_,_,⟨s1,s2⟩,⟨t1,t2⟩,_,hs,ht,_,hn,os,ot,_⟩ := F
  have sel : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → OnL a b c u v n → 5 ≤ (cellsOn a b c u v).card →
      ∃ K ∈ fives P M, K.testBit n = true ∧ ∀ x, K.testBit x = true → x < 343 ∧ OnL a b c u v x := by
    intro u v u0 v0 on h5
    obtain ⟨S,cS,nS,mS⟩ := others on hn (d := 4) h5
    have m : ∀ x ∈ insert n S, x < 343 ∧ OnL a b c u v x := by
      intro x hx
      rcases mem_insert.mp hx with rfl | z
      · exact ⟨hn,on⟩
      · exact mS x z
    obtain ⟨K,k,e⟩ := fives_mem R W h u0 v0 hM gM m (by rw [card_insert_of_notMem nS,cS])
    exact ⟨K,k,(e n).mpr (mem_insert_self _ _),fun x kx => m x ((e x).mp kx)⟩
  obtain ⟨X,kX,xn,xm⟩ := sel _ _ s1 s2 os hs
  obtain ⟨Y,kY,yn,ym⟩ := sel _ _ t1 t2 ot ht
  refine ⟨X,kX,Y,kY,Nat.eq_of_testBit_eq fun i => ?_⟩
  change (X &&& Y).testBit i = _
  rw [Nat.testBit_land,Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨xi,yi⟩
    exact OnL.eq h (fun e => st (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e))) hn
      (xm i xi).1 os ot (xm i xi).2 (ym i yi).2
  · rintro rfl
    exact ⟨xn,yn⟩
def allCenters (P : TP) (W : List ℕ) (V : List (ℕ × ℕ)) (M : ℕ) : Bool :=
  let L := fives P M
  L.all fun X => L.all fun Y =>
    let K := Nat.land X Y
    let n := Nat.log2 K
    bif Nat.beq K (2^n) then triN P (gB W V n) n M else true
theorem leaf_all {D : Dat} (R : D.Right) {P : TP} (W : P.Right D) {S : St}
    (Wl : List ℕ) (Vl : List (ℕ × ℕ))
    (hb : ∀ a b c, Mix D.p D.q D.r a b c → GoodK a b c S →
      (∀ w ∈ Wl, Bad a b c w) ∧ ∀ z ∈ Vl, BadP a b c z)
    (y : allCenters P Wl Vl S.1.1 = true) : ExclT D S := by
  rintro a b c h ⟨n,F⟩ g
  obtain ⟨X,kX,Y,kY,e⟩ := meet_fives R W h g.1.1 g.1.2.1 F
  have z := List.all_eq_true.mp (List.all_eq_true.mp y X kX) Y kY
  dsimp only at z
  rw [e,Nat.log2_two_pow,Nat.beq_refl] at z
  exact triN_sound R W h F (gB_ok (hb a b c h g).1 (hb a b c h g).2) g.1.1 g.1.2.1 z
def relT (L : ℕ) : ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  frc (Nat.land L 511) fun w => frc (Nat.land (Nat.shiftRight L 9) 31) fun m =>
  frc (Nat.land (Nat.shiftRight L 14) 31) fun n => frc (Nat.shiftRight L 19) fun R =>
  bif Nat.blt w 343 then
    frc (Nat.add n m) fun p => (m,21,w,decC p R,decC n (Nat.shiftRight R (Nat.mul 9 p)))
  else
    frc (w-343) fun u => (m,u/7,7*(u/49)+u%7,decC n R,decC n (Nat.shiftRight R (Nat.mul 9 n)))
def endsT (D : Dat) (Q T : ℕ) (G : List St) (k : ℕ) (S : St) : Bool :=
  match k with
  | 0 => false
  | 1 => G.any (sameK S)
  | k+2 => D.certC S (relT (Nat.shiftRight Q (Nat.mul T k)))
theorem endsT_sound {D : Dat} (Q T : ℕ) {G : List St} (hG : ∀ g ∈ G, ExclT D g)
    (k : ℕ) (S : St) (y : endsT D Q T G k S = true) : ExclT D S := fun a b c h F g => by
  match k, y with
  | 0, y => exact Bool.noConfusion y
  | 1, y =>
    obtain ⟨N,hN,e⟩ := List.any_eq_true.mp y
    rw [sameK_eq e] at g
    exact hG N hN a b c h F g
  | k+2, y => exact cert_false h g (certC_imp y)
theorem runT_sound {D : Dat} (R : D.Right) (Q T : ℕ) {G : List St} (hG : ∀ g ∈ G, ExclT D g)
    (m L : ℕ) {S : St} (h : D.runC (endsT D Q T G) (dec m L) [S] = true) : ExclT D S := fun _ _ _ h' F =>
  runG_all R h' (fun k M y => endsT_sound Q T hG k M y _ _ _ h' F) _ [S] (runC_eq R _ _ [S] ▸ h) S
    List.mem_cons_self
def rankCells (K : ℕ) : List ℕ :=
  (List.range 343).filter (fun i => K.testBit i)
def getCells (L : List ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, z => ([],z)
  | n+1, z =>
    let (tail,z') := getCells L n (z / L.length)
    (L.getD (z % L.length) 0 :: tail,z')
def makeRel (K z : ℕ) : ℕ × ℕ × ℕ :=
  let L := rankCells K
  let (p,n,val) := if z%4 = 3 then (z/4%16,z/64%16,z/1024) else (z%4+3,z%4+2,z/4)
  let (P,a) := getCells L p val
  let (N,b) := getCells L n a
  let (w,m) :=
    if p = n then
      let x := ((List.range 21).find? (fun i => co P i > co N i)).getD 0
      let y := ((List.range 21).find? (fun i => co P i < co N i)).getD 0
      (343 + 7*x + y%7, co P x - co N x)
    else ((P.sum - N.sum)/(p-n), p-n)
  let cells := (P++N).foldr (fun k d => k + 512*d) 0
  (w+512*m+16384*n+524288*cells,(23+9*(p+n))/5,b)
def expandStep (D : Dat) (S : St) (tail : List St) (z : ℕ) : ℕ × ℕ × List St :=
  let L := rankCells (Nat.xor S.1.1 S.2)
  let tag := if z%2 = 0 then 2 else if z%4 = 1 then 3 else 1
  let val := if tag = 2 then z/2 else if tag = 3 then z/4 else z/16
  let n := L.getD (val % L.length) 0
  let r := val / L.length
  let i := n/49
  let j := n/7%7
  let k := n%7
  let pos := D.yesK i j k S
  let neg := noK i j k S
  if tag = 3 then (15*n+3,r,pos::neg::tail)
  else (15*n+5*(r%3)+tag,r/3,(if tag = 2 then pos else neg)::tail)
def searchData (D : Dat) (S : St) (n z : ℕ) : ℕ × ℕ := loop n [S] z 0 0 0 0
where
  loop : ℕ → List St → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, _, _, _, _, Q, t => (Q,t)
    | _+1, [], _, _, _, Q, t => (Q,t)
    | k+1, A::tail, u, i, j, Q, t =>
      if u%8 = 3 then
        let (v,len,r) := makeRel A.2 (u/8)
        loop k tail r (i+14) (j+len) (Q + (v <<< (5*j))) (t + ((14+5*j) <<< i))
      else if u%16 = 15 then
        let (tok,r) := if u%32 = 15 then (5*(u/32%3),u/96) else (9,u/32)
        loop k tail r (i+14) j Q (t + (tok <<< i))
      else
        let (tok,r,next) := expandStep D A tail u
        loop k next r (i+14) j Q (t + (tok <<< i))
theorem search_sound {D : Dat} (R : D.Right) (U : ℕ × ℕ) {G : List St} (hG : ∀ g ∈ G, ExclT D g)
    (m : ℕ) {S : St} (h : D.runC (endsT D U.1 5 G) (dec m U.2) [S] = true) : ExclT D S :=
  runT_sound R U.1 5 hG m U.2 h
theorem all0 {D : Dat} : ∀ g ∈ ([] : List St), ExclT D g := fun g h => by simp at h
theorem all1 {D : Dat} {S : St} {G : List St} (h : ExclT D S) (k : ∀ g ∈ G, ExclT D g) :
    ∀ g ∈ S :: G, ExclT D g := fun g hg => by
  rcases List.mem_cons.mp hg with rfl | x
  · exact h
  · exact k g x
end OMA.S_g_gasca_maeztu_7.LineSeven

namespace OMA.S_g_gasca_maeztu_7.LineSeven
open MixSeven AddSeven Finset
variable {p q r : ℕ} {a b c : ℕ → ℝ} {S : St} {x α : ℝ} {m : ℕ}
def logCheck (K m i j n : ℕ) (z : ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  match z with
  | (d,_,b,P,N) =>
    allK K P && (allK K N && (Nat.blt 0 d && (Nat.blt (d+b+P.length+N.length) 1000 &&
    (Nat.beq (b*m) (d*n) && pkL P (d*2^(32*j)+b*2^(32*1)) fun w =>
      pkL N (d*2^(32*i)+b*2^(32*0)) (Nat.beq w)))))
theorem logCheck_sound (h : Mix p q r a b c) (g : GoodK a b c S)
    (hx : Real.log (a 1)-Real.log (a 0) = (m : ℝ)*Real.log x)
    {i j n : ℕ} (hi : i < 21) (hj : j < 21) {z : ℕ × ℕ × ℕ × List ℕ × List ℕ}
    (e : logCheck S.2 m i j n z = true) :
    lg a b c i = lg a b c j+(n : ℝ)*Real.log x := by
  obtain ⟨d,_,t,P,N⟩ := z
  simp only [logCheck,Bool.and_eq_true,allK_eq,Nat.blt_eq] at e
  obtain ⟨hP,hN,hd,sm,ht,e⟩ := e
  rw [pkL_eq _ _ _ (inK_lt hP),pkL_eq _ _ _ (inK_lt hN),Nat.beq_eq] at e
  have h0 : 0 < (21 : ℕ) := by norm_num
  have h1 : 1 < (21 : ℕ) := by norm_num
  rw [← dig_one d hj,← dig_one t h1,← dig_one d hi,← dig_one t h0,
    ← dig_add,← dig_add,← dig_add,← dig_add] at e
  have cb : ∀ (b : Bool) (v : ℕ), (bif b then v else 0) ≤ v := by
    intro b v
    cases b <;> simp
  have T := dig_inj
    (fun v => by
      clear e
      have := co_le P v
      have := cb (Nat.beq v j) d
      have := cb (Nat.beq v 1) t
      omega)
    (fun v => by
      clear e
      have := co_le N v
      have := cb (Nat.beq v i) d
      have := cb (Nat.beq v 0) t
      omega) e
  have sums : ∀ v ∈ range 21,
      ((bif Nat.beq v j then d else 0 : ℕ) : ℝ)*lg a b c v+
      ((bif Nat.beq v 1 then t else 0 : ℕ) : ℝ)*lg a b c v+(co P v : ℝ)*lg a b c v =
      ((bif Nat.beq v i then d else 0 : ℕ) : ℝ)*lg a b c v+
      ((bif Nat.beq v 0 then t else 0 : ℕ) : ℝ)*lg a b c v+(co N v : ℝ)*lg a b c v := fun v hv => by
    rw [← add_mul,← add_mul,← add_mul,← add_mul]
    exact congrArg (·*lg a b c v) (by exact_mod_cast T v (mem_range.mp hv))
  have E := sum_congr rfl sums
  simp only [sum_add_distrib] at E
  rw [sum_one _ hj,sum_one _ h1,sum_one _ hi,sum_one _ h0,
    sum_co h P (all_sol g hP),sum_co h N (all_sol g hN),
    lg_a a b c (show 1 < 7 by norm_num),lg_a a b c (show 0 < 7 by norm_num)] at E
  have u : (t : ℝ)*m = (d : ℝ)*n := by exact_mod_cast Nat.beq_eq.mp ht
  apply mul_left_cancel₀ (show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne')
  linear_combination (t : ℝ)*hx+Real.log x*u-E
def signed (t i : ℕ) (v : ℝ) : ℝ := if i < t then v else -v
theorem power {f : ℕ → ℝ} {t i j n : ℕ} (x1 : 1 < x) (o : Ord t f)
    (hα : α = |f j|) (hi : i < 7) (hj : j < 7)
    (e : Real.log (f i) = Real.log (f j)+(n : ℝ)*Real.log x) :
    f i = signed t i (α*x^n) := by
  unfold signed
  split
  · exact pw_p x1 o ⟨hi,by assumption⟩ hj hα e
  · exact pw_n x1 o ⟨hi,by omega⟩ hj hα e
def Powers (f : ℕ → ℝ) (t K m offset ref : ℕ) (α x : ℝ) : Prop :=
  ∀ i n L : ℕ, i < 7 →
    logCheck K m (offset+i) (offset+ref) n (relQ L) = true →
    f i = signed t i (α*x^n)
set_option maxRecDepth 100000 in
theorem Powers.pos {f : ℕ → ℝ} {t K offset ref : ℕ}
    (H : Powers f t K m offset ref α x) (i n L : ℕ)
    (e : i < t ∧ i < 7 ∧ logCheck K m (offset+i) (offset+ref) n (relQ L) = true := by decide +kernel) :
    f i = α*x^n := by
  simpa only [signed,if_pos e.1] using H i n L e.2.1 e.2.2
set_option maxRecDepth 100000 in
theorem Powers.neg {f : ℕ → ℝ} {t K offset ref : ℕ}
    (H : Powers f t K m offset ref α x) (i n L : ℕ)
    (e : t ≤ i ∧ i < 7 ∧ logCheck K m (offset+i) (offset+ref) n (relQ L) = true := by decide +kernel) :
    f i = -(α*x^n) := by
  simpa only [signed,if_neg (Nat.not_lt_of_ge e.1)] using H i n L e.2.1 e.2.2
theorem leaf_powers {D : Dat} (R : D.Right) {P : TP} (W : P.Right D)
    (Wl : List ℕ) (Vl : List (ℕ × ℕ)) (m i j : ℕ)
    (e : 0 < m ∧ 1 < D.p ∧ i < 7 ∧ j < 7)
    (hb : ∀ (a b c : ℕ → ℝ) (α β y : ℝ), 0 < α → 0 < β → 0 < y →
      Powers a D.p S.2 m 0 i α (1+y) → Powers b D.q S.2 m 7 j β (1+y) →
      (∀ w ∈ Wl, Bad a b c w) ∧ ∀ z ∈ Vl, BadP a b c z)
    (u : allCenters P Wl Vl S.1.1 = true) : ExclT D S := by
  refine leaf_all R W Wl Vl ?_ u
  intro a b c h g
  obtain ⟨hm,hp,hi,hj⟩ := e
  obtain ⟨x,x1,hx⟩ := ratio_ex h (m : ℝ) (by exact_mod_cast hm) hp
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = 1+y := ⟨x-1,by linarith,by ring⟩
  refine hb a b c |a i| |b j| y (abs_pos.mpr (h.oa.ne hi)) (abs_pos.mpr (h.ob.ne hj)) hy ?_ ?_
  · intro k n L hk he
    rw [Nat.zero_add,Nat.zero_add] at he
    have l := logCheck_sound h g hx (i := k) (j := i) (by omega) (by omega) he
    rw [lg_a _ _ _ hk,lg_a _ _ _ hi] at l
    exact power x1 h.oa rfl hk hi l
  · intro k n L hk he
    have l := logCheck_sound h g hx (i := 7+k) (j := 7+j) (by omega) (by omega) he
    rw [lg_b _ _ _ hk,lg_b _ _ _ hj] at l
    exact power x1 h.ob rfl hk hj l
def lineMask (cells : List ℕ) : ℕ :=
  cells.foldr (fun n w => Nat.lor (2^n) w) 0
set_option maxRecDepth 100000 in
theorem line_at {M i j : ℕ} {A B u v : ℝ}
    (k : ∀ n, M.testBit n = true → OnL a b c u v n)
    (hi : a i = A) (hj : b j = B) (r : ℕ)
    (h : j < 7 ∧ r < 7 ∧ M.testBit (49*i+7*j+r) = true := by decide +kernel) :
    A*B+A*v+u = 0 := by
  obtain ⟨e,f,-⟩ := cell_parts (i := i) h.1 h.2.1
  have l := (k _ h.2.2).2
  rwa [e,f,hi,hj] at l
theorem det_line {a b c d e f u v : ℝ}
    (h : a*b+a*v+u = 0) (i : c*d+c*v+u = 0) (j : e*f+e*v+u = 0) :
    a*b*(c-e)+c*d*(e-a)+e*f*(a-c) = 0 := by
  linear_combination (c-e)*h+(e-a)*i+(a-c)*j
theorem det_nonzero (a b : ℝ) (ha : 0 < a) (hb : b ≠ 0) (eq : a*b = 0) : False :=
  mul_ne_zero ha.ne' hb eq
end OMA.S_g_gasca_maeztu_7.LineSeven

namespace OMA.S_g_gasca_maeztu_7.MixSeven
def d543 : Dat := ⟨5,4,3,
  eval% Dat.nbT ⟨5,4,3,[],[],[],[]⟩,
  eval% Dat.hfT ⟨5,4,3,[],[],[],[]⟩,
  eval% Dat.bsT ⟨5,4,3,[],[],[],[]⟩,
  eval% Dat.tbT ⟨5,4,3,[],[],[],[]⟩⟩
set_option maxRecDepth 100000 in
theorem d543_right : d543.Right := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> decide +kernel
end OMA.S_g_gasca_maeztu_7.MixSeven
namespace OMA.S_g_gasca_maeztu_7.LineSeven
open MixSeven AddSeven Finset
open scoped Classical
def tp543 : TP :=
  ⟨eval% lineTab d543 0 0, eval% lineTab d543 0 1,
   eval% lineTab d543 1 0, eval% lineTab d543 1 1⟩
set_option maxRecDepth 100000 in
theorem tp543_right : tp543.Right d543 := by constructor <;> decide +kernel

def s543_L0 : St := fullState 0x1041000820801040020820800041000000011041000000411041000010411040000410401000000410000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_0 : ExclT d543 s543_L0 := by
  refine leaf_powers d543_right tp543_right [lineMask [22,58,336]] [] 2 0 4 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 2 0x100001
  have a6 := A.neg 6 5 0x3ecc86030168803a95cae346a180c0200539c02
  have b1 := B.pos 1 3 0x11a42210c8402010074fb351a8d45a08040200342002
  have b3 := B.pos 3 7 0x11a42210c8402010080401d0e874fb351a8d45a0b058201008040200763002
  have b6 := B.neg 6 4 0x210803a350c0200218c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 1) (line_at k a1 b1 2) (line_at k a6 b6 0)))
def s543_L1 : St := fullState 0x20800820800820820820800041000000011041000000411041000010411040000410401000000410000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_1 : ExclT d543 s543_L1 := by
  refine leaf_powers d543_right tp543_right [lineMask [22,132,186]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a2 := A.pos 2 2 0x401d1a8200210801
  have a3 := A.pos 3 3 0x6420100749435040200321001
  have b3 := B.pos 3 3 0x6420100746a0b040200321001
  have b4 := B.neg 4 0 0xfb3244d080010802
  have b5 := B.neg 5 1 0x3ed086420100743a899a8d45a2d040200239c02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 1) (line_at k a2 b4 6) (line_at k a3 b5 4)))
def s543_L2 : St := fullState 0x20841041000820841040000041000000011041000000411041000010411040000410401000000410000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_2 : ExclT d543 s543_L2 := by
  refine leaf_powers d543_right tp543_right [lineMask [180,234,287]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a3 := A.pos 3 6 0x6420100749435040200321001
  have a4 := A.pos 4 8 0x1908c40200e9886a0b040200429401
  have a5 := A.neg 5 3 0x168803a8cc08200318c02
  have b4 := B.neg 4 1 0x102321908113421a8200121002
  have b5 := B.neg 5 3 0x40908643210080401d0ea266a351a8b45a0804020034a402
  have b6 := B.neg 6 5 0x40908643210080401d0ea266a351a860300804020054a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^10*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b4 5) (line_at k a4 b5 3) (line_at k a5 b6 0)))
def s543_L3 : St := fullState 0x1041041041001040041040000041000000011041000000411041000010411040000410401000000410000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_3 : ExclT d543 s543_L3 := by
  refine leaf_powers d543_right tp543_right [lineMask [22,132,186]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a2 := A.pos 2 2 0x401d1a8200210801
  have a3 := A.pos 3 3 0x6420100749435040200321001
  have b3 := B.pos 3 3 0x6420100746a0b040200321001
  have b4 := B.neg 4 0 0x10232190b51a42210740021002
  have b5 := B.neg 5 1 0x1023219080401d468d46a2d040200231802
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 1) (line_at k a2 b4 6) (line_at k a3 b5 4)))
def s543_L4 : St := fullState 0x1041000820801040020820800000800000820020800020820820800820800820800820000820000800000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_4 : ExclT d543 s543_L4 := by
  refine leaf_powers d543_right tp543_right [lineMask [47,83,161]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 2 0x100001
  have a3 := A.pos 3 6 0x6b2391c829b3885c2e0321001
  have b2 := B.pos 2 4 0x953591c8e9b3885c2e0221001
  have b4 := B.neg 4 1 0x3ed2a6b2391c82298d26ce2532985c2e0139c02
  have b6 := B.neg 6 5 0xfb4a9acb2592391c831a4d9c45e2f1485c2e0542002
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b6 5) (line_at k a1 b4 6) (line_at k a3 b2 0)))
def s543_L5 : St := fullState 0x20800820800820820820800000800000820020800020820820800820800820800820000820000800000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_5 : ExclT d543 s543_L5 := by
  refine leaf_powers d543_right tp543_right [lineMask [47,83,161]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 1 0x100001
  have a3 := A.pos 3 3 0x6b2391c829b3885c2e0321001
  have b2 := B.pos 2 2 0x953591c8e9b3885c2e0221001
  have b4 := B.neg 4 1 0xfb4a9ac8e4720c4d36712985c2e0231802
  have b6 := B.neg 6 3 0x3ed2a6b2c964a64723906269b388bc5e291485c2e064a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b6 5) (line_at k a1 b4 6) (line_at k a3 b2 0)))
def s543_L6 : St := fullState 0x20841041000820841040000000800000820020800020820820800820800820800820000820000800000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_6 : ExclT d543 s543_L6 := by
  refine leaf_powers d543_right tp543_right [lineMask [95,149,203]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0x100001
  have a3 := A.pos 3 6 0x6b2391c829b3885c2e0321001
  have a4 := A.pos 4 8 0x953591c8e4720b1536710b85c2e0431801
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0x9523a6c2e0110801
  have b6 := B.neg 6 7 0x4092a9535964b2532391c8e4189a6d3671178bc52290b85c2e075ac02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^8*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b6 4) (line_at k a3 b0 2) (line_at k a4 b1 0)))
def s543_L7 : St := fullState 0x1041041041001040041040000000800000820020800020820820800820800820800820000820000800000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l543_7 : ExclT d543 s543_L7 := by
  refine leaf_powers d543_right tp543_right [lineMask [47,83,161]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 1 0x100001
  have a3 := A.pos 3 3 0x6b2391c829b3885c2e0321001
  have b2 := B.pos 2 2 0x953591c8e9b3885c2e0221001
  have b4 := B.neg 4 1 0x4092a953591c8e47208a6349b4d9c4a6530b85c2e024a402
  have b6 := B.neg 6 3 0x1024aa54d6592c91c8e4720c69369b388bc5e290b85c2e0652802
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b6 5) (line_at k a1 b4 6) (line_at k a3 b2 0)))

def s543_0 : St := eval% sharedState 0x70e1ec38f1e03870fe3c70d1a3c780e04087f1e38050e1c3b8f1c03870e1dc78f01c3870ae3c480e10207 0x0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x543_0 : ExclT d543 s543_0 := search_sound d543_right (eval% searchData d543 s543_0 593 0x15021569ed2abf19eee65c7b800620efd4ac8cd55f70f13d7912edd54352748a7d0e6fc55759c26e1440b891d42fae7e5ae976024c70f40add9219a637ddca1c2d1fb273efa25f0c2c82e3bc2f7a923f506503f33761307404f669dac2bd23fb0c8d43b1765af30aa9093d950779c46a6be4c56cf2f237052b9421b40acad690fb44a9d4ec4141a4574bbf560885ff36e12c9e643a9a61f556446fc55b426f9aea74afeeea83f9900c72a4232da60c124304ae16b3aa2bcf1d82f14235b1bb2b6afbf23ee74ac9d0ede8a4281041dd25dac4a85c75c39180da75e761660632e450eb39206485136ac7d8737832ff36639e64a1d381ddbf1ac3e678eb2d7d3203dc28e9260525f6d55cefd37dba6db77916173700f94f69ad7b018c50f70bd5c3750c19139a2367a2a0b4cd637a07d443c529adf7289421aaf22be7c59768eb3b9dd6689df2667761f48f1535e94a4b2cfdd1885e5c79cd2b7db466ccacc166a0d54c90291b08aca3463423d02ad72a079becdab53591db804e92843bb148a6e17328cef068070dd0e0e663b8c749212f92f5393c36b07cf9391fa61163e8b26579c7c8fb0c11cc1f86f5506558f4d171b53a71475813338818255782a4dd6c97c4cbdda2394ebb8208ffcd581319ab49ea12f8338d38f60fdc9b0385848cf7801338caaee32b95583f29f6f0a9066b080baf4d996396edafb57e8b5fe6626095a0c575777d3ce4f921e4f37ebc42d988ac219bac426ee1565bbe0d1c75a64c7c3a1d415c427c62473381db0dd3655caf9481254f50cf75fe471dd6211f70fd4f2bd76dffb11a6ea3f4b1734727d7d97fd49320037f94fb956a545c46c06fe372fc3d09004625703787109ac8517fb83ac196a081425b110d5d34f97226dfad325da19ccdcbb9a926f5f2b1f6c67ff8f5293032e2d69e923143f8df8289bcccb4fd5e263ce05d23b900c0406534ffabee5d8afbedc4c9f6c74484c3010206c635dbb95590b18556ff8066acf2d99069330551982bfd923efd3c209aa274bd9bd797d2ecd43bce487a2a92bcba944720484ad67f6f93f0750184a1ce94a61da13ed8d9dc1bac73b6d8403e51d1fbbe32d73718e2bb8ca9f4c52c4d77ad3a012d2655b6ac685e0a3e6208fd77d9561a5a07aa3cf3ea02057c55522b5d54b032d918dc24f0650ed2bcc588e6b12a768f98919aef652a78cefe3217e340f6add07e392ebad740304c6be2a9a502425ee7c382844dcdce18be35441e7b08669ea1a6c02fd24521a10dcf0a85dae544dbf50413194f3d9690863512dab6180863d97)
  (all1 l543_4 (all1 l543_5 (all1 l543_6 (all1 l543_7 all0)))) 593 (by decide +kernel)
def s543_1 : St := eval% sharedState 0x70e1fc78f1e03870fe3c78f1e3c780e1c387f1e3c070e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387 0x0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x543_1 : ExclT d543 s543_1 := search_sound d543_right (eval% searchData d543 s543_1 480 0x8447ee1511cb321d4940a63fea389347f4817e0c33c625dc158c0feea16f1a08b354def94fa6ea38baf7bb5eca24daa2a80de825adc067aace253e5809009daa72b517211ff2fcd3eee6cb7bf05d482e00a94f54e59428098603b03e433729efd92640edee898e182a5e6c65952f230192bf98969e834e6d19eb00c9b3f89e64891379a24053376f368e9c0da0c931249497b92ddb4faaf59962a9eab0bb139bd40533c781aa6aaecd8fccf8c84aafc8703a8460673d447601c51c88d7e37aa81ee8656fd3a67abfb6b45e17bc356f4a9bada5bd735794dbd900b06582b33d7c7f701dc5d3a1de9ba8d94fefbdc5951f5fcfca73cfa5f8b937d6490a12ee6f5e4b29605ed24e33b8b9dc6b3682fec654182b35f0d21e7b2da5510dde3370ac0165f65c7ccc4218fd0e0c33fe60bc2185f05365e33c4e9168b1419c399ffb0486be16064ae7b9893878b9d3d752ee124e32c29c7a82388a56f99ac6f64d2e55518a3acac34b6dd7a8ef759a3bd8879d143fc711e00e91292fd3131381afcc4f9f69f3bffdb67f7894330a7d1b33a3670cfadee5111a476185227f104173d2a1777b82411820a4d4493131719464a61da2d582034963f3c01a3165f552b2c4e694a03ef916636fb94900fbfa9b5b2f179318bdab2a86c8a4b0f0374bbd84365df38566abcdb629664cca00f7294a444fd96b46a49bde32599c24860ac3c54f141b8f4a0dd5ba71c1c2109bb4c2b71e20fea83838ff839ddcdcffcceb83e305ae935d3e16a08d3aeef520189bd78c28ca0ca7b453e51c2865740957c66b6043120f7bab7496291c39cbdb9d950a9de55c478c38b3e9f39fe10a589b130115a74d90287b2b881e9c2c5432e2e865dce1c756a8fda9289d3bda139d75344c52e83848bc8f6bd5f4c4e7b2073b79a0838671a11a1f840987efa643bbe5d53b924ec10ee3c9f140be736890c0b57d90a4d148d407b70c9e44cef532813b7020b780800d1c51e339d6bd024a2149a6b3f7)
  (all1 l543_0 (all1 l543_1 (all1 l543_2 (all1 l543_3 (all1 x543_0 all0))))) 480 (by decide +kernel)
theorem excl543 : ExclT d543 (base d543) :=
  x543_1

theorem line543 : LineType (5,4,3) := fun _ _ _ H hA hB hC p q r => line_claim d543_right excl543 H hA hB hC p q r
end OMA.S_g_gasca_maeztu_7.LineSeven

open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.LineSeven
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro A B C a0 b0 c0 signs P r d _ x y z L
  have H : CarrierNumbers (fun a b c => a*b*c = 1) (fun a b => b*P = a) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  have plain := CarrierNumbers.plain H
  rcases signs with ⟨i,j,k⟩ | ⟨i,j,k⟩
  · exact line543 A B C plain a0 b0 c0 i j k
  · have all : ∀ {S : Finset ℝ}, S.card = 7 → (S.filter (0 < ·)).card = 7 → ∀ t ∈ S, 0 < t := fun {S} c n t ht => by
      have e : S.filter (0 < ·) = S := eq_of_subset_of_card_le (filter_subset _ _) (by rw [c,n])
      rw [← e] at ht
      exact (mem_filter.mp ht).2
    intro p q v pq _ _ p1 p2 q1 q2 _ _ p5 q5 _ t tp tq _
    exact mul_pos_apart (all x.1 i) (all y.1 j) (all z.1 k) H p q pq p1 p2 q1 q2 p5 q5 t tp tq
