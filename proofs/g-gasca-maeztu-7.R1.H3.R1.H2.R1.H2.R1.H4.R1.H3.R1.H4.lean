import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# The three-line bound for (4,4,4)

This handles step H4 of the sign reduction of the line bound.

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
end AddSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
namespace AddSeven
open Finset
theorem upTo_iff {n : ℕ} {f : ℕ → Bool} (h : upTo n f = true) {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)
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
theorem inj_of (h : ∀ i j, i < j → j < 7 → a i < a j) {i j : ℕ} (hi : i < 7) (hj : j < 7) (e : a i = a j) : i = j := by
  rcases lt_trichotomy i j with n | n | n
  · exact absurd e (h _ _ n hj).ne
  · exact n
  · exact absurd e (h _ _ n hi).ne'
theorem okRow_of {f r : ℕ → ℕ} (h : ∀ i < 7, f i ≤ r i) (h3 : ∀ i < 7, 3 ≤ f i)
    (h9 : ∑ i ∈ range 7, (6-f i) ≤ 9) : okRow r = true := by
  simp only [sum_range_succ,sum_range_zero,zero_add] at h9
  have a0 := h 0 (by omega); have a1 := h 1 (by omega); have a2 := h 2 (by omega); have a3 := h 3 (by omega)
  have a4 := h 4 (by omega); have a5 := h 5 (by omega); have a6 := h 6 (by omega)
  have b0 := h3 0 (by omega); have b1 := h3 1 (by omega); have b2 := h3 2 (by omega); have b3 := h3 3 (by omega)
  have b4 := h3 4 (by omega); have b5 := h3 5 (by omega); have b6 := h3 6 (by omega)
  simp only [okRow,Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;> omega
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
variable {x y z : ℕ → ℝ}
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
def rho (p i : ℕ) : ℕ := bif Nat.blt i p then p-1-i else p+6-i
set_option maxRecDepth 100000 in
theorem rho_a : ∀ p < 8, ∀ i < 7, rho p i < 7 ∧ rho p (rho p i) = i ∧ (rho p i < p ↔ i < p) := by decide +kernel
theorem rho_eq (p i : ℕ) : rho p i = if i < p then p-1-i else p+6-i := by
  unfold rho; by_cases h : i < p
  · rw [if_pos h,show Nat.blt i p = true from Nat.blt_eq.mpr h]; rfl
  · rw [if_neg h,show Nat.blt i p = false by rw [← Bool.not_eq_true,Nat.blt_eq]; exact h]; rfl
theorem rho_b {p i j : ℕ} (hp : p < 8) (hj : j < 7) (e : i < j) (k : j < p ∨ p ≤ i) :
    rho p j < rho p i ∧ (rho p i < p ∨ p ≤ rho p j) := by
  rw [rho_eq,rho_eq]; split_ifs <;> omega
theorem rho_bool (p : ℕ) (hp : p < 8) (i : ℕ) (hi : i < 7) : rho p i < 7 ∧ rho p (rho p i) = i ∧ (rho p i < p ↔ i < p) ∧
    ∀ j < 7, i < j → (j < p ∨ p ≤ i) → rho p j < rho p i ∧ (rho p i < p ∨ p ≤ rho p j) :=
  ⟨(rho_a p hp i hi).1,(rho_a p hp i hi).2.1,(rho_a p hp i hi).2.2,fun _ hj x y => rho_b hp hj x y⟩
open scoped Classical
noncomputable def rv (p : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ := (f (rho p i))⁻¹
variable {p : ℕ} {a b c : ℕ → ℝ}
theorem rv_rho (hp : p < 8) {i : ℕ} (hi : i < 7) (f : ℕ → ℝ) : rv p f (rho p i) = (f i)⁻¹ := by
  rw [rv,(rho_bool p hp i hi).2.1]
theorem Ord.rv (hp : p < 8) (h : Ord p a) : Ord p (rv p a) := by
  refine ⟨fun i hi k => ?_,fun i hi k => ?_,fun i j e hj k => ?_⟩
  · obtain ⟨x,-,y,-⟩ := rho_bool p hp i hi
    exact inv_pos.mpr (h.pos _ x (y.mpr k))
  · obtain ⟨x,-,y,-⟩ := rho_bool p hp i hi
    exact inv_lt_zero.mpr (h.neg _ x (by by_contra n; have := y.mp (by omega); omega))
  · obtain ⟨x,-,-,y⟩ := rho_bool p hp i (e.trans hj)
    obtain ⟨u,w⟩ := y j hj e k
    have x' := (rho_bool p hp j hj).1
    change |(a _)⁻¹| < |(a _)⁻¹|
    rw [abs_inv,abs_inv]
    exact inv_strictAnti₀ (abs_pos.mpr (h.ne x')) (h.mono _ _ u x w)
theorem cnt_rv {x y z : ℕ → ℝ} (hp : p < 8) (hz : Ord p y) (i : ℕ) :
    cntM x y z (rho p i) ≤ cntM (rv p x) (rv p z) (rv p y) i := by
  have g : ∀ j, ∃ m, HasM x y z (rho p i) j → m < 7 ∧ x (rho p i)*y j*z m = 1 := fun j => by
    by_cases k : HasM x y z (rho p i) j
    · obtain ⟨m,u,w⟩ := k; exact ⟨m,fun _ => ⟨u,w⟩⟩
    · exact ⟨0,fun n => absurd n k⟩
  choose m hm using g
  refine card_le_card_of_injOn (fun j => rho p (m j)) (fun j hj => ?_) fun j hj j' hj' e => ?_
  · obtain ⟨u,w⟩ := mem_filter.mp (mem_coe.mp hj)
    have u := mem_range.mp u
    obtain ⟨s,t⟩ := hm j w
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (rho_bool p hp _ s).1,rho p j,(rho_bool p hp _ u).1,?_⟩)
    rw [rv_rho hp s,rv_rho hp u,rv,← mul_inv,← mul_inv,show x (rho p i)*z (m j)*y j = 1 by linear_combination t,inv_one]
  · obtain ⟨u,w⟩ := mem_filter.mp (mem_coe.mp hj)
    obtain ⟨u',w'⟩ := mem_filter.mp (mem_coe.mp hj')
    obtain ⟨s,t⟩ := hm j w
    obtain ⟨s',t'⟩ := hm j' w'
    have e : m j = m j' := by
      have := congrArg (rho p) e
      rwa [(rho_bool p hp _ s).2.1,(rho_bool p hp _ s').2.1] at this
    rw [← e] at t'
    have n : x (rho p i)*z (m j) ≠ 0 := fun k => by
      have : x (rho p i)*z (m j)*y j = 1 := by linear_combination t
      rw [k,zero_mul] at this; exact zero_ne_one this
    exact hz.inj (mem_range.mp u) (mem_range.mp u') (mul_left_cancel₀ n (by linear_combination t-t'))
theorem row_rv {x y z : ℕ → ℝ} (hp : p < 8) (hz : Ord p y)
    (h : (∀ i < 7, 3 ≤ cntM x y z i) ∧ ∑ i ∈ range 7, (6-cntM x y z i) ≤ 9) :
    (∀ i < 7, 3 ≤ cntM (rv p x) (rv p z) (rv p y) i) ∧ ∑ i ∈ range 7, (6-cntM (rv p x) (rv p z) (rv p y) i) ≤ 9 := by
  refine ⟨fun i hi => (h.1 _ (rho_bool p hp i hi).1).trans (cnt_rv hp hz i),?_⟩
  refine (sum_le_sum fun i _ => Nat.sub_le_sub_left (cnt_rv hp hz i) 6).trans (le_trans (le_of_eq ?_) h.2)
  exact sum_nbij' (rho p) (rho p) (fun i hi => mem_range.mpr (rho_bool p hp i (mem_range.mp hi)).1)
    (fun i hi => mem_range.mpr (rho_bool p hp i (mem_range.mp hi)).1) (fun i hi => (rho_bool p hp i (mem_range.mp hi)).2.1)
    (fun i hi => (rho_bool p hp i (mem_range.mp hi)).2.1) fun i _ => rfl
theorem Mix.rv (hp : p < 8) (h : Mix p p p a b c) : Mix p p p (rv p a) (rv p c) (rv p b) :=
  ⟨h.oa.rv hp,h.oc.rv hp,h.ob.rv hp,row_rv hp h.ob h.ra,row_rv hp h.oa h.rc,row_rv hp h.oc h.rb⟩
def cellT (n : ℕ) : ℕ := 49*(n/7%7)+7*(n%7)+n/49
def cellR (p n : ℕ) : ℕ := 49*rho p (n/49)+7*rho p (n%7)+rho p (n/7%7)
theorem cellT_parts {n : ℕ} (hn : n < 343) : cellT n < 343 ∧ cellT n/49 = n/7%7 ∧ cellT n/7%7 = n%7 ∧ cellT n%7 = n/49 := by
  obtain ⟨x,y,z⟩ := cell_parts (i := n/7%7) (show n%7 < 7 by omega) (show n/49 < 7 by omega)
  exact ⟨by unfold cellT; omega,x,y,z⟩
theorem cellR_parts (hp : p < 8) {n : ℕ} (hn : n < 343) : cellR p n < 343 ∧ cellR p n/49 = rho p (n/49) ∧
    cellR p n/7%7 = rho p (n%7) ∧ cellR p n%7 = rho p (n/7%7) := by
  have x := (rho_bool p hp (n/49) (by omega)).1
  have y := (rho_bool p hp (n%7) (by omega)).1
  have z := (rho_bool p hp (n/7%7) (by omega)).1
  unfold cellR; omega
theorem cellR_two (hp : p < 8) {n : ℕ} (hn : n < 343) : cellR p (cellR p n) = n := by
  obtain ⟨-,x,y,z⟩ := cellR_parts hp hn
  rw [cellR,x,y,z,(rho_bool p hp (n/49) (by omega)).2.1,(rho_bool p hp (n%7) (by omega)).2.1,
    (rho_bool p hp (n/7%7) (by omega)).2.1]
  omega
theorem cellT_three {n : ℕ} (hn : n < 343) : cellT (cellT (cellT n)) = n := by
  obtain ⟨x,y,z,w⟩ := cellT_parts hn
  obtain ⟨x',y',z',w'⟩ := cellT_parts x
  rw [cellT,y',z',w',z,w,y]; omega
theorem sol_turn {n : ℕ} (hn : n < 343) : SolN b c a (cellT n) ↔ SolN a b c n := by
  obtain ⟨x,y,z,w⟩ := cellT_parts hn
  unfold SolN; rw [y,z,w]
  exact ⟨fun k => ⟨hn,by linear_combination k.2⟩,fun k => ⟨x,by linear_combination k.2⟩⟩
theorem sol_rv (hp : p < 8) {n : ℕ} (h : SolN a b c n) : SolN (rv p a) (rv p c) (rv p b) (cellR p n) := by
  obtain ⟨hn,e⟩ := h
  obtain ⟨x,y,z,w⟩ := cellR_parts hp hn
  refine ⟨x,?_⟩
  rw [y,z,w,rv_rho hp (by omega),rv_rho hp (by omega),rv_rho hp (by omega),← mul_inv,← mul_inv,
    show a (n/49)*c (n%7)*b (n/7%7) = 1 by linear_combination e,inv_one]
def symB (p A : ℕ) : Bool := Nat.blt A (2^343) && (List.range 343).all fun n => !A.testBit n ||
  (A.testBit (cellT n) && A.testBit (cellR p n))
def orbL (p n : ℕ) : List ℕ := [n,cellT n,cellT (cellT n),cellR p n,cellT (cellR p n),cellT (cellT (cellR p n))]
def delB (p A B n : ℕ) : Bool := (List.range 343).all fun k => !A.testBit k || (B.testBit k || (orbL p n).any (Nat.beq k))
theorem symB_mem {A n : ℕ} (s : symB p A = true) (hn : n < 343) (h : A.testBit n = true) :
    A.testBit (cellT n) = true ∧ A.testBit (cellR p n) = true := by
  rw [symB,Bool.and_eq_true] at s
  have := List.all_eq_true.mp s.2 n (List.mem_range.mpr hn)
  rwa [h,Bool.not_true,Bool.false_or,Bool.and_eq_true] at this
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
variable {x y z : ℕ → ℝ} {u v u' v' : ℝ}
end AddSeven
noncomputable def mulOn (A B C : Finset ℝ) (p : ℝ × ℝ) : Finset (ℝ × ℝ) := by
  classical exact (A ×ˢ B).filter fun t => (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0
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
theorem turn_inj {p q : ℝ × ℝ} (hq : q.1 ≠ 0) (e : (p.2*p.1⁻¹,p.1⁻¹) = (q.2*q.1⁻¹,q.1⁻¹)) : p = q := by
  have e1 : p.2*p.1⁻¹ = q.2*q.1⁻¹ := congrArg Prod.fst e
  have e2 : p.1⁻¹ = q.1⁻¹ := congrArg Prod.snd e
  rw [e2] at e1
  exact Prod.ext (inv_injective e2) (mul_right_cancel₀ (inv_ne_zero hq) e1)
def LineType (s : ℕ × ℕ × ℕ) : Prop := ∀ A B C : Finset ℝ, PlainNumbers A B C → 0 ∉ A → 0 ∉ B → 0 ∉ C →
  (posPart A).card = s.1 → (posPart B).card = s.2.1 → (posPart C).card = s.2.2 → LineFor A B C
end LineSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.LineSeven
open MixSeven AddSeven Finset
open scoped Classical
variable {a b c : ℕ → ℝ} {p : ℕ}
theorem Tri.map {a' b' c' : ℕ → ℝ} (F : Tri a b c)
    (f : ℕ → ℕ) (t : ℝ × ℝ → ℝ × ℝ)
    (lt : ∀ n < 343, f n < 343)
    (inj : ∀ i < 343, ∀ j < 343, f i = f j → i = j)
    (nz : ∀ s : ℝ × ℝ, s.1 ≠ 0 → s.2 ≠ 0 → (t s).1 ≠ 0 ∧ (t s).2 ≠ 0)
    (one : ∀ s r : ℝ × ℝ, r.1 ≠ 0 → t s = t r → s = r)
    (send : ∀ s : ℝ × ℝ, s.1 ≠ 0 → s.2 ≠ 0 → ∀ n < 343,
      OnL a b c s.1 s.2 n → OnL a' b' c' (t s).1 (t s).2 (f n)) :
    Tri a' b' c' := by
  have le : ∀ s : ℝ × ℝ, s.1 ≠ 0 → s.2 ≠ 0 →
      (cellsOn a b c s.1 s.2).card ≤ (cellsOn a' b' c' (t s).1 (t s).2).card := by
    intro s u v
    apply card_le_card_of_injOn f
    · intro n hn
      obtain ⟨h,o⟩ := mem_filter.mp (mem_coe.mp hn)
      have hn' := mem_range.mp h
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (lt n hn'),send s u v n hn' o⟩)
    · intro i hi j hj
      exact inj i (mem_range.mp (mem_filter.mp (mem_coe.mp hi)).1) j (mem_range.mp (mem_filter.mp (mem_coe.mp hj)).1)
  obtain ⟨n,s,r,w,sr,sw,rw',⟨s1,s2⟩,⟨r1,r2⟩,⟨w1,w2⟩,hs,hr,hw,hn,os,or',ow⟩ := F
  exact ⟨f n,t s,t r,t w,fun e => sr (one _ _ r1 e),fun e => sw (one _ _ w1 e),
    fun e => rw' (one _ _ w1 e),nz s s1 s2,nz r r1 r2,nz w w1 w2,hs.trans (le s s1 s2),
    hr.trans (le r r1 r2),hw.trans (le w w1 w2),lt n hn,
    send s s1 s2 n hn os,send r r1 r2 n hn or',send w w1 w2 n hn ow⟩
theorem Tri.turn (F : Tri a b c) : Tri b c a := by
  refine F.map cellT (fun s => (s.2*s.1⁻¹,s.1⁻¹)) (fun _ h => (cellT_parts h).1) ?_
    (fun _ u v => ⟨mul_ne_zero v (inv_ne_zero u),inv_ne_zero u⟩)
    (fun _ _ u => turn_inj u) ?_
  · intro i hi j hj e
    rw [← cellT_three hi,← cellT_three hj,e]
  · intro s u _ n hn on
    obtain ⟨-,i,j,-⟩ := cellT_parts hn
    obtain ⟨o,l⟩ := on
    refine ⟨((sol_turn hn).mpr ⟨hn,o⟩).2,?_⟩
    rw [i,j]
    have a0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one o)
    have h : s.1*s.1⁻¹ = 1 := mul_inv_cancel₀ u
    have : a (n/49)*s.1*(b (n/7%7)*c (n%7)+b (n/7%7)*s.1⁻¹+s.2*s.1⁻¹) = 0 := by
      linear_combination s.1*o+(a (n/49)*b (n/7%7)+a (n/49)*s.2)*h+l
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero a0 u)
theorem Tri.rv (hp : p < 8) (F : Tri a b c) :
    Tri (MixSeven.rv p a) (MixSeven.rv p c) (MixSeven.rv p b) := by
  refine F.map (cellR p) Prod.swap (fun _ h => (cellR_parts hp h).1) ?_
    (fun _ u v => ⟨v,u⟩) (fun _ _ _ e => Prod.swap_injective e) ?_
  · intro i hi j hj e
    rw [← cellR_two hp hi,← cellR_two hp hj,e]
  · intro s _ _ n hn on
    obtain ⟨-,i,j,-⟩ := cellR_parts hp hn
    obtain ⟨o,l⟩ := on
    refine ⟨(sol_rv hp (a := a) (b := b) (c := c) ⟨hn,o⟩).2,?_⟩
    rw [i,j,rv_rho hp (by omega),rv_rho hp (by omega)]
    have a0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one o)
    have h : a (n/49)*(a (n/49))⁻¹ = 1 := mul_inv_cancel₀ a0
    rw [show (c (n%7))⁻¹ = a (n/49)*b (n/7%7) from inv_eq_of_mul_eq_one_left o]
    change (a (n/49))⁻¹*(a (n/49)*b (n/7%7))+(a (n/49))⁻¹*s.1+s.2 = 0
    linear_combination (a (n/49))⁻¹*l-s.2*h
def CondT (p A : ℕ) (a b c : ℕ → ℝ) : Prop := Mix p p p a b c ∧ Tri a b c ∧ ∀ n, SolN a b c n → A.testBit n = true
theorem CondT.turn {A : ℕ} (s : symB p A = true) (h : CondT p A a b c) : CondT p A b c a := by
  refine ⟨h.1.turn,h.2.1.turn,fun n k => ?_⟩
  have hn := k.1
  have x := (cellT_parts hn).1
  have k1 := (sol_turn hn).mpr k
  have k2 := (sol_turn x).mpr k1
  rw [← cellT_three hn]
  have y : A.testBit (cellT (cellT n)) = true := h.2.2 _ k2
  exact (symB_mem s k2.1 y).1
theorem sol_back (hp : p < 8) {n : ℕ} (k : SolN (rv p a) (rv p c) (rv p b) n) :
    SolN a b c (cellR p n) := by
  obtain ⟨x,y,z,w⟩ := cellR_parts hp k.1
  refine ⟨x,?_⟩
  rw [y,z,w]
  have e := k.2
  simp only [MixSeven.rv] at e
  rw [← mul_inv,← mul_inv,inv_eq_one] at e
  linear_combination e
theorem CondT.rv {A : ℕ} (hp : p < 8) (s : symB p A = true) (h : CondT p A a b c) : CondT p A (rv p a) (rv p c) (rv p b) := by
  refine ⟨h.1.rv hp,h.2.1.rv hp,fun n k => ?_⟩
  have hn := k.1
  have q := sol_back hp k
  have x := q.1
  rw [← cellR_two hp hn]; exact (symB_mem s x (h.2.2 _ q)).2
theorem table_good {A : ℕ} (s : symB p A = true) (h : CondT p A a b c) : GoodT a b c (A,A,A) := by
  have g : ∀ {a b c}, CondT p A a b c → GoodM a b c A := fun {a b c} h i j m hi hj hm e => by
    obtain ⟨p1,p2,p3⟩ := cell_parts (i := i) hj hm
    exact h.2.2 _ ⟨by omega,by rw [p1,p2,p3]; exact e⟩
  have l := s
  rw [symB,Bool.and_eq_true] at l
  exact ⟨Nat.blt_eq.mp l.1,g h,g (h.turn s),g ((h.turn s).turn s)⟩
def EmptyT (p A : ℕ) : Prop := ∀ a b c, ¬CondT p A a b c
theorem all_step {D : Dat} (R : D.Right) (e : D.p = p ∧ D.q = p ∧ D.r = p) (hp : p < 8) {A B n : ℕ} {S : St}
    (s : symB p A = true) (hn : n < 343) (t : D.yesK (n/49) (n/7%7) (n%7) ((A,A,A),0) = S) (x : ExclT D S)
    (d : delB p A B n = true) (y : EmptyT p B) : EmptyT p A := by
  have hit : ∀ a b c, CondT p A a b c → ¬SolN a b c n := fun a b c h k => by
    subst t
    have m : Mix D.p D.q D.r a b c := by rw [e.1,e.2.1,e.2.2]; exact h.1
    refine x a b c m h.2.1 ⟨yes_good R m (table_good s h) (by omega) (by omega) (by omega) k.2,fun q hq => ?_⟩
    change (0 ||| 2^(49*(n/49)+7*(n/7%7)+n%7)).testBit q = true at hq
    rw [Nat.zero_or,Nat.testBit_two_pow,decide_eq_true_eq] at hq
    rw [← hq,show 49*(n/49)+7*(n/7%7)+n%7 = n by omega]; exact k
  intro a b c h
  refine y a b c ⟨h.1,h.2.1,fun k hk => ?_⟩
  have z := List.all_eq_true.mp d k (List.mem_range.mpr hk.1)
  rw [h.2.2 k hk,Bool.not_true,Bool.false_or,Bool.or_eq_true] at z
  refine z.resolve_right fun z => ?_
  have h1 := h.turn s
  have h2 := h1.turn s
  have n1 := (cellT_parts hn).1
  have r0 := (cellR_parts hp hn).1
  have r1 := (cellT_parts r0).1
  have rr : ∀ {a b c}, CondT p A a b c → ¬SolN a b c (cellR p n) := fun {a b c} h k => by
    have := sol_rv hp k
    rw [cellR_two hp hn] at this
    exact hit _ _ _ (h.rv hp s) this
  simp only [orbL,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,Nat.beq_eq] at z
  rcases z with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hit _ _ _ h hk
  · exact hit _ _ _ h2 ((sol_turn hn).mp hk)
  · exact hit _ _ _ h1 ((sol_turn hn).mp ((sol_turn n1).mp hk))
  · exact rr h hk
  · exact rr h2 ((sol_turn r0).mp hk)
  · exact rr h1 ((sol_turn r0).mp ((sol_turn r1).mp hk))
theorem all_end {D : Dat} (R : D.Right) (e : D.p = p ∧ D.q = p ∧ D.r = p) {A : ℕ} (s : symB p A = true)
    (x : D.ok 0 (A,A,A) = false) : EmptyT p A := fun a b c h => by
  have m : Mix D.p D.q D.r a b c := by rw [e.1,e.2.1,e.2.2]; exact h.1
  have := ok_of R m (table_good s h) (o := 0) (by norm_num)
  rw [x] at this; exact Bool.noConfusion this
theorem table_excl {D : Dat} (e : D.p = p ∧ D.q = p ∧ D.r = p) {A : ℕ}
    (t : (D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0) = (A,A,A)) (x : EmptyT p A) :
    ExclT D (base D) := fun a b c m F g => by
  have g := g.1
  change GoodT a b c (D.bs.getD 0 0,D.bs.getD 1 0,D.bs.getD 2 0) at g
  rw [e.1,e.2.1,e.2.2] at m
  rw [t] at g
  refine x a b c ⟨m,F,fun n k => ?_⟩
  have hn := k.1
  have := g.2.1 (n/49) (n/7%7) (n%7) (by omega) (by omega) (by omega) k.2
  rwa [show 49*(n/49)+7*(n/7%7)+n%7 = n by omega] at this
def rotateMask (M : ℕ) : ℕ := bits (fun n => M.testBit (cellT (cellT n))) 343
def sharedState (M K : ℕ) : St := ((M,rotateMask M,rotateMask (rotateMask M)),K)
def fullState (M : ℕ) : St := sharedState M M
def reflectMask (p M : ℕ) : ℕ := bits (fun n => M.testBit (cellR p n)) 343
def ExactCells (a b c : ℕ → ℝ) (A : ℕ) : Prop :=
  A < 2^343 ∧ ∀ n, SolN a b c n ↔ A.testBit n = true
theorem exact_bits {f : ℕ → Bool} (e : ∀ n < 343, SolN a b c n ↔ f n = true) :
    ExactCells a b c (bits f 343) := by
  obtain ⟨bound,get⟩ := bits_spec f 343
  refine ⟨bound,fun n => ?_⟩
  by_cases hn : n < 343
  · rw [get n hn,e n hn]
  · have h : bits f 343 < 2^n :=
      lt_of_lt_of_le bound (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact ⟨fun s => absurd s.1 hn,fun t => by rw [Nat.testBit_lt_two_pow h] at t; exact Bool.noConfusion t⟩
theorem ExactCells.turn {A : ℕ} (h : ExactCells a b c A) : ExactCells b c a (rotateMask A) := by
  apply exact_bits
  intro n hn
  have h2 := (cellT_parts (cellT_parts hn).1).1
  rw [← h.2 (cellT (cellT n)),← sol_turn (a := a) (b := b) (c := c) h2,cellT_three hn]
theorem ExactCells.reflect {A : ℕ} (hp : p < 8) (h : ExactCells a b c A) :
    ExactCells (rv p a) (rv p c) (rv p b) (reflectMask p A) := by
  apply exact_bits
  intro n hn
  rw [← h.2 (cellR p n)]
  refine ⟨sol_back hp,fun k => ?_⟩
  have := sol_rv hp k
  rwa [cellR_two hp hn] at this
theorem ExactCells.possible {A : ℕ} (h : ExactCells a b c A) : GoodM a b c A :=
  fun i j m hi hj hm e => by
    obtain ⟨x,y,z⟩ := cell_parts (i := i) hj hm
    exact (h.2 _).mp ⟨by omega,by rw [x,y,z]; exact e⟩
theorem full_iff {A : ℕ} : GoodK a b c (fullState A) ↔ ExactCells a b c A := by
  constructor
  · exact fun g => ⟨g.1.1,fun n => ⟨fun k => sol_bit g.1.2.1 k.1 k.2,g.2 n⟩⟩
  · exact fun h => ⟨⟨h.1,h.possible,h.turn.possible,h.turn.turn.possible⟩,fun n => (h.2 n).mpr⟩
def moved (p : ℕ) : List Bool → ℕ → ℕ
  | [], A => A
  | b :: l, A => moved p l (bif b then reflectMask p A else rotateMask A)
theorem orbit_leaf {D : Dat} {A B : ℕ} (eq : D.q = D.p ∧ D.r = D.p ∧ D.p < 8)
    (l : List Bool) (e : moved D.p l A = B) (x : ExclT D (fullState B)) : ExclT D (fullState A) := by
  induction l generalizing A with
  | nil =>
    change A = B at e
    rwa [e]
  | cons u l ih =>
    intro a b c m F g
    rw [eq.1,eq.2.1] at m
    have h := full_iff.mp g
    cases u
    · refine ih (A := rotateMask A) e b c a ?_ F.turn (full_iff.mpr h.turn)
      rw [eq.1,eq.2.1]
      exact m.turn
    · refine ih (A := reflectMask D.p A) e _ _ _ ?_ (F.rv eq.2.2) (full_iff.mpr (h.reflect eq.2.2))
      rw [eq.1,eq.2.1]
      exact m.rv eq.2.2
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
def d444 : Dat := ⟨4,4,4,
  eval% Dat.nbT ⟨4,4,4,[],[],[],[]⟩,
  eval% Dat.hfT ⟨4,4,4,[],[],[],[]⟩,
  eval% Dat.bsT ⟨4,4,4,[],[],[],[]⟩,
  eval% Dat.tbT ⟨4,4,4,[],[],[],[]⟩⟩
set_option maxRecDepth 100000 in
theorem d444_right : d444.Right := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> decide +kernel
end OMA.S_g_gasca_maeztu_7.MixSeven
namespace OMA.S_g_gasca_maeztu_7.LineSeven
open MixSeven AddSeven Finset
open scoped Classical
def tp444 : TP :=
  ⟨eval% lineTab d444 0 0, eval% lineTab d444 0 1,
   eval% lineTab d444 1 0, eval% lineTab d444 1 1⟩
set_option maxRecDepth 100000 in
theorem tp444_right : tp444.Right d444 := by constructor <;> decide +kernel

def s444_L0 : St := fullState 0x1041001041001041041040001040041000000041000000009041000000209040000008209000000208208
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_0 : ExclT d444 s444_L0 := by
  refine leaf_powers d444_right tp444_right [lineMask [15,240,276,300],lineMask [15,51,132,336]] [] 2 4 4 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0xea6c0e4665a07824060121002
  have a1 := A.pos 1 3 0xea6c0e4665a07824060321002
  have a2 := A.pos 2 5 0xea6c0e47239198cc6663319681e0904824060542002
  have a4 := A.neg 4 0 0x1
  have a5 := A.neg 5 2 0xd81cc081e0110801
  have a6 := A.neg 6 4 0x36072339603c120218c01
  have b0 := B.pos 0 1 0x46908841c8e6046331968120129402
  have b2 := B.pos 2 5 0x3a908841c8e47233198cdb063319681e090482406054a402
  have b4 := B.neg 4 0 0x1
  have b6 := B.neg 6 4 0x2107233318c0120218c01
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^5*(4+4*y+y^2))*((-1)+y+y^2+y^3) = 0 := by linear_combination (det_line (line_at k a0 b2 1) (line_at k a4 b6 2) (line_at k a6 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^2*(4+4*y+y^2))*((-1)*y+y^2+2*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b2 1) (line_at k a4 b6 2) (line_at k a5 b4 3))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(-5)*y+(-5)*y^2+(-2)*y^3)*f0+(4+3*y+2*y^2)*f1) one_ne_zero
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^8*(4+4*y+y^2))*(1+(-1)*y+(-1)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a1 b0 2) (line_at k a2 b4 6) (line_at k a6 b6 0))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4+4*y+y^2))*(y+(-1)*y^2+(-2)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b2 1) (line_at k a1 b0 2) (line_at k a2 b4 6))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+5*y+5*y^2+2*y^3)*f0+((-4)+(-3)*y+(-2)*y^2)*f1) one_ne_zero
def s444_L1 : St := fullState 0x20800020800820800820800820820820000000000020820000400820820010400820800410400820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_1 : ExclT d444 s444_L1 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,59,130,239]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 2 0x100001
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a4 := A.neg 4 1 0x3b1138da20110802
  have b1 := B.pos 1 2 0x65209ac220110801
  have b3 := B.pos 3 6 0x6520904766b0b844220321001
  have b4 := B.neg 4 3 0xd13299482411db8cd66b11044220331802
  have b6 := B.neg 6 7 0xd132994b0582914882411db8cd66b170b8502811044220752802
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^7*(4+4*y+y^2))*(1+(-1)*y+(-1)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a0 b3 2) (line_at k a2 b4 4) (line_at k a4 b6 1))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^4*(4+4*y+y^2))*(y+(-1)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b3 2) (line_at k a1 b1 3) (line_at k a2 b4 4))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+(-1)*y+(-2)*y^2+(-1)*y^3)*f0+(2+2*y+y^2)*f1) one_ne_zero
def s444_L2 : St := fullState 0x21000020800821000820800820020820000000800020820000800820820010800820800410000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_2 : ExclT d444 s444_L2 := by
  refine leaf_powers d444_right tp444_right [lineMask [40,83,161],lineMask [101,239,329]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 2 0x100001
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a3 := A.pos 3 6 0x6520904769535844220321001
  have a4 := A.neg 4 1 0x1aca62874b45060118c02
  have a6 := A.neg 6 5 0x101779dcee582c104823b1dd26631f6e9acd64714044220552802
  have b0 := B.pos 0 0 0x1
  have b2 := B.pos 2 4 0x194823b35844220218c01
  have b4 := B.neg 4 1 0xd1329948241143a5066b29844220131802
  have b5 := B.neg 5 5 0xd141994ca4120904823b1dba4d66b3594c501108844220552802
  have b6 := B.neg 6 7 0xd141994ca582c1048241208ec76e9359acd653170b8501108844220763002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b5 5) (line_at k a1 b4 6) (line_at k a3 b2 0)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b0 3) (line_at k a4 b6 1) (line_at k a6 b5 0)))
def s444_L3 : St := fullState 0x20801000800820840020800820800820000000800020820020000820820800400820800010400820000
set_option maxRecDepth 100000 in
theorem l444_3 : ExclT d444 s444_L3 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L4 : St := fullState 0x20801041000820841040000820841000000000000020820000400820820010400820800410400820000
set_option maxRecDepth 100000 in
theorem l444_4 : ExclT d444 s444_L4 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L5 : St := fullState 0x20880041000820801040000820841000000000800020820020000820820800400820800010400820000
set_option maxRecDepth 100000 in
theorem l444_5 : ExclT d444 s444_L5 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L6 : St := fullState 0x1041000020801041000820801040020820000000000020820000400820820010400820800410400820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_6 : ExclT d444 s444_L6 := by
  refine leaf_powers d444_right tp444_right [lineMask [234,251,305]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a4 := A.neg 4 0 0x2e0bbc1ba0010802
  have a5 := A.neg 5 1 0x511e0772c162a11a8d375040229402
  have a6 := A.neg 6 2 0xd132994a441208ec512b95ba8d66b11044220442002
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x65209ac220110801
  have b5 := B.neg 5 2 0x344ca6529104823b751acd62811044220439c02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a4 b5 3) (line_at k a5 b0 6) (line_at k a6 b1 4)))
def s444_L7 : St := fullState 0x1042000020801040000820801040020820000000800020820000800820820010800820800410000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_7 : ExclT d444 s444_L7 := by
  refine leaf_powers d444_right tp444_right [lineMask [83,161,221]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 1 0x100001
  have a3 := A.pos 3 3 0x6520904769535844220321001
  have a4 := A.neg 4 0 0x6b298a022ea68a0c820021002
  have b2 := B.pos 2 2 0x194823b35844220218c01
  have b3 := B.pos 3 3 0x6520904766b0b844220321001
  have b4 := B.neg 4 0 0x344ca65208a1d4833594c220029402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(4+10*y+12*y^2+6*y^3+y^4))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b4 6) (line_at k a3 b2 0) (line_at k a4 b3 4)))
def s444_L8 : St := fullState 0x1041001041001041041040001040041000000000000020820000400820820010400820800410400820000
set_option maxRecDepth 100000 in
theorem l444_8 : ExclT d444 s444_L8 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L9 : St := fullState 0x21001041000821041040000820041000000000800000410000800010410010800410410410000410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_9 : ExclT d444 s444_L9 := by
  refine leaf_powers d444_right tp444_right [lineMask [154,233,276]] [] 2 4 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a3 := A.pos 3 7 0x3a5b08320100743a1d0d068344a250c8531404020100502814075ac02
  have a4 := A.neg 4 0 0x1
  have a5 := A.neg 5 2 0xd81d408200110801
  have b1 := B.pos 1 2 0xd0140108401
  have b4 := B.neg 4 1 0x360c83a1a0a1d28329840140129402
  have b5 := B.neg 5 5 0xd8418e8743a1a0d068e93214c501005028140542002
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b1 0) (line_at k a4 b5 2) (line_at k a5 b4 3)))
def s444_L10 : St := fullState 0x1042001041001040041040001040041000000000800000410000800010410010800410410410000410400
set_option maxRecDepth 100000 in
theorem l444_10 : ExclT d444 s444_L10 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L11 : St := fullState 0x1041080041001041001040001040041000000000800000410020000010410800400410410010400410400
set_option maxRecDepth 100000 in
theorem l444_11 : ExclT d444 s444_L11 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L12 : St := fullState 0x1041001000801041040020801040000820000000800000410020000010410800400410410010400410400
set_option maxRecDepth 100000 in
theorem l444_12 : ExclT d444 s444_L12 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L13 : St := fullState 0x20801040000820841000800820840020000000800020820020800820820820000820800800400820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_13 : ExclT d444 s444_L13 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,227,251,306],lineMask [101,239,329]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a4 := A.neg 4 1 0x3b1138da20110802
  have a5 := A.neg 5 3 0x13274acc8e4723d0e330e6f26c2e0331802
  have a6 := A.neg 6 5 0xd141a0c82411d8ec77329938cd66b11044220542002
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0x65209ac220110801
  have b3 := B.pos 3 6 0x6520904766b0b844220321001
  have b4 := B.neg 4 3 0xd13299482411db8cd66b11044220331802
  have b5 := B.neg 5 5 0xd141a0cca652090482411d8ec76e3359acd66b2c964441108844220563002
  have b6 := B.neg 6 7 0xd141a0cca652090482411d8ec76e3359acd66b178bc441108844220763002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^3*(4+4*y+y^2))*((-1)+y^2+2*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b3 2) (line_at k a4 b4 3) (line_at k a5 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^4*(4+4*y+y^2))*(y+(-1)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a4 b4 3) (line_at k a5 b0 6) (line_at k a6 b1 5))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+y+2*y^2+y^3)*f0+(1+3*y+3*y^2+y^3)*f1) one_ne_zero
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b0 3) (line_at k a4 b6 1) (line_at k a6 b5 0)))
def s444_L14 : St := fullState 0x400020800820841000800820840020000000800020820020800820820820000820800800400820000
set_option maxRecDepth 100000 in
theorem l444_14 : ExclT d444 s444_L14 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L15 : St := fullState 0x1041001040001041041000801040040020000000800020820020800820820820000820800800400820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_15 : ExclT d444 s444_L15 := by
  refine leaf_powers d444_right tp444_right [lineMask [234,251,306]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a4 := A.neg 4 0 0x6b2c88822ea68a0c820021002
  have a5 := A.neg 5 1 0x52a88a12f97ea13890469660229402
  have a6 := A.neg 6 2 0xd141964823b1dcca64ea35888220431802
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x65209ac220110801
  have b5 := B.neg 5 2 0x34506653290482411d8edd46b359acb2220884422044a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a4 b5 3) (line_at k a5 b0 6) (line_at k a6 b1 5)))
def s444_L16 : St := fullState 0x20800020801041041000801040040020000000800020820020800820820820000820800800400820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_16 : ExclT d444 s444_L16 := by
  refine leaf_powers d444_right tp444_right [lineMask [234,251,305]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a4 := A.neg 4 0 0x6b2c88822ea68a0c820021002
  have a5 := A.neg 5 1 0xd132994b241113edf6ea419ac220231802
  have a6 := A.neg 6 3 0xd141994ca5920904823b1dcae56ea359acd62208844220652802
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x65209ac220110801
  have b5 := B.neg 5 2 0x34506653290482411d8edd46b359acb2220884422044a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(4*y+5*y^2+2*y^3))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a4 b5 3) (line_at k a5 b0 6) (line_at k a6 b1 4)))

def s444_L17 : St := fullState 0x20801041000820841000000820840020000000800000420020800010420820000410400800400410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_17 : ExclT d444 s444_L17 := by
  refine leaf_powers d444_right tp444_right [lineMask [101,154,222]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a2 := A.pos 2 2 0x401d1a8200210801
  have a3 := A.pos 3 3 0x65200e8749535040140321001
  have a4 := A.neg 4 0 0x220538da20010802
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0x194803a35040140218c01
  have b3 := B.pos 3 4 0x19480401d0e8d41608040140429401
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(4*y+6*y^2+4*y^3+y^4))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b0 3) (line_at k a3 b1 0) (line_at k a4 b3 5)))
def s444_L18 : St := fullState 0x20801040000820841000800820840020000000800000410020800010410820000410410800400410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_18 : ExclT d444 s444_L18 := by
  refine leaf_powers d444_right tp444_right [lineMask [52,239,329]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 1 0x100001
  have a4 := A.neg 4 0 0x220538da20010802
  have a6 := A.neg 6 2 0x34506831d0e86834994c9c66432088140439c02
  have b0 := B.pos 0 0 0x1
  have b5 := B.neg 5 2 0x34506831d0e868341a0d1c66432164b2220502814044a402
  have b6 := B.neg 6 3 0x34506831d0e868341a0d1c664320bc5e220502814064a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b0 3) (line_at k a4 b6 1) (line_at k a6 b5 0)))
def s444_L19 : St := fullState 0x400020800820841000800820840020000000800000410020800010410820000410410800400410400
set_option maxRecDepth 100000 in
theorem l444_19 : ExclT d444 s444_L19 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L20 : St := fullState 0x1041001041001041041000001040040020000000800000420020800010420820000410400800400410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_20 : ExclT d444 s444_L20 := by
  refine leaf_powers d444_right tp444_right [lineMask [58,101,179],lineMask [154,240,276]] [] 2 4 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 3 0x3a9a283200e8d45911040140329402
  have a2 := A.pos 2 5 0x3a9a28320100803a1d0e8d46a3516444100804014054a402
  have a3 := A.pos 3 7 0x3a9a283329948040200e8743a1d0e92a95351a8d4591104020100502814076b402
  have a4 := A.neg 4 0 0x1
  have a5 := A.neg 5 2 0x3450640841a8440118c01
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 4 0x194803a35040140218c01
  have b4 := B.neg 4 3 0xd132994b2401d3a9066a11040140331802
  have b6 := B.neg 6 7 0x3450665329648040200e8743a751a8d46a178bc44100804014075ac02
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^8*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b1 2) (line_at k a2 b0 3) (line_at k a3 b4 4)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b1 0) (line_at k a4 b6 2) (line_at k a5 b4 3)))
def s444_L21 : St := fullState 0x1041001040001041041000801040040020000000800000410020800010410820000410410800400410400
set_option maxRecDepth 100000 in
theorem l444_21 : ExclT d444 s444_L21 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L22 : St := fullState 0x20800020801041041000801040040020000000800000410020800010410820000410410800400410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_22 : ExclT d444 s444_L22 := by
  refine leaf_powers d444_right tp444_right [lineMask [154,240,276]] [] 2 4 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a3 := A.pos 3 7 0x3a9a28320100743a1d0d068344a250c85911040200a0502814075ac02
  have a4 := A.neg 4 0 0x1
  have a5 := A.neg 5 2 0xd11a3ec140110801
  have b1 := B.pos 1 2 0xd0140108401
  have b4 := B.neg 4 1 0xd13216468ea418e8440121002
  have b6 := B.neg 6 5 0x34506591d0d06834751905e2f11028140539c02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b1 0) (line_at k a4 b6 2) (line_at k a5 b4 3)))
def s444_L23 : St := fullState 0x41000020800841000820800840020820000000800020820020800820820020800820800420000820000
set_option maxRecDepth 100000 in
theorem l444_23 : ExclT d444 s444_L23 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L24 : St := fullState 0x1041000020800041000820800840020820000000800020010020800800410020800010410420000410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_24 : ExclT d444 s444_L24 := by
  refine leaf_powers d444_right tp444_right [lineMask [52,161,221]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 1 0x100001
  have a3 := A.pos 3 3 0x10074344a040140318c01
  have a4 := A.neg 4 0 0x29053a9a20010802
  have b0 := B.pos 0 0 0x1
  have b2 := B.pos 2 2 0x3a1a040140210801
  have b3 := B.pos 3 3 0x10074340b040140318c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(4*y+6*y^2+4*y^3+y^4))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b0 3) (line_at k a3 b2 0) (line_at k a4 b3 4)))
def s444_L25 : St := fullState 0x41000020800841000820800840020820000000800000410020800010410020800410410420000410400
set_option maxRecDepth 100000 in
theorem l444_25 : ExclT d444 s444_L25 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L26 : St := fullState 0x41001041000841041040000840041000000000800020820020800820820020800820800420000820000
set_option maxRecDepth 100000 in
theorem l444_26 : ExclT d444 s444_L26 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L27 : St := fullState 0x20800020800841041040000840041000000000800020820020800820820020800820800420000820000
set_option maxRecDepth 100000 in
theorem l444_27 : ExclT d444 s444_L27 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L28 : St := fullState 0x41001041000841041040000840041000000000800000410020800010410020800410410420000410400
set_option maxRecDepth 100000 in
theorem l444_28 : ExclT d444 s444_L28 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L29 : St := fullState 0x20800020800841041040000840041000000000800000410020800010410020800410410420000410400
set_option maxRecDepth 100000 in
theorem l444_29 : ExclT d444 s444_L29 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L30 : St := fullState 0x1041001041000041041040000840041000000000800020010020800800410020800010410420000410400
set_option maxRecDepth 100000 in
theorem l444_30 : ExclT d444 s444_L30 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L31 : St := fullState 0x1041001041001041041040001040041000000041000020821041000820821040000820801000000820000
set_option maxRecDepth 100000 in
theorem l444_31 : ExclT d444 s444_L31 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L32 : St := fullState 0x41001041000841041040000840041000000041000020820041000820820840000820800800000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_32 : ExclT d444 s444_L32 := by
  refine leaf_powers d444_right tp444_right [lineMask [47,90,107,270]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 2 0x100001
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a5 := A.neg 5 3 0xd82d0ec7702813a8220321002
  have b1 := B.pos 1 2 0x65209ac220110801
  have b3 := B.pos 3 6 0x6520904766b0b844220321001
  have b5 := B.neg 5 3 0x360ca6520904763b751acd65a08844220339c02
  have b6 := B.neg 6 7 0x361148a32994824120904763b1d8edd46b359acd65a178bc22110884422076b402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^8*(4+4*y+y^2))*((-1)+y+y^2+y^3) = 0 := by linear_combination (det_line (line_at k a1 b5 6) (line_at k a2 b1 2) (line_at k a5 b3 4))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4+4*y+y^2))*((-1)*y+y^2+2*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b6 5) (line_at k a1 b5 6) (line_at k a2 b1 2))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(-5)*y+(-5)*y^2+(-2)*y^3)*f0+(4+3*y+2*y^2)*f1) one_ne_zero
def s444_L33 : St := fullState 0x1041001041001041041040001040041000000000800000411041000820821040000820801000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_33 : ExclT d444 s444_L33 := by
  refine leaf_powers d444_right tp444_right [lineMask [101,154,222,312]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a3 := A.pos 3 8 0x1948e41208ed286b0b844220429401
  have a4 := A.neg 4 1 0x5a08ba9b00110802
  have a6 := A.neg 6 5 0xd832994b441208ec772c963a8d66b08844220542002
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0x65209ac220110801
  have b2 := B.pos 2 4 0x194823b35844220218c01
  have b3 := B.pos 3 6 0x6520904766b0b844220321001
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4*y+4*y^2+y^3))*(1+(-1)*y+(-3)*y^2+(-3)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a3 b1 0) (line_at k a4 b3 5) (line_at k a6 b2 4))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4*y+4*y^2+y^3))*(1+(-2)*y^2+(-4)*y^3+(-3)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k a2 b0 3) (line_at k a4 b3 5) (line_at k a6 b2 4))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(-2)*y+(-1)*y^2)*f0+(2+y)*f1) one_ne_zero
def s444_L34 : St := fullState 0x1041000020801041000820801040020820000041000020821041000820821040000820801000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_34 : ExclT d444 s444_L34 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,251,305]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a5 := A.neg 5 2 0x344ca652d104823b7dbedd46b35844220439c02
  have a6 := A.neg 6 3 0x344ca6530180b441208ee572b751acd6301804422064a402
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x65209ac220110801
  have b3 := B.pos 3 3 0x6520904766b0b844220321001
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a5 b0 6) (line_at k a6 b1 4)))
def s444_L35 : St := fullState 0x41000020800841000820800840020820000041000020820041000820820840000820800800000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_35 : ExclT d444 s444_L35 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,251,305],lineMask [47,90,161]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 1 0x100001
  have a3 := A.pos 3 3 0x6520904769535844220321001
  have a5 := A.neg 5 2 0x194b4472090634fb3885c220429402
  have a6 := A.neg 6 3 0xd145228ca652090482411d8ec772b95ba8d66b359acb41108844220663002
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x65209ac220110801
  have b2 := B.pos 2 2 0x194823b35844220218c01
  have b3 := B.pos 3 3 0x6520904766b0b844220321001
  have b5 := B.neg 5 1 0x3ecca472090634712d05c220229402
  have b6 := B.neg 6 3 0xd145228ca652090482411d8ec76ea359acd66b2d0bc5e1108844220663002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a5 b0 6) (line_at k a6 b1 4)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b6 5) (line_at k a1 b5 6) (line_at k a3 b2 0)))
def s444_L36 : St := fullState 0x1041000020801041000820801040020820000000800000411041000820821040000820801000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_36 : ExclT d444 s444_L36 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,113,234]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a2 := A.pos 2 2 0x411d9ac220210801
  have a4 := A.neg 4 1 0x5a1dba9a20210802
  have b2 := B.pos 2 2 0x194823b35844220218c01
  have b3 := B.pos 3 3 0x6520904766b0b844220321001
  have b5 := B.neg 5 1 0xd13299482411dba8d66b2d044220231802
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a2 b2 1) (line_at k a4 b5 3)))
def s444_L37 : St := fullState 0x1041001041001040041040001000841000000041000020821041000820801040000820011000000800400
set_option maxRecDepth 100000 in
theorem l444_37 : ExclT d444 s444_L37 :=
  orbit_leaf (by decide) [false,false] (by decide +kernel) l444_33

def s444_L38 : St := fullState 0x1041000020801040000820801000820820000041000020821041000820801040000820011000000800400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_38 : ExclT d444 s444_L38 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,132,186],lineMask [48,52,107]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 1 0x100001
  have a2 := A.pos 2 2 0x47209c42e0210801
  have a3 := A.pos 3 3 0x6b2390468953885c140321001
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0xd0140108401
  have b3 := B.pos 3 3 0x6b2390468710b85c140321001
  have b4 := B.neg 4 0 0x344e2341a05dc68423904140029402
  have b5 := B.neg 5 1 0xd14211c82341a38ce25a2d05c140231802
  have b6 := B.neg 6 2 0xd14211c82341a38ce2301805c140431802
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a2 b4 6) (line_at k a3 b5 4)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b6 6) (line_at k a1 b0 3) (line_at k a2 b1 2)))
def s444_L39 : St := fullState 0x20800020800820800820800820820820000041000020821041000820821040000820801000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_39 : ExclT d444 s444_L39 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,251,305],lineMask [101,180,239,329]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a3 := A.pos 3 6 0x6520904769535844220321001
  have a4 := A.neg 4 3 0x84208ec76e3689ac220321002
  have a5 := A.neg 5 5 0x34508653290482411d8edf6fb719acd66b0884422054a402
  have a6 := A.neg 6 7 0x345086532980c04120904763b95cadc66b359ac60300884422075ac02
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0x65209ac220110801
  have b3 := B.pos 3 6 0x6520904766b0b844220321001
  have b4 := B.neg 4 1 0xd13299482e3421ac220121002
  have b5 := B.neg 5 3 0x34508653290482411d8edc66b359acb45a0884422034a402
  have b6 := B.neg 6 5 0x34508653290482411d8edc66b359ac60300884422054a402
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a5 b0 6) (line_at k a6 b1 4)))
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4+4*y+y^2))*(1+(-1)*y^2+(-2)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a2 b0 3) (line_at k a3 b4 5) (line_at k a6 b5 0))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^10*(4+4*y+y^2))*((-1)*y+y^3+y^4) = 0 := by linear_combination (det_line (line_at k a3 b4 5) (line_at k a4 b6 1) (line_at k a6 b5 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+(-1)*y+(-2)*y^2+(-1)*y^3)*f0+((-1)+(-3)*y+(-3)*y^2+(-1)*y^3)*f1) one_ne_zero
def s444_L40 : St := fullState 0x20800020800820800820800820820820000000800000411041000820821040000820801000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_40 : ExclT d444 s444_L40 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,113,227]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a4 := A.neg 4 3 0x84208ec76e3689ac220321002
  have b2 := B.pos 2 4 0x194823b35844220218c01
  have b3 := B.pos 3 6 0x6520904766b0b844220321001
  have b4 := B.neg 4 1 0xd13299482e3421ac220121002
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^4*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a2 b2 1) (line_at k a4 b4 3)))
def s444_L41 : St := fullState 0x20801041000820841040000820841000000041000020821041000820821040000820801000000820000
set_option maxRecDepth 100000 in
theorem l444_41 : ExclT d444 s444_L41 :=
  orbit_leaf (by decide) [false] (by decide +kernel) l444_34
def s444_L42 : St := fullState 0x20801041000820841040000820841000000000800000411041000820821040000820801000000820000
set_option maxRecDepth 100000 in
theorem l444_42 : ExclT d444 s444_L42 :=
  orbit_leaf (by decide) [false] (by decide +kernel) l444_38
def s444_L43 : St := fullState 0x20800020800820800820801040041000000041000020821041000820821040000820801000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_43 : ExclT d444 s444_L43 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,251,305]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a5 := A.neg 5 5 0xd832994b441208ec76fb7dba8d66b08844220542002
  have a6 := A.neg 6 7 0xd832994c0602d104823b1dcae56ea359ac603008844220752802
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0x65209ac220110801
  have b3 := B.pos 3 6 0x6520904766b0b844220321001
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a5 b0 6) (line_at k a6 b1 4)))
def s444_L44 : St := fullState 0x20800020800820800820801000841000000041000020821041000820801040000820011000000800400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_44 : ExclT d444 s444_L44 := by
  refine leaf_powers d444_right tp444_right [lineMask [48,52,107],lineMask [23,52,132,186]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 2 0x100001
  have a2 := A.pos 2 4 0x47209c42e0210801
  have a3 := A.pos 3 6 0x6b2390468953885c140321001
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0xd0140108401
  have b3 := B.pos 3 6 0x6b2390468710b85c140321001
  have b4 := B.neg 4 1 0xd8358d068e342104140121002
  have b5 := B.neg 5 3 0xd8421ac8e47208d068e3389c4b45a0b85c140342002
  have b6 := B.neg 6 5 0xd8421ac8e47208d068e3389c460300b85c140542002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b6 6) (line_at k a1 b0 3) (line_at k a2 b1 2)))
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^6*(4*y+4*y^2+y^3))*((-1)+y+3*y^2+3*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a1 b0 3) (line_at k a2 b4 6) (line_at k a3 b5 4))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^2*(4*y+4*y^2+y^3))*(1+(-1)*y+(-5)*y^2+(-7)*y^3+(-4)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k a0 b3 2) (line_at k a1 b0 3) (line_at k a2 b4 6))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-2)+(-2)*y+(-4)*y^2+(-3)*y^3+(-1)*y^4)*f0+((-1)+(-1)*y+(-2)*y^2+(-1)*y^3)*f1) one_ne_zero
def s444_L45 : St := fullState 0x20800020801041041040001040041000000041000020821041000820821040000820801000000820000
set_option maxRecDepth 100000 in
theorem l444_45 : ExclT d444 s444_L45 :=
  orbit_leaf (by decide) [false,false] (by decide +kernel) l444_32
def s444_L46 : St := fullState 0x20800020800841041040000840041000000041000020820041000820820840000820800800000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_46 : ExclT d444 s444_L46 := by
  refine leaf_powers d444_right tp444_right [lineMask [101,180,239,329]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a2 := A.pos 2 4 0x411d9ac220210801
  have a3 := A.pos 3 6 0x6520904769535844220321001
  have a4 := A.neg 4 1 0x5a08ba9b00110802
  have a6 := A.neg 6 7 0x361148a32994824120904763b1d8ee572b751acd66b3596822110884422076b402
  have b0 := B.pos 0 0 0x1
  have b4 := B.neg 4 1 0xd832994b4ea42210220121002
  have b5 := B.neg 5 3 0x360ca6520904763b751acd65a08844220339c02
  have b6 := B.neg 6 7 0x361148a32994824120904763b1d8edd46b359acd65a178bc22110884422076b402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4+4*y+y^2))*(1+(-1)*y^2+(-2)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a2 b0 3) (line_at k a3 b4 5) (line_at k a6 b5 0))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^8*(4+4*y+y^2))*((-2)*y+(-3)*y^2+(-1)*y^3+3*y^4+3*y^5+y^6) = 0 := by linear_combination (det_line (line_at k a3 b4 5) (line_at k a4 b6 1) (line_at k a6 b5 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+(-4/3)*y+(-5/3)*y^2+(1/3)*y^3+y^4+(1/3)*y^5)*f0+((-2/3)+(-1/3)*y+(2/3)*y^2+(1/3)*y^3)*f1) one_ne_zero
def s444_L47 : St := fullState 0x1041000020801041000820801040020820000041000000411041000010411040000410411000000410400
set_option maxRecDepth 100000 in
theorem l444_47 : ExclT d444 s444_L47 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_39
def s444_L48 : St := fullState 0x20800020800820800820800820820820000041000000411041000010411040000410411000000410400
set_option maxRecDepth 100000 in
theorem l444_48 : ExclT d444 s444_L48 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_34
def s444_L49 : St := fullState 0x1000800020800020800820800820820820000041000020011041000800411040000010411000000410400
set_option maxRecDepth 100000 in
theorem l444_49 : ExclT d444 s444_L49 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_38
def s444_L50 : St := fullState 0x41000020800841000820800840020820000041000000410041000010410840000410411000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_50 : ExclT d444 s444_L50 := by
  refine leaf_powers d444_right tp444_right [lineMask [23,52,132,186],lineMask [23,64,154]] [] 4 0 4 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 4 0x100001
  have a2 := A.pos 2 6 0x100743435190220318c02
  have a3 := A.pos 3 8 0x401a250220210801
  have b0 := B.pos 0 1 0xea75211088442100743a1d345a26a32190c85a2d0d0220152804
  have b1 := B.pos 1 3 0x3a9d48442211084020100743468b44d46a35190b45a0884422035ac04
  have b2 := B.pos 2 5 0x452291477b45685f2f9188c348fc7e02dd6ea5060110884422055ac04
  have b3 := B.pos 3 7 0x3a9d48442211084020100743a1d0e8743468b44d46a35190b45a0b85c2e170884422077bc04
  have b4 := B.neg 4 0 0x1
  have b5 := B.neg 5 2 0x21108401d0d0d4642d168220129402
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4*y+4*y^2+y^3))*((-1)+y+2*y^2+y^3) = 0 := by linear_combination (det_line (line_at k a1 b0 3) (line_at k a2 b4 6) (line_at k a3 b5 4))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4*y+4*y^2+y^3))*(2+y+(-3)*y^2+(-6)*y^3+(-4)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k a0 b3 2) (line_at k a1 b0 3) (line_at k a2 b4 6))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+2*y+y^2)*f0+(1)*f1) one_ne_zero
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^9*(16*y^3+40*y^4+44*y^5+26*y^6+8*y^7+y^8))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 2) (line_at k a1 b2 1) (line_at k a3 b1 0)))
def s444_L51 : St := fullState 0x41000020800841000820800840020820000041000000410041000010410840000410410800000410400
set_option maxRecDepth 100000 in
theorem l444_51 : ExclT d444 s444_L51 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_43
def s444_L52 : St := fullState 0x1041000020800041000820800840020820000041000020010041000800410840000010410800000410400
set_option maxRecDepth 100000 in
theorem l444_52 : ExclT d444 s444_L52 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_44
def s444_L53 : St := fullState 0x20801041000820841040000820841000000041000000411041000010411040000410411000000410400
set_option maxRecDepth 100000 in
theorem l444_53 : ExclT d444 s444_L53 :=
  orbit_leaf (by decide) [true,false] (by decide +kernel) l444_39
def s444_L54 : St := fullState 0x1000801041000020841040000820841000000041000020011041000800411040000010411000000410400
set_option maxRecDepth 100000 in
theorem l444_54 : ExclT d444 s444_L54 :=
  orbit_leaf (by decide) [true,false] (by decide +kernel) l444_40

def s444_L55 : St := fullState 0x1041001041001041041040001040041000000041000000411041000010411040000410411000000410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_55 : ExclT d444 s444_L55 := by
  refine leaf_powers d444_right tp444_right [lineMask [154,240,276],lineMask [52,222,312],lineMask [22,112,276]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 1 0x100001
  have a2 := A.pos 2 2 0x3a1a190140210801
  have a3 := A.pos 3 3 0x10074344a040140318c01
  have a4 := A.neg 4 0 0x168200a75360740018c02
  have a5 := A.neg 5 1 0x5a1d46a040210802
  have a6 := A.neg 6 2 0x408b43a1a0d2592c8d028140429402
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0xd0140108401
  have b2 := B.pos 2 2 0x3a1a040140210801
  have b3 := B.pos 3 3 0x10074340b040140318c01
  have b4 := B.neg 4 0 0x360c8642d029d484420e8200029402
  have b6 := B.neg 6 2 0x408b43a1a0d2343018028140429402
  refine ⟨bad1 ?_ (bad1 ?_ (bad1 ?_ (bad0))),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b1 0) (line_at k a4 b6 2) (line_at k a5 b4 3)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b0 3) (line_at k a4 b3 5) (line_at k a6 b2 4)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b3 1) (line_at k a2 b2 0) (line_at k a5 b4 3)))
def s444_L56 : St := fullState 0x41001041000841041040000840041000000041000000410041000010410840000410410800000410400
set_option maxRecDepth 100000 in
theorem l444_56 : ExclT d444 s444_L56 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s444_L57 : St := fullState 0x1041001041000041041040000840041000000041000020010041000800410840000010410800000410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_57 : ExclT d444 s444_L57 := by
  refine leaf_powers d444_right tp444_right [lineMask [106,161,270]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a2 := A.pos 2 2 0x3a1a190140210801
  have a3 := A.pos 3 3 0x10074344a040140318c01
  have a5 := A.neg 5 1 0xd82d0e81502813a8200221002
  have b1 := B.pos 1 1 0xd0140108401
  have b2 := B.pos 2 2 0x3a1a040140210801
  have b3 := B.pos 3 3 0x10074340b040140318c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^4*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b1 1) (line_at k a3 b2 0) (line_at k a5 b3 4)))
def s444_L58 : St := fullState 0x41001041000841041040000840041000000041000000410041000010410840000410411000000820000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_58 : ExclT d444 s444_L58 := by
  refine leaf_powers d444_right tp444_right [lineMask [64,154,300],lineMask [52,222,312]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0x100001
  have a3 := A.pos 3 4 0x401a250220210801
  have a4 := A.neg 4 1 0x5a08ba9b00110802
  have a6 := A.neg 6 3 0xd82d0d0692c963a8220321002
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x1908034350e8220118c02
  have b2 := B.pos 2 2 0xd0220108401
  have b3 := B.pos 3 3 0x64200e8686a0b85c220321002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b2 1) (line_at k a3 b1 0) (line_at k a6 b0 6)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b0 3) (line_at k a4 b3 5) (line_at k a6 b2 4)))
def s444_L59 : St := fullState 0x20800020800820800820801040041000000041000000411041000010411040000410411000000410400
set_option maxRecDepth 100000 in
theorem l444_59 : ExclT d444 s444_L59 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_35
def s444_L60 : St := fullState 0x20800020801041041040001040041000000041000000411041000010411040000410411000000410400
set_option maxRecDepth 100000 in
theorem l444_60 : ExclT d444 s444_L60 :=
  orbit_leaf (by decide) [false,false] (by decide +kernel) l444_56
def s444_L61 : St := fullState 0x1000800020801041041040001040041000000041000020011041000800411040000010411000000410400
set_option maxRecDepth 100000 in
theorem l444_61 : ExclT d444 s444_L61 :=
  orbit_leaf (by decide) [false,false] (by decide +kernel) l444_58
def s444_L62 : St := fullState 0x20800020800841041040000840041000000041000000410041000010410840000410410800000410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_62 : ExclT d444 s444_L62 := by
  refine leaf_powers d444_right tp444_right [lineMask [16,52,329]] [] 1 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 1 0x100001
  have a6 := A.neg 6 3 0xd845228743a1d0d068341a4ae56ea32190b41005028140652802
  have b0 := B.pos 0 0 0x1
  have b2 := B.pos 2 2 0x3a1a040140210801
  have b5 := B.neg 5 1 0x1314d0d069495d028140221002
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b2 2) (line_at k a1 b0 3) (line_at k a6 b5 0)))
def s444_L63 : St := fullState 0x20800021001041041040001040041000000041000000421041000010421040000410401000000410400
set_option maxRecDepth 100000 in
theorem l444_63 : ExclT d444 s444_L63 :=
  orbit_leaf (by decide) [false,false] (by decide +kernel) l444_57
def s444_L64 : St := fullState 0x20800020800820800820801040021000000041000020821041000020821040000420801000000420000
set_option maxRecDepth 100000 in
theorem l444_64 : ExclT d444 s444_L64 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_50
def s444_L65 : St := fullState 0x20800021000820800820000820820820000041000000421041000010421040000410401000000410400
set_option maxRecDepth 100000 in
theorem l444_65 : ExclT d444 s444_L65 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_36
def s444_L66 : St := fullState 0x20801041000820801040000820821000000041000020821041000020821040000420801000000420000
set_option maxRecDepth 100000 in
theorem l444_66 : ExclT d444 s444_L66 :=
  orbit_leaf (by decide) [false] (by decide +kernel) l444_36
def s444_L67 : St := fullState 0x1041000021001041000820001040020820000041000000421041000010421040000410401000000410400
set_option maxRecDepth 100000 in
theorem l444_67 : ExclT d444 s444_L67 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l444_40
def s444_L68 : St := fullState 0x1041001041001041001040001040021000000041000020821041000020821040000420801000000420000
set_option maxRecDepth 100000 in
theorem l444_68 : ExclT d444 s444_L68 :=
  orbit_leaf (by decide) [false] (by decide +kernel) l444_33
def s444_L69 : St := fullState 0x21001000800821040020801040041000000041000000411001000010410020000410410820000410400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l444_69 : ExclT d444 s444_L69 := by
  refine leaf_powers d444_right tp444_right [lineMask [41,52,222,312],lineMask [22,240,276,299],lineMask [100,154,222]] [] 2 4 4 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0x3a9b03a14840140118c02
  have a1 := A.pos 1 3 0x3a9b03a14840140318c02
  have a2 := A.pos 2 5 0x3a9b03a1d0e8683432190521005028140539c02
  have a3 := A.pos 3 7 0x3a9b040200e8743a1a0d128941484020100502814074a402
  have a4 := A.neg 4 0 0x1
  have a5 := A.neg 5 4 0x36074347d840140218c01
  have a6 := A.neg 6 6 0xd82c8e8692b14840140321001
  have b0 := B.pos 0 1 0x3a908841d041b064320a4140129402
  have b1 := B.pos 1 3 0x3a908841d0d068106c190c82905028140339c02
  have b2 := B.pos 2 5 0xea42210743a1d0d068d832190521005028140542002
  have b3 := B.pos 3 7 0xea4221080401d0e874341a360c864148582c1005028140752802
  have b4 := B.neg 4 0 0x1
  have b5 := B.neg 5 4 0x2107434320a4140218c01
  have b6 := B.neg 6 6 0x842c8e86864178a4140321001
  refine ⟨bad1 ?_ (bad1 ?_ (bad1 ?_ (bad0))),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^4*(4+4*y+y^2))*((-1)+y^2+2*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b5 6) (line_at k a1 b0 3) (line_at k a4 b3 5))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4+4*y+y^2))*((-2)*y+(-3)*y^2+(-1)*y^3+3*y^4+3*y^5+y^6) = 0 := by linear_combination (det_line (line_at k a0 b5 6) (line_at k a4 b3 5) (line_at k a6 b2 4))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(4/3)*y+(5/3)*y^2+(-1/3)*y^3+(-1)*y^4+(-1/3)*y^5)*f0+((-2/3)+(-1/3)*y+(2/3)*y^2+(1/3)*y^3)*f1) one_ne_zero
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^7*(4+4*y+y^2))*((-1)+y+2*y^2+4*y^3+3*y^4+y^5) = 0 := by linear_combination (det_line (line_at k a0 b3 1) (line_at k a4 b6 2) (line_at k a6 b0 5))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^4*(4+4*y+y^2))*((-1)*y+2*y^2+6*y^3+7*y^4+4*y^5+y^6) = 0 := by linear_combination (det_line (line_at k a0 b3 1) (line_at k a4 b6 2) (line_at k a5 b4 3))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(-7/3)*y+(-3)*y^2+(-8/3)*y^3+(-4/3)*y^4+(-1/3)*y^5)*f0+((4/3)+(4/3)*y+(5/3)*y^2+y^3+(1/3)*y^4)*f1) one_ne_zero
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^6*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b0 2) (line_at k a3 b1 0) (line_at k a4 b3 5)))
def s444_L70 : St := fullState 0x20800020800841041000800840040020000041000000410040000010410800800410410820000410400
set_option maxRecDepth 100000 in
theorem l444_70 : ExclT d444 s444_L70 :=
  leaf_all d444_right tp444_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)

def s444_0 : St := eval% sharedState 0xf1e3f870e1c07871fc3060e03c78bc102070e1c3801023c7f0e1c00811e3f870e00408f1fc3870020860c 0x8000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_0 : ExclT d444 s444_0 := search_sound d444_right (eval% searchData d444 s444_0 855 0x6d6307ae55563cc0d92135c0ac00c622d4ec84b88a988fb81f06a9f9120c2e7be2601c22477f6df238a5f770829571878836350a8dbdc769cc4f76285fc498c079b5c3d7855a4aade02184f93f10e00023a7871fdcc636b2950b4305790462c258cf927a8f13a9f19fdeca29fe80dfe98d6a6f2f008a5405873e7513d76309436fde4a2f1fae5c111ac8f9ebd9d4f6d93cbd71c26fb1666767a3d81c46e63810390f81dbbb46345aa7acc0aea410f4c5987d93cc048d8429b4f7fffced65fa70e125ab34e61f6beaf8f3d515db9318dcfa3813bf5f54cc40c4f5a93b1e0df8a6edead00326941a94ec4788bbc34b6834ebdb582246300ace3faf2391778cd683e6a3666b9c21143e06fc5ebf1e18a49889403a21ba209a723bc7ff0aad48e4c4a70f8ff6756064de5879e15bfc98bc3a12d9db64e567d0b498daf5df0ea1587cc88f9e5fd0ff355b73a6ae784c29bfd01d1daa153f55048ebfdeb66fef46599889df0dd02c4f0e5b3329da855d541df431a9ce021939255c278a0eb89a85296037de771fb2557420d83c467022437abf11e341a450fcc8f6426d4f3484ec8d8f9a0539f88fbe6dbf61fad0d299abb57a33c74787a53c5dce7425daa81f5dd81ee0a94289be3f96b954b197fddb086d9e6898cbc87a65be6939f5d00233b6b93bdf18bdc700ee091bd40e3736d9b34c196e04ba1facafb05b261919f978742b152ea051dabc75a0bb930e98114b7a638adc89449f53354f6b94fead8bcaa19a4f988668c38bd8ec827a2080a42164c6f40aa245b1cf8e294c4cafabb2895c4d84969ae15113fc419268947872cbc46e08b34638a3584a569d1f07a2cbf378d2d5343b2af44c69a3e58ab15a425ea7d52d25e553034c2715ba9f4f2f10b4937522b330730260118568e9fd8ea661791613d73b9fd5d94c35ad81873aa9963b1c267d09745c4d93ee18c0e361e71967d9d0d29d82205062e34d064a4b97d4716c991bb08b5e595d62399f7a1b0e19406f571ecaf7b879880100d58d24d7937e0d5180e9a43145634468f52dc4c3ac702fbf4d698788c0a62dae4e89cae57130ea2c61f48b8ea5b942c5d96c5c43e6f91145bfd9c62b76259e7eb59c47a24dd7eb86afd448ea622448b3f8e9b5c1267893c0a483084bd345eeb9958ae939d4efe06fa60a2a66dd040963545d77240448969af17cbe96b9447a9a855bcef33a378ee7425eb172fe32ff3eaab61e12334f49fe4d93c425a92b8ff3f8bce60864d696dc8545043291af1355ef50ccdf82048c2c330e0de1e1300a62a54dadd4d576ee75ec69d716d93aa30de347e84ccca0901e4865826496f22f0487a4e662d7d3610cc2cbbdb90d71fb89aa3eb29e7a0fee31b19521cfad7341ab764575bc39d3c7454889326736bc2dbe9dc8bd758ed34960b0fdf74ecb22fd7fa9368b14ecf5e4776fa34f5f2fac96a324bd5d5cb01dd3c616d5febe9c74d9137b838f347ea79b187f0ca0ce5d4d24b94c4d6a754a4df38aade090c9332e02af1254d819f9d89489d57786a5439c2d65ef21a38ad433ce36d7425cd1ce42892c2b3cf4c4e4e1eefa421416ff7b302ec50cf499b14ffd84fa313d62f72d69f8e5350cf124d5faeb167497288f52bf3412d159830a30228378bb5d5b91f8a105d62af452f933282ec53549)
  (all1 l444_0 all0) 855 (by decide +kernel)
def s444_1 : St := eval% sharedState 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c3801023c7f0e1c00811e3f870e00408f1fc3870020860c 0x8000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_1 : ExclT d444 s444_1 := search_sound d444_right (eval% searchData d444 s444_1 53 0x314e02dee88e6bceed5db5809392f5a86f711fa9b1ea46230cbe4866b390c51b5bc687c53384e42fabd0856c6af19096477ea71b48298af6e3b8895cf3412c3bcb3f50f47)
  (all1 x444_0 all0) 53 (by decide +kernel)
def s444_2 : St := eval% sharedState 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380102047f0e1c0081003f870e00408117c3870020410c 0x100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_2 : ExclT d444 s444_2 := search_sound d444_right (eval% searchData d444 s444_2 12 0x1db9c3b46ceda99b39b7a9d125364d17)
  all0 12 (by decide +kernel)
def s444_3 : St := eval% sharedState 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c3803020c7f0e1c0183043f870e00c18213c38700604208 0x200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_3 : ExclT d444 s444_3 := search_sound d444_right (eval% searchData d444 s444_3 422 0x545e21d7064c91b6f5b353e3eb003ad9e92c6c68b43681df215bdba3d5e7645fee6f4c0fa707ba5c0a314260914b967a611d18d07bb05dee71c4f6f15806f04bb5e88b14714cedccdb674068e9bef1cd52051f1e653021160557c60b0a78bf6f6f6191e85c98fd381aba1e5a057b9c8ed55d7fa749fb496e516cf5db171fe9ee1d6dd450fbe8c7c5a17c687edebaedf22d247e50292a44fc96b690b706cbe752aebec69531125edef8728186daf0dc7aa3439d20f2d84d06d1315d92efe1f7e7539188211e8a6171a6f2f6f1bcf62e7bbb79119158d41dd084eecba5330258c05fd60bb8a6042ddf1066e16c6d5e70bfd58a226e5a27dc636ca9e065f006f9d0617e227887ea51cf28fd5d7248cdae2e0cfaa7a4d10c6bfb436e6111ef8971963eb821acfaa8cdf586016b120e6b92d9013ea2905305532bac181b72a46a1b7e6df394f618b6288930480e3fe76286a8df1b8664253f6d4c0957f0afaa69279deb85cee597b72ae8a409242b5d30febd997483cd67e2edffa16401677322e9c7694fcdd1b90030001d9b567937e08ccce17ddd73d445b701172e4b26de723be88963e4b0dff8bf637b3f29505a5af37622ebe89c42753471488a167148762a22cb235a56f2ea1788554246ce8a5e069d84913c1c2d63121801a92b743f5187dfa7c741555cfefe6247fe00a100cafafaee09b43c458bb8b6c3332c3a669af243e236b53e0ff495abc67c149f462540047bdd3857acb8947d7)
  all0 422 (by decide +kernel)
def s444_4 : St := eval% sharedState 0xf1e3f830e1c078e1e43870a03860fe1c38102043801122c79021c00870c34810e00820c1041040183040c 0x800000010000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_4 : ExclT d444 s444_4 := search_sound d444_right (eval% searchData d444 s444_4 531 0xbe476914c4c934365cb0827510ba14cf88eff3bf88225c18684005f119ec00340eb166346e36a1cf3d6e2b8881e85a3d63c8bef0f160a82fedbece8147e1be9cf0591eea4d58a20a080a4d4242ac6570cee3a8f575da2ef424dca56f6db1485a5d38dc11b4e73e6999092cb00b45b6b1372636dc67026895358897e84849a969e7854240051a7338dc96449e7231289b3e0bc52c05d797bc9f091a0b2b980ee1595d0d87cdb800796a69af72d8aee01e49e138cce4da1eb22e59c2422dd35b9b4e221c34f19f7d6f05958bd73d44358e5ad6fd8243a2b58db738b494af5aff5cac8ece521f8850270207d35b4592f006495cae905b4a3adcdc272d3c172c565fb3271a7a783cb053d4e3ec847cb1e72243e42641db8bf58cd25639f45b01c0928ae81f9c99185cdd22647b86878d2dc3bfcdb0226eaf88430afdfde46924141f7e68ea918d4573c0bd205bea58cc1ba498b2cf6c5e2ce02fe742ef481270a478544f75fa4a1eb404cf874f280c9ef9852e5a1812fa13fcf843bdde9538e7c6b87c49f588e4a24ff2c962f5519370a2610279663f0c01809158f5cc25eea2efec994ddfff136873a09d56747a21141f5ca538bb0a26ba12cbb0e3a5d83ba01a64d18773265dbc2d4b84c650bb9acc9bc17d52ed317cf247c14cc8c1cb3acd419b739238cc0ce0b450cb69be68f25deb41853993dc94209aaab580fd5f9dc62c6699e5feea482289accb154d0161decbcce7e9aeed9fcdceea379fba4f973f4561680b8f95e1ec8ba9445a843d0a5cef31d45c15415377f1eaab2c74cfab204f1539a45a4bebf523ba55a971b91d161b95fe5bf70aa0a0d6b84b1da43232f8e517e20dd2aaa3616c4535cacb1f0251f2733c52640240261b339e8e8bd97fc600f103ca3b19424dfdfcb2e20ce5bd82ef775db89e21260c13d35f3cb6cf1e867358fd4f380ea8ef0e44a5976f6645fce2adf8132aa2db1a4b88c7f2f8f905ad140ae54997560527d9f42e53d872d956375cddc2bf510a5aa3d0fbc4915cf89a64233bad1c6752e0f2c14f9a98204f5d139101b04afe15aa52f4699185a61f0ecca9fd93df1896630d701d07a4101ddf044173ad3177)
  (all1 l444_1 (all1 l444_2 (all1 l444_3 (all1 l444_4 (all1 l444_5 (all1 l444_6 (all1 l444_7 (all1 l444_8 all0)))))))) 531 (by decide +kernel)
def s444_5 : St := eval% sharedState 0xf1e3f870e1c078f1fc3870e03c78fe1c3870204380f122c79021c04870c34810e02c30e12410401e3448f 0x10000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_5 : ExclT d444 s444_5 := search_sound d444_right (eval% searchData d444 s444_5 488 0xce4642bf04ea3aecee01c3487f4f1769d54f7611bc4bf6665b18de7404e491501430340f50029c70f0e73a842c5115e7bd54b5d255500a4e95755052ca7da940cd831582d3f7c765fe6e9cf7f7f260af8a5f33beeeff5bcc113aeb8bc90395a1838b6c76552d56640aaecb6a76245c6b9c2e8ee85e721e5bf7d1177cea6f1fe8a5a6da62e50eaa155884f4a0d0d3ff94d3d0cbe7114c879c30f49fda9a067a0cfca1c39fe4f05871843ad94b2c7a10305f592538040b24f25d8ac343ec69b821f41945b519b6108d4680317dddbb0e08f1fd99927790d623f07f326506e8e7d92afa5ddad1803c414b936317995f0571a23bd4ec840b813074860e4766a03c8361612945a812b2a9e59a9d941966eaf1103d898e07e0d352dab8cfe04bc4eb9f0a8da31bbd438c618e2c4f26daa115589a372f88d2f8b015a54eac164413740598e690e47313e071e4193c1d01c475a1476971ca156cebc4778939c0934dfe4f682dcc0a2accfc64e2e88cec7b0466f5e11dd6148dd7eec96f08e3fc4e4e51b9a7823fb71c81947498b3238c328c585e787d0d7de324aa1dba75ec11b97f82895547afee69dd87358dbbb5e7793c3f26db147ccef0b295219b8ca551805f040183587a8d588ea254e35a0e7c018b11586e3bfc70c9464b0cb45ab9e469c2c6f0bd0a8a325719880211e953c1aeeddd5c4220282a89f416486400e30339488d9877c347d69d324d9790eb488c2d1c647553a0355cec2df5b70db3e6c0cb867eeda29c2a14a1092cec2038245d792700739963db7c7f82190e09d4ec66b8846d6904bff264a7fed59f10051ea47be6d5b95c5b53601c300861bd3ec2375ef2becf2a8552585ea907e7a842a8263d34712349098f4389815a9f4a8809a97b12f1949cbb544532219e174cbae27231d2a1e5ec659e414804cee1e7805aa368e18084c89df97c80178e82d409c0829263c9b817)
  (all1 x444_4 (all1 l444_9 (all1 l444_10 (all1 l444_11 (all1 l444_12 all0))))) 488 (by decide +kernel)
def s444_6 : St := eval% sharedState 0xf1e3f870e1c07861f43870a03c78fe1c3870614380f122c7b0e1c04870c36000002c30e12000001e3448f 0x2000000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_6 : ExclT d444 s444_6 := search_sound d444_right (eval% searchData d444 s444_6 198 0x36315c2ceaba60977174b854ce528c127699b12462b77120e20f9b4dd8f7bb4481153d636bcddbc277772f3fcea359ccf75863db6a23b5695c4a2078e78430a2b91978028deacd2957fa55a6bffe7fe87ba53fcd4f721b8d112066697764519852dfff7dd5400414ce689566a408bae6e5563462e063b480ab03f837661f2d360d40b7904543c034fc7376f919ca2b44d3d3a6bc6df89df742a46d718f915790eb9d297625ff630af911e33b9730808dc36e0206f2009c33cab44d8b6fbc773c2b1dd80d62acd9d28845d3e0898b4c51271ca3d794cf2a579dad5ce38d28ada02dfcf8c5a477674811bf9209629fc7c8580a78533c54fdbf1aa2085a5f5a1c3d69465c7998857b9cf8cd03ccf28408bf549d207d30e21fea6d89b9e18ded09378d618)
  all0 198 (by decide +kernel)
def s444_7 : St := eval% sharedState 0xd1e3f87061c07861f43870a03c78be183870000380f122c78001804870c34000e02c30e12008601e3448f 0x8000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_7 : ExclT d444 s444_7 := search_sound d444_right (eval% searchData d444 s444_7 10 0x37a300423cdca0732e450b7098a)
  all0 10 (by decide +kernel)
def s444_8 : St := eval% sharedState 0xd0e3c03060c07861c01830803c78b2182000204180f020c7b060804870c35830400c30e12c00401c3040f 0x800000020000000000000000000000000000000000000000000000400000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_8 : ExclT d444 s444_8 := search_sound d444_right (eval% searchData d444 s444_8 749 0x5045a341fd9ecd5dd80280303643a7a984a5b3d6d4ca40a4dfe2f4b379278d7b7219cdfefed45a800b8c10a3315baab1bd90c19aa798d0e6c072583aead3adb2ada9e0efe7c4766408a6a766170fc3d1abb698b1b7f6c75c73fd1463293876663cf488206163deb57a73bd5da19387e718b76e6ecd9ca76dcab877fc2c64ced713b14a5f54d66265123baf78c80518d735ef5cef43abba649efe6d13104528806462c622277fb57361d386a11aeebd550341311a4621087e157d66113d3b317b238451af8facee773c08cc860068d13d830026cd41f107c06bf90118dd67b0df378dcce75c0ebc8dfd0a0358b5ea83e5e41c1fe93851bbd6ef044646407086e3524f43b8ffc19a6d04b46ac4074d9f0a3560db777286bce4e82d2753afca1d629028bb6af079440a3fb9f974687838bdf98af053a9c3606427061e6a31c5748e04a10c3297f3e2f1c8fcd076d99746673874357ecdb046ed9075488a5be7b3d89cc9f3a458be0faf88a1496bb819e3e2ca286e2d0074d1b4ebe39dab9c2e8ad4f3295e5001a7ee72110c178a080d4cb7a3330fccc844f9d9aa6c5d974032d5a06a8c7ef6072f3aef040b3d58c8f7c53860dd11e1918eacae063513a4c20631ce5ba5c364149a9e270f6630812973e199f00d856764467b164fb037d96020ec8df8d9efa01c4db8ab1c06525944bc144ea4c784f60d280df07eb4e06079035e312da3b4c744ec35dc8f67022a5de9db48fb813082d40a7f8ec1db60f512323c39008d07902c5c58511dbe624ad0097f386e506dddd4810b54b9df8a14bd1b50f07349d27b2ee493af70f72b0e0381ac64e7525b0b5a6777779c04a1649f16b968396fb8b6bdddd1907cf282e5edff43fbc03f01a5a4c165fe78b8e45a0df7d0d15cb783b261dc6285308063ea9025484b742298e91fe6ac7d8308851072efa520fb5a3ca4ea63b4173c439bec836789f115be12682406ac81e1e72aad9580ed6af5ad9b221ae5d577b158578ab0eebb4383c79b39f091c5f23343e990f51fb50e7f1c49b1a4fbb2b37b9cecdbf2f85351c942d7ac01f00109182f340e340cedda6b1d2562fdfeb1ace68e50ed5485f43ba65f8b35e9ec5a88285d711ad72443daa4887fd7c05b9ce96c32ed0a472ce9656b671e37448ccf9f40880bd9b61d3325511f8b1d552cabee1fc8e0035e8a8b53e50c735155c14328d3673acb1b094a50d3e7e693e890044499c5c3efc66503b66187653f73708bdf834245b81571cdb24c4a6d2d9d4814dfef84e65e287eb38b633f2e6bb1d89bcdac64ddfaf7582faf5e2a34beb0ddb4ff86bbabcd63a7d110add7139aca93f528e779ca87ce5cd1efc7d33164bba8aaab93e7bab78567ed2642989b8051a0b51f654bedb729b039b0c13c1f26e277c4e9245b5c5b59e4a553e42ea91fd0e90fa282df2d6aa4bedb1ec69e460b500b45f7fefb10e8da34908ab7ff32f837ac7c1a7791489533f2912a77135cc097459d9fb1c157f59b8d9efb54e277295346da79ae43218736c3b81f272de78abe3ad8c86c33079)
  all0 749 (by decide +kernel)

def s444_9 : St := eval% sharedState 0xd0e3f83061c07861c43870a03c78bc1828102041800000c7b060800010c31830400c30610c00401e3040e 0x10000000000000000000400000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_9 : ExclT d444 s444_9 := search_sound d444_right (eval% searchData d444 s444_9 708 0xa20bcbeae6173c433b13264b5a5c7bd9866ad8023b46bfee67ef74ed55b2098639ce485f3b925006847ab9f22db9d9a5cc16aabaa7eb7a798080624839988f126bd549d991ee14985c4e26a251f2c7535c4d556a921457c98950d758e2b72b4c8d73d7ad9b948bcc137cf7c340f2c452d02019d01c593c16af3854fc7589b71989fdaa296306fb9129100bd269a70fc1221bb4475b7a01d09fe7858076948bb0ac83f9537f2887e2d77814932ee0d14bb7d63095623e37488612de5a99d1e74be13267eaa7f6e4614128f693eb233bb95091c3abad1802c69c5b63302b39cf1227379f41a98c478318d6ae1067b77602aae526bdf30bc950a7316c807804dcaf74c2c98be23f2c6a0ce41e717f74195af7cd7eb19cae09743350399ed874fa92621d20df33483a10a5a06edddf4893ee1658a21ec0d07d90e76b76f15b2d0a7198e5f20df042ef2b80a892999b8f124196142b2c1363c0746a96efd2e010e2c4fb6ea340bedb2239e11b8aeaa168058ef85906776a8ee866311cfcbea429c76674868e595601329554980202811353719a1a8c59667a75390275267fb0d3958c6d3a5da653b5ff75f07be83651b1ebc1b452c22c7516171218b46a8e59443fb05abca4daa5cbfa38e80f5515e73776b12e741c8752562c6c7cfa082fe62228cfee379a23c9d5a98aab059708a54ee9d5c44886c005a26618e372f76340a9f152ba03f10bfd58cbf36911615772ef7c89f771a93bb32632086d96b8cbe59c30f5072b5339b5c63d9ad372517bac047abd021dde1f8ef33351aca1e18733ef4ddac3214752132a7921db4055fe1d42aac05e3eeef4b86984067ffc03c0789b4b52f133ff6ec26bf20028b9e8f4d8b6a92b0b2d36ec8e0a6d3e08247c27018cec08ab3be7593935e8ee78f4d73f36739837f5d192086232b35307dfa7f63328aa6f51f49a22fd5ae5ecded0f3f022bb502ceb20a43208b7eaaa59a5d53dab9b8c95321cb2096606873ba8f13c9de23508503c4a48ba20d9d36913185a0d39fdf5fb270e2e8407a1f2def2d971638d4888f73c7a9db32f2c4e072270f4266402527c1cf89274b9d32ed1e4ef5f955c01ad96a2bcf24565655f4c3ab4b7a5a299682d793a1453fcf37786e8f20b8d6b65cd44944520c7bda94b4bb0779aed251eedda3d9c9ac1494393168e942a8b10d65a410004fb2873b0ab04732fc3b3669d56f24b8a36d2c8e799cc237d44ee5f26a6a567a5015b3be29195d57da1cbe57dbdacc10968ce27363a6a573a73c633906c4723e56f5dee5108499ac314ff9636202f23983705da106c2f29fda9c853469b2cd97e03ef52626a2eae3abfb030536d11d6b3debd622ae23be206f11c09bd9d40cdd943e3e5811c80ad0b31946ff68232af6eb0dc4012f22c93080ee23b62a98e5afb9a88dff467a2f6d2fbc1f1fef5c4e0f51b20d9891c0d308e4ea7c09cc7b5bf9845fd8587023dcf05f12d422e759a636a671a2465b13a7187d3fef5462fba95b02ad1fa4031bb50c703936e71b0f8c158cb371ebb5859d60c771)
  (all1 l444_17 (all1 l444_18 (all1 l444_19 (all1 l444_20 (all1 l444_21 (all1 l444_22 all0)))))) 708 (by decide +kernel)
def s444_10 : St := eval% sharedState 0xd0e3f83061c07861c43870a03c78bc1828102041807020c7b060800870c35830400c30800c00401e30000 0x800000400000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_10 : ExclT d444 s444_10 := search_sound d444_right (eval% searchData d444 s444_10 556 0x39ccc23389af9c053c7b7287da5e8ece9bdc598159d98b51d6689cc984be12b979a64dd627120387cc90d65e650a80a852bf151cb2172e7f31b086deb4924430cfaf76025b5a12010e532182aaeab19f884622dbad9ef2b468525b6f5be69533c2df59b20141cc7f4edd4071c4dafcd47069174709cb200936912ecb73c089b9cc8425d9f1fb6cd32bc1c031e3b266beb30030e8433c7b102d2d5f5a3596ff004815033da8145950e2795bd9d84823e902a9d408e67dbb603ea0653d2bf5ff515c2069b041c1ed5cf36098214fd5e6004f2a9ed4b61f1ebb38c476e53adbb334205c88550114e26afd7efaaafe948003fc4ecc159bd3cd792cf3a495fd5ff58b385b6945221578e4909f61e2cc639b155e4d41ee4b991c4eedbfc19ea9b217a599595ee8616177f93ab88296dd66c02b2c78e29d663d7dd2c9e15aea440dc82016742672fea3fcb1d098785a9fb48e13882ce3b32edb87fc86f46820d0359d11cbc0e30c6b8d98a2d1f8255b8bbdce07109a0d98257eb89c221d11de058d5f64aa90f26b33cfee337323942560385c8cb46522a7fd43d82f55031b1ca12f3e4b4eb75be7a67bb490aa34db75ecf296814c58a40ac9c0d6782a1f7da6ce89c6c7a7a6c37f6855d9dde6334740960219c78bdf4bd89428902d3c729b16dddfa7fa18b6b6056cb73dd8e162fe5e51f4c14331b3448a9388f25e8aae439064e57fc68239c01e480fa73bf5ddeca6b94f2a913844ea06dc7d9d861dc6773d36a2100b8e7644820f27987ac899f71e5e4e64e01b7a39c049bc591efb0be65b1e6ff602253645a2a89527a67317422a159f402874f93022e6961a02f6dc5d7792e325f42451fa6cddea3199a7a70499be8988b35744fa55804c66f419f48a4923eb6627d7d8bf69ef3625fac6aedf08c4bdae25cb8e39d734be42aa8ceb153a7e6ae40e3ed5bbb90d8471e259fe45e93867af2d990534baaa10026a10661d934404acc78f1b19c4bb4904df75afe1dffdd3d4865fb6fff654096553f172595246bdcccc678cafbe51c5024814515e6bc534729a764b4c8f0fb51aaa2deb92581fb8b0755d84e94a40ab505af14428fe6d7dd6951153a780e510833732ba46b1ed3a8d32c3a23f33b9809aba33f2cb516e92b1a49859163f6924a4541086aafcb5849d51714d03254962ba3e02386d7d58d17a1d78dcb4a0af8695be58419e9125)
  (all1 l444_13 (all1 l444_14 (all1 l444_15 (all1 l444_16 all0)))) 556 (by decide +kernel)
def s444_11 : St := eval% sharedState 0xd0e3f87061c07861c43870a03c78be183850204180f122c7b060804870c35830602c30e12c00401e3448f 0x400000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_11 : ExclT d444 s444_11 := search_sound d444_right (eval% searchData d444 s444_11 538 0x3c5b6e239781cbc55e2bd1185da4414edc66518cca281b37566f65bd57830f71f7a9abb55badd5205ba5f4592e9d70c84f8ea30b7debb8d71ee90f56279fcb9341653d2379af836b87892ff84ccd3206a6a30203a83e22f86454a0d9a3d3db7435c9917dd5f2265e404443e71ffb834c3e3867d96577bc2a378192ae7f76c1a809fd1f7526c722093bc906bd783a141683912cc55dcf0d6066e94e9c87a96e12c8880a56badd9e41b35e4e41ad3aebea66639b8a9b04fb93d1c53c3c189039d445737d7e29ad68ee7996a987bdb53101cfed60f78dd6158aef2f5f7970deea1f4f577b8459dd1d9347564973d826fd9137f7ad51afc78213d83afe136f4e8c7f55d920c12ae2a875c12d290643f036c8200ae931bcd041ddbd660cbbbd3bec2244531693d91e4c4e18fbc6dc2c9f6dab6eb5adf0720d094d3a74230db558a69e06a1788dd163d63c3a56328e18c5f1ac5d826008a2a93574f79b12d64ac095d9709bc9dfd811677312d19fbfa99a5d4ab63df97dd18c66011a963259eca5ee9e9e3e09275c77ffb2a31e16a29904e95218ddffb084699354b3a32d56def633ae2923a2c4fe7ae6ae24bf387128fd4bfbee82487bacf0378dad296fee8e281c62393b6d04ec419a733ef92a3d78a78bc04d2409957f473fc14b75436027ef0f037b030fa93bed93aecfdde98214f4fd8beeb16aa139fb52998a08361f113c68837c94a3f09d3f53be3f9e9c3719883059fff5f6b386e8279dd20d6dd2ff6e121e97e49f061d28dd59605a451af5776ed16a1a4047ad34a0e0032566ba63985a5ebe309b06de822c95b7c981969d8235353ca4abcbd0a5da7ac3071193b5c070d786b4eecd27a843ac850ad23cce629117d6af34948f587a5d7deab25e5ff87b0c6fb5b9bef5cf694842af8af0c9b4807d166c853cdbad690c9df1e118a8ba347d12f4b2c985190aafa6315ca3a072deff5190dacf06f4a3b1e0a94f29f62b06e9d53eafc61d8c95b3fe2884688c872741eefcba06e83f72932b7)
  (all1 x444_8 (all1 x444_10 (all1 x444_9 all0))) 538 (by decide +kernel)
def s444_12 : St := eval% sharedState 0xd0e3c07061803861c03870a01860b21830400141809020c780e1804870c30070e02430e10420201c3448f 0x20000000000000000000000000000000000000000000400000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_12 : ExclT d444 s444_12 := search_sound d444_right (eval% searchData d444 s444_12 541 0x1025a873f7035e74b1438bce1d7f7ee5a4ee6f7fd8063dfdcb01430638ea79c80d378b2dc7ecb28f90fa60c5cf96288d46d245838c8daa02d4da9bdf7a8a569dc5fe4ad71a9150583f33554ad3f26742c79aaf087b4ae29ee8781671b57a87cbd3fca0b9c76e257489b0cfb95fd866615c0b18e3df36be277083905051ad74f49795f0ac3044e52058c3562a6de19f36f01e56e137a56f5e41b16e2bc11f847d4e3bb14ac7cc1a43afb2f12ec0a5f5a18ad8ccc26bc74bac3297166cae97e4127898947191cf76d2fe3241682cda3fbae2513d1ec7747be448da2b0ec6b1d5e7c4bf6220c2c66073e8b40c4711ce9d63f42d474d0551fd80f0373d247ce30d7171f39e2418cce54934ff42e6c68f809ec212f42dcd7f6a19b55e23306470044fdfd043bc57e4f8d45092ad114bed29b53e3cbe1345f1bc5b7fc3e2cecfa057105839092cd709927b2a50854142965ef372705fb44dd2cdac0911045ef5d4314be7ea38980a2b2c5d32faf81172534660b51775a428f455da6c7163292b579833e95a38251e650a9bbc5ecfa8c737d095ab50a8bb7bfee4b8001f2cd503df2c9b52aa9b4b8b452139f6aaecd5a8863eba7ae20ea5942ff4aafd5b415a30e52a4850408ebbd8f64a68116ac44995804c84a8325b6558e28436805248cdd7e7ec225375d829d5c9fd4e7d0a7ccea48401869903d9b99ddc09c9a9ab083bc524b3ec29266f729f0276895432138b70d321113353156befd6fcca33ce8e7803cfc4f615c17e55487331f6741e17d4de23fda5c16afcdb5a07e1b8c0c97b60a735ff9b920d12b1cefa527053227c3ad3e333952945f7659651f729cb1b23da730ba833327dc0af63ed6971e09469086dec5f286a3def5e47f721e7d9cdb197b5ab673cdb196782c9b4bedaf019a80db1e8b38323040d300521f424f87c8f28518fbde1955f867d0725cf90b355163b324fe211a175d39e2d6bd394421bb61b66067f8b3ee4fc97d8475f28030b83d6852e091f5dc90cb529c94bc5a18e5119ab7a64a02fa04801b24dd88d86a53db4f215bed2a15211a0ef84c6e5c550387d45d6d70d26b0fee5e451bf03b2cb7a4d29bbe07bc4123f1542758e3b9611760f307a8d)
  (all1 l444_24 (all1 l444_25 all0)) 541 (by decide +kernel)
def s444_13 : St := eval% sharedState 0xd0e3f07061803861c43870801860bc1838500141800000c780e1800010c30070e02c30610420201e3040e 0x10000000000000000400000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_13 : ExclT d444 s444_13 := search_sound d444_right (eval% searchData d444 s444_13 511 0x1fb42be95eebf75a681d157c6b9e00ffd0d7b4797a4116b4d43b82c3bbaf07b6a23b3a74a3f25cedff51d06470f64c0e0dc87c0e4717ce2c18dbcea3fa2b32c70592d0b3014aab1825d20e7a76cc721a9068d4c322b9aaa8e3040433e9e30e79b7b33ecae4b90f953be7786b95a04b70a8ad0945e564cebd14c7301b95db4e9257913aaad2fa0b220416ed7c198c814ebf87b1356d356f384c92133eebb7f3dab7170a44954a6a12513b82eb813a79d3722b190e1651b59dbcd5c35d8bb9b08c84bb8bc767fb4ff5d93de6c80b1c161f2b7c618e5836957f8995d6198478794d9a67a28aac4e9b468f1c3709fa861d0a8c082890cec12b8395a1043064713345b4bcd45a47dad3bf28ad184f6e334b69d2f5a89aa12bd4a62ad173039fa7b524b4c94e5e047cc7768d6e464a82bcfd71baa9beed56e41940e3fa2664334c60901a0f56eca2affd3fdd48914d672643b683a5b96a35fd76d489b72fd0e62b908a1caa50e58b3c045add677977108e3e9f5cb333d131a3745d747d579d56f0a9b42f0863b517a6ebc05afd6af6bfa14b85d5e0d19bb3f284d0b06ef3b812ef476faf9b7d66bf52ac17188ce9be71f5f6cd8fc960b6351cf022a5b9fe58274aab15824e23296b6b8769546089f18cc7cf4aaa7c742da72eaaba205802627b8f38c289efedd5222bb46b7d7c3762dfd4113e506c9a591c0fbde552f5bf195d11b04ff1e7bb8e36b22851180ce2bd99cbcdd91b15a4c1e358d62cca0b6bf54a7583f8dd721400d44ca8ddc918cf6f6d70522d5d0a5ce963d4c677c793f5d6d25c9ba63ed76c100fc141ac3e779a81b8398b9a60264aad940a02280830168897c244ed1e9e10539e64c1afe666954a644730ec0cbb506330b898d172a226b763b5d54978fb879d7a4a6c08aa66ef7686c7658f209a3adac9930adf42a6fb66fd4820f9a3523e66f635148870bf6cccabb7c69c22b03062a79fd6cf785da80b1976b45ca07c6b6d34fd1e6f46df85bebc0067f101256560529d5b98a1e8de7cb36e8dda069cb335401c4484c36c1af7efb05c1b367ef609b4b9ab40f2b976ade0f37a711c753d185f134d13b5191253f9ca638953051d7a11c9bc92cf55b54101a394c4fc7397f07cca63a9a20aa4b6818181b51f153f7f55307c0e7446d523205db32469)
  (all1 l444_28 (all1 l444_29 all0)) 511 (by decide +kernel)
def s444_14 : St := eval% sharedState 0xd0e3f07061807861c43870a01860bc1838500141809020c780e1804870c30070e02c30e10420201e3448f 0x400000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_14 : ExclT d444 s444_14 := search_sound d444_right (eval% searchData d444 s444_14 769 0x612516af02e00d953a283d68a98a87e7b7646b1d2730fc5a8b1fa0a017ebde79f0ccbc3aa011d6a1823027f19c393ea557eff31c78b6911122e8f8ec61f1e071f50363805ea99bc717ea0f7248fea0eb4ec8e40f44961048bccdbcaf869e9cdcefefc7e1acc54b5f2a62566eaddb84dddc81133d40fdb73a6e1de1589c6031f593b22184ef6f7cabd29d6d668c916f5275eae169d089f9b7681088a408d703af5beaa421c7e7d26362ecbd4613e3fe6bcd45ca95b35372217e3cbcbc4c52094b5afb35c361203b675e1d0c7f7b5bc29b07f785595e69af3e8f72aaabf40e8622f9a397bbce04d66358d1c1f5525e3c3c69dbcea962930ae3a5f49f41f9336c038e8af4022acc8582a0d516b8f06f24b346461f97873134e29b542deec33478a82d893c1c09e039f6e7a8b023049db449d66e4c048159ccaaab5ce342ea3320a847a90966ef2db46c3abd2abd187bb13122eb64fb236234cfba112b4d228da202bd7f915aef94fc5e618ac5fc70e0395e2cb2e1630d0093a5e5f0d49bd288c515ec289b7e22f88820ec06e464b6d9bad44100ded56e1d13da26efb2e962899c2e1eed20c59b6d924e800e2bfe98bbb192a143ce2a48cbeff6f7dfd06245e636cb9c70e3d2fba25958e3a4e2fec8a3d5d6cbc264973a805a70d53b9da48b8a59babaa9b454b8facbdfa8185894efc62371a94e8dff789341c20df16f57579301a762a61fb906e8d3301dc3987e66308e34211fa6efb37e0f5be2b9779ee90bc93795afbebab14228f1bf877065082a1788034980c6c4a3bb89cb4a355a408c5d2bb0e1a140855cab692ce5c7dcb64134732d73fdff7e8dae5b0f2ec22783162cf9c3a84fa87e91fa043b60d911fe3b173ba03b448e28cec371100c5c75af1c2c911152d907976386e2b27b64d8e33cadb4dfebaa84df9cddd7c2bcba86191f5244ca92998fc3b7ddf133dda21fd5535f760371b129eb0e927432203fa60d81249cdd6beee1c69b81b37d94a4ba89f5da573602231aca4e199f53d928c29651f9e1ba6009217b3b986631d224a7f468bea37f7c877793500a699b7fff873a71d3bdbf7a6a58e03823479c09ea374ac6be258b262d6c2fcd41148d58c95e19f55b268fbbb00b9ee619e3bea9252419fa822169aecaa437f0a038ab13cf1e771e3ae4bc6073df3b22b7b0d865dc6a112812b7a560d45c2380fd419cebeea65d1a0eb3eb513dc38f4a1cda4672456cf68562eb497e2f1ebeb19ad3e8a47e0eeb7a9eb4e7495cb997b7357e07a6ce8681b0a57c624b8055610cd64a1e16d0a1a766b8b38d9100875349b9820d9d21dd8523a626fcf33fc8ad81dff452b4878d5e51555f361ea72ce1b9b04e232ca925385dc5b40008fc3a72eaad21a52be3b4bf19f7f2a803c85cd9ab77383b76a40d05023ba0c2429452881280e1147ffb1a3744ad8f4039aa97a95c139d90acf4ba5381fa4ca6e49c2e68588d51c44a859128ecaa5c960935c38a46d6b702b37d07aacdd6a629aa444fb398aaec5e61cf6a0518cad6c52b7f6baeaefe02f986bd02a49154215bd297515983987c42b44130720c7)
  (all1 l444_26 (all1 l444_27 (all1 x444_13 (all1 l444_30 all0)))) 769 (by decide +kernel)

def s444_15 : St := eval% sharedState 0xd0e3f07061807861c43870a01878be183850014180f122c780e1804870c34070e02c30e12420201e3448f 0x400000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_15 : ExclT d444 s444_15 := search_sound d444_right (eval% searchData d444 s444_15 440 0x12e727eda20dfa5c0214806c9916772af8d61fa686cb12f91d546d413991c9689a31f28b72ab57935977b014bf61ba33288c5d91664b9583c50069c471c3432670eb33b8b1c1c110811c98e4dae3dbaf90059b41505be34916b18c6aee5e403082eff3c2d9755ef2d1b1576765f04dfd60e8bb29359b5f86508e8fe7a2a167ca169d354c22b8c49ef76f69a2b222ccc36178b80d0d8f37f234384fa9695f245b3bed93f5b2623f0af430092c1a007b186bb8c27b2cc399c8079fa6a0b6b9d6e43c8c0b5318f1e3197954b127fb0a4618771b75b40ea871b83ec89d5271e7bbc7e32c5b483fc85c327377b76b3b0fc435d3942756bcaa60b5e6cb0f762398be9b81f6af7d5f88f530d89c99e6c24a80dcee6b49b2c2e8d0acfdf1da273d365cd970209975d540a275ee5f25311e121ee9eb20ae62ef4b59bb82a51d95dcbb49cc629622d6f9e7b0e1e2cc7b7a8aa123b8cffa7ade50ce1d3646d92b6118c1be0e633707b7fe4ec883dab6ab11f1dde87cfe64c31fb808d4db0fb4bb17ff6707abd18da4843cae43c3a0dca2d9261569c8c9f2b2366e883de050a01151872386ac412af23fdb76fca5a91b36d497177cdbf87404d5f70389ba1e271f98f2b3c66a7275773ad2ecaefd373d44aa31e5214e7ff2162f42a397908aebbe5ad442d81eb9832e50082c5cf1827104272a530330c7f9cc6c47d6a6f0f1e185cf7147fbc7a43c70500136e2138db7fe47afc48a2d0e3baeaacd6c495d3a1bc35009e3d933018d6208a077b5d58cc3413689bdeae9e9398ec385f725988cc16ec02427adcc8165f30d67f09ce4424baf5eb0444322d05fc5731a3b4d109378f77438c5d7b70cfe1fb7bbc930ec98f73e1688b1239983d5280e12e0d75cb69a4058ba709e26b8c2d459b14c5d896d7b68a66045963371ae4c677f175a3a29f24317aef036ffd53e01ef428b394c3f7b8e2611b10145baacc1927)
  (all1 l444_23 (all1 x444_12 (all1 x444_14 all0))) 440 (by decide +kernel)
def s444_16 : St := eval% sharedState 0x1041107061807841843870801860861838100041800020c7b041800870c31840000820801800000830000 0x40000000000000000000000000000000000000000000000000000000000040000800800000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_16 : ExclT d444 s444_16 := search_sound d444_right (eval% searchData d444 s444_16 456 0x1515ca476e8cf9c3bb0f6d64c4b60ef3ff5db181d08c0c65f34c2738c8a9e5ec15b186755a7c5b19d74a83abdb939142ebbb4c99b0de2db45b432605e399684312f77c38cacd56e9179265070478677b6157bb8088ee40caabd7be72c4a36eca700b30788f807cafd75c194c6fed5823a09a7cb48482cbca67e4f83df01ec8f744e10012013b152d8daefb5319b56189ee3f3c4756ed8a50f599a54c14b65f32136487e14743592d436e0ba71597e842c9d3e7cab101c99bcf2f9ad12a5ebf1f36498d378482e203d466865c8c66cd9dfd67c61d54415e5c14ee1d3e7552f8d64c02de6f2648eabf8b2b226fa1efc168ef798e3e83b3758e717ee913a90db95070a9ef9b0fb792889858e90c68402d9c719b46734c80d1d1e6d815c9b2a516690beb5e374d5e52a4b1254ef0efc7953bc69bd941e9396521b037aa7acd714d98d996ad98f112a6b02b2a936214d7f37e3ac1aa003399277f13892de529cec72eeba1ae3af9d2948ab6432f731def46768473b735286ec91a65404e6686d8160a989789736929b11b56ee0870bec33a51bc34fb884b0f22b926569c1e5513c76160b7cb1f585d21262351f944d009e3132ab789315a9267f276efcc767a8ba39438feede142145d4fa8d9c367e9c41fc645fa1e9dcb23bdb6eaf014482c17d6df46e17aba17de563eb9856ebf8736b327f66e9747a2cffcd3218adde36395151317a82acfb95e9223d493d15d5680bf54e2f2de336b914e27a2ddeb018fce9bd69b45ed9ad50d6919bc99e0a271e54168948a2d6afd460435a294c37083bcb3a0933956b557bd0b8b560d66e737133aa46daa1691f0d554f6062604c2ce8c26cf8c96cf413ef7fad6e611255f0ef1ca4641f7d50449369927e1f2b3e6b81ac815e73dfe259b2b14d0c80ecaf2d838e68b2c05fb296de75dbe8a2ed2a5c8dce8d722fd81b432db773324d756f09eb4c65b87ef264ecb83f2dbc0ea3c25196176701f7bdae9ac3753b65371a1f75d873e87024f99bbf76c33cb2a1ce936a460a680d1c769cf608cd7af1daf8173a0d051e26a651a4b1a4efff13ef9d34d26c39a7ebc2543b1c9efe895117c1d57987a096f80d949051093e1980b51e1808439721884306b57879e6fc2dd7f46e153ca41904ae0f15ca11aae23172c30b0e7d826b19a04748c1d55e04966d77eb24a4035bf16ea52accf2bd16fd3dfe7e6fd16ef5be)
  (all1 l444_31 (all1 l444_32 (all1 l444_33 (all1 l444_34 (all1 l444_35 (all1 l444_36 all0)))))) 456 (by decide +kernel)
def s444_17 : St := eval% sharedState 0x1021907061801821c43870800820861038100041801020c7b061800870c31840000820c11800000830408 0x20000000000000000000000000000000000040000800000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_17 : ExclT d444 s444_17 := search_sound d444_right (eval% searchData d444 s444_17 506 0x6a53379565f98644ab92294081a315d9db8d7bcb886d9d66568b865c17a5b06135c87cfdef0b3c7a583b8733733d6285fe71195060c18843b7b5501cd5426d427c1dcab1e40a7e4f1f7a25de819cd727596a9c8823740999a67d6278f88b67c6cd947a6e70e9435ffd6ab9c325114dbc6c72b8b0ea48d57db54585d9104be68a503216a807de0d0bfcc2d2f7667cf6471a83b14becfa31a91f0094679bbf5365cf02dbd3e2ee3477445ec3627ed141c125c29bde2ff67583b1e26dc8c6ef446279b483d306d343795cfb7a5d76ea40a97d33a5a55b6c605c83a725ea7dd2a438e36867c0751b8481484ac34956285001b1c7c226f0757bb871da50a8d17e45acfd8d54a22a2b44df11a6713a9363b20b0771bd05b059477635c5fc0785372481673322b2f8bfe44c7652e8d5c581d8cf081704b2a2aa0ff0433defb77b740c97ea97853f9ac29b025664e2ee78fe153babe8b5b219392ad727681c1abf9a93d468a315f8aa779b0bb5f3a811c9082153be1f72ad32686f414d7300bf2a2df2239dc2af805428df31c744d61bee529a5220a56672e10c9508ca329640f9571633c8cb4c948945738e055b3e6ff9f8af06b227e1cee50bccce0da5b33b5082b37378c8d31d65262af003510bb9538fa8c7a46dbd5c6e1c65ee02a1580263aecca25e5edeb17b8e448c94919385f39c44f79e851b145dc441112debd7be3171efdf4a8d1024c9c92b8c7ef37493c5b523f375a085a8d53e9754ae989b9d02b9c4b005f879f197a4cc19009a358d1de37a8058607c61375d98a50eb055eb4aa712087ace5a7582c3b4c9a4c203a203e6e196c8efbae02215d36c671161e551881783b576991bc8e894b4c3abbc6f03403771c5518f2d0387c3bbb68a5cbde437ae5f5cc043a263869efb662784d2123bba30618fae3bd019527bc4bd2663918f6a9ade738466493d6db4e21432be89d0df6e9386f333b694a97bf2c90df64c8e5919e6d915309eca160f77290b4b0f0a4a393719b33ba4843213025f3562c32b80a42bbbf40cfb86b8a8923bf2cf81c47bd84f1a9c4486a0622f7c1ce9ff867df67677ec9d77fcf0864391c4de8b72979ab9eea305fcaac25505e0d990c1cd2e6d3aa64ec0cad293683ecfb34e1545466ebb35e82812cbc83ed611282a4bf3fec2dd2101f2a2b33faf9a371b0f289daa44451cb0356ba17)
  (all1 l444_41 (all1 l444_42 all0)) 506 (by decide +kernel)
def s444_18 : St := eval% sharedState 0x50a1801061807861c40870801870a20820000041801020c7b061800870c31840000820c11800000830408 0x800000000000000000000000000000040000800000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_18 : ExclT d444 s444_18 := search_sound d444_right (eval% searchData d444 s444_18 575 0x217751503d2f8a62c32af3ff9d0064fb0aab7f3b337b07d3acbc35b72d8a068415830011902960cd2e0704823b82c2a8a884901f004f19628181a9cfb4e7001ef0cd99ce5204eb313320073ff56946c73cb770dff890341750e986186fa2918abac1e04b4ecc6a06b19e35507422a7ea2ad6b0688bd1394a75d52d802cd35ac3b692a65ccc65a48d75287980f9192284b22304751d728942673e2dba715d855ce3fbffcd11127d3993e0022ee7f636f726cedd22aeca00d683423de9b8c5f75cf2b44a3cf9183f78d0418ecbc72a88db26c5638e893c5205a9861f41f14aba150728d905565a6e58482461c59bdeb9b78824dde7d90983f0250f50dab0e9f5475af70235c81a9e386b02584a77abcc37189723634eb2d841c051cce08b1a757d4881d303a1905cf3247d63db98252725e74b0146240e26d8035ed70e92fd80dfff688da657a1bf0c0ad2a106e40b8a6aa529ae9ade0c6183202d5e94221f473af17c32159c4a9a43c42cabe92017bf9cdf0776bbda0cf98e630e22b3d73b4dfed22f5609ce1b2a9fba00ecee61e713b8d49434d104df5b694c932e697d88cd0591961fe5085178b1a39736505bcb736697c8b4436c3d7db1d5357a00307501cc7f83b71683023ae74ed607c223ff5d5c0435239c237c15de8e46775c7aa4219ad949c81377cff25a9fd8d3a7f92236353eb57a9e6c7373ca05480f8b34f7509aa9788f68a1f44ab4a61fc2866587a04d8f5191bfadaaa8491f57477f977790690426adf96700ee25dcf171da2be736b5da9415877a95cdf69fd9260fda24be3b93aa938047d3cb3d95ebd5f42117e6bc51240235e98268ebd8c3a82d9e034572ee8f0890efbd7f40ecb2a7f7356d81c97a2e709a6cc09228275631598bd173ff0a1299b93ab8ceeed5b4f3ddc5cc30b8ca09be400eefade3efe28c389b711d9fe73dcdc162f2f103e74cac3e66cf225188b9a1080151d480363158df1f6e865d82a272abbaf0964a6f529f78b8cb1f32c07d9e0d8c60c178f0b8c14ef773df4aba8fd741c9d807d6311cef01bbaf82ef28950defddbb1f2e6c1d6f2feea4c15e6d624f18c49b44df072b0ed8b58e1608882498509b2548d638296d0ad7369e6d6992b5b2fa4a83396e757a8c02af38036c791816f33698d5a3c583305f2910e3ec1b5fba4b79a09bce340598fec7007701191be9daa56d750a1e6b60161c5da5427c83845fd7b7ea016552127ff4a4b7bf77b071c1ecf3f62defe68b53a35f078860f8bf41c13fd0363e43c953c21a9e1df1a62069059e64fe9a40f07ffa77bbdf8a24822d4d97382c67ecf68b5f37ce39a6415a3242d5b4ee2575cace916425a764a7c152261700a0bad9a58ea7eb3e9)
  (all1 l444_39 (all1 l444_40 all0)) 575 (by decide +kernel)
def s444_19 : St := eval% sharedState 0x50e1803060803861c01830800870a21830000041801020c1b061800830411840000430e11800000c34488 0x800000020000000000000000000000000000010040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_19 : ExclT d444 s444_19 := search_sound d444_right (eval% searchData d444 s444_19 620 0x116179d173b4205d15633f0646db6c9fc4e5c17c3952bb894847622b7da00f5c3dcf4510cdb4c8ef91e31a7ddd76b87a57e9da7c862e8feee3e11c4e256c2152698c8f222a6fd3c31b23b9b85fe863eba46288250c9711089cda5f98eef4bf6ea3bfca00f2dc6600d7e9036f6a581388d827da5b67958b34e7732997b2f7def1c0a38486b1d610ce93c6f2bf9c0b49b3701c2cc1a1450039f941b874fa7b1729a376c511dd95b4f60a9343e4ff43fa1cd036ff28e301239adfd612fcfda182fb6dd62e331934a858a5df0987bc1f7a2b34608e319ad03853448c2c5b70d488f2a020e0245b1093152d34fbee78c069c4514eb6520f64c9e049badc3eef09deb6ead8050ba00752991dbab54242eaf06da20e814b340782d088bfb7d27eb4c069debd9e3864d8afb704777850c25e5e75d19a11e065394183127aa7506bdc138e20e10c3197690bc85cafdee2f161a64fc9109ee350490950a7f0fa8a600176d07961dc1b15a07ce55df7b6b05f4cd6345fc73238a07f68644710361043545cd474ee86eac76396d0f1ae37265fd81857c0a529bcfde0ecf7c9cf06b7663cf82fbbe4ed38fadfbef18205413a86042c3b91587e430b2c549ea7d922bd853d24e296aed48d5931bfb58a58f78aef4f60f36b608d3372238552a89dacf76f85fc03de888cd6473e5544c3bed4ddcb56d2597be161d71e0fd8a544be7c27e8081846eb3ec76f1a5e8269f6ce4f8c2d552fbff5bdc162ed7ef15580b7a67cc59ea5dc8f86e767fb1eafcd37c86301ce8d0d42e4451b0bb87d55e8d8e11ce86e062582d1958fc040b28ad86df85f269cf8846c3054c8848efdb84d7ef84c1719ff3575084e50031fb1300d80e665152dd97aefb1345a144e06dcc548a8c70c44de4c641079146eccd7c1fe55abf45033c0a5f30b2967f9c37589b11f1de35865ab710fe31e525fbbfd7a888227190dc60a687df05da1c5efe055287b7521def46713074b48d7f0b81d2af98bf5d2fc34c86de6f8478ab967d654074d062222eb9cf6bf8ee2672b7f3ef9ad256f37c9150d46cf3a957c6b82757d34e9643b82cfaecb112ecac92fadcdcdc5f0c009275b044dc35e0d3d40fe87cc797bdb0c6671f9ea52b1b614971e623b85de5608738c34f30c6e96659ab4d71f1d23ffc1d5d89aa9cfddab4d474fc9d969f213a219c2b0938b04098dee284c8018d3a7f52ff966b5c4e647e15366719e54f3139f6a283b7b64cc8b4538273d90aabd4481a462510784ed2922b4badac758119396cbe4db8e60c2192c9c37040b48c646955dcf44f40bfe89bd59b0cdff16bcd6d559cb6b578373a6478eff1e7f75534faa038f0fe5e33f656e36af5)
  (all1 l444_48 (all1 l444_49 (all1 l444_50 (all1 l444_51 (all1 l444_52 all0))))) 620 (by decide +kernel)
def s444_20 : St := eval% sharedState 0x50e1803060803861c01830801870a21830000041801020c1b061800830411840000430e11800000c34488 0x800000020000000000000000000000000000010040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_20 : ExclT d444 s444_20 := search_sound d444_right (eval% searchData d444 s444_20 464 0x1c89a6d3b173b5888fa221abebe495f0a503842aa64c5aa06bc3c1cf8031222a2601a8ee6b7c175101c001b722b29389c38ff06bb85bdb1c2e2bf0f9d63a95f9e81798087fd14d1e7cbf444d2268994664e35accedb671b627cd8dae94e3c1ccabdaf0ac725665a8f6b3805bccc4c463bd368f06862f7fd6bb500cdc48c535e54375e8d8b6be89d6b95bbf2af9f1ed20879ff9a16f18c9a7896fd1e3ed6810b076058ca2dd5403d27e10138944a7d8f61305b7f262408e922f4044bcf069b78e7acc0a8f79e7d22b329ab0a95f807da2f089f77b4728566c02e607077c87f45ebb5a278977de7fd42032a4bd6f210a3a98f1b4d077af50438bbf98f9eae803b00df697146709d3971ecde778e8e1363ab252142bfbcff8c71356887f9593e4601a9aa3d7775e379717d7b5e6303738b059c66737bff93c556175011ec17078e38c813ee83da8dab9d06d32c9b994400474e42ccf2f0d0c049bd62b847b042f5645140d59c4ced2929971f6cc86ab6cd6d3018fa8e0817c2ff508183d9cbff4262df674c22071d463d13f498130d141b4a4ab6ba1f741d00c4f65392d5b35bc822605eaad31fccba57748b77e297bad48d111f22b57b4306e8dd8386e6aabd0c338e49c69e629d688efafef425f22b43f08d305105e4f3e9b36f95cb365bc4a2dff660bcf5caaa71c697cc127d1f43f9773d9fb2bd501699517a4905db53354aac97d70416478de60d45a5276cda943bf5a080ca1115a990c785685df2de0d874e75ab2894b8acbf6ba210141adf6360242b749059913796a5718b5af5c65c5accb0e7a925ee05eca486feee734013dc570b6cf5f3224706463a5c4e8a425974831d02ab2a5097c7db19946e46666bfdf46cd2bfca51f18a0b98d41574ce7be70c7db409a951e0b8dc9f21b27c71b3d641f28212ae3474330f5adee8db045d483c112688637165f3fa873d3e36797a7e22aca634c2110f34fd2bf987ad0ca90464da929b5841bb3e73bfe117b7dba821c5dc4afbfab4d71529b58c6ca91fbd266e743f72d4a5c69f1786c11d3004faf3fef8bd37ca0e45be8f6196f5c33bf3446ee7fe9492425983d9d43d56a07948000f6a2cd24a7935)
  (all1 l444_47 (all1 x444_19 all0)) 464 (by decide +kernel)

def s444_21 : St := eval% sharedState 0x1041007061803841843870801840841838100041801020c19041000830411840000430e11800000e34488 0x40000000000000000000000000000000000000000000000040000000010040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_21 : ExclT d444 s444_21 := search_sound d444_right (eval% searchData d444 s444_21 618 0xd802f23d1fa56cb403fc12a5c47b2d7f832612b5899e5b04263bb28dbcb96210fe45c19d10e68481543a133c395d714abb8425a02ff752614973945e37610b1547fa1142092f99add469cdac60588a101da3e8ee59aaef72c947cfe0bdc529b205d80fe273b1dc2aadc42f3944ad2ca0e35f8b39505912fddf17d61cc55135b410971d63fac205b1dbd33817a8b02a8b1ae850b15081a8bb58940d405a7a584b4f3ee67e9b8b1d99f635099e36817c429328a96fb783b5d472712dc6453684482a79c84ca9dc61c63db3f9d20e8268df1e9901dc245a731fd9abcab9c7938a76ce407bd09dfb63fcb62f87e7e8cf6593235fcf51d670fedcc7185955cfabc4b8325e443a964dffb958494d8c5d03ed692fc794fad532ab463c13b942bce1e30673246ea4cc610acef2cf9356a575ddcde044a68a1f86036cccb3aa0181720313bd7e06b8e6631a168777ffc1abfa676bfc752df69152c3f1f653f0ba10c2ab6afc2b811f5ea74ef867987e746d432198cb279b5936cb154408b2849ffe735a12ac67d87368106ee31fb9dae9496259c7f79a113082814566f3c681606babea4ab7d2dadfdebd0765d1deb2f13aa930aa0c3e718f620d3e2d821a1588911b13b59dc4fced6c73025f425ac5e06fb7fdc0f9a2710041dfe79a7720b1d105d56a82845083bdd68ba99b760cbf81f117540a8a34826e80fef6209a5fcfef042ed4f0a61a3a57f8e61ddcce38ee67680155dbe13c9c81a2a8ebc4b125af0af4e085765f4749c8adc1730731c73b9ddb1534f3eef9901ab90c0dc9b071c7a79ad6b607a35cf181ab4f3f3ebe06da80c547dc01f0affe802025eb256d0cf430adf43b7d99fe75420df1dd32eba87444906f0c0920a434df68fdc154550f89fc2035656e05f1d2b7bc0cda9e1ecfd83031a36ca02447d64af4fdb4e396658680b1ffab26d5656e5f99b7316108cb6959ec21fd54e95859fed2a5b48b072514ff3bc0eeab16433c3430d9bf7870e896281a98569c24a6cd62767dfa4d845ac99f6a00abd32317c8c7f66b63b45c55da78d7e7494b75aa2642716e0648723dccedde8b3d91513a76bd7af7176ce5e2a4ed618c57880e3d1d54f2ae1c86455860c4fe005a33a8eaf5f43934591b0d9798465ce55072af555371ab8c37199f97138c79b723642fddf09680d4364934828bc001cb402aa362da390aead4b3f0735d74dcf9cc75a435248984988f1eb9429624014cf4824a8a822c80b98f235c42a6d4f72b4fd59998c62cdeb35fa6e02a4a900e6f89993f20246f28fbecceb39f579fae3222655d63267c002f9934a6bc26787cae3670829ab38458e8daca996be8be6d06db3f30ca6ac303c2334a8b74bde8a72051a30c4867ae0f715601bf1771d483c6ba272fe2fcb92fbe619cc7622aaa5bedd5477cddc3ed4189b9ad98645418b20f69b830b26d7644627af792935d3539de4ff01f6b9e89c16ce612a3d89)
  (all1 l444_55 (all1 l444_56 (all1 l444_57 (all1 l444_58 all0)))) 618 (by decide +kernel)
def s444_22 : St := eval% sharedState 0x50a1803061003861c43870001850a41838000041801020c1b041800830411840000430e11800000e34488 0x1000000000000000000000000000000000000000000000000010040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_22 : ExclT d444 s444_22 := search_sound d444_right (eval% searchData d444 s444_22 474 0x911fb7c7683d2c22224fa7f4ec3eae604b9d90cddf7138e51d0ae95a5ef7ddb87590bb3e9b83a45c61509629d9d3720b9c6279eafb286fe32599d5031052c5041b6a04427412f70bf2777c62c1493d38a724113f02423a7e9bd5d3537410d1cae180d85da858565eeb16ae1dcf3b1bc640ec1506d2f485b53f2bc2b604f1ed8a6686697d01ed0d58bef2d54260de17ade5d08c42a22334dc4ea87c56d7b677398178770a94df04f6d25768b311ba79dcb34e615ad218c5d721e45a6e7dfed44d1d12ee07736690869b63b9f6974cb4f831ddd83d3e0ebc804c6925a3b701586920d9645903d47187e42b4dd1c1a35c71bd6b3a64f59ac445dd8ebf6b888b7435c03e5bef341b86b444f2596b83238cd868f2b6429bd9b8aafad0cb5de876d45f6a3f8ea54f344dac4a7e5d68c99d538d392c17bcffe0f29e86d04472140a96638dd9fd00f0e554abaf888f0c36e79ed37e40a6db0958a903829de7092992749c41afe77ca92971c5371cb9834afc7f928da6424f00f474a97c9d6dc924cc5a275bd55aaed0723de9b2aaaf36145f7e0e0b0fa75c1bbe2f76e9b43d9d5fc1b568df8bf90bec7f9b2003a535b881e151fc160d3e5b9efe02e9e152b6dba1c84cf8854c7112004b14a77aa54a99674d2fc35d28ab7c58ee0b40f2d68c4555c558925a9599d4d7411379cd15618eb47cbc427a7f22c8c38981ee8c6826a568e7119067629ab56364f164c47bd3c9bff528fb2afbee39a547a75d31b31f18f85b6c5aa6d90ccfec3ea200d9fb27056459d74528c38922cfba06bcdf02bb44a6f32d5201012ea77d4a71e88b1e283d63776d813ba425b79f214c88c20cd72dc3f2e2f199563be79cc0933c063b0c1aa861379cc843cc28de2ac413af4e5a2dfd373fa133248bbad00ee232c599943bfcf8898fbb5585b0f81fe6bf2709f5736b98bfbc3d97aff417fcfc0d53a0a3a9555148602dbecb340bb618c8d66890827cf924c2b16eb857a430d5b6b024a550b3b7d5bcdcb9b67a6eeb982bac42f1f2e8e6073a68c86faef103df2f8361d5e3a1c205e5defe035531b245c1158f7e81ac78ac9e32495a75f038ac578d6b29d970054259)
  all0 474 (by decide +kernel)
def s444_23 : St := eval% sharedState 0x1061807061801821c43870800820841838100041801020c1b061800830411840000430e11800000e34488 0x20000000000000000000000000000000010040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_23 : ExclT d444 s444_23 := search_sound d444_right (eval% searchData d444 s444_23 540 0x855fe306fff0377372da7efae7084c1e889d36efc99a1583ee5fa9f48ac1af17b8f10012cea142adbc46ec773e7b01cc72ffec184f04c75e33285ca8d6a7a3cf16571d32a9a25912787d0f3a3db39f581a1d2e80b313d003b88b943bdb472b0297b6e32a90246c0f2fadd2078d2302e0b38db21b217a562bdcb8e0484b05905271eedb24f0fcd3daca5eb2332aaa63ae54c093550651129ad0a372213f6a182185f19d87ee058280bc405f4745f4817ffaf9056117325ca197b0843bbacbeecdd297f6f1528b53faeea4de941068ae188e5fd6d265d525f49e204e8ee48e310bd3e4392e66c3ad2a35aa571df65e9778d4431a7f3d33f246b072c90a2dbdbcf1d46ad6bd2323da7fd3df5e13e065d15a69a7305c343f171aa1caf8a378c607b845a170cc31b792a5de65f48a6433e785781930ca80df56eeaa1cb4698467f55ac206aaec41f9b2b40c35613ecc98a51dbb0cda70d35705b0d24d0b0eba5eb3e1cf82b033fa67b5fc5d9af3db4be3110f3240e9b137e0580806809449769a0460b2f7acf6de946184f02311fdec5d02c9dbd8047c2b6c3612b9a3dbd4c3c56b99d08bddb2036cf676ac76f39c6957927a502fbab3802e6c587c2dd4eab97f663ad18d500c6687a108539ee81d2294e91ccc744940c90766fbdc8a20bb4afb96d24f71bd42ffad827747b40dc716c43669def6c7e725b7426c6077abf1505ec58ddf15500be28e08796cbc36abf44b13664f1a210a6336e2efd89a550d750496fd033a2161ad2917cc77e862a138674e3931c4268d96bad50cab0a8d66b89237a14b11572fbafe43612beef425d1e61d653ea3d4c026167c2c24bc7928f2321fe8c5f9cd680f544da2b79cc8ac0a36a4753e2a58bb69d95196a70a3aaddfc9f2e9d723793196cbfc707a2affb36f85dd64943e93adf01ef733da2f85de3d35c53b3d5e4e4414139e908b0bdd139fb021283ed262095fecb4a4becd53f9d401a47ff7a5bd326eb817b45fc4917385829931eea7336f7bca483ec83fcaf48307fc7c6e6d8a9b9b909fd52c9d730133839e9d181a5cb67cea04b836713b8b454856229b73487149b415a1bc7d6999b724f4d5a0523a17270564c1bbd7011b7d055991241b0f90bdf6fc013dd727a0b608a44a735f386358008ff4e264a4a5b15f574c62cc22fc16d6b307d96e58d23225c817fe2b1842b015ba97c018d6ced4c04b68451c0d660cf130808e9f1325361849b8a37ebd5fd3b76f697c83f41d0f69300238ffe801ab6088c3d333a44266d90eb0d534dfda2e602e73107d6edf62f3d4d005)
  (all1 l444_53 (all1 l444_54 all0)) 540 (by decide +kernel)
def s444_24 : St := eval% sharedState 0x50e1807061803861c43870801870a41838100041801020c1b061800830411840000430e11800000e34488 0x10040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_24 : ExclT d444 s444_24 := search_sound d444_right (eval% searchData d444 s444_24 531 0x56495cc8f812c61c6899d3a5a69aa8022080afb4b2acc82533f8fcca97a91ffee57c509ad43bee23971bcf5d134f0b1358f44ef6fe50e23169d573d12b49fa08f20a6f681f3392133e4c618ae7413bb795757a972608bb49501244de64ae60fbe57b386a2a19ba49e8b0332a344b2113381f8e47103dc76139c569db8407938dcac7fec9ee1000437b0e28954a2dc061b6fb410a9d01965dcbc9f04f4c4b650d9911c300b35a73273525db46247a943e5765b36f59875e2fb04571d26f079040d0186a3f1f9493bc63ac7eb6c46498dbeb77cdd2616bfe8e16e3d4a808c3480c9e67d46191b9a95b2e22f1e6997eac2212fb31fb2b07b5ad10c8f53dfecb7ad7c86e52b76c4d941c6d289c6261cd415b49fbf48f33c930a4eb68b3043e31783700939f8036ad3361e59d6387753969781cfdc7e5375f34d96b00e6f1550a703839bf7b3bd65031c7f6c8d119aa2adcc623badfcb2f589bc87a7e4481d2022678fe9853739f8d98fba71c9d407686cdb1bfaf6ec75ca20c90b4e09e5061736a3401f138714c58bb86c8fb79314ed594ec4a22e3a7c5ad677e8ed0784046b064606784c8a7430064b4bc857c7bb9c54293c35cafcdc6c6adfa8925ace451f13dbb660b48a4eeacd624e09948fdb85ad82c321d3fecb0e6afaa899a75a943147294214a30d5119f41d94b3d023be13ece50b56c321feb5dc1a35e7cc40f1479f9ed4c16c28b4b21dfa90b95769257274375b74eb454b69a2c6c81eaf6d8f675e25907794628b341230fc273f649032c7f7586c70a3cef1710561ff73d8d887f8c0f522b7fec1a5fd196e1c3f00e363a5df52b53b76fbd7243f17213174d3a972ad2175a2ee2efa1a1cd47ad36a69063da7beb728dff6f35c474e94e9f238444e7c372f42e9ab3e9922b59842d608429ec0d2f1fefaebafa044476df197147054b08391c630a05cd05ec1b0ff49ad2d560f00078c01abf5f49c6f5877b0d22ac78fe61afb070461a87d0aaba9d3245d864b1d594a4587663197c622d588f731a87c9978f89717be0de98e7cb2e1d39cb265a5df983ff67d0d522b032b7cdb9963a857ea835aa12732710d88ab5d384530934037e3bc2fc45e260848e28d25c4b649b91b42cbbb01e5ce28d38f8a881dbba9f99283d335bfc37a4b4a03416a2d519ec14daa9da1e058a29ea252af35899bdce4bfe83fbd697b22292098ef71e7c7279)
  (all1 x444_23 (all1 x444_21 (all1 x444_22 (all1 l444_59 (all1 l444_60 (all1 l444_61 (all1 l444_62 all0))))))) 531 (by decide +kernel)
def s444_25 : St := eval% sharedState 0x50e1807061803861443870001870a4102000004180d020c7b061800870c21840000430e11800000e34489 0x40000000000000000000000000000000040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_25 : ExclT d444 s444_25 := search_sound d444_right (eval% searchData d444 s444_25 642 0x9222cc9f9c7c9696dc247b947dbdbc758f7de390c31d60cf4394c5f7fa31723df6e1f5fe4b1d435eee3c9fd069f2b85c6e21a36aa3fd9d1a6d21738cbbd69e6d031db7f4328b18d08ff83db8c69115189b2dbb3842f73417db868304660b62abc529a6f9864eaf0dfc50fc51410d9c3f81e121b352bccde91691823dcea5f6e1184222b0be17aa4019ca88b1561985b212d9095e2aa24a1df19d40ef82ebf68e2462c0dfb74fcf27f369ec53ed687295716bee4dc7aa9e13794d6ba24ea9ab5720d390ba9f2ad919fe87ecb6c877f79d12b96ee5c6fcdb2fdc7c9898779850028d368687d6810fe2839e1bca3bd7ef867928f1e9e2915f587215a208f2f4972b5f39cce653c5338c59b3c82cc4799ca932d6b856e81aa48be006dce569742c5c5f12cd8d798d3ae44f8e601a1fd4286e755ac202d17ff34dc0dd9d8ad2895ec3eea7690497de34b8462fd0f5c7ca32cb21d546ab73bdb645e8ce394746b9790e27c9a89f8df79e39312fc3580796ff4b27f371adbea1a4b98106f1b65f1d29332b4a064c97050059c6efeef97254b3bb9c0a6736986e6b0163da69e48e1500bf77a0673b25ff462ffdba6392c6c448009f7fb60dabcb1e1e0d4928b24e04c08f1acf47451aac223f20a6f290c70a3df02b306bd3f9b92b6148db9eef2372b6b0a713a06d610f6d6c68d0ce4248167b1309db873d950c108505013af42f6bb3d1deddfba604b012cf22e55ce3216a52a1ccf56810307e459fe1b7f488465b12a4a1e50b8c154f5d024b673b2c3576d9c40477a93b7a75a56a66aa4dbcea4f0f748bf09daa4305704e96931c07de588a7a664bbd8556ffddcc5e8427aabbd57ed34a963f926102bd2e55e4327f3e7ca34a12fede11da54f7a3deea0607ad7beeed023956aef62e466c7bdf447623844a21dd6a2a81b9d93316eb6570e962b5d0bb32812ed0199662858831fb706b4c8b9d918cac8c8c96068ef47818c8c56477176683bf8ffcd17404bb4589416c0b55a21185130e9b97336f2f2453605436b16e5e3f6da521e2cf5a845dfe06ad5c452f3280995b64ffc77e0e3ce4e1518b1688607e16d8c6318c87cac22277060fda928789a6002858e4f5e3d2f008010bfe3208c1665a1bbbd6a1801ab51eec12759f17e4d43d9a1974a76154d2ef7e5017cfadbe3ed8b50838bc839c9133a0bac8e33fb688c073031cbb0fe6145ee270794d5afd84765b27f6cb9d25d229b13f3254f15dffa3ca011a7e43de31e06e7b04ee1815e475c5648a4a02f9215411a409d4f5bfdfbef1c74d354bed1c5731eb0780c962ef9bf5704f2b5b183518d7ad3d9a4c6570c9b1496f584fbef900128bf0459d8e8a01b60a6611061079d2454551f92f07b695c00b2a6472fa9b90ce35d2af982ebc7df4a65e731de3d42d618ac3c135bab5232b89365d2367acb2241)
  (all1 l444_63 all0) 642 (by decide +kernel)
def s444_26 : St := eval% sharedState 0x50e1807061803861c43870001870a4102000004180d020c7b061800870c21840000430e11800000e34489 0x40000000000000000000000000000000040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_26 : ExclT d444 s444_26 := search_sound d444_right (eval% searchData d444 s444_26 519 0x6ccd9770d7a77a08f3dcdd41b47a47281caf0c2c9989830f4567a18ca4b5e14858a13094ac1027d228240ff6ba63372dcf370ffdabdd2cd8b3a5c1a7d495117575d3f89262890540662ac5b3656936b469e6d452fb9e13291b746262ade0dcedeba4d8d1cb8221522585e4942f8c0286af3042eea41b79c8c87e87e63510fe25b77e83dca6fa98c5dc4f3eb7a741fb215a3a9cebcd450a4527e3a7c9d39e102f747ca55db5007485e93864e74e1540c51816b7d0da03d6c054cd97fce23b9329216e22f4a0e60820b0d1333102525d08aca8508a3fd3993742e8c450a85114915aad2f9b748a248c30404d8d49a2218c11e26c0d2003f1ba5e3467960e1c0ba210d188f936bfe5e583930630b70b40fe08b36b84c8e0ba76580932cc534f569ceb0032211218818d9f3f27ff7f2f02f51f93c07dcdb0dcf6bc99669f7b9ce8b241023aee52ebcb6143bb208fb50ea99821d3b985ace81faf1742e181fa3065b87ce31c5121148148bce0e4d44d062de18fd286e61c372e85aa8c7ed5bcee64a9779b9f34e311ad4e92c92cb4b2f3b706ce6cd254a50a4fb7f3592a732805ac609394dd1c708ada911530a1cdee7e621cf2aa9d3966e265dfa42503cbc500b4bda7f08ba607d79e7c40a88c7933b744a564cbe140463fc84b38c4753648d4221ad4114e97c09767bbdc2511680bcb2c9fa73b904c54089553aaaf219a04c8ab3a4e0de132d12fe252c60a7997aff0cd33f6c812eeb1736c835099dd0317211538579d5c43262e5d549aa540d6aa52cf4d1240954a2072b1328fd8e410ff7c7c62acb82565320760ac33aed956194b37f2c80f135fa9e2bab7c9634d2c225402ce2b4531a6935679ad85619fb01d81fa4cea7ae99f5a357e3d9b2e6680f1bc9e552a0d53789a3f5a9fc77c790e6ee5e910b4b579d00bc24ac82cd3f83a2a1de71b9fe6d88b65c06951d11ee255c56f891cac86321d59aa6898b9c517f3de18fb4f6be7a200060e7be6c970c3256a4814621c3c8ab0be3ca6de0df3b781b2c2d55b38b4da0b8807f0e2ef7abfb9812a991b5b83dbd97415b9f41d6c3fdfa11ba202a964d1cdb4a189a4e22e728d)
  (all1 x444_25 all0) 519 (by decide +kernel)

def s444_27 : St := eval% sharedState 0x106080102080182084387080187082183800004180d020c7b061800870c21840000430e11800000e34489 0x800000800000000000000000000000000000000000000000000040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_27 : ExclT d444 s444_27 := search_sound d444_right (eval% searchData d444 s444_27 544 0x9969d7043c81151c8538e81ea146ad15cd162de890d7f778c1644903f1b5b27c0c0516af8c9948cccc19a69614d303a73d14df775c09f1563af6b1b85168672d831e2bb0310f220822fcc9eaecf2c1269f7696fd7f5b04316b23fab0a47c7d8634181cda0dcfa05fe47c7286007e871284013f122a753b3dc6563f36c4679157a66ccdaf90966b5cc29b90a251513588aac51236d481270949822b8460bd3ad43a467d73810ffc814bb0872e68e8a5f0ad28c59810e800d38f8d83142af2593160c1267e659cd2e0178001490178e9ba8b6dbd04ba7bdc69f775be1bae95c7c6adee2f2c05a3f5e1204f90b63745fc2df3a7674e81e70897bba71b4b6299d8d6efe7c0d442f716c60f74540d869ee48bd147955e84fe9996061044de964430c69f3e52b42c0c8f648e60c6682ca50080a1c707471af74a5a050aec9306785d7e8fd258f6308a1bc31dcba64e1c75a8b86a5254635390769da6aa23ab422eb64dcdd5c981745d2409050883336eaec4a224325ce65283eb78e062623415f7b6d2df4fc8c93ad47c5df02d656407f6a51518c5c5833e5ffeb00d5de1c3603cd9c2002264143e512bd2a1bbe4d020ee996d0f22df418bfbbea871171c01a518b6d051ecc5c3f89c0f1b9afe57b19b96698adb1d958817a75fcad10c47f556d5b18d282589c7ef61f060131e2c208772a0c68d1987e685eb196d6a9db9a405b1622ddd0640e06f0b4a727bc84549c22ed99c67801d34673244de9bf5b1d7d9cf40d15b51d7445cc0ea7248746ddf1b9a16f27ab8ef3cd48e5d2bcc67f400125afc99ad551f1fd417ea7518a4d25c3d9036c7d9fee078ece95c6562f18a37a1d41d0e551fd571a7be11c91b224f25fae160bacaa0c675ea5a6ebddc1e27b31bd8d0b3813fc6d72fafe991f4dab17137a24ab5084698e8866b6e1581bf0bfd71eb2f6c0ef5c4bfce73064d7a20780e4c2ac6c4fb378c444a81423dca59d8f7d9422b10a3526cf952b6d33184fa9d5c7cf3148401c00d3086c53a7168472a712d12843a7bb4a5ff15641fc08750b58bb82a0d39ed0e489624fc655f0ea049d7706b2f8c279756a8194efe4ab751f1c81b0eab8612cae6be478af88d0974ee42bda78fdbfc01784a225290ff0330726839e604bb2651e199970d6fac32718e3b06a8d361240a6d2c1c8f9c0725526a7429c906967ace09ac78dc5)
  (all1 l444_64 all0) 544 (by decide +kernel)
def s444_28 : St := eval% sharedState 0x50e1801020803861c43870801870a2183800004180d020c7b061800870c21840000430e11800000e34489 0x800000000000000000000000000000000000000000000000000040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_28 : ExclT d444 s444_28 := search_sound d444_right (eval% searchData d444 s444_28 554 0x6a6b44cfc56040d6a2ce19e61a4d92f64d8e4508c6d2666f002db9293ef69b3f2376756c1fba20007445fdf2ebd91b8b82f8f6fd603f273a43466d0dbb180fdaf58f8241b51eb11d47fd39cd99a580bac6ee877c961120034023e466963b7193dc04cbdb6329b4ed889d7282685757e8dc55674d7fe806e3cac7188dc03885efa0eaf3d5b6e170e3d29dfc42ca2ff5bbe41da9b1e87a76460515e397575b591dfa349906251cf649c3e06cff30a5f7b9f19b0984a4135bec8636371392d2648941f0330f404543bfbc74201611f2e82ece216051bac8eb876f20a7387ec035457c7f2435f6781aad775cbefaadd012c9d3827ad3f69d321e5315ea06f48bf5efd6a74e1135d9d7ce8b94cbcbcf32c15bb28de99583a6d31324bb98003587779fc570e3ad0ef2b530a500659f05c570322baa9999e96f49643f5ffe6ee69980932e16462ac9d95cea7a1238285afcddd53c08db0b81c3c41fe09f792f39c1b2eea0eb7be06ea5f6adc3b20d871afb8b3a83a8e7ef45e6121682e6d168486a0e7748f41853724aa14404fc97a732f41d2fbc9af641bfc94604c9cbdb61892e651dbe9b62adf475bd09b8fbce17a9e1a0534e399adcc6a31c2c1fc8df81f8c2665b3b65652f70f8eba6c8fc7c6989811c63aef8b0aa174e7914522cd40c49421ec82290615e67827265b3664c67b1f332295592b71110eefcd12d40fc04196f8dbcb3817c09248578db65f6d19bb770d031c88282b112e7a1b8b682509536146fa1fd893b5fe2e3d5f1bc40aa0691831b66e77de597cabad91ae513526a0b2ef7b9fd33945d6a9f81fbc1946d130123a61acb9a4879c89b642c126db5fa21fa952496df2e3bbf78f9fad04154afc6dcb000ea5ba3476aba11715b73fd58c59e6979902d1ffbfbdd8a0cb667454d0ddc8769438ac66a16764e6327e2046364440411131b28d7d57ed589bf1f332831da9749a28288e39b56afc2444c22435ce2c902f29374d46c4fecde5705c9a78639158f06a99477e3c3ceb8d457430ee4f1632eafa5c7d36bba607c59e5ff896dfb2b4c7ca354eeec20abef3500b2ff600bb4c6f9e3883fca818d4a3476e2820970a81971c9a7b179a8430c22ab42c827cfc75835ecd09a00332df927e8382fb20ed0dbf346c1)
  (all1 x444_27 all0) 554 (by decide +kernel)
def s444_29 : St := eval% sharedState 0x50e1807061803861c43870801870a2183810004180d020c7b061800870c21840000430e11800000e34489 0x40000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_29 : ExclT d444 s444_29 := search_sound d444_right (eval% searchData d444 s444_29 365 0x2d4802480ef53a8cbb4897fc19c635d47c9683f76d7b282468ccdb4a356c1a203a7be3afcd7af71764cbadede3f14f758fa7d6aec1a6cadc7f7296abf517456997f966f9484da118af3e97f19ed8700664ab968da2be192563689cb2191fbf4e97848cb8b7497ef9939fb28f285c3385af6a19d150fe8e6f81c8123d8ab120a0c4f2a2cf8fef98c2662db7ad1cc411f8b6272ac46c6ae4a7db85955f5ebc13c4a9a69599b3cfad923e6a8a54c986d65b83582f6f81970f2d216250bbb2f67d48b759f0bd12d91bcb5a3643e57659a22bf0d10e26e90ead088d2f426c546812a719c256afefbc7b11e39fea9e5f1c10a14df2b1c40b8dd2838e791e568864ae264dfa5286320a7e633d0fa933193711e2da3edc67201680e90ced776daafabdfeff78c850fc1a7e5232290a1626939f335d8942550054e4c4e0936b5717c817ba9752fde1da47b5aab9099274fce3424b9a1bbf43bc3adca6db531431be086e0de92f85a99368f841df75cc09b9e2a4d9d268b7b1c8406c186162355394c0264d6d9a9fe19e6eb500dee5869ab7c4410230af723e79a01fe0f83b40d2d3e9645ba50f423a56eded04b3026368ee45102cf86d0f3df2cb412cc653ac4ad6854238e3a2854991bdebf01d00d388473e77d047e95ff98887e8da5f1c6c7d16470783a178e29fda46c5c3682dda2d63aeba26cbbe73295d8196a2856b47ddfeda025e127f74d343f5de794be4dc2344d75f0ec7e500ca55f7984ee4d0de852c8e705210c5566302a2ce54f15e606a7f3b9494d1ed0f04b2b94d813b0381c485d586a14356b1961ef8351f684b9c70935abf353ebc9)
  (all1 x444_28 (all1 l444_65 (all1 l444_66 (all1 l444_67 (all1 l444_68 all0))))) 365 (by decide +kernel)
def s444_30 : St := eval% sharedState 0x50e1807061803861c43870801870a61838100041801020c1b061800830411840000430e11800000e34488 0x10040000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_30 : ExclT d444 s444_30 := search_sound d444_right (eval% searchData d444 s444_30 461 0x2dadb738b0da7e2e6a3233242272eb2990f0c96951168485743324f7759fd1471f04271fde1ddcff6e5ee6429e5bec0c5284dcd6cf1eab14c086e9bd24137371eea843124937d7b1deeb04f8b0aa70c553223fb0e08ee12cbcc337325d2696ef761c782840cebf83c9053ffd21f23dbba63513d7bd2e34813ce97876c2137e0e0f20bd612a6eb3ba5d65b10fca6ddb83c4b65dec8870748ee9406db9e4598b81b0546660df36303cb6172d80e8b9505766f13564e7bd3f713344c8e91be112a2bd3e66d9c958083a633d1c494157ad66d1150c784cc040b719fc80e0f2e62e106c8db8f334978f7a72c63111a17b62c99d5cca74e62e92abc150b100e147bf3b602614536fbaa52f06ccd80f6906d09ca46e2c724cbe6965131a7dbe39c679091816cb0425f25641724cae4cb893d78db0184600e101edc7c1a4ad5f95c3ffa9ee780eee17e077aac2fdb4f08cb2b142eeaa55b49daf74038ac009eca1f42ddce50b2904ed23111cc9431f9de7d08c67cece673acec5f14d3dc475861d27ab4ba079cdb557c92233892f660a9d3e2d687f86190ad2391affcecacbbf73bb69ada9ae4ea572b6cc5e41ef06b41217a40bd9cd517bb3feb9cc2e5e8f75acb9c4d0f199ad2707b1eb1be39362f8819274eda3428267c1d67402b1da3183255c2394cd658e1fd82611b4f1b3fbd65f51c6b53959d7aebb6470ea5c5a6ad2c62409e93c22e8870eebda39a7d003fa116a0a522bd7be8ea11ccbafd87732d6a3e8b2f7ccc0cd01ebc7a2788d7d932cc1686e0ddcfead4e29c89754916ecc2edc429d61a72c4c1e176490dd2da908ee75e900c363320a5f1730badfcb7f8de3b816305198790db0102cfa2d113a1f1120b06d9544af0799b2828c7d927c9d9f4cb864fae12eb6978d2dd98ce77880e7b1f8a596d158d31aa62a4a6fc1e62fa91999af49872bb3f7c9482ec20d3fe5)
  (all1 x444_20 (all1 x444_24 all0)) 461 (by decide +kernel)
def s444_31 : St := eval% sharedState 0x50e1907061807861c43870a01878a61838100041801020c7b061800870c31840000820c11800000830408 0x40000800000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_31 : ExclT d444 s444_31 := search_sound d444_right (eval% searchData d444 s444_31 539 0x157bb656fc7b8a5095816f9d70b963d85b06ef7538d519fb0d7bc947ff59c81ab48f55db60b507c6566d0ac8df82728dff40ff12b0ac770bca700e85e634c2bd8fd09fb2c0173b8de06d0dcb1d2f2633cc32e54e81c97a61873e1ad8bf1f2dd4867e649f654bb6e0633fc5c4f7620860ce1518e2db4b8ec641d3207a34631a68747c3ca65c94105cb25f0ba983eaba1e715f061fd24d8e863a812154a0ebd7a5aa14982b16d565ba5a7cd152f0b547ab5bee1c4ece59fa0f0051dea58f37a23890152e4d5f543e36a2595cc8b099a8117900402093337a07c18551865ce89eee9695d9faa8d0e722b92d5ecfc168f7397a027993a42772846d13948735e6b5a2137d3f501c6eb133d69931622ffc26ef52eb202728b3adc64c023f9422702f10d76ed33f3993672258aece8bc7eb505c581f1d8dbe13949bb06f523e872830dda02af054ac961c733e72d9f467b35e461d14ddb2f74a91352f3bf8124fac38306265033ce03d934fdc2840a3f05cbe3c70aac1c1bd17dd0049eace824f26bb9fbf3d7716f9aee3a5ba1441b4b9dbd86e539f3b93e7276759612b405a4dc7bf56315c73de834515690b17290222db9c47a7fe90fd0a58a1bdd637db213614edddb7b165cc17d8695506b27acbc36cb9efaf69363a8be5539f64ab545115fc310e240590dc3b2478e6a735567a2f7050e01ec16ce713213caa9f0d9258a2c9a41822bd0f10c7bd83e990512102eec043d2f10965f0c4931dadc4f66fc66e41024f46fecb39a06f939e74097e0002e2032afa7bf8ba79e2ec1070f18713f8256a860a3001d7f6353e5a677241bd15c443e9e69aed9c0ef4a771164f9aa5e00eb07e448108bd6b2e7eff1955ebad5bc560c6249e687bec668541f009cef6408e28e833f7a9c7271ecc86b6e9346a53f39707e9c7f2f34f5ea60976cc8dd73231b8c47fe86fb3b8da9cfb3add566adc273ab207ca1d0ad09a034ba63e5bf558e5c0c73aaab0c42ffa991bc6ea3cc19b2d9bfe85cfd716f7ea87a0c0afa1798ac9d523b045028310a85a9343e77c7986146b5eb06276d431136b1223c474669ed4659af9b6187d3fff71084b35007c4aa80de963eda6a61a1470852dcc582c260f318bdcc202bba1f700cdfe369c6506dd1f03be2ba75cb04bf3cee40a3f15c70b1bbafb6ceb168137014e817d691e0edca87af86e2837)
  (all1 x444_16 (all1 l444_37 (all1 l444_38 (all1 x444_18 (all1 x444_17 (all1 l444_43 (all1 l444_44 (all1 l444_45 (all1 l444_46 all0))))))))) 539 (by decide +kernel)
def s444_32 : St := eval% sharedState 0xd0e1b07061807861c43870a01878b6183810004180f122c7b061804870c35840002c30e13800001e3448f 0x40000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_32 : ExclT d444 s444_32 := search_sound d444_right (eval% searchData d444 s444_32 460 0x24ac74ea6079e181b35203378d484f77ff2c330ad522904a7b307324e9c9e06d30751f0a47294f8bdcfc87e04909be2bee8e827a40dc8fa02e981c31175e4c988f2dfca53e7e353f37c9c4ebc40a091805fcfcbedf13e619940e13a4a326435d413013b273fb40511d14ec735623c823bcc1c02a90e8ab20ddf18828ef266f17e79c13646bb797c19dfe29005e6993a40d02e220a0b70b69440d818273def8a53d3a769b52c321f7ecdf0830e45ed6479763457fc75755b119d4ea6c7722384469b290bc529633d77ce45d9102a8ebf4d526758ceb1bc16d6e35cf9323f00ff8f914b0cbe075654bb3698153c2732f2a2381d1f469217acb3276050cc45189fe9f5b754d16ee0cf705d4d393e5ae50cd2aac4e9a17bf931e038c155b0c1872ca40c3cbf0a35262a562b48d0569d56f3ca6ed521eca5f40d5744f1c930b5fd9917faa2c8dfd0fd12d086d8d55b80815e0ca385b6bcb40ecf27eb419dd2404344d9462fc53b5f6fd002bb0d0c1147a5f736050133b47402ffa89073e2368570d474d37fe6ddf4678929457a59d4507c9adde5ca6e54777831c6659fc351d1b5e41bf1cc903f1a413eadbf7fc0c359a418d0bfd8570c6cde660148090c372d4f0d6c8d677f0071bd8f4e13c156dd0e8f5b2ecf29c184e165242e3d6c722d2fb267afee5e09b1368cab347386596894ffe69b69907125e5176b6a888c851c89f08b8afa05b890bb4648585a8f8ab43d1628ac1178f0f69606174025610014cc2687d4a8a4dd9a7ca0d89227d57fd622cd198eae886495a9b8a1ae182451bce206f11072024fd24ba63bae5800119903c9c074923ef7be3880c93cfa17a07d4e0dd2913b1062e18130d4be6bc9563797abfcdfb74f2ae318e291cb3ad291fdbf50101087a405a73841c5b7ca2810838c7)
  (all1 x444_31 (all1 x444_30 (all1 x444_26 (all1 x444_29 all0)))) 460 (by decide +kernel)
def s444_33 : St := eval% sharedState 0xd0e1b07021806861c43070a01858b61838108141803022c7f0e1000830c35830e00c10e13820300610408 0x10000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_33 : ExclT d444 s444_33 := search_sound d444_right (eval% searchData d444 s444_33 456 0x201f9a3e0a604c4396ea860adeb6fa3d21c628376461ce890077fe7105323470d137f4d8ef226306a298ba793a5b46ccd31e314cc3de9f85e813ad9e7e7177f368c1e1f51442c49603548f1de471a1d888943e4bfd23c0be9e0613b7dc5ca9b0527aa71aecec2bb0cfe217e18e26db769d7e5487bb05cf888fe213509ca786632cd9d8e679244d4ebaeba8dbe5f8f5983eee83ffe8ec7f41ced364bb232f5d35cc020901ee7c0bf2e2732bfb09f3883776094bce0d48803f73e4d35d8f4b296aebb6216385c1efb7c0ce4e5bc130913b077071112c93ae9aeac9b89ec3e4e0bce723755dcba10980423b5ec2de0e2684498f9616e04600f4f251d4f15716aeaaee21e7ccc9e849ae6c97010bc7ab17522090f49355076c464aef1da38660700f17a7a8533f02951ddbd6ebcd919277a7b316b20a0d693cdafd0ea34134eb4820edcf0d08c14ad6664521cba0ddd41b7fa8dbba0087c2de633a630a2bb0e6ec2e355131bc7c51886c42803f3ade101cf482ac7badadd8ebab63caea6173f1b95165203d5e9e7c6e9094d7a259a2d186b83be69516b700a1768e04d06419245ea9be03618613d3530d029d4af020bb7e1efc55972d399167a293c65b7c274da11281066db1f0b25dc20283041e0209c2718e2fbc63c289b4d4b585650539d1be6c0e5ad3a351c63497c9db5354be26931dae3ec7c1298b6488b2bf9d70ea39a6d9ce7e33d625c025f8609b449c38f0e26b0fab0e03dfd79b639d3c33ce2ecba13907eaba2b13f01c1f21363a36e5a5dec0494e07254c8b27f326ca1199844e7ee9aa29c7bc1a99b840f8acc25faa40a2214074da5f6bde896cde7b89a4b54103396f97b04324dc3555)
  (all1 l444_69 (all1 l444_70 all0)) 456 (by decide +kernel)
def s444_34 : St := eval% sharedState 0xd0e1b07021806861c43070a01858b6183810004180f12247b061004860c25830e02430612820001e2448f 0x20000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x444_34 : ExclT d444 s444_34 := search_sound d444_right (eval% searchData d444 s444_34 113 0xba0d2e64bb087fc9ff8e36b819e04f48380d73f5c5b030c8de7e8b0df1f945a6f2138bd02e6c78951d198f71b5a917ac592393893b03c7310cf7ae03d7655f2d78ffce60324f49da6c5c68215769f318b72485dbca1184e7130f35940f903cdee7e262d0ec36a4696020322278264914ea69904909c14eeff193bf97a0d35)
  all0 113 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem r444_11 : EmptyT 4 0xd0e1b07021006061c03070a01818b6183810814080f12247f0e1004860c25830e02430613800301e2448f :=
  all_end d444_right ⟨rfl,rfl,rfl⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem r444_10 : EmptyT 4 0xd0e1b07021806861c43070a01858b6183810814180f12247f0e1004860c25830e02430613820301e2448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 41) (by decide +kernel) (by decide)
    (by decide +kernel) x444_34 (by decide +kernel) r444_11
set_option maxRecDepth 100000 in
theorem r444_9 : EmptyT 4 0xd0e1b07021806861c43070a01858b6183810814180f122c7f0e1004870c35830e02c30e13820301e3448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 16) (by decide +kernel) (by decide)
    (by decide +kernel) x444_33 (by decide +kernel) r444_10
set_option maxRecDepth 100000 in
theorem r444_8 : EmptyT 4 0xd0e1b07061807861c43870a01878b6183810814180f122c7f0e1804870c35870e02c30e13820301e3448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 90) (by decide +kernel) (by decide)
    (by decide +kernel) x444_32 (by decide +kernel) r444_9
set_option maxRecDepth 100000 in
theorem r444_7 : EmptyT 4 0xd0e3f07061807861c43870a01878be183850a14180f122c7f0e1804870c35870e02c30e13c20301e3448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 46) (by decide +kernel) (by decide)
    (by decide +kernel) x444_15 (by decide +kernel) r444_8
set_option maxRecDepth 100000 in
theorem r444_6 : EmptyT 4 0xd0e3f87061c07861c43870a03c78be183850a14380f122c7f0e1804870c35870e02c30e13c20701e3448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 34) (by decide +kernel) (by decide)
    (by decide +kernel) x444_11 (by decide +kernel) r444_7
set_option maxRecDepth 100000 in
theorem r444_5 : EmptyT 4 0xd1e3f87061c07861f43870a03c78be183870e14380f122c7f0e1804870c35870e02c30e13c28701e3448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 39) (by decide +kernel) (by decide)
    (by decide +kernel) x444_7 (by decide +kernel) r444_6
set_option maxRecDepth 100000 in
theorem r444_4 : EmptyT 4 0xf1e3f870e1c07861f43870a03c78fe1c3870e14380f122c7f0e1c04870c37870e02c30e13c28701e3448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 97) (by decide +kernel) (by decide)
    (by decide +kernel) x444_6 (by decide +kernel) r444_5
set_option maxRecDepth 100000 in
theorem r444_3 : EmptyT 4 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f122c7f0e1c04870c37870e02c30e13c38701e3448f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 40) (by decide +kernel) (by decide)
    (by decide +kernel) x444_5 (by decide +kernel) r444_4
set_option maxRecDepth 100000 in
theorem r444_2 : EmptyT 4 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f123c7f0e1c05870c3f870e02c78e13c38701e3468f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 9) (by decide +kernel) (by decide)
    (by decide +kernel) x444_3 (by decide +kernel) r444_3
set_option maxRecDepth 100000 in
theorem r444_1 : EmptyT 4 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f1a3c7f0e1c078f0c3f870e02c78f17c38701e3478f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 8) (by decide +kernel) (by decide)
    (by decide +kernel) x444_2 (by decide +kernel) r444_2
set_option maxRecDepth 100000 in
theorem r444_0 : EmptyT 4 0xf1e3f870e1c078f1fc3870e03c78fe1c3870e1c380f1e3c7f0e1c078f1e3f870e03c78f1fc38701e3c78f :=
  all_step d444_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 15) (by decide +kernel) (by decide)
    (by decide +kernel) x444_1 (by decide +kernel) r444_1
set_option maxRecDepth 100000 in
theorem excl444 : ExclT d444 (base d444) :=
  table_excl (D := d444) (p := 4) ⟨rfl,rfl,rfl⟩ (by decide +kernel) r444_0

theorem line444 : LineType (4,4,4) := fun _ _ _ H hA hB hC p q r =>
  line_claim d444_right excl444 H hA hB hC p q r
end OMA.S_g_gasca_maeztu_7.LineSeven

open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.LineSeven
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro A B C a0 b0 c0 signs P r d _ x y z L
  have H : CarrierNumbers (fun a b c => a*b*c = 1) (fun a b => b*P = a) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  have plain := CarrierNumbers.plain H
  exact line444 A B C plain a0 b0 c0 signs.1 signs.2.1 signs.2.2
