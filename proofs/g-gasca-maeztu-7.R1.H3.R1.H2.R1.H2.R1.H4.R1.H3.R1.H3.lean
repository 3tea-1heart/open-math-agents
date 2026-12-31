import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# The three-line bound for (4,4,3)

This handles step H3 of the sign reduction of the line bound.
Changing the signs of the first two sets gives (3,3,3).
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
noncomputable def negPart (A : Finset ℝ) : Finset ℝ := A.filter (¬0 < ·)
theorem parts_card (A : Finset ℝ) : (posPart A).card+(negPart A).card = A.card := card_filter_add_card_filter_not _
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
theorem CarrierNumbers.turn {A B C : Finset ℝ} (H : PlainNumbers A B C) : PlainNumbers B C A :=
  ⟨⟨H.seven.2.1,H.seven.2.2,H.seven.1⟩,⟨H.three.2.1,H.three.2.2,H.three.1⟩,⟨H.nine.2.1,H.nine.2.2,H.nine.1⟩⟩
theorem solCount_scale {B C : Finset ℝ} {α β γ : ℝ} (h : α*β*γ = 1) (a : ℝ) :
    solCount (fun a b c => a*b*c = 1) (B.image (β*·)) (C.image (γ*·)) (α*a) = solCount (fun a b c => a*b*c = 1) B C a := by
  have b0 : β ≠ 0 := by rintro rfl; simp at h
  have k : ∀ b c, α*a*(β*b)*(γ*c) = a*b*c := fun b c => by linear_combination a*b*c*h
  symm
  refine card_bij (fun b _ => β*b) (fun b hb => ?_) (fun b _ b' _ e => mul_left_cancel₀ b0 e) fun x hx => ?_
  · obtain ⟨x,c,hc,e⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_image_of_mem _ x,γ*c,mem_image_of_mem _ hc,(k b c).trans e⟩
  · obtain ⟨x,y,hy,e⟩ := mem_filter.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp x
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact ⟨b,mem_filter.mpr ⟨hb,c,hc,(k b c).symm.trans e⟩,rfl⟩
theorem CarrierNumbers.scale {A B C : Finset ℝ} (H : PlainNumbers A B C) {α β γ : ℝ} (h : α*β*γ = 1) :
    PlainNumbers (A.image (α*·)) (B.image (β*·)) (C.image (γ*·)) := by
  have a0 : α ≠ 0 := by rintro rfl; simp at h
  have b0 : β ≠ 0 := by rintro rfl; simp at h
  have c0 : γ ≠ 0 := by rintro rfl; simp at h
  have h' : β*γ*α = 1 := by linear_combination h
  have h'' : γ*α*β = 1 := by linear_combination h
  have ca : ∀ {x : ℝ} (S : Finset ℝ), x ≠ 0 → (S.image (x*·)).card = S.card := fun S hx =>
    card_image_of_injective _ (mul_right_injective₀ hx)
  have de : ∀ {x y z : ℝ} (X Y Z : Finset ℝ), x*y*z = 1 → x ≠ 0 →
      arithDefect (fun a b c => a*b*c = 1) (fun _ _ => False) (X.image (x*·)) (Y.image (y*·)) (Z.image (z*·)) =
        arithDefect (fun a b c => a*b*c = 1) (fun _ _ => False) X Y Z := fun X Y Z e hx => by
    rw [arithDefect,sum_image fun _ _ _ _ k => mul_left_cancel₀ hx k]
    exact sum_congr rfl fun a _ => by simp only [and_false,exists_false,if_false,solCount_scale e]
  have th : ∀ {x y z : ℝ} {X Y Z : Finset ℝ}, x*y*z = 1 → (∀ a ∈ X, 3 ≤ solCount (fun a b c => a*b*c = 1) Y Z a) →
      ∀ a ∈ X.image (x*·), 3 ≤ solCount (fun a b c => a*b*c = 1) (Y.image (y*·)) (Z.image (z*·)) a := fun e k a ha => by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    simp only [solCount_scale e]; exact k b hb
  exact ⟨⟨(ca A a0).trans H.seven.1,(ca B b0).trans H.seven.2.1,(ca C c0).trans H.seven.2.2⟩,
    ⟨th h H.three.1,th h' H.three.2.1,th h'' H.three.2.2⟩,
    ⟨(de A B C h a0).le.trans H.nine.1,(de B C A h' b0).le.trans H.nine.2.1,(de C A B h'' c0).le.trans H.nine.2.2⟩⟩
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem zero_scale {S : Finset ℝ} (h : 0 ∉ S) {x : ℝ} (hx : x ≠ 0) : 0 ∉ S.image (x*·) := fun k => by
  obtain ⟨s,hs,e⟩ := mem_image.mp k
  exact h ((mul_eq_zero.mp e).resolve_left hx ▸ hs)
theorem posPart_one (S : Finset ℝ) : (posPart (S.image ((1 : ℝ)*·))).card = (posPart S).card := by
  have : S.image ((1 : ℝ)*·) = S := by simp
  rw [this]
theorem posPart_neg {S : Finset ℝ} (h : 0 ∉ S) : (posPart (S.image ((-1 : ℝ)*·))).card = (negPart S).card := by
  have : posPart (S.image ((-1 : ℝ)*·)) = (negPart S).image ((-1 : ℝ)*·) := by
    ext x; constructor
    · intro hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp u
      refine mem_image_of_mem _ (mem_filter.mpr ⟨hs,fun k => ?_⟩)
      have v : 0 < (-1 : ℝ)*s := v
      linarith
    · intro hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨u,v⟩ := mem_filter.mp hs
      have n : s ≠ 0 := fun e => h (e ▸ u)
      refine mem_filter.mpr ⟨mem_image_of_mem _ u,?_⟩
      have := lt_of_le_of_ne (not_lt.mp v) n
      change 0 < (-1 : ℝ)*s
      linarith
  rw [this,card_image_of_injective _ (mul_right_injective₀ (by norm_num))]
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
theorem badP1 {z : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : BadP a b c z) (k : ∀ z ∈ l, BadP a b c z) :
    ∀ x ∈ z :: l, BadP a b c x := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | y
  · exact h
  · exact k x y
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
open Finset in
open scoped Classical in
theorem mulOn_scale {A B C : Finset ℝ} {α β γ : ℝ} (h : α*β*γ = 1) (p : ℝ × ℝ) {t : ℝ × ℝ} (ht : t ∈ mulOn A B C p) :
    (α*t.1,β*t.2) ∈ mulOn (A.image (α*·)) (B.image (β*·)) (C.image (γ*·)) (α*β*p.1,β*p.2) := by
  obtain ⟨u,⟨c,hc,v⟩,w⟩ := mem_filter.mp ht
  obtain ⟨m,n⟩ := mem_product.mp u
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ n⟩,⟨γ*c,mem_image_of_mem _ hc,?_⟩,?_⟩
  · simp only; linear_combination t.1*t.2*c*h+v
  · simp only; linear_combination α*β*w
open Finset in
open scoped Classical in
theorem mulOn_scale_card {A B C : Finset ℝ} {α β γ : ℝ} (h : α*β*γ = 1) (p : ℝ × ℝ) : (mulOn A B C p).card ≤
    (mulOn (A.image (α*·)) (B.image (β*·)) (C.image (γ*·)) (α*β*p.1,β*p.2)).card := by
  have a0 : α ≠ 0 := by rintro rfl; simp at h
  have b0 : β ≠ 0 := by rintro rfl; simp at h
  refine card_le_card_of_injOn (fun t => (α*t.1,β*t.2)) (fun t ht => mem_coe.mpr (mulOn_scale h p (mem_coe.mp ht)))
    fun s _ t _ e => ?_
  exact Prod.ext (mul_left_cancel₀ a0 (congrArg Prod.fst e)) (mul_left_cancel₀ b0 (congrArg Prod.snd e))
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
theorem mulOn_turn {A B C : Finset ℝ} {p : ℝ × ℝ} (u : p.1 ≠ 0) {t : ℝ × ℝ} (ht : t ∈ mulOn A B C p) :
    (t.2,(t.1*t.2)⁻¹) ∈ mulOn B C A (p.2*p.1⁻¹,p.1⁻¹) := by
  obtain ⟨m,⟨c,hc,k⟩,l⟩ := mem_filter.mp ht
  obtain ⟨m,n⟩ := mem_product.mp m
  have ec : (t.1*t.2)⁻¹ = c := inv_eq_of_mul_eq_one_right k
  have a0 : t.1 ≠ 0 := by intro h; rw [h] at k; simp at k
  have k' : t.2*c*t.1 = 1 := by linear_combination k
  refine mem_filter.mpr ⟨mem_product.mpr ⟨n,by simp only [ec]; exact hc⟩,⟨t.1,m,?_⟩,?_⟩
  · simp only [ec]; exact k'
  · simp only [ec]
    have : t.1*p.1*(t.2*c+t.2*p.1⁻¹+p.2*p.1⁻¹) = 0 := by
      have i : p.1*p.1⁻¹ = 1 := mul_inv_cancel₀ u
      linear_combination p.1*k'+(t.1*t.2+t.1*p.2)*i+l
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero a0 u)
theorem mulOn_turn_card {A B C : Finset ℝ} {p : ℝ × ℝ} (u : p.1 ≠ 0) :
    (mulOn A B C p).card ≤ (mulOn B C A (p.2*p.1⁻¹,p.1⁻¹)).card := by
  refine card_le_card_of_injOn (fun t => (t.2,(t.1*t.2)⁻¹)) (fun t ht => mem_coe.mpr (mulOn_turn u (mem_coe.mp ht)))
    fun s hs t ht e => ?_
  obtain ⟨-,⟨c,-,k⟩,-⟩ := mem_filter.mp (mem_coe.mp hs)
  have e1 : s.2 = t.2 := congrArg Prod.fst e
  have e2 : s.1*s.2 = t.1*t.2 := inv_injective (congrArg Prod.snd e)
  have b0 : s.2 ≠ 0 := by intro h; rw [h] at k; simp at k
  exact Prod.ext (mul_right_cancel₀ b0 (by rw [e2,e1])) e1
theorem turn_inj {p q : ℝ × ℝ} (hq : q.1 ≠ 0) (e : (p.2*p.1⁻¹,p.1⁻¹) = (q.2*q.1⁻¹,q.1⁻¹)) : p = q := by
  have e1 : p.2*p.1⁻¹ = q.2*q.1⁻¹ := congrArg Prod.fst e
  have e2 : p.1⁻¹ = q.1⁻¹ := congrArg Prod.snd e
  rw [e2] at e1
  exact Prod.ext (inv_injective e2) (mul_right_cancel₀ (inv_ne_zero hq) e1)
theorem LineFor.of_turn {A B C : Finset ℝ} (H : LineFor B C A) : LineFor A B C := by
  intro p q v pq pv qv p1 p2 q1 q2 v1 v2 hp hq hv t tp tq tv
  exact H _ _ _ (fun e => pq (turn_inj q1 e)) (fun e => pv (turn_inj v1 e)) (fun e => qv (turn_inj v1 e))
    (mul_ne_zero p2 (inv_ne_zero p1)) (inv_ne_zero p1) (mul_ne_zero q2 (inv_ne_zero q1)) (inv_ne_zero q1)
    (mul_ne_zero v2 (inv_ne_zero v1)) (inv_ne_zero v1) (hp.trans (mulOn_turn_card p1)) (hq.trans (mulOn_turn_card q1))
    (hv.trans (mulOn_turn_card v1)) _ (mulOn_turn p1 tp) (mulOn_turn q1 tq) (mulOn_turn v1 tv)
theorem LineFor.of_scale {A B C : Finset ℝ} {α β γ : ℝ} (h : α*β*γ = 1)
    (H : LineFor (A.image (α*·)) (B.image (β*·)) (C.image (γ*·))) : LineFor A B C := by
  have a0 : α ≠ 0 := by rintro rfl; simp at h
  have b0 : β ≠ 0 := by rintro rfl; simp at h
  have inj : ∀ {p q : ℝ × ℝ}, (α*β*p.1,β*p.2) = (α*β*q.1,β*q.2) → p = q := fun {p q} e =>
    Prod.ext (mul_left_cancel₀ (mul_ne_zero a0 b0) (Prod.mk.inj e).1) (mul_left_cancel₀ b0 (Prod.mk.inj e).2)
  intro p q v pq pv qv p1 p2 q1 q2 v1 v2 hp hq hv t tp tq tv
  exact H (α*β*p.1,β*p.2) (α*β*q.1,β*q.2) (α*β*v.1,β*v.2) (fun e => pq (inj e)) (fun e => pv (inj e))
    (fun e => qv (inj e)) (mul_ne_zero (mul_ne_zero a0 b0) p1) (mul_ne_zero b0 p2)
    (mul_ne_zero (mul_ne_zero a0 b0) q1) (mul_ne_zero b0 q2) (mul_ne_zero (mul_ne_zero a0 b0) v1) (mul_ne_zero b0 v2)
    (hp.trans (mulOn_scale_card h p)) (hq.trans (mulOn_scale_card h q)) (hv.trans (mulOn_scale_card h v)) _
    (mulOn_scale h p tp) (mulOn_scale h q tq) (mulOn_scale h v tv)
def LineType (s : ℕ × ℕ × ℕ) : Prop := ∀ A B C : Finset ℝ, PlainNumbers A B C → 0 ∉ A → 0 ∉ B → 0 ∉ C →
  (posPart A).card = s.1 → (posPart B).card = s.2.1 → (posPart C).card = s.2.2 → LineFor A B C
theorem LineType.turn {p q r : ℕ} (h : LineType (q,r,p)) : LineType (p,q,r) := fun _ _ _ H hA hB hC e f g =>
  LineFor.of_turn (h _ _ _ H.turn hB hC hA f g e)
theorem LineType.flip {p q r : ℕ} (h : LineType (p,7-q,7-r)) : LineType (p,q,r) := fun A B C H hA hB hC e f g => by
  have o : (1 : ℝ) ≠ 0 := by norm_num
  have m : (-1 : ℝ) ≠ 0 := by norm_num
  have x : (1 : ℝ)*(-1)*(-1) = 1 := by norm_num
  have nB := parts_card B; have nC := parts_card C
  have f : (posPart B).card = q := f
  have g : (posPart C).card = r := g
  rw [H.seven.2.1] at nB; rw [H.seven.2.2] at nC
  exact LineFor.of_scale x (h _ _ _ (H.scale x) (zero_scale hA o) (zero_scale hB m) (zero_scale hC m)
    (by rw [posPart_one]; exact e) (by rw [posPart_neg hB]; change _ = 7-q; omega)
    (by rw [posPart_neg hC]; change _ = 7-r; omega))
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
def d333 : Dat := ⟨3,3,3,
  eval% Dat.nbT ⟨3,3,3,[],[],[],[]⟩,
  eval% Dat.hfT ⟨3,3,3,[],[],[],[]⟩,
  eval% Dat.bsT ⟨3,3,3,[],[],[],[]⟩,
  eval% Dat.tbT ⟨3,3,3,[],[],[],[]⟩⟩
set_option maxRecDepth 100000 in
theorem d333_right : d333.Right := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> decide +kernel
end OMA.S_g_gasca_maeztu_7.MixSeven
namespace OMA.S_g_gasca_maeztu_7.LineSeven
open MixSeven AddSeven Finset
open scoped Classical
def tp333 : TP :=
  ⟨eval% lineTab d333 0 0, eval% lineTab d333 0 1,
   eval% lineTab d333 1 0, eval% lineTab d333 1 1⟩
set_option maxRecDepth 100000 in
theorem tp333_right : tp333.Right d333 := by constructor <;> decide +kernel

def s333_L0 : St := fullState 0x410010400010410410400410400410400410000410000000004000208000104008208208208010000
set_option maxRecDepth 100000 in
theorem l333_0 : ExclT d333 s333_L0 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L1 : St := fullState 0x410820800010410820800410400820000410000800000000208000208008208008208208208008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_1 : ExclT d333 s333_L1 := by
  refine leaf_powers d333_right tp333_right [lineMask [63,190,226],lineMask [9,190,280]] [] 2 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0x2e14e51258e44e210d83c120329402
  have a1 := A.pos 1 5 0x2e14e51258e44e210d83c120529402
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0xa71cb441e0110801
  have a5 := A.neg 5 4 0x29c72337d83c120218c01
  have b1 := B.pos 1 2 0xcc120108401
  have b2 := B.pos 2 4 0x391983c120210801
  have b4 := B.neg 4 3 0xa7258e4663313ae0a2210d83c120331802
  have b5 := B.neg 5 5 0xa72892c723319ae04e210d83c120531802
  have b6 := B.neg 6 7 0xa72b95ca24b1c8cc66b8168b44e210d83c120742002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b2 0) (line_at k a3 b6 1) (line_at k a4 b4 2)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b1 2) (line_at k a3 b6 1) (line_at k a5 b5 0)))
def s333_L2 : St := fullState 0x8010400010410820800410400820000410000800000000208000208008208008208208208008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_2 : ExclT d333 s333_L2 := by
  refine leaf_powers d333_right tp333_right [lineMask [9,190,280],lineMask [63,190,226]] [] 2 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0x2e14e51258e44e210d83c120329402
  have a1 := A.pos 1 5 0x2e14e51258e44e210d83c120529402
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0xa71cb441e0110801
  have a5 := A.neg 5 4 0x29c72337d83c120218c01
  have b1 := B.pos 1 2 0xcc120108401
  have b2 := B.pos 2 4 0x391983c120210801
  have b4 := B.neg 4 3 0xfb3d8e4723319c48c6510d824120331802
  have b5 := B.neg 5 5 0xa72892c723319ae04e210d83c120531802
  have b6 := B.neg 6 7 0xa72b95ca24b1c8cc66b8168b44e210d83c120742002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b1 2) (line_at k a3 b6 1) (line_at k a5 b5 0)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b2 0) (line_at k a3 b6 1) (line_at k a4 b4 2)))
def s333_L3 : St := fullState 0x420820800010400820800410400820000410000800000000210000208008210008208208200008200
set_option maxRecDepth 100000 in
theorem l333_3 : ExclT d333 s333_L3 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l333_2
def s333_L4 : St := fullState 0x410020800010410420800410400420000410000400000000208000208008208000208208208004200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_4 : ExclT d333 s333_L4 := by
  refine leaf_powers d333_right tp333_right [lineMask [39,129,166,316],lineMask [9,190,280]] [] 2 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0xb8531a4a2391998c4e2107024120331802
  have a2 := A.pos 2 7 0xb8531a4a2391c8e466331998cc663138841c0904824120752802
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 4 0xd15c14497017109c360221001
  have a6 := A.neg 6 6 0x298d239198ce566307024120329401
  have b1 := B.pos 1 2 0xcc120108401
  have b2 := B.pos 2 6 0x691c8cc666307024120321001
  have b3 := B.neg 3 1 0x40466338612c120118c02
  have b4 := B.neg 4 3 0x10c68b44963319c05c4e20d86c120331802
  have b5 := B.neg 5 5 0x298d2511c8cc66335c18c4e2107024120539c02
  have b6 := B.neg 6 7 0x298d2572b9447233198cd7063168b44e210702412074a402
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4+4*y+y^2))*((-1)*y+y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a2 b4 3) (line_at k a6 b3 1))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^7*(4+4*y+y^2))*(1+(-2)*y^2+(-4)*y^3+(-3)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a6 b3 1))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(-3)*y+(-3)*y^2+(-1)*y^3)*f0+(1+(-1)*y+(-1)*y^2)*f1) one_ne_zero
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^5*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b1 2) (line_at k a3 b6 1) (line_at k a5 b5 0)))
def s333_L5 : St := fullState 0x410820800010410820800410400820000410000800000000208010410008208010400208208010000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_5 : ExclT d333 s333_L5 := by
  refine leaf_powers d333_right tp333_right [lineMask [226,251,305],lineMask [215,251,316]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a4 := A.neg 4 1 0xa71d344200110801
  have a5 := A.neg 5 2 0x2e0a24b8609c420218c01
  have a6 := A.neg 6 3 0x29cc84b200ea566a0d840200329401
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x64201a8200110801
  have b2 := B.pos 2 2 0x190803a35040200218c01
  have b3 := B.neg 3 1 0x29cc86420100743a13885706a35144961b0804020024a402
  have b4 := B.neg 4 2 0x29cc86425900803a1d09d706a35144421b0804020044a402
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a4 b4 2) (line_at k a5 b0 6) (line_at k a6 b1 4)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a4 b2 5) (line_at k a5 b0 6) (line_at k a6 b3 1)))
def s333_L6 : St := fullState 0x410820800010410820800410400820000410000800000000208000004008208000104208208004104
set_option maxRecDepth 100000 in
theorem l333_6 : ExclT d333 s333_L6 :=
  orbit_leaf (by decide) [true,false,false] (by decide +kernel) l333_5
def s333_L7 : St := fullState 0x20010010400800410410400010400410400410000410000000208000200008208008004208208000104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_7 : ExclT d333 s333_L7 := by
  refine leaf_powers d333_right tp333_right [lineMask [2,190,329]] [] 2 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0x2e14051258c84e210d820040329402
  have a3 := A.neg 3 0 0x1
  have a6 := A.neg 6 6 0xa02892c652a1086c100321001
  have b0 := B.pos 0 1 0xe82892c36ca1909c420121002
  have b5 := B.neg 5 4 0x512589c420210801
  have b6 := B.neg 6 6 0x15ca24b1689c420318c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^4*(8*y+28*y^2+58*y^3+81*y^4+81*y^5+58*y^6+28*y^7+8*y^8+y^9))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b0 2) (line_at k a3 b6 1) (line_at k a6 b5 0)))
def s333_L8 : St := fullState 0x410010400010410410400410400410400410000410000000208000004008208000104208208004104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_8 : ExclT d333 s333_L8 := by
  refine leaf_powers d333_right tp333_right [lineMask [2,190,280]] [] 2 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0x2e14051258c84e210d820040329402
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 4 0x28096327d06c100218c01
  have b0 := B.pos 0 1 0x10c860e04f1880008040121002
  have b5 := B.neg 5 4 0x512589c420210801
  have b6 := B.neg 6 6 0x15ca24b1689c420318c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^4*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b0 2) (line_at k a3 b6 1) (line_at k a5 b5 0)))
def s333_L9 : St := fullState 0x410800400010410010400410400410400410000410000010008000004400208000104008208004104
set_option maxRecDepth 100000 in
theorem l333_9 : ExclT d333 s333_L9 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L10 : St := fullState 0x20820010400820800410400820000410400800000410000000208000004008208000104208208004104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_10 : ExclT d333 s333_L10 := by
  refine leaf_powers d333_right tp333_right [lineMask [75,129,239]] [] 1 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 3 0xbf5015ca24b190b44e210d820040631802
  have a2 := A.pos 2 4 0xbf5015ca24b1c0e0643219188c42d13884360804020040852802
  have a4 := A.neg 4 1 0xa019328100110801
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 1 0x12c420108401
  have b6 := B.neg 6 3 0x15ca24b1689c420318c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^4*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 5) (line_at k a2 b4 3) (line_at k a4 b6 1)))
def s333_L11 : St := fullState 0x20820010400820800410400820000410400800000410000000208010410008208010400208208010000
set_option maxRecDepth 100000 in
theorem l333_11 : ExclT d333 s333_L11 :=
  orbit_leaf (by decide) [true,false] (by decide +kernel) l333_10
def s333_L12 : St := fullState 0x20820010400820800410400820000410400800000410000000208000208008208008208208208008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_12 : ExclT d333 s333_L12 := by
  refine leaf_powers d333_right tp333_right [lineMask [9,129,239,329]] [] 2 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0x2fd40572892c5a271086c120329402
  have a2 := A.pos 2 7 0x2fd40572892c7239198ccc6631689c421b0482412074a402
  have a4 := A.neg 4 2 0xa019b28120110801
  have a6 := A.neg 6 6 0xa02892c672a1086c120321001
  have b1 := B.pos 1 3 0x2fcae512586d402d13884120329402
  have b4 := B.neg 4 2 0x12c420108401
  have b5 := B.neg 5 4 0x512589c420210801
  have b6 := B.neg 6 6 0x15ca24b1689c420318c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^12*(4+4*y+y^2))*(1+(-1)*y+(-1)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a0 b1 2) (line_at k a2 b4 3) (line_at k a6 b5 0))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^8*(4+4*y+y^2))*(y+(-1)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b1 2) (line_at k a4 b6 1) (line_at k a6 b5 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+(-1)*y+(-2)*y^2+(-1)*y^3)*f0+(2+2*y+y^2)*f1) one_ne_zero
def s333_L13 : St := fullState 0x20820800400820800010400820000410400800000410000010008000208400208008208008208008200
set_option maxRecDepth 100000 in
theorem l333_13 : ExclT d333 s333_L13 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L14 : St := fullState 0x410000200820800410400820000410400800000410000000208000208008208008208208208008200
set_option maxRecDepth 100000 in
theorem l333_14 : ExclT d333 s333_L14 :=
  orbit_leaf (by decide) [true,false] (by decide +kernel) l333_13
def s333_L15 : St := fullState 0x410010400010410410400410400410400410000410000000208010410008208010400208208010000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_15 : ExclT d333 s333_L15 := by
  refine leaf_powers d333_right tp333_right [lineMask [16,129,190,280]] [] 2 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0xb850144963a13884360121002
  have a2 := A.pos 2 5 0x2e1405125900803a351a84e210d840200539c02
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 4 0xa03212c80fa3506c200221001
  have b2 := B.pos 2 4 0x190803a35040200218c01
  have b4 := B.neg 4 3 0xa0321909640200e84eb8351a8a2210d840200342002
  have b5 := B.neg 5 5 0xa032190a24b2010074b8351a84e210d840200542002
  have b6 := B.neg 6 7 0xa032190ae572892c80401d2e0d46a168b44e210d840200752802
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^9*(4+4*y+y^2))*(1+(-1)*y+(-1)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a0 b2 2) (line_at k a2 b4 3) (line_at k a5 b5 0))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4+4*y+y^2))*(y+(-1)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b2 2) (line_at k a3 b6 1) (line_at k a5 b5 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+(-1)*y+(-2)*y^2+(-1)*y^3)*f0+(2+2*y+y^2)*f1) one_ne_zero
def s333_L16 : St := fullState 0x410010400010410010400410400210400410000210000000208000410008208008400208208008000
set_option maxRecDepth 100000 in
theorem l333_16 : ExclT d333 s333_L16 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L17 : St := fullState 0x410800400010410010400410400410400410000410000010008010410400208010400008208010000
set_option maxRecDepth 100000 in
theorem l333_17 : ExclT d333 s333_L17 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)

def s333_L18 : St := fullState 0x410010800010410410800410400410000410000410000000208000210008208008200208208008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_18 : ExclT d333 s333_L18 := by
  refine leaf_powers d333_right tp333_right [lineMask [39,129,251],lineMask [75,129,190]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0xb85014496271086c120221002
  have a1 := A.pos 1 2 0xb85014496271086c120421002
  have a2 := A.pos 2 3 0xb850144963f1f8e472693489c421b0783c120642002
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 2 0xa0320fc72fb3483c120221001
  have b0 := B.pos 0 0 0x1
  have b3 := B.neg 3 1 0xfb7db58ae5707c1a0ce81386c360231802
  have b4 := B.neg 4 2 0x280c864258fc7e391c89d706934944421b0783c12044a402
  have b5 := B.neg 5 3 0x280c8642892c7e3f1c8e570693489c421b0783c12064a402
  have b6 := B.neg 6 4 0x280c8642b95ca24b1f8fc72395c1a4d22d1689c421b0783c12085ac02
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b5 4) (line_at k a2 b4 3) (line_at k a5 b0 6)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 5) (line_at k a2 b4 3) (line_at k a3 b6 1)))
def s333_L19 : St := fullState 0x20800010400820010410400800400410400010000410000000208000208008208008200208208008004
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_19 : ExclT d333 s333_L19 := by
  refine leaf_powers d333_right tp333_right [lineMask [39,129,268],lineMask [166,202,329]] [] 2 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0xb85018ca24b1f9a44e210d83c040331802
  have a2 := A.pos 2 7 0xb85018ca24b1f8fc7e391c9a4d26913884360f0783c040752802
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0x280c63f651a41e0118c01
  have a5 := A.neg 5 4 0xa03192c7efa3486c1e0221001
  have a6 := A.neg 6 6 0x280c651258fe54691086c1e0329401
  have b0 := B.pos 0 1 0x10c6b0e437006503c040121002
  have b2 := B.pos 2 5 0xb831944963f1c8e436a03489c420f0783c040542002
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 2 0x12c420108401
  have b5 := B.neg 5 4 0x512589c420210801
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^7*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b5 4) (line_at k a2 b4 3) (line_at k a5 b3 2)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b2 5) (line_at k a4 b0 6) (line_at k a6 b5 0)))
def s333_L20 : St := fullState 0x410010800010410410800410400410000410000410000000208000008008208000108208208004100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_20 : ExclT d333 s333_L20 := by
  refine leaf_powers d333_right tp333_right [lineMask [14,190,226,304]] [] 2 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0x2e1406328944964b3d8cc4e211086c100339c02
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0xa025b40360110801
  have a6 := A.neg 6 6 0x280c6512592e567b1086c100329401
  have b1 := B.pos 1 4 0x18ca24b3d884100218c01
  have b2 := B.pos 2 6 0x632892c707b10838100321001
  have b4 := B.neg 4 3 0xa03192c963313ae0f6211086c100331802
  have b6 := B.neg 6 7 0x280c6572b944a24b258cd707b168b44e211086c10074a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^5*(4+4*y+y^2))*((-1)*y+y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b2 0) (line_at k a3 b6 1) (line_at k a4 b4 2))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^9*(4+4*y+y^2))*((-1)+y^2+2*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b2 0) (line_at k a3 b6 1) (line_at k a6 b1 3))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(-3)*y+(-3)*y^2+(-1)*y^3)*f0+((-1)+y+2*y^2+y^3)*f1) one_ne_zero
def s333_L21 : St := fullState 0x410010400010400410400410008410400400200410000000208010400008208010008208208000200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_21 : ExclT d333 s333_L21 := by
  refine leaf_powers d333_right tp333_right [lineMask [112,190,219]] [(lineMask [39,166,202],lineMask [64,129,238]),(lineMask [39,166,202],lineMask [129,214,250]),(lineMask [39,166,202],lineMask [129,160,219]),(lineMask [39,166,202],lineMask [51,129,232]),(lineMask [39,166,202],lineMask [27,129,232]),(lineMask [39,166,202],lineMask [51,129,238]),(lineMask [39,166,202],lineMask [27,129,238])] 2 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0x2c5404b1086c120118c02
  have a1 := A.pos 1 3 0x2c5404b1086c120318c02
  have a2 := A.pos 2 5 0x2c540512892c964b3d9ec42211086c120539c02
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0xa019b28120110801
  have a5 := A.neg 5 4 0x28096337d06c120218c01
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 2 0xcc120108401
  have b2 := B.pos 2 4 0x6a2892c667b20084120221001
  have b3 := B.neg 3 1 0xa0198cc42b12586c120121002
  have b4 := B.neg 4 3 0xa0258cc66b11086c120321002
  have b5 := B.neg 5 5 0xa028944963319ac44e271086c120531802
  have b6 := B.neg 6 7 0xa02b95ca251258cc66b1168b44e271086c120742002
  refine ⟨bad1 ?_ (bad0),badP1 ?_ (badP1 ?_ (badP1 ?_ (badP1 ?_ (badP1 ?_ (badP1 ?_ (badP1 ?_ (badP0)))))))⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(8*y+28*y^2+58*y^3+81*y^4+81*y^5+58*y^6+28*y^7+8*y^8+y^9))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b2 0) (line_at k a3 b6 1) (line_at k a4 b3 2)))
  · intro u v u' v' _ _ _ _ k k'
    have d0 : α^2*β*((1+y)^9*(4+4*y+y^2))*(1+(-1)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k' a1 b2 1) (line_at k' a2 b4 3) (line_at k' a4 b6 0))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^2*(4+4*y+y^2))*(y+(-1)*y^2+(-2)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a4 b0 6))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+y)*f0+((-1))*f1) one_ne_zero
  · intro u v u' v' _ _ _ _ k k'
    have d0 : α^2*β*((1+y)^2*(4*y+4*y^2+y^3))*(1+(-1)*y+(-2)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a4 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^6*(4*y+4*y^2+y^3))*(1+(-1)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k' a2 b4 3) (line_at k' a4 b2 4) (line_at k' a5 b0 5))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)*y)*f0+(1+y)*f1) one_ne_zero
  · intro u v u' v' _ _ _ _ k k'
    have d0 : α^2*β*((1+y)^2*(4+4*y+y^2))*(y+(-1)*y^2+(-2)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a4 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^3*(4+4*y+y^2))*(1+y+(-3)*y^3+(-3)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k' a2 b4 3) (line_at k' a3 b1 6) (line_at k' a4 b3 2))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+(-1)*y)*f0+(1)*f1) one_ne_zero
  · intro u v u' v' _ _ _ _ k k'
    have d0 : α^2*β*((1+y)^2*(4+4*y+y^2))*(y+(-1)*y^2+(-2)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a4 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4+4*y+y^2))*(1+2*y+2*y^2+(-1)*y^3+(-2)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k' a1 b0 2) (line_at k' a2 b4 3) (line_at k' a4 b5 1))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-2)+(-2)*y+2*y^3+y^4)*f0+(1+(-2)*y^2+(-1)*y^3)*f1) one_ne_zero
  · intro u v u' v' _ _ _ _ k k'
    have d0 : α^2*β*((1+y)^2*(4*y+4*y^2+y^3))*(1+(-1)*y+(-2)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a4 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^4*(4*y+4*y^2+y^3))*(1+(-1)*y+(-5)*y^2+(-7)*y^3+(-4)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k' a0 b3 6) (line_at k' a2 b4 3) (line_at k' a4 b5 1))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+2*y+4*y^2+3*y^3+y^4)*f0+((-1)*y+(-1)*y^2)*f1) one_ne_zero
  · intro u v u' v' _ _ _ _ k k'
    have d0 : α^2*β*((1+y)^2*(4+4*y+y^2))*(y+(-1)*y^2+(-2)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a4 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^5*(4+4*y+y^2))*(1+2*y+y^2+(-6)*y^3+(-12)*y^4+(-11)*y^5+(-5)*y^6+(-1)*y^7) = 0 := by linear_combination (det_line (line_at k' a1 b0 2) (line_at k' a2 b4 3) (line_at k' a4 b6 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-3)+(-6)*y+(-7)*y^2+(-4)*y^3+(-1)*y^4)*f0+(1+y)*f1) one_ne_zero
  · intro u v u' v' _ _ _ _ k k'
    have d0 : α^2*β*((1+y)^2*(4*y+4*y^2+y^3))*(1+(-1)*y+(-2)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a0 b5 4) (line_at k a3 b2 5) (line_at k a4 b0 6))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^4*(4*y+4*y^2+y^3))*(1+(-3)*y+(-15)*y^2+(-28)*y^3+(-28)*y^4+(-17)*y^5+(-6)*y^6+(-1)*y^7) = 0 := by linear_combination (det_line (line_at k' a0 b3 6) (line_at k' a2 b4 3) (line_at k' a4 b6 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((2/3)+(7/3)*y+(22/3)*y^2+10*y^3+(23/3)*y^4+(10/3)*y^5+(2/3)*y^6)*f0+((1/3)+(-2/3)*y+(-2/3)*y^2)*f1) one_ne_zero
def s333_L22 : St := fullState 0x410010400010410410400410400410400410000410000000004000208008208010400208208010000
set_option maxRecDepth 100000 in
theorem l333_22 : ExclT d333 s333_L22 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L23 : St := fullState 0x410010400010410410400410400410400410000410000000208000208008208008208208208008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_23 : ExclT d333 s333_L23 := by
  refine leaf_powers d333_right tp333_right [lineMask [75,129,190]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0xb85014496271086c120421002
  have a2 := A.pos 2 3 0xb85014496391c8cc66633189c421b04824120642002
  have a3 := A.neg 3 0 0x1
  have b3 := B.neg 3 0 0x328c627741ec360018c02
  have b4 := B.neg 4 1 0x28096331989d70511086c120229402
  have b6 := B.neg 6 3 0x280ae572892c66335c0b45a271086c120639c02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 5) (line_at k a2 b4 3) (line_at k a3 b6 1)))
def s333_L24 : St := fullState 0x410010400010410010400410400210400410000210000000208000208008208000208208208004200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_24 : ExclT d333 s333_L24 := by
  refine leaf_powers d333_right tp333_right [lineMask [190,250,304]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 2 0x28096337d06c120218c01
  have a6 := A.neg 6 3 0xa02892c672a1086c120321001
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0xcc120108401
  have b6 := B.neg 6 3 0x280ae572892c66335c0b45a271086c120639c02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a5 b0 5) (line_at k a6 b1 3)))
def s333_L25 : St := fullState 0x410010400010400410400410008410400400200410000000208000208008208008200208208008004
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_25 : ExclT d333 s333_L25 := by
  refine leaf_powers d333_right tp333_right [lineMask [2,190,280]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0x2c54063258fcd2210d83c040229402
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 2 0xa03192c7efa3486c1e0221001
  have b0 := B.pos 0 0 0x1
  have b5 := B.neg 5 2 0x280c6512892c7e02589a44e271086c1e0439c02
  have b6 := B.neg 6 3 0x280c6572b944a24b1f8096269168b44e271086c1e064a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b0 2) (line_at k a3 b6 1) (line_at k a5 b5 0)))

def s333_L26 : St := fullState 0x20010010400800410410400010400410400410000410000000208010008008208000208208208008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_26 : ExclT d333 s333_L26 := by
  refine leaf_powers d333_right tp333_right [lineMask [75,129,190]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0xb85014496271086c120421002
  have a2 := A.pos 2 3 0xb85014496391c8cc66633189c421b04824120642002
  have a3 := A.neg 3 0 0x1
  have b3 := B.neg 3 0 0x12a7d15c1f3c8312c4e0021002
  have b4 := B.neg 4 1 0x28096331989d70511086c120229402
  have b6 := B.neg 6 3 0x280ae572892c66335c0b45a271086c120639c02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 5) (line_at k a2 b4 3) (line_at k a3 b6 1)))
def s333_L27 : St := fullState 0x410800400010410010400410400410400410000410000010008000208400208008208008208008200
set_option maxRecDepth 100000 in
theorem l333_27 : ExclT d333 s333_L27 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L28 : St := fullState 0x420010400010400410400410400410400410000410000000210000004008210000104208200004104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_28 : ExclT d333 s333_L28 := by
  refine leaf_powers d333_right tp333_right [lineMask [2,190,280],lineMask [33,76,98]] [] 2 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 3 0x2e1407c288e06432311304e2104020040339c02
  have a1 := A.pos 1 5 0x2e1407c288e06432311304e2104020040539c02
  have a2 := A.pos 2 7 0x2e1407c288e07038190c8643231188c44c1388410080402004075ac02
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 4 0xd65c15c65067409c040221001
  have b0 := B.pos 0 3 0x2e0f851260e1406213884040329402
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 4 0x1f0703231084100218c01
  have b5 := B.neg 5 6 0x7c288e0646213884100321001
  have b6 := B.neg 6 8 0x1f0ae511c0c8c42d13884100429401
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^6*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b0 2) (line_at k a3 b6 1) (line_at k a5 b5 0)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^8*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b4 5) (line_at k a1 b3 6) (line_at k a2 b0 0)))
def s333_L29 : St := fullState 0x420010400010400410400410400410400410000410000000210010410008210010400208200010000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_29 : ExclT d333 s333_L29 := by
  refine leaf_powers d333_right tp333_right [lineMask [16,129,190,280],lineMask [112,190,226]] [] 2 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0x2e1407c28900d44c13884200129402
  have a2 := A.pos 2 5 0x2e1407c2890080401d0e8d46a351304e210804020054a402
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0xbe2bba05a0110801
  have a5 := A.neg 5 4 0xee5f15caf18740b45a0221001
  have b2 := B.pos 2 5 0x2e0f85126100743a501a84e2108040200539c02
  have b4 := B.neg 4 4 0x1f0803a35084200218c01
  have b5 := B.neg 5 6 0x7c28900746a13884200321001
  have b6 := B.neg 6 8 0x1f0ae51200e8d42d13884200429401
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4+4*y+y^2))*(1+(-1)*y+(-1)*y^2+(-1)*y^3) = 0 := by linear_combination (det_line (line_at k a0 b2 2) (line_at k a2 b4 3) (line_at k a5 b5 0))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^6*(4+4*y+y^2))*(y+(-1)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a0 b2 2) (line_at k a3 b6 1) (line_at k a5 b5 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+(-1)*y+(-2)*y^2+(-1)*y^3)*f0+(2+2*y+y^2)*f1) one_ne_zero
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^6*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b2 0) (line_at k a3 b6 1) (line_at k a4 b4 2)))
def s333_L30 : St := fullState 0x420010400010400410400410400410400410000410000000210000208008210008208208200008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_30 : ExclT d333 s333_L30 := by
  refine leaf_powers d333_right tp333_right [lineMask [9,190,280],lineMask [190,250,304]] [] 1 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0x3894ca61c8e5a0210783c120229402
  have a3 := A.neg 3 0 0x1
  have a5 := A.neg 5 2 0xe2530e473126803c120221001
  have a6 := A.neg 6 3 0x10071298723919caa24d007824120331801
  have b0 := B.pos 0 1 0x2e0f851260e540631989c420229402
  have b1 := B.pos 1 2 0xb83e144983919a80c62710824120431802
  have b5 := B.neg 5 3 0x7c288e4666313884120321001
  have b6 := B.neg 6 4 0x1f0ae511c8ccc62d13884120429401
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b1 2) (line_at k a3 b6 1) (line_at k a5 b5 0)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a5 b0 5) (line_at k a6 b1 3)))
def s333_L31 : St := fullState 0x410010400010410410400410400410400410000410000000208010410008208010400410400000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_31 : ExclT d333 s333_L31 := by
  refine leaf_powers d333_right tp333_right [lineMask [46,268,322]] [] 4 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a5 := A.neg 5 5 0x50a2500771c0e0572b95cae579846231188c41a0ce840a045c055ac04
  have a6 := A.neg 6 7 0xee773b9dca640a04a25128900743a1d50a853098389c4e2682f8e070170b85c0773804
  have b3 := B.neg 3 1 0x281406432190c85728944a2285c2e1027b3d9ec963a1d08844015ac04
  have b4 := B.neg 4 3 0x281406432190c8572b95ca24b5c2e10281409ec743a1408844035ac04
  have b6 := B.neg 6 7 0x281406432190c8572b95ca25128944a24b5c2e10281409ec743a170b85c2e1408844077bc04
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^6*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b6 4) (line_at k a5 b3 2) (line_at k a6 b4 0)))
def s333_L32 : St := fullState 0x410010400010410410400410400410400410000410000000208000004008208000104410400008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_32 : ExclT d333 s333_L32 := by
  refine leaf_powers d333_right tp333_right [lineMask [129,166,202]] [] 4 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a2 := A.pos 2 7 0x2e170a05015ca2512892c964b409ecf67b140a050221102412075ac04
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0xbe5314412e2680b81e0121002
  have b0 := B.pos 0 1 0x1429e4f2793c8040200ee40a04af30984c2552a8944a24e8311885c0163004
  have b2 := B.pos 2 5 0x2e170813d9ecf64b1c0e07038190c864321108940a031188c4622b944a2511403c1e0f0782412058c404
  have b4 := B.neg 4 2 0x1ecae4b40944500118c02
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(4*y+8*y^2+17*y^3+37*y^4+55*y^5+50*y^6+27*y^7+8*y^8+y^9))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b4 3) (line_at k a3 b2 5) (line_at k a4 b0 6)))
def s333_L33 : St := fullState 0x410010400010410410400410400410400410000410000000208000208008208008208410400010000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_33 : ExclT d333 s333_L33 := by
  refine leaf_powers d333_right tp333_right [lineMask [129,166,202],lineMask [190,250,304]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a2 := A.pos 2 3 0xfc72333498c200318c02
  have a3 := A.neg 3 0 0x1ec72331408970a031944960029402
  have a4 := A.neg 4 1 0x1123495c5d00773a1020121002
  have a5 := A.neg 5 2 0x1423495caf308c461020221002
  have a6 := A.neg 6 3 0xe8501ec7e3319cf254ca5c1a4200331802
  have b0 := B.pos 0 0 0x1
  have b1 := B.pos 1 1 0x18c7e33348e4200118c02
  have b2 := B.pos 2 2 0xcc200108401
  have b4 := B.neg 4 1 0xa03d8fc6633142e0d25125888200131802
  have b6 := B.neg 6 3 0x280f6511f8cc66285c1a4962e17088200339c02
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^1*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a2 b4 3) (line_at k a3 b2 5) (line_at k a4 b0 6)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a5 b0 5) (line_at k a6 b1 3)))
def s333_L34 : St := fullState 0x410800400010410010400410400410400410000410000010008000208400208008208410400010000
set_option maxRecDepth 100000 in
theorem l333_34 : ExclT d333 s333_L34 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L35 : St := fullState 0x420010400010400410400410400410400410000410000000210000208008210008208410400010000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_35 : ExclT d333 s333_L35 := by
  refine leaf_powers d333_right tp333_right [lineMask [76,129,190],lineMask [190,250,304]] [] 2 0 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0x100001
  have a2 := A.pos 2 3 0xfc72333498c200318c02
  have a3 := A.neg 3 0 0x69260a020b8501f07e0021002
  have a5 := A.neg 5 2 0xfc66288c3e8200218c02
  have a6 := A.neg 6 3 0x280c651289306628954a9707c1c888440339c02
  have b0 := B.pos 0 1 0x3a0f84c6518c500118c02
  have b1 := B.pos 1 2 0xb83e1307ea0348a0200221002
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 2 0x130440108401
  have b6 := B.neg 6 4 0x51260b8440210801
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(4*y+6*y^2+4*y^3+y^4))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 6) (line_at k a2 b4 3) (line_at k a3 b6 1)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^3*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a5 b0 5) (line_at k a6 b1 3)))
def s333_L36 : St := fullState 0x410010400010410410400410400410400410000410000010410000004410410000104410400004104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_36 : ExclT d333 s333_L36 := by
  refine leaf_powers d333_right tp333_right [lineMask [190,226,304],lineMask [76,130,190]] [] 1 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0xb850148642811020040421002
  have a2 := A.pos 2 3 0xb8501487038190c86462310a0440804020040642002
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 1 0xb8193a0040110801
  have a6 := A.neg 6 3 0xa02c148652a14088100321001
  have b1 := B.pos 1 2 0x2e0a44c260c9402811020040429402
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 1 0x130440108401
  have b6 := B.neg 6 3 0x160a44c170a0440318c01
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a4 b4 2) (line_at k a6 b1 3)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 6) (line_at k a2 b4 4) (line_at k a3 b6 1)))
def s333_L37 : St := fullState 0x20010010400800410410400010400410400410000410000000208000004410410008004410400000104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_37 : ExclT d333 s333_L37 := by
  refine leaf_powers d333_right tp333_right [lineMask [2,190,329],lineMask [190,226,304]] [] 1 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0xb850148642811020040221002
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 1 0xb8193a0040110801
  have a6 := A.neg 6 3 0xa02c148652a14088100321001
  have b0 := B.pos 0 1 0x2e0a44c26021403214088040229402
  have b1 := B.pos 1 2 0x2e0a44c260c9402811020040429402
  have b4 := B.neg 4 1 0x130440108401
  have b5 := B.neg 5 2 0x52260a0440210801
  have b6 := B.neg 6 3 0x160a44c170a0440318c01
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(4*y+5*y^2+2*y^3))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b0 2) (line_at k a3 b6 1) (line_at k a6 b5 0)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a4 b4 2) (line_at k a6 b1 3)))

def s333_L38 : St := fullState 0x410010800010410410800410400410000410000410000000208000004410410000108410400004100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_38 : ExclT d333 s333_L38 := by
  refine leaf_powers d333_right tp333_right [lineMask [190,226,304]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 1 0xa029340440110801
  have a6 := A.neg 6 3 0xa031160a452264acf63814088440331801
  have b1 := B.pos 1 2 0x622c148987b1c0a0440221001
  have b4 := B.neg 4 1 0x280c458260cd707b1c088440229402
  have b6 := B.neg 6 3 0x280c4582c160a452260cd707b1c0b85c281408844064a402
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a4 b4 2) (line_at k a6 b1 3)))
def s333_L39 : St := fullState 0x410010400010410410400410400410400410000410000010410000000410410000002820000004104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_39 : ExclT d333 s333_L39 := by
  refine leaf_powers d333_right tp333_right [lineMask [14,250,304]] [] 4 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0x461dca6532814058803405e29148381c0139c04
  have a5 := A.neg 5 4 0xa618be81c0110801
  have a6 := A.neg 6 6 0x2994c822c1306231954a8f852148381c0339c02
  have b0 := B.pos 0 3 0xb85c1f0b05226130980e072994c82188c4522914808040352804
  have b1 := B.pos 1 5 0x461dca653160984c2613200d0502805e29148381c054a404
  have b2 := B.pos 2 7 0xb85c1f0b05226130983118a994c82148a4520e07008040752804
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^8*(4*y+8*y^2+13*y^3+17*y^4+14*y^5+6*y^6+y^7))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a0 b2 0) (line_at k a5 b0 5) (line_at k a6 b1 3)))
def s333_L40 : St := fullState 0x20010010400800410410400010400410400410000410000010410000200410410008004410400000104
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_40 : ExclT d333 s333_L40 := by
  refine leaf_powers d333_right tp333_right [lineMask [76,130,190]] [] 1 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0xb850148642811020040421002
  have a2 := A.pos 2 3 0xb850148a45226130647c3e0a0442211020040642002
  have a3 := A.neg 3 0 0x1
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 1 0x130440108401
  have b6 := B.neg 6 3 0x160a44c170a0440318c01
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 6) (line_at k a2 b4 4) (line_at k a3 b6 1)))
def s333_L41 : St := fullState 0x410010800010410410800410400410000410000410000010410000008410410000108410400004100
set_option maxRecDepth 100000 in
theorem l333_41 : ExclT d333 s333_L41 :=
  orbit_leaf (by decide) [false,false] (by decide +kernel) l333_40
def s333_L42 : St := fullState 0x20010010800800410410800010400410000410000410000010410000208410410008008410400000100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_42 : ExclT d333 s333_L42 := by
  refine leaf_powers d333_right tp333_right [lineMask [190,226,304]] [] 1 3 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 1 0xa029340440110801
  have a6 := A.neg 6 3 0x280c65229132567c11088100329401
  have b1 := B.pos 1 2 0x18ca44c3e088100218c01
  have b4 := B.neg 4 1 0x280c64c198a1707c11088100229402
  have b6 := B.neg 6 3 0xa031960b0522913066b83e0b85c2811088100642002
  refine ⟨bad1 ?_ (bad0),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a4 b4 2) (line_at k a6 b1 3)))
def s333_L43 : St := fullState 0x410010800010400410800410008410000400200410000010410000008410410000100410400004104
set_option maxRecDepth 100000 in
theorem l333_43 : ExclT d333 s333_L43 :=
  orbit_leaf (by decide) [false,false] (by decide +kernel) l333_37
def s333_L44 : St := fullState 0x20010010400800410010400010400210400410000210000010410000200410410000004410400004104
set_option maxRecDepth 100000 in
theorem l333_44 : ExclT d333 s333_L44 :=
  orbit_leaf (by decide) [false] (by decide +kernel) l333_38
def s333_L45 : St := fullState 0x410010400010410410400410400410400410000410000010410000000410410000002410400000082
set_option maxRecDepth 100000 in
theorem l333_45 : ExclT d333 s333_L45 :=
  leaf_all d333_right tp333_right [] [] (fun _ _ _ _ _ => ⟨bad0, badP0⟩) (by decide +kernel)
def s333_L46 : St := fullState 0x410010400010410410400410400410400410000410000010410000208410410008208820000010000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_46 : ExclT d333 s333_L46 := by
  refine leaf_powers d333_right tp333_right [lineMask [76,99,214,304],lineMask [63,190,226,250]] [] 4 0 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 4 0x100001
  have a2 := A.pos 2 6 0xfc72333498c200318c02
  have a3 := A.neg 3 1 0x691c8cc5229082e170a05018c7e0131804
  have a4 := A.neg 4 3 0x28140631f8cc6633148a594ca6532970b8348e420034a404
  have a5 := A.neg 5 5 0xee3e1f0b0391c8cc67188643200d03198c5e0542004
  have a6 := A.neg 6 7 0x28140632c160b0581f8cc6633954aa552a5c2e0d239148a420075ac04
  have b0 := B.pos 0 1 0x10c863b8f87c2c0e4731880340c663198cc5e0142004
  have b1 := B.pos 1 3 0xb85c18c984c261307ea0501a47233148a4200342004
  have b2 := B.pos 2 5 0x2e1706926130984c1c8cd40a0318fc52290804020054a404
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 2 0x1f0f83f1c8ccd26329148200129402
  have b6 := B.neg 6 6 0x1f0f83f1c8ccd263178bc200329402
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4+4*y+y^2))*((-1)+y^2+2*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a1 b3 6) (line_at k a2 b0 1) (line_at k a6 b1 3))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^10*(4+4*y+y^2))*(y+(-1)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a2 b0 1) (line_at k a4 b2 4) (line_at k a6 b1 3))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+y+2*y^2+y^3)*f0+(1+3*y+3*y^2+y^3)*f1) one_ne_zero
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^9*(4+4*y+y^2))*((-1)+y+y^2+y^3) = 0 := by linear_combination (det_line (line_at k a1 b2 0) (line_at k a4 b4 2) (line_at k a5 b0 5))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^6*(4+4*y+y^2))*((-1)*y+y^3+y^4) = 0 := by linear_combination (det_line (line_at k a1 b2 0) (line_at k a3 b6 1) (line_at k a4 b4 2))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+y+2*y^2+y^3)*f0+((-2)+(-2)*y+(-1)*y^2)*f1) one_ne_zero
def s333_L47 : St := fullState 0x20010010400800410410400010400410400410000410000010410010008410410000208820000010000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_47 : ExclT d333 s333_L47 := by
  refine leaf_powers d333_right tp333_right [lineMask [16,76,190,329],lineMask [76,99,214,304]] [] 4 0 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 0 0x1
  have a1 := A.pos 1 4 0x100001
  have a2 := A.pos 2 6 0x160a44c411f0520318c02
  have a3 := A.neg 3 1 0x208f8391c8cc6629148a570b850280c6632c14898014a404
  have a4 := A.neg 4 3 0xa05018cc65829130663314b2994ca652e170823e0e4720352804
  have a6 := A.neg 6 7 0x281406331960b0582c160a44c198ce552a954a970b8411f07239148a452076b404
  have b0 := B.pos 0 1 0x2e170823e130984c1c8e540a03198cb052198cc52014a404
  have b1 := B.pos 1 3 0x2e1706331960a44c26130984c50281047c1c8e46633148a452035ac04
  have b2 := B.pos 2 5 0x2e170823e130984c1c8e4663350280c6632c14852100804020055ac04
  have b3 := B.neg 3 0 0x1
  have b5 := B.neg 5 4 0x130520108401
  have b6 := B.neg 6 6 0x7c2c1489882178bc520321002
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^4*(4+4*y+y^2))*(1+(-2)*y^2+(-4)*y^3+(-3)*y^4+(-1)*y^5) = 0 := by linear_combination (det_line (line_at k a0 b2 2) (line_at k a1 b3 6) (line_at k a3 b6 1))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^6*(4+4*y+y^2))*(2*y+y^2+(-3)*y^3+(-6)*y^4+(-4)*y^5+(-1)*y^6) = 0 := by linear_combination (det_line (line_at k a0 b2 2) (line_at k a3 b6 1) (line_at k a6 b5 0))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination (1+(-2)*y+(-3)*y^2+(-1)*y^3)*f0+(1+2*y+y^2)*f1) one_ne_zero
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^10*(4+4*y+y^2))*((-1)+y^2+2*y^3+y^4) = 0 := by linear_combination (det_line (line_at k a1 b3 6) (line_at k a2 b0 1) (line_at k a6 b1 3))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^10*(4+4*y+y^2))*(y+(-1)*y^3+(-1)*y^4) = 0 := by linear_combination (det_line (line_at k a2 b0 1) (line_at k a4 b2 4) (line_at k a6 b1 3))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+y+2*y^2+y^3)*f0+(1+3*y+3*y^2+y^3)*f1) one_ne_zero
def s333_L48 : St := fullState 0x410010800010410410800410400410000410000410000010410000210410410008200820000010000
set_option maxRecDepth 100000 in
theorem l333_48 : ExclT d333 s333_L48 :=
  orbit_leaf (by decide) [false] (by decide +kernel) l333_47
def s333_L49 : St := fullState 0x20010010800800410410800010400410000410000410000010410000208410410008008820000008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_49 : ExclT d333 s333_L49 := by
  refine leaf_powers d333_right tp333_right [lineMask [190,226,304],lineMask [76,130,190]] [] 2 0 0 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a1 := A.pos 1 2 0x100001
  have a2 := A.pos 2 3 0x160a44c411f0520318c02
  have a3 := A.neg 3 0 0x2904ae1400010802
  have a4 := A.neg 4 1 0x280f85829025a0d05c208980129402
  have a6 := A.neg 6 3 0xa03e160a43319cae56b841130120331802
  have b1 := B.pos 1 2 0xcc120108401
  have b3 := B.neg 3 0 0xa0198cc52b826130120021002
  have b4 := B.neg 4 1 0x280f858198cd708229130120129402
  have b6 := B.neg 6 3 0xa03e160a43319ae1044c178bc120331802
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) (-1) (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a3 b6 1) (line_at k a4 b4 2) (line_at k a6 b1 3)))
  · intro u v _ _ k
    exact det_nonzero (α^2*β*((1+y)^2*(2*y+y^2))) 1 (by positivity) (by norm_num)
      (by linear_combination (det_line (line_at k a1 b3 6) (line_at k a2 b4 4) (line_at k a3 b6 1)))
def s333_L50 : St := fullState 0x410010400010410410400410400410400410000410000010410000208410410008208410400008200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem l333_50 : ExclT d333 s333_L50 := by
  refine leaf_powers d333_right tp333_right [lineMask [63,190,226,250],lineMask [40,76,99,214]] [] 2 3 3 (by decide) ?_ (by decide +kernel)
  intro a b c α β y ha hb hy A B
  have a0 := A.pos 0 1 0x2e1405214088120118c02
  have a1 := A.pos 1 3 0x2e1405214088120318c02
  have a2 := A.pos 2 5 0x2e140521c8e466333198c502204824120539c02
  have a3 := A.neg 3 0 0x1
  have a4 := A.neg 4 2 0xa019b28120110801
  have a5 := A.neg 5 4 0x280a4337d088120218c01
  have b0 := B.pos 0 1 0x2e0a44c260254033198a0440129402
  have b2 := B.pos 2 5 0xb82913098391ca8050220783c120531802
  have b3 := B.neg 3 0 0x1
  have b4 := B.neg 4 2 0x130440108401
  have b5 := B.neg 5 4 0x52260a0440210801
  have b6 := B.neg 6 6 0x160a44c170a0440318c01
  refine ⟨bad1 ?_ (bad1 ?_ (bad0)),badP0⟩
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^7*(4+4*y+y^2))*((-1)+y+y^2+y^3) = 0 := by linear_combination (det_line (line_at k a1 b2 0) (line_at k a4 b4 2) (line_at k a5 b0 5))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^4*(4+4*y+y^2))*((-1)*y+y^3+y^4) = 0 := by linear_combination (det_line (line_at k a1 b2 0) (line_at k a3 b6 1) (line_at k a4 b4 2))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+y+2*y^2+y^3)*f0+((-2)+(-2)*y+(-1)*y^2)*f1) one_ne_zero
  · intro u v _ _ k
    have d0 : α^2*β*((1+y)^7*(4+4*y+y^2))*((-1)+y+y^2+y^3) = 0 := by linear_combination (det_line (line_at k a0 b5 5) (line_at k a2 b0 1) (line_at k a4 b2 4))
    have f0 := (mul_eq_zero.mp d0).resolve_left (by positivity)
    have d1 : α^2*β*((1+y)^4*(4+4*y+y^2))*((-1)*y+y^3+y^4) = 0 := by linear_combination (det_line (line_at k a0 b5 5) (line_at k a1 b3 6) (line_at k a2 b0 1))
    have f1 := (mul_eq_zero.mp d1).resolve_left (by positivity)
    exact absurd (show (1:ℝ) = 0 by linear_combination ((-1)+y+2*y^2+y^3)*f0+((-2)+(-2)*y+(-1)*y^2)*f1) one_ne_zero

def s333_0 : St := eval% sharedState 0x70e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387f1e3c000003c070e1c00011c03870fe3c70e01c387 0x100000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_0 : ExclT d333 s333_0 := search_sound d333_right (eval% searchData d333 s333_0 174 0x27b7568a210126fae57e1c71f4588b2b817b6fbc3a58f17ba67c793698628841ddc7114439bc65a1ad896a43c29c23267cc2e286486fe3e44b87678b05e6ff464fc9b93b943321ed5df507689648fae0859d9ee0a39d91e19899411483821b94c888bcad5ce7e4d6a08f3322c218d5e213373c414c23c079390a71f3c31f15e08d73025988a54a3286dceef84f516bbb89a1d8b44e298a3a3b1aebf31b9bafe05fb1f962f30e2281e38d7522c6e9d9db8dccf17f66c5073181504f1e8ede5995ebf1a2d44479462e96e52e66a5e83261a2a8c3ecbcffd32696aeac1e77)
  (all1 l333_0 all0) 174 (by decide +kernel)
def s333_1 : St := eval% sharedState 0x10a043f811e00870e12c30e0043060ae18400410204f1204000021c05060c00820801860820820801c304 0x400000000000000000000000008200000000008008000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_1 : ExclT d333 s333_1 := search_sound d333_right (eval% searchData d333 s333_1 641 0xa15dccff06967d10c7fb8a2ea2d81a238743f798e9703e36eb1a3fda58ccdb15c970120eb785b36f98307d2760b3118714000ed69ca9f7e155c2c88f03e2dc6c9bb17a4f58711eff98ad9dcbff33676976533e3d00790e5800b12848f1c860604526b0c5ccae51cb293cc49c374e17b29b39c6c93cf0e372ad17c43376367eaa927ececf919cc91913860eb6ef297f134b7db3d8e4c5502229ea6d0d04e231a51b7ce3f946a1754fb4188bdd95a9cc69e91837d1f2f9934e7088c3e709a2272fb54fb2f79799f7f388c7885908afb98a33bea371c1bd9dd6e3b068b10bae7fc4a119f545d28f121acdfa70a876c6e09eb886916745ef8a3afc7d4e8bc0ffc5c2222fd231dd9e311261511c2abbdccda1ae93671a84aed3d8a2fbfc8bede070a67cdc3c5405f140e87aead1996c31018df53b781cca54fa0a7ca330e4bd840311da16bd2338513b43224ac9dd4df4cdb10e4f89f151d2e380150fa20c30751ee8c4f642bd6b8e3e175984fb68d1a96f98d82372cec7230fd10e2597450ffd6df2c0c0ffc4acd49d2ed6799165de33f9350c64970cf640e8a7f27c7f39dc21b7466276efc33623ac4b17de2e1d62ce4cc1ac0c942b7fb610f6c3c0187f07cf12502929787d9c84ae4728f5b15e6f8d352d5401673f6852628660951332f7d4b9c05b240758a52a3f1c0384aef5e99086d7e370fbc40c33c1a1c3d47897f421a2c8b79a799906504bb9a8dec21f8f139489a296d7cb81b7ce87f5b02be84090700849de47ec01880d32050ffff0043078b7720789fc37f52ac667369d30cb3cccdf2c729b6970ee09d716e8d24e7aeb97a68434c4e5f05cfef5ce60852767226a33373f7cb255c56a8f26cdecdde1faf76efd6345c2c7ecc0a7995437a37cbabb258bf6060f90034c223aa46d3ed51371492225add99b1395a13f4e9950f9911fa09a3db9e6fbb8edd1a38d79028c257f4741074cdc9c1a67e95fc10c16edfec7fddc6929793b1d5a4e0aadf0d96607f3d5759b94e98a1838132bfc14eb409749d64f3eea8645a9318ec1d63a7ba521d1ce0dba2bbccae62f90aa43a61dd9eb5d93d3b31d4c739b4ad61d07881dfb2cbcfaa8d35397d744bfe7470f491d096b6e8dc136ed2cb7eaea515feef414308c885b9aac115624e54b80596a014f49d2e58d168c9f538adcc5ec04f2e126f5e8d36a1f1c54dd8a83bc8f283036d1f08e2a36a8befdf949a402ea47c8e52c15c9a556f902955882b64416f22d6e8287a74ffd9bdcde5a0504a324b07a549b77e02d6e86918b8f7e4a5cc481f49f5682c35076406b4b3ea03bd0944000707dfca02b7fe7504ddcb0f19ac4de6e8e64f09a5dfa581dba62552b1936f12e3aaa0db23474713667e0482900d132e8f0fb591d3d7038df2d2b46ab3ee517602afb70c9e8f27c93121c1e44cac4d711d81ee8a4000f3f98c1cacb6eda879228d6c973d4fdde3557ba394823c98960b4d3ce8d3f8664e61882a6a18de5e64a248d500b0014173949cf75da93bd5a93a26798e73cf00377b57ea975c6865be3adf3bd41cb17df69c649a8c09079b34392617e319bc808a13d247268fe2f5eafef83090e199bc134dd9bb6eb3fe5bb0d28d2654a038014061fb1d96a6b568478da36351eef88cf96c8b33156)
  (all1 l333_21 (all1 l333_22 (all1 l333_23 (all1 l333_24 (all1 l333_25 (all1 l333_26 all0)))))) 641 (by decide +kernel)
def s333_2 : St := eval% sharedState 0x70a0c3f831e01870e12c38e00c3060ae18400410205f1204081061c03061040860e03870020820801c380 0x10000000000000008008000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_2 : ExclT d333 s333_2 := search_sound d333_right (eval% searchData d333 s333_2 599 0x4402081af016146b8760926a31ac45ea992cfcee1badd52b4f68b7d0c1fa51f66b36fbe50db0bab859d022bca29c962d2bd037f7e2c069d5dc65e7ad9c68f89cad7c45573df420c1c013bc1667e640215d56e367addeecbcdbcfe4f9dfd31279b9c34689113f25615161c25caaeb38573b73a2e5a6958da27c95445f34931d47048e3fe3f4667ff52bfc22b0ec6633c1fd04a962f57fcdf507e787da84756f2a25b3b89621cf67ade65131a10ff44e6f4c750e56e76e79847d24479a139980c7a24d92448809b861c70382ffdda3a93877716972d4261b56473690c0b8ddc0eb0cf58181e4a053d15af4b665498b16cc694b1bf90f550ed09e902c4d3d497f630226d4a77743f18d0a4c5c67db90cd0ebd530bb3087fbf90b7edde90bc560352e47efbadf50ec505f96e89c77480c866db6d194e8374d3c3f7f57ec13d4f76a341b292f89fa0f5f14fc639d5ea6f80f3588bdf1ad154a4e9263a9502c521ebf40d466108837e35c490e2957f8baa4e876de3445fb3c47f732e57adbc0830b461f2d037fb7fce258ad5e167545fd359c838af7534b943eb80fabc8b4a850e8b944c726b70c4ac1f7cc38fc37662699b3579e1036edce4cf82aadcaf175c8d7fb59262c4c3b8584da717ef556913204f74fa8c64885676ca3c0ea2c77d7c876401077b09c6086526747844026c4e592833548e8e73b3e72edc4363ad8f44818f4f7e9aebd54997a6ab0a3abf4747ccfea760249fa4039f0bc44e8f13c0d855b8c8e0d6db4cdfba9e6092937a4509ca989d7ba399af9f5f1742bf6a4d6e6b8b4b2e92884c3302b2aadf546ab06f7a774f3ea8ddcd6a692975a6e4a9f9863d5b21d18c1574dced0139ba91356f125e56c239b7f0142cb712e8742cd6f1398d218e9ef3667038af08f3b54d13a4770724547f7f2fa65593860f4bcb91274219ee098f63ea7372c9532e981a89c7a646ed7fb7c3c4468a71a675bce351b2f918ff9f38cb71cc809ca0accc85e53148802b54a370c9cf5cece1e9f29e177f369b194495b849a8cebc3ba8bb5106cb40abe6c8252935f28b4de681fe8cdd998d2290e2e0ca0fa4a1911b71686ee306c1098dfd3be6a4f22646b7bbe6546ccfbd4fc532f9480bde3f6e1c17c1a01a7eb7a1bcda1dbb929fd12e2ea6022f9c68cc2ed4fc3a1c5f6e60a012136168420c725ae0e66078361e7fa36d80b6a6f631b0436d35c270c4b9ab31eaf94a18417e9081f95d1e3d002cc41e081665159ac0b26024d3da684b96757fd1b7e480a7674b0b5fc369e70a038201d6e79d86e717a60946589415b98ba723100123ac57fbf3310cb64cd31ae3168d877b95718b4f7)
  (all1 l333_15 (all1 l333_16 (all1 l333_17 (all1 l333_18 all0)))) 599 (by decide +kernel)
def s333_3 : St := eval% sharedState 0x30a1c3f831e01870e12c38e00c3060ae1c400800000f1204081061c070e1c40860e03870820820801c386 0x800000000000000000000000000000000000008008000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_3 : ExclT d333 s333_3 := search_sound d333_right (eval% searchData d333 s333_3 475 0x8135fe7c4869ab1714db24c5d7cfeeee9df71949d9c7a1e673a10e40ec58ba593408a8f2f9a203a9a1895f8c835ab37a7f2003c9d7c88470518c07380bf1c8fa0bb031611873a72e2729deb78a5186c2064b760b933c959e13dd882b3043533cf42d11dfa29cb2c59bb2bd26127b17698cca901011bd9725add03f876d2571f05f1351d51c5b3cf2029153ded1f397964ddb113a027e72d3e34019d37c922a9cbc99d2718f5462a4de0c51abc66292d900df3e4a3cfb6a80c6bf95239ebc1e2ea528dce9f4ca103bd4a7c3d1f8cf20e77b05258c2d298779ce39a2f140d8037cf654c225f724b3fd59416d12714cbf7d171556b45e90a2c12d3b8541c5b4651511524da50953e0d2d46da2ed9a12dc4d98f6fae57a6e81499462e004e70ff673be8275bcabe20c24539a0e0f249e9a8cc2a8db3abb62d694a7b1a30bffd717e26be59dba25cbd8f1ad53ef58e81765b85215d8e741034b249ec0ac52f33678783aa803ee85d289e1d36b8caf7ea34ef3cd9b035caf949d8983246bdaf7fc82d98413f027eccea27a2cc0d9ec720b8e4f87d5638705aac603b7deb055f87c77e901ea6b03758b00acb7be186538129e51067771ea66708051338e01b4a178ea911de40ddcf5de80541377529023fe1e52514e104e38b157b417be89064bde44a4fade14c92e26c9182a3413ccd1f27c55c35757e8d7138084ff18d7f5d7c1f132fa4a87d5c24e74413ade672fdaf0869507c562b56780794e61cc9427032c201e1b4bb2d88ab4bac0036293837bbe0c132143de7863d2c01f5a124772dab657e0b93af8295d79f08924bb743ed32017f8cf6b2a75c5419660f4a8526e944d2c06008784e2b935261ee6df85c81862825038891f779b602318a229b778dc586fb7579beb4a87bde8b60f803570c79b44b478ded43639be3fc754717f7603edebe87addcf5db13c8c0c17f132b0ff3e1c8b558b1b2b96a7abc7eb6189ec7abf5db79a6cc537d889fd08b20f480d9d595540220de1434e0685d248793c5d4f34f8fc1e5c8aa5509d76893082aa653c)
  (all1 l333_11 (all1 l333_12 (all1 l333_13 (all1 l333_14 all0)))) 475 (by decide +kernel)
def s333_4 : St := eval% sharedState 0x70a1c3f871e01870e16c38e00c3060ae1c400c10205f12040810e1c070e1c40860e03870a20820801c386 0x8008000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_4 : ExclT d333 s333_4 := search_sound d333_right (eval% searchData d333 s333_4 516 0x159c89be8585ab31827d7b6ff41e42f6bbdf433fede292eb6d8f638971740a15466cf568456f48b7ed5291f15273837b750a013619f98175721ed35ee2744713875f437232ae4fdd137886cc1f3cf86fc9283572dc828402584fd0c53b23b5d267cd87cbcb06fc9d7dada3d2f81f58e23bb47dabea3271bc63448e21835c9332343ea49e28e4dcd747810ea6cab93944e8075917f31afe925ed4109a9ae79405d2f4edffc90cb474dbfa8382e62f1ef40c5b7f82e3cefd42d52d9f773b8f97d8906c146efa539762ccb2e06d73aefaf4fbc0dc05f8dc6a0a85a663d82a7640e167cac6a620eca407b1e2be690461e67e401452bc123fccf6205c4bbe4a081bd51c7ff5ff94967793275a72e090fbc5e7dbde3030ee95f02a873ec70122ac6a700bd5b0b2312326f6277dba4b636556593fb3203f8fab7e6a4d35a9f99a4c701003848623e229eab1c0d166eaa85a00b93b62f82cc43dcdcee819bcafca34f95f0c77577ee3e3fb813b257e2bcb9f1ac354e3d8e3c80936bb73ba3662020ee3af578e756727437d4d687204aca0d5d5361ac1d33b82aed8ae650400ed10c130692eeccc0459be138a6c4fb1d0583492655e6713fc7e354e0a10100c5fd1ae07725904a4498a7ce764a7d05944e777d671e0a1887650486d23609ceca479ad815be5f48d3bf8d3d286b0ed0208d3dde53118d4c3a6fe0c5c8b0afa0feadddb0be5c5889d47e75cbc78719e9ad8ee755d1d6d4f0289ba8042aaedcacb15e1c969cf7face3bc38e686cb91f6cf821bdb70ac5cc99672d365d8976deeb81df1d83e3cddd82b5a611da1e743de8223abcd59973f748f8d4e94f49ed7570972a3d8b995732d1c9e18b35ff36e545b81c270e8a042f88b82e0769c0045ec7855886004c8c0783d2117a8187ad9ba574d1e12ffe99b1ab5f31255dd31fafd74fc89492c27f454cd86062003cb1d4b3eb727d2458c6e06e72e5fb2783f12d8963d438dd4d988d4494642bdb4b2eac3d754762e40c0d368ef52d0c8d345c780abdefc135)
  (all1 x333_3 (all1 x333_2 (all1 l333_19 (all1 l333_20 (all1 x333_1 (all1 l333_27 all0)))))) 516 (by decide +kernel)
def s333_5 : St := eval% sharedState 0xa0c3f811e00030e16c38e00430608e1c700c10204f1a240811e3c070e1c408e1e03870e208600018386 0x400000000000000000000000000000000000000000000000008000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_5 : ExclT d333 s333_5 := search_sound d333_right (eval% searchData d333 s333_5 640 0x50246f2ffc43a49730d7f11127f3ba5e2edb32465527df2bc0ed99c9665f4712ed42a6d1c112c8bd1252f4c9ee24b68962037a6afac63c6dd9a19e3fd1f5f76e886b097565ce1e941b6d39799efdcfe024ef47b174439b2cb0c8c670238c486f1320cb907912d3f48a1295c433d9bc0dc2d2a101dd161995b0726cdefc8e1182628583c33cf9e00c7bfd95a87841a7c07b3ff08ed9098a4bdc84aff6e16ac0c1a37ed716d0d700cb8c317175c75a08a7feda3ea9764ba75bca3e0b86498f283b2937a048202e2d24bd3ff36262f4bc7ab2316c668d4d1f861a091b32ebb6fcbe761b61d640f8c916d9ffde9b60c01e158fe928120aa3db222ed72d5a23f454c13bcc67a86e21497201e28eaa8cbb73e55c0637db674cde9974e6cf3bc299cb1931bd5b83f57f01c0e81bad4bd34b22f8093d1e669b125e0a7c236f197a13ba1721d0afde73a6db47c01b7a86c9733cddf68c606b6608e249fa90c4f4d78dd1fdbc6112047f9706a19c9d6d162c365a9f7f637579d00222fc0a3df08ac320713d40df696a1cf759af547b8f365146a3c21130b7a75d9c14ca769c963f6753971da48f9ca4942b6b3fccf4e8e0ebc9ef1230e7672d59ea224ace9d07c02e6562163b3f1825f13ea6ee9e1c83b31466b1d02f1fabe70b71e5ce81d5e568d473f963d04bab77c977516e92925862de235a7961ff95f7576a4ac1f00e6e7214ca1b42e39a679874a7ec2b720f377ed1381a99b3cfa27339ec5850d4ce7e9c020e1982990e382676969a607b5209c8ca5255c85fc62bea88d49f6637af9d9f4dd7eb313d4d99230b5e4ea91c2b18c49700e3285129062c155f5a8fd4e9cc65ac820979e4d7d95d9fefe1da04db1c8d7c014c85de5f1aa565e2584c7d9da35a18ecea1c3802ee33c6f92825f1f2168d2f9aa56f43ad0ac9cfe5f41c4eba0da3f7347bec0abd23a4af83c5e00591ea687648c7aaefc751cead04b8aaa523530ca90418804849c1e74096b8d4af487fc8ad69b5c919d3a24f9d5bbf47549878944ff4ada3ba246911e0de67ba0d2dad6d7ad346b1c01222d577bb9c28ff5c3735fde56077245224b61895bf217c858901de08dba081631ada1d8eebd02cbd560ba5284e9f80e14f4e92e06d8f9ec709916bcfa7d33b647e005be0fbbb25d9ddeb1ba5bc9cbacd6789ff2635929c792128a9a18a854c0b8d8eb9bf9c11e03ea79d08ebd47ccced761e2ee952d740c661372b2640cc03a21f77a592e228081685b1c798f79a93ee1931ccf914e4e4811928e6a3d8fcc989c4c0f09)
  (all1 l333_29 (all1 l333_30 all0)) 640 (by decide +kernel)

def s333_6 : St := eval% sharedState 0x70a1c3f871e01870e16c38e01c3060ae1c700c10205f1a240811e3c070e1c408e1e03870e20860001c386 0x8000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_6 : ExclT d333 s333_6 := search_sound d333_right (eval% searchData d333 s333_6 651 0x70191aa615fe90d59e676d01e858d5373f59e3e7f28ab650ff8e60cafd4a2c8415fbffc1cd71a9cd36a6293a1932c4259bbb751f9eea384af49213e02e3ce580b8a56427c6102004cba7490713acccbcafd83f45a0bcddb11519823c66080c63034168efc12409d2fdcc1a604281b50615574beac2810e0028100c4f51c6cb5138185e6ada9e86bb4e665f7a3c7ef99040895ead1999d32ec0d2c7b8828a305999587ce1c57865729feb0a9b39080f2c6c874ccccf5d72a5b8ef07fc07aeb01f4a5103daad32a2ce2e200d260f01aeb09f056e2da7d05fc05433a33e60a81a24170d8f683b2c8aa25260f3fcdac7527b09c0aa69404204679a47492810a8680e07b5cf6bd0deb516fd7dec8931ae0217877a9b10ea46b3546570e066c21c8b6ad42a30a4a11fe3904b6c93d31c32a816b6fe0eb97f4b8fd68d13aaaba61727882475a9730c0197be362f09fbf68ad98f19c2cfd11faf8ae1fbdd579903fc5ab9cb7bbc7fdd0cf8e830df5e0d5fa7cfc0239ad296c82a36b50b617e56e3820e18a12371b7bd0cfeb7fc78fe4c2eded66431975aa56798a29331d3c10fc5709a4a5fdf49b218cc757bc4a4e7d48bf8949a758232e7e95f27fe31085a81b6ad0e78f9506f15b42491490304af74ed5b830c7a57095d0882e936faa8be214264304518d95ee63a9efdda2515933b630949d40e4f1a4e105f97456d69d299234ec3afb2013006fc58ddeafa736204764e1dead2a800d293d81043ce8ceb553460322408b364f7fd3a28145fcbc353afd4e19719d43d81b8df054587b84b81681f33d379317ef55f1f1a204e1768bfaa93008906dee4ecf0f9762c6c7c8da2cb7b786404ab10b801e37c0cf339ac90a650470dafd98a92d32492d8e6c309410fe4134c961c1180f605b60d82cc44761fda47dbf1fbd16d63d3cc63c47a5bd8a9abb96c7e2a4c0a70f20db1eb4271009ab625fb30fa48a9926df0856e6db7a3d7515320e435c64dbe898e8e90529792a6fef1185464285753a1fcb91d7eac1f5e3c2469156f05a1d53e3e0be0239f08cb8201a5a53491bf186bcbbcb6f271e7f446004ef9d531cd242d718fdd5307257eca94fd81f0a8d5ae728f30be22441c2dce6098f7e2b98ffd6a441f0809b7759355d69a8becd3c2c7bd9ba83579d51ce23f95bb6beca79be18e0258d5bc15cf3c7)
  (all1 l333_28 (all1 x333_5 all0)) 651 (by decide +kernel)
def s333_7 : St := eval% sharedState 0x70a1c3b871e01870e15c38e01c3060ae20000c10205f00000811e3c070e1c408e1e03870e20860c01c386 0x20000000000000000000000000000000000000000008000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_7 : ExclT d333 s333_7 := search_sound d333_right (eval% searchData d333 s333_7 472 0x2835e6a23c4d786dcb401576ef5f9051fd4a6681f44381a3f31514cd805f434dd32076db5fe42df56aebfc966f0ce0e6662ca6faa6761fd7c6bf61a9d210daf1c75b3198f1f14c7227fb215f2d6c23240d2e6ebb72ef7b1a7934e4dbd18e377bd3f77452cdecffb8360906e81218680e8e65d277900447289984f98405b0334898f9c40373108d805c73fa364459157443c91e0a74ce545c10dc6d2d42d0c4f55c343a5461e8e58a7155a5d653ac25b94645ad14ae11234df9531297671ac9e0372f1b4e60262c79fa8793a05445b522fb1b1b8ef71f4c5fabfb3e8f250c19b0042bf2330c4e146eb4823b197ea3685f7d7a227bf628a1a846aeb2bcbe37733f0c1ff3f60d55f0c8ad84e5636fb5bca9353a1eb1f2e6f12bfffe27a6127c2addf1d68d3b267259c6f8425016c167b7188566d0fd5e0727a7be15349f03c4bc2e16be2535d390656f6cca412d92435f7a8d731ed8f3ca6ab80b9e9e4c9c82fe618e9582fb1fb0306da392fc9b3bdb0156d965b8cfc75835be16411398dc91b953755a71a11a8f7c4e2e5ff24e233b9004fe032e0bee975a9378049d593857a0156ff0bc0e4bd66b62f89f1f7e4f347fe0e4b0010b7b32ad4d4cc3f33394ddaa982a4cf154d09ddd326260901ca7bab0457232b38351e3a7c4ad22cad2785a1759a9bec927db360a3c760ff90484ec5cd6ffb66567abf635c91819325b3a969f0d36aac8ad1b4371e983806f78f6b63e54c36894608836d04e7bb48f41019f9f9bebe5f974da6dd7b9b735b7168120d16348f38c2bea8e3ef3fd851b46ef47740764c5497db48f70d2292ca773b5df6c56938c697280d7795c312745e85969d65b13d592ec42a7c83b701a1ed3e4fd74a159dbfed87e6f6235d3b600394ece64e9ad5854e042fdea5afcf0e21f7a8c7d830b3577d95dc4622c3fd050332361ad67f0ff63752e72fb709671f5bcdf1badce9a3708814591a4447ed75361fa3f22476aa26f8246418fc99803f253dc9ffd3673064eee9f79e29d990aa3972d4)
  (all1 l333_1 (all1 l333_2 (all1 l333_3 (all1 l333_4 (all1 l333_5 (all1 l333_6 all0)))))) 472 (by decide +kernel)
def s333_8 : St := eval% sharedState 0x70a1c3f8f1e03870e1fc38f01c3870be3c780e1c387f1a3c0811e3c070e1c408e1e03870e20860c01c387 0x8000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_8 : ExclT d333 s333_8 := search_sound d333_right (eval% searchData d333 s333_8 474 0x10d94b01b4f514b26fef846b43cbea2395fe116509707d6b0fde55a372d00aada8946b45f70f76b70d30e07505240f821b0dbd4b3f2b1cd40e59155422fce21321056c2d53ec10f612f7b69b26fc870efcaef944d33b1a76e487b5a1aea4d337ef88fb7e5a8aa355e7db78b14475d6112eea4a7160bab2e3737c9fac93af1b3ab4642cce817fa24b29991b9d7ecdea700e8f3983dfe2ba36e77d2301c2f611ca8bcc9b7bb4c37cf98bc514213b8ae865023cb8e674a37cf2bed4c7ee0b2039f57bbdaa18abbc1240e1dfb57b79748b054843c2efea570c447018fa546a759593bb715c089c3908b655fab1ad62123d0fd8a0e431810962c1eaaa9ef726e27d1a46e73053607feaef6455b3d5c0092c2998b31492b5d9bade829ebc9c1c1d4cfcd891290426df0183a1fb3fb69e29e59b283b8476ecce8627c934c046d161e7d0c89a81579bc809fa0377f999af76aea2e416fd634525c60382156fc9aeda8420c02db351065f4570776edd2bd98cf8891688528271f2fbb5d95e2f7223fe54e8a5b9009ced0a52dfea62fe022c67bdf6a43f1e45515a60cead42cd76056df7d69a18acce61a2950f86ba6ec0840fa4d9be96811aa7019cfeb880b20f141e8d005a23285944459b3cb049abe598193b6df47ba410e9a1cd6d07b38132036ef9457936dcaea447c462a67acbe8c81aa2e0acc549ce84bf331764a39f2ee9f19fd765ccbfd4910b9672c76e62dd69c3c028b0a1f2d28e23eabcd169d1be3712a744c3806d122b80573fc4b6efdee391c166e003feafb37a93da53c116f34cde1ba86fb9df9bb9c1e3b444522c477c6e6dade5a1d5a7242c5331dd37062ca31af74a6a0ba47d9972a42733693e2c0979282015efdd33df6d097cf78e93dc68b9371921ad1ecc3dc08ff6e27599c1dcb4cdd87517d29826ed7)
  (all1 x333_7 (all1 l333_7 (all1 l333_8 (all1 l333_9 (all1 l333_10 (all1 x333_4 (all1 x333_6 all0))))))) 474 (by decide +kernel)
def s333_9 : St := eval% sharedState 0x70a1c3f8f1e0387041dc38f00c3870b63c580e1c305f1204181060c070e1cc1820803830de34788018387 0x8000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_9 : ExclT d333 s333_9 := search_sound d333_right (eval% searchData d333 s333_9 727 0x9993309e012de4502505e9b2da4b176328ee0783202c958fe5e0f4c6605eb704cc389cd9b4a709bb6b9ba20074d0e3900dd403e158025409f8966c30260c37bb6a05cde4bb4fd5f138cd2962c46dc1307e3b63b04147d7f24c643d1569a3d5132fb73c7b0adadb18af81648f66b7d9484c74c9c99ce725b443c5cb9d047d169358beee2323f2937d7288c9793eaf47ecbad7faa334db0de3a8ccb929ba7bd3c6ae7adf48d0fcc3fe50f4f1d3865ade95cd97202347f778922c6df84a470364299de000d99512c3f42e3f85e2d47e2ada775d31e3e27c625bda3acac031d30151e25d31eb33ffac60d0037b719f6b8332ce6b7c868b9e61b816b2341626ed210fe69f1eadfff8044b2d54f8b7a23e03f2f7b720deeb348bb1934088289ea85c1ee4708573b65dece5c8884e0cfa36bf9f8907eda6688c5a9f8bd9372b4247a66e2988c07a317af32332af998a752a3702bb30234b7d0a7a6d5b60df4f34e60725be87827d2fdadb691340e80c1d5c8f5a8980ff5a1caccd3ce98b6ac8ace22ede6ae26b82d1c65660b6cc675622545126c88374ce16b58781e6f76b336a6f796de22f0c2fbceff253b50fbab3ab272a54d094ae3f06a25e7ed9eebccde67bc249f24b038c17c121a7b90f80833bc64dd6a5b2a3d150c26b3e5a30e5bce6f46691ff7755de05c978a78306be6961ed7ff4566dce15ff7b4a3c1aeb0c1bebde557e80f99eb5e0a1d3d52cbb0ad1d29a1630d416ad48f580f3939cdad756d1a7c45c2f3467375cea2021365e4735f85e49354fbb8a916877a3ab3c486a0ae639158ee55150e66c81fea1d1aaf501648a6a068ba659ace1c43eaaac5f74fbb8b4a9a3a09f91dc937bdc05ec82532f9756a00cd2d4ef39bddcb1c51e3041de19fd9889ffc2dfe507cd5703d2b93c24e2d02399b62fd32850a6ccd162806d67d2c4afaa7dda93a565fccbdcb5dd97312e4b2a43e99800f8674a64cef762f9400b0e7c11dfff991bb675b0d6a468a767a0de5e79736c52b5b857fb17ef54168cf409cfee3de078e9679e51bb86eaf62bfecb12c5e1659dbac2950517a44eec37ace0c12da1dc782fd972465aa154e636e673b8c45ac121ad72707fae90728261b0afbaaf2ebb68336124e06ff2b19db25f439f1177e1dcf11a19ae8b5cccaeb4ab10e6d9164ed926bd5ada0edb84d67e0789fbb2d2171a7b77d1c506e0ae45bab5914284fd00cb3cf46c7476a2c84c7d1a746e686b3945c551ce263d3add58127fd3be452f176159bb7564619461aa08d2908bf5082e9dbeddcec37d954e8545d8ab50dc131e73cabededa4d0113ec2cebf871162725abae1972d9dfef74b20e9ae0ac1dd4563192a8e7a7df642ad8ae384c24230f4543145d6700dd1822c65d779c688efed18384133e6ee69f47f6b210ab82f31dda8a7dee7acef118822a1e858e1fdca1d29913c731256ce5e4d0c5e3068b6eb2b76caf16b93a35c9caf6d15d9a0000acc67414e4f7ff0d975a07805716f11c9857aeb51898b6e35afab8f18fad59581645ff3eddf7d21596fefadaf6f15837e15b446ffcd82579e58ef7)
  (all1 l333_32 (all1 l333_33 (all1 l333_34 all0))) 727 (by decide +kernel)
def s333_10 : St := eval% sharedState 0x70a1c3f8f1e0387041fc38f01c3870b63c580e1c387f1a3c181060c070e1cc1820803870fe3478801c387 0x8000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_10 : ExclT d333 s333_10 := search_sound d333_right (eval% searchData d333 s333_10 587 0x24c0060043c3181c6417a442a03a07a141f2e9abb5f42f12a12688a322af29b1e585945a2acf0464dc0da9b845d8df207877dccf203ff6a8e47e70f5ce66d83d30ea3510dafa78bdc7e4f601f8cdddea60b13c57356d12b37ef6d244d0aeed929f6bae6cd873cce9e105ecb7a5207a0594b475ddb9f5b7621e19fd3ba0948cddb037309051334e70d0763b5d99026fac675804f01c9c154b7b038371b479e5af85bc3b4dab4276b9a34503c685bd3e28e3db30242abd505bb5ffab76e6a63e71f0e294b9b5759904beaf2ebcd20b11586db573a91502da4663e046bc52d5439d2143691292f68eec89fd6830b7ed47ed67c047a86954dec23084a56de7b3adf55aa7e7bddb0eccae138eb189534ffcd4c2daa2cb2dfa2d59d058ba416fe203441aeac859b84426c4ac4c67728b03d2048524608c8678b2f316d83768627a95d53883c9c0f032e6be2aee67e3f8f0d6a657d1011fe20bc6c3875bccd446e11f0557d7243de1900d4f2cb2aa13e134a150f1a1cc49d0552af63a6737e45b740412c532974842a25ef25e7f7dc3024d0bce1fb9a3d812ad1f4f59ab947aaa9903760f0b267ebd56d1c4846f2d1800e110924307a8cd87d82bbb2c6bc224e92c91d9309bee874cc91a3eeef3bb5823a6028028e743b2f6eedd872b277f7348c544db48f43cc754027a2d0348352cbd4b38ed4a0f9997614678ab785a6aa9e63dc6ecc40330ed642687c02c75650448e0d4b795e819b641360f9b44f4c12e8ccc08b4ec97049572998ed1f9195d874711f756f4c5c237a92fa22bf2510a35edd8d26606b13cb3c16d281d51965faa99172be2dec7e4a126fdf4b8d4da0410e29e2a3680834ccf65ba919e3aed68a5c2d006e28855ac2c6dbb0b03d8eb52b5c70dca3fed2a3615975e3c550be49b445cc425ac4493c54d61159764abd3ce2c1e8635aac4361cfa3ec8750ddf861d2070a488ddf6c03ed88f35ffb17d77dbb2d758d600923f5b96f6bf04563a4e83431342f5fab156d75f03faebcd30a195565d75d0faea950a2600ba16e8150ebb610d42267dc1f679489e8e31918fd31e1c57abe1686085ced417f670c1e10f4245b118fe65df07608145d53f39d6779bd38772ed9ec77c5c38d09d74d2ece1d19987d587fe788b0fb0c7)
  (all1 l333_31 (all1 x333_9 all0)) 587 (by decide +kernel)
def s333_11 : St := eval% sharedState 0x70a1c3f8d1e0387041fc30f0143870b63c580e14387f1a3c081023c070e1c40821003870fe3460c01c387 0x200000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_11 : ExclT d333 s333_11 := search_sound d333_right (eval% searchData d333 s333_11 802 0x44e46778e798f9205fc35eb596013a72a201c5a05cab041b3a89f808d4cd79bddb4156333f61e831add22235d52d03e90c3cfc130e984e41f229164b2dd1c05906842d2ebfcc4a2be34120d1bd486ca42664abea530e870d61732bbc8c90d812bedc9b0bba99637a8ded425939ab175f4d9e715c13dba1cdc8076885f51b1113fa2901c399ddc66f51646e67abe5f7a731c0a54d2537523289b8a816292aa9d494fa6be22d8defc40e57ebc31f86e3926dabc5265c7c399cf9a34d96cd2bd39b0e7180a23d637dbee0399ea69ff549d9dee19d63a0cbdcd2f6eb56bacd05d8775e8b0606841b18864e0ffc857de5dbd1ac04ac6852925308a976ffb6a35c8194da010c620c934418e0696eb2ddab9e84f05aa6f7dbbe88971d13ef2a20d1a0a5460fae4d1e99994ccecdd0057126323946c9454704ae81e12fbae410817b96a2d9408119c3e7b319aa2ba02117a7bbcdf517b8cd29d873a14685d00232da5c7c16ebc143c92fe0f0f4b70e1c43f9a2e1619852ddec0cdfcb9a82f7c29d9ba56c4a2a0cf1f934cda9b94eedf46e6dde78fbb79a0755ec97ada795777933f6910cba077908f84dd31cb6c3a598bdcc04eb6359c5e64fa5f49c16a3692b253581d95e8e4f27c37900f98db43dc9bd46afa88d3e0555c40ceaf0a852b96623003f780f2391a7863206831fed31e6b49801f23bda7a166bb14af583f364372bc2676833f2cbca41ab106117c7fbdc49d1d1012a0c579be8f50e4dc74201bba3c8ec14e01e4b68ec3e464a5c0ad80d603034be695be4e43952a9514e1ee76c592c67094003e84d7055f3aacfe1ab770a9e7da542ae04505cbcc3be30b8d4c5ab354b0b56dcb9179778611f0ab5c9eaf7bab2e5ad4b3017f14c3b3be10db23ec69d86626cade8caf6a794298f2c0bb51e482a069b5b14c97025b5ad1e240873576fa5def074b4c7d33b23ac1839100241787085c859d6b50b0228bc095c5808c0d2ad5bdf8a7aaaeb1a38d9acbc258758976b48c8a2d91964f1393770594c0c259fc3023ee8a4fa3e08cf548244033622eba89c3f67b63f5dd04b19e846b71443efabeaefe00a77e74421cb32a503fe66f2b31fbcfaac9a9ecf4bbfb2be97607860b25d3735574a9f6e90ac9c7ea4dcd57b9c85fb561250a571b3cedfabb5e55eab667fe0220c5860e507ccbc9dbe63a6448ee09a07275482ef265c0874d1666f6099134225232a0799bb2ccf431e1627c77ee070a49a1ccd3bd7d9002afe12b7d4a9e14fa61c78d901f5c9ffa3c5a992831b351c47d9f654eb012660d12ad43a270332b5ded9e4067a59e0eda1fdca62f4df78a02c67d6fc73006809c8c15d9869018367ee1711fc11593bfc4e19c6cf903b8b9fc596012905b82298ca2cf80ab43a0858b70066af0ebfbaa003c4816fba7e98bd66fedfaa1da2fbada77e45e797933df66e8e76826eeb5b8c2772f622f9a79486c756d1db1c52d62bca6af87aaebbeeb12d86f11004d4397e2122fc1964c52717ad57cab0137978dc9a0b5e8163e0028d35c01ed2d20c4b1f824f8ade311cd0f091a7aeac021c9b88d0f21)
  (all1 l333_35 all0) 802 (by decide +kernel)

def s333_12 : St := eval% sharedState 0x1020439811e00810410c10f01438408610400e14200f10200811e3c00000441041000810de3060c004104 0x400000000000000010000000000000000000000000004010000000000000000000100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_12 : ExclT d333 s333_12 := search_sound d333_right (eval% searchData d333 s333_12 514 0x2debabb80eac2117fa4b7f8f898828a8910e009a20049fe0aae4fd87e27fcc9750b3efdee9c965be564023c9ae6526d48f561c27530e370a4bae952271942b6219780361b663062a37e2a9adbee6381203687c2c81cc493e20202375af16f897b7113a8c68089d740a543c31d756b2eb7a9b439da71ee3f6bba41220621e1c658d7f05fe91f5ed21ba6f5b65fb424abcf90bc94a792ec1b7696014218b4a55ce037d04aba6ec92c37d843d49744b0e1b5a5669c62398384879813dc2ea93ad2f8a940d829fde4afeb3e251ee61719590205650b648d764640ecdc031fb39bff8ed4d4e0b52c2740dd68bffef65cf2980703e6f2dcf795db5f178f3cef53870e9aa5280f4bd8e384a7f9b6f1733ff0d9bf2dd13a4dc91c2fcf165274a11ee54e71ff0afa8547633ce4b249b070fa5893fad52f7cafc2dcc8129418694b1ed730a87fef7300bd29419d76e49f88d7d07f751f45971a7ce8dc5221e324d5a33762a55d0dc666369ad9beed26e04a3cc47af1812a57a6903513507323255535ad2147722f947ec58b5a2db13da93e9ee5d05caf5f8468504da99936f47a80fd5277e15d97f37224dd2ad2914b5a6a843453594e34f8fa5840ee786dc83447967aaab5312c0cf69a475a9c1f471123e8eafa0262e4bde24e971418602cc21897f86b8028026b23220208871b1a14f010d4f83ad5dab55e2fe68ab910b795f7fdeae6dd90c3933b456fae6275e6322c76044575e2039c00223bf944739243ded57afffbe1b81ab6ec42e3afead53509a0490ae801b08286f9c0296e9ed416b2513517b6186f5fba65c0f48c6c3c9548a43b1acd079cd6e18168ca459b933fea371c86f7e996f17ab555cf4a0779dc18dd958c7556b2786b9ee7ba663a60e20cf8609365faf1996edf8f502d81839df51a4f7a83cb602d67fc1bd6a67b62fa9bdd4ce18951c2695d76bb4ac63e9020469f5d050bfc2c4e9717a1354fa0596044a5b3eed233e54f67f8d0807d9fd8c9f859b92cc236aa382acec9a24804511d98ea0f0f1d33e7a69494d041de603cc9d274317e56a268ec669192dcfc39b2c11a06c708524e72cfec57ebff4ddedb37479893201c879d9b926d04a2ee4ef13051603888667d18944305c800c91dc32593cece68dc44442cf7c04916ab086f6822c3d9bc2067a1b2b948932781e96f06f765483792de9be105dd926432b5854d)
  (all1 l333_36 (all1 l333_37 (all1 l333_38 all0))) 514 (by decide +kernel)
def s333_13 : St := eval% sharedState 0x102043d8d1e00810413c10f01438408630480e14200f1a3c0811e3c01021c41041000810fe3060c004104 0x400000000000000000000000000000000000000000000010000000000000000000100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_13 : ExclT d333 s333_13 := search_sound d333_right (eval% searchData d333 s333_13 621 0x19c6d13d4e32805a927b57c2f8032f0839e4141a836cc5eaeeb4003e283503153e009e7a0bf420e0fc549cd134013b6a5f1bc9c7c35f121c686858ff29cde21ce5af1b91c61ba303faa06fd0333a22f661c3c6306f91540c0ab9144c71a5555edfe3ac887dac8477a6cf0e1c34ecf34d9345338f62dc83167619abf4f697f83e09416a5000fb88e6ca092cfd9c9f18a403bd00ec0bfc382d66bee86e88deded75ec1ad4379305bbb726bacf301718c0adc9831ffbc9e5a505ee4230f0b879095246bef4c0a8bf2cb98ccc421ebac2b04b5c749bb9cebc8cbe9d34f0ecb3098b3b9870007f9eabd1b3096313de20f7ec8f2bbe0745a774f1482027c0da48b89c5baec1c9df90df00d71f026b7d98cc5b7f3ad8cb34d56cab49548afbab3be63016af3628b4ce5646ce4820d07f0ef2e337d55c01a711e4793e5743e4c8c7d5953eca6f67109c553ea1939f8205caa32f7205fbc24e22dc8828f4a9be5b716bcf744119c2d2b5d7594856100dd4f91401b268edbef4bcc6c730cdc1fcec197cc94f10206cb34f37ce9182a1c39deec2e454cc0b0ce666ef50e004e29471d4bab34ade3e099d0527e1627fba22c2d38b9a07b1d04ed107c7063d06994a2d3a9196965c484ca1f495c359cc47c86aae243e559441e5a55f850d5642380623f4d675304d57e0925d0b08836d8496b5692090148c66f15974e3fc418b321afa3a7296b02263860d90c0f0b4ebf358bf622172d0d4e58f03af00144be553d7ab23b3cf9a36ee2302ae8ab5f154400a2d0c3b0a5956f0c6a5b417d022f62f485155f9ce7619628bdc36e0a504780de41e128061c874211c94287c5310a9acf7b6fb43ac59df651c39f38a7036734db103373a88805ae69c1ca6d957e91e9ce26a122e5c5445914b597d05d8c868cc09d92b711ec7df7dc5ca16094baaa5cca957fe1359feafde03a1cc84252025ec3da0a6d09b59e58e36bf208aadd74e6734d3cc87ea8da0098d87c8b998b3755901ad3372ac610f589843155fd43c773c5476c9400d93a1e9eb19ebb270e5417f7afdb13afba9a5b5e96583a383a8215cc94a226d2959325b729d4ea7b1dbcb8cd8e3b3ea17a66bbc0a6aeb22f9786d815d0295012a93d227e6b8977c7430a4fe7953d1dbd62d3c58e9e1e3d9570d88fb862caf2090bf9a69ddea5536b39f61c96d9575e7691d962ec328a33287cf2a78790426c69f3b68d48ee94ff96fbb0755bd8e4400242ebb7165ad7ae562ee3cee706100a7c184cef2bf246f4235c6f48f2863da3c916a66d29645d03e022b88a02a43199c5870d3e8688f7297374917d297ec5e08fe0e2a3afb8ac454f9df18e502238f235a08d0844cf0c42f6b406dc5bdcb99cd30743f7e4badd17c1fe50c2fb5eb890dca4f507edfa2e8f1eada5ad5252dfc05450c536090cbe40a5b01825b26f387f1d53ea9b169ad37f3e7)
  (all1 x333_12 (all1 l333_39 (all1 l333_40 (all1 l333_41 (all1 l333_42 (all1 l333_43 (all1 l333_44 all0))))))) 621 (by decide +kernel)
def s333_14 : St := eval% sharedState 0x70a1c3f8d1e0385041fc10f0143850b634580e14387f1a3c78d1e3c01021ec5841600810fe3478f004104 0x100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_14 : ExclT d333 s333_14 := search_sound d333_right (eval% searchData d333 s333_14 705 0x88cce88f60d904d79c894ea5928d145c104f02e3c5c65a8bb26a47b6073758729f478c5e2947ff9e53091a23e3edee4939e83685f61957b98f715b2a97b0164d2dfada9b634a95e287e235ce391078beadbb0173d236ea5da50bf04b6f00fd9f784e40d3977d9a11d6c8002ab4c46551f4a6152b09bea48dc75dbfbf0ed99a86b4001ec6d4ad1e11e2d374d373a358268e2d7f0a43f32b987621c1203c695553a0b42c7996429e6ef54b1d3c36cc3b112ed484e8c6ead2909ca6e47d5a7c9768debddf5224cdb96c70ccba71c126d5dee59d7f29441de51a52814083418f4f529665d4288ccda58fe2cc3a392e5db2c074fac7b2b8824b942e9f19e14dac8b7cfadc39553f1e62af7a9c67e001daadd761dbf609e61838fbcd0107193061f34767d50b7d8a0dff8e486d448b6f49e5eaa3886c47034abe7674b788f438c563464075d96c46b9e860cfcd82b64cfd83def32e6642927ac24a5fa12b93f61cc2f7adbde37fbc72c6aab8d78831ea6acd90bb434a294cf352e7777de8b53e7cd509971f2e8e04a0ddca5c9bef66d76c4b6b1fbeb2bfc7ad4f6707668bdb76a82e72fca1f6b9733085ce77d5ae530145240d2968b95310edcc4b16b1acba62255675438da1c0a4fa1c7a0feacb5aab19e240bd631915576d06a8cf63b229c9b64bc205afac4c86891852b27165092ebd2fc59708590cbca454c5fc9891f8299cfeb853b0e830d5c1b32ae8a92d6c8d25bb8b9dd473e45c7c657aad50c1bfd2d39a99d02d400db28ea6e3419a97471a5f9d6343b87e7b074a2437305b118c1cbcd4a256c5a3ad63dff8f39d974c9435564fb9a8a3464f4ed73e424e0e1c69261dfd4807bb0ffacdcbce50c281e88adbe60293c6eddbaf9b2e5a49a4cc417f0f719e69dfbb90f86f62044aef5fdf49b152b3e20df247510ad9075d9f1db67e6782f7ebdf2e0802f7521454fd04e52173389c95643a35c101d18ce02e8d69af356486acf96505c669e410becdf28df1cbf1215fbd3a3b5722157a2f42e4fe11404be98262c0a0dd1d07b1fc8d3514844b73fa1a3c678c5c8fb96939b42f0fddc1bd1a80a79623a370e846ac3d1a5033b90e978cf0019f955dda4c06ee7e9975283e7ca08021b07ffd0e3d4e46ee301f0f51fd69a66038cd1c54c310647e2da9799957d7ad42bf734346a187f0b9534c3aeeaba4de938f1046c4ddd09ff1835c0a556c81d52c7dde9ee416ff483ff45441779ab0328914950b49febc0149e31862edd3b1ac7f27095f14a7eeebace0426d9b6097e0c64fd124471615571a72446445158433f5bbb08c760e822edbfe4b7902a97ad5fd67cb6e37def73b74b10b159ceedc1835f5250878e0674e815181b632fe61722a5b67433c5c1700d61b3baa4a0f9e281528e536559007460d860be50b7e0173b9bfd7bd4fb78dadbdc7)
  (all1 x333_13 all0) 705 (by decide +kernel)
def s333_15 : St := eval% sharedState 0x70a1c3f8d1e0385041fc10f0143850b634580e14387f1a3c0001e3c070a1c00841402820be3070e01c287 0x8000000000000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_15 : ExclT d333 s333_15 := search_sound d333_right (eval% searchData d333 s333_15 105 0x868e3202dc62fb87eca7669d71192e75cfaf563d03079f140e69d7875a10fac2e75d2335eb118bbbf4e957b8742c93c74d1eba687c3abee0db8cbd9597e3f6e2c675fcf97338ac14053f81451882f55c0e2025344c307458919ccd2b43fa5496f30bcc5d4f51dbbae9c795786ee1820b8e3bf0db42398eed16885b45151c18a1f9c573b4550bd4c97476961a1e6dd284e37)
  all0 105 (by decide +kernel)
def s333_16 : St := eval% sharedState 0x70a143f8d1e03850417c10f0143850b614580e14387f123c081023c070a1c40001602820a20410c01c287 0x100000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_16 : ExclT d333 s333_16 := search_sound d333_right (eval% searchData d333 s333_16 2 0x2998)
  all0 2 (by decide +kernel)
def s333_17 : St := eval% sharedState 0x70a143f8d1e03810416c10f0143840b614480e14387f123c181063c070a1c41001602820a60420801c287 0x200000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_17 : ExclT d333 s333_17 := search_sound d333_right (eval% searchData d333 s333_17 47 0xeda373c2a1d0b2a3b8eb6a044de5a6997a6a0f381a020d576a40638a523fc0b8700831586512409d4c0d57f9db2e3791f3361d8fbb30e96ad5ac1150c8ac0df6836262f7)
  all0 47 (by decide +kernel)
def s333_18 : St := eval% sharedState 0x70a143f8d1e03810416410d0141040b614480e14387f123c789163c010206450416008003e3448f004082 0x2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_18 : ExclT d333 s333_18 := search_sound d333_right (eval% searchData d333 s333_18 37 0x452bc70204e813e48daa14831f4aed032372595cc55c224cc0aadd018c3dc457cdeaa68635b2504)
  (all1 l333_45 all0) 37 (by decide +kernel)
def s333_19 : St := eval% sharedState 0x70a143f8d1e03810416410d0141040b614480e14387f123c389163c05021c45041600820900000001c205 0x1000000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_19 : ExclT d333 s333_19 := search_sound d333_right (eval% searchData d333 s333_19 74 0x102a7a6fc7ca515693f4e8744206b2aef74eb0c3aa87d9e2a35cb81f5518abcde778bd6e8d2695532bf383c5ec1f10c6910afc9cb6f7bec3f7a68b5a748409586188611b16de734b6f033a5c8922672fcdb7de15148ac301309ae68bc177e4a6d1f1982288be8a6a83b7509a424237)
  all0 74 (by decide +kernel)
def s333_20 : St := eval% sharedState 0x60a143f8d0e03810416410d0141040b614480e14383e123c189163805021c45041600820882040801c205 0x800000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_20 : ExclT d333 s333_20 := search_sound d333_right (eval% searchData d333 s333_20 646 0xa1697b09a54d058cff0700087d10400bd4544bc91b793ef4950da360d3300ae30b6f6d3c15d58100e05d05f90cca0edf48f246bd57a579e5e69974938ea8623654b1c76c0d87694003657591e55a98cd8d7dc2feb5f42753d86c2d1fec4be5bc333a171b6982c4cbe4d2666d8e5621c33e65d610e737da60ec0fe44a22e574c29524a7b5a38dae82bd234ca41feb72224cb7898a5a88a244e1fbbfe2cfa58bcb956144ac8522bfc31ff26bede2e84c9ada7be154bd017fdb00d51a68c4de00629f765c0df72035624fde43aa6243b116b5857d6a05aad73ce3443c548171a7a15ffbcda616dc397dbe6a90562f4f309f67e9b62170ad3cd2985c218802bb83a8373a8a36d7c13f319f3d5f9e7bbd676455a15638a4398c24a08025a786a2b0f27c8f2d062e2fb4ae49801a78ee8e68dbd756510122eb1528e21d86fb63d4bdc570902e5049936e6f549d11a51d478d44f2f6f4b76a941057dd345ba43ea69ad9c87d4c1d4d254483a7c2d416fac2a2f2d74d94a2fe7a79187973b38c2fcc31a4d8ae31dd03c4c6b5ef630bd4b65cab8d1d3a79c9d3d4510cc859d978dcd7921170960ba18031ed119bfcb6afbb26caf022df544b32941c3bd090d02b98c80c109a795bf91a41e4ff0d9a4a544fb0c89608785a72a085a9f22be1c5e9b244733bde655cbe168cb7661617bfeb107ba1e51b3d1e9152faa702a5dd19860c75128a9e105c7126cd881307dac810eeeb422547ac59cbffe8e43451dc7d9d0811562caab3f2ab39305cbed3215e0f047417e98a027c5890a2fbeef6c8c8385bd432b4f3c12e4842956bab2acba3f00aed1bd8139ccb3e0aaae1d6990fa54b61274a03fa829396b5e15453f7bdbe15833e5ea1ba95da899afcc54e03843a0d641916b8ff9a04ebf6238523c02b42aad49443d541988562d13205fd69826498a875259a80417bc9a59393ef57abbc26d14aee5a0c5b20cd8c0d7e5ab253aea4590213e2b93da9649e65542f9edcaf2cd16484c66dce8540eb7f621ed4b1b556e45fd86298128b7482a6ba9e976f31b930ba560eadfe99d62d87fbb70d4c0e69e3b2a0de4ee0ea734306837b19cf8310381c93bb86f7298e196705e800c586d3f937a11d84b36471d68681351683e248042232db71a5554b68333722096c499a906ad07f2f58441f78eda470bfc59f72e3fc0d9892b01b39f487a67f769354708df9715f6692030ec52ec6158134945a22cc1bbe16ff143fe4883e18e0dc90d3c84319c082db5797312cff229f602f27920bae3af3e36151e11b679255c0f3e119758112aeb07264d5bafcb835978d657ecb3c1dfb88d2eded703dd30ca7cfea200b09b4e9ff35b5d05240798af708cbf1c0ca5c7ac4f3486e60acd4e5d596e7a8ba829d7b563d40be0d9ef45daba896c5c83ebb32bae963a6fdb0ecaf7a51bf9a46fc87400f653c2ff362567d3a4ec6290dbe406f65994ba177eaf70c94de2529096b65920c706775e83837311de45cd07dd8f340c95b750a8aefa63edb476aae28ef8d455962ef08e8a487bd8b9cefb23c8e04606957)
  (all1 l333_46 (all1 l333_47 (all1 l333_48 (all1 l333_49 all0)))) 646 (by decide +kernel)

def s333_21 : St := eval% sharedState 0x200041e850e01810412410400410401614480e14280c103c081043805021c41041600820841040001c205 0x10000000000000000000000000000000000000000000000000000000410400000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_21 : ExclT d333 s333_21 := search_sound d333_right (eval% searchData d333 s333_21 575 0xbc47b831ca1e5d83e0722e54ef741eeca25846fac8859e175e9c61dd57692b758540dc50b872b90194f59d73435a08b17ae55c2977e22417807878404d118eae5b73e6f2d0f11d78c5b53f8773f158d86d997069484e74c3f20e1ad104c8e738b8b085f359ca0027570d9e6d8d20373d0eacec5a579ec6ef40ba9f25eef4d71581a3b3aed5bc9120495b40210e1016f03dd7da1bd1f2ab7a6f0bf970d206e832a61209f8cedd350b0fb2835adaaf126fdd78cb576a21bb6b3c37e0b3a0d431db7069debc69b1d8726f1beeaae6b2ea857ccebf3040d8675b1b27113fbccdb684d49f7d01d26e533dbd3b40d450a863ad5aca0235b905388df9dbdfe2bcec1a3b9b6f74134a343c3c4c818bd769e6ac82e6984a97fde23a1b1d58c75c0cf6bdbf05f20f2d36c24e72bbda1b8c01ca7562b534280d2587e876bfab184707142de07ba339e2ad10731e8a01192b1301b82919fc383e53c6eff570cebda439aa1821286e1eedfab628d6c22a82c830082187c3412f8a91ccd9bd83d68e75dc37e34b615ed6452d3c6d8002065acb404242f36ffb34321dac7c7fbdcfeaa6758594383bc2a018632d79844523da9b7fd70ef7207a15e6cf32e67aad12da81e92f2df15cef41e003affe3e8c821a939a1e3e0c4df2c0b6a555393536ca7351f8714051d95e419e1fe0fb33299bbda0898d5236dec0e34641fae9f5e31e0fdf89be28f661df0419ef1c0bd2e3ec59c92a9aa3984070c41133cbf8758884ec8b015da0c5e8308f2529c533a923d162ea59f0cff8c4599e8a13e37dcb671e8f9f0a942d872a927501fa1658614935058c0da15550f8625913ff946b49409fc2c4a7e453a012abdf1da409b15fbb3527f9b70bbc415844c704ecd355c8ca7a030d8d75c4bb02d65d89955215aee30da6941a620b5e11feacbac47b95eac78d597624cae7bc4fa11da510d86aa2a8f64cecff610fae694dd657c0b816ef5b7d053fe4501d0dc331d602d1956ac972c38cfef730c1cb2def9c9d39493e8d2f119250fb748ae221772b7da413dc9e247e8a8202c808ffb2e8e050ac6a80c511cc9ac756efe3f1d53a29e5b78725214137a07774324024c8d4f4ba5eadf8a05604f8adc3fe4cada70de212d2a98ff4eec848dbdc76cc032e28d856274e81d770298876a6cb0492ffc224b2974e580f57051cb90b5d56b1c31bac6086c841d3687a3e4d7da5cceadcc47eece065b19d907fed55325def82a074efff4bd59b960205a1359bd0ed5d6de1f495f25863fdb2f5767e483eabbcb62326e5fc1215814699cd4f9fb78fa00737b4e2aa42ed621b3815167238ecf9c0aa566c11ebf0387775d1bdfc588820584ca8f2d3eb0096c558b99f5ea7fc8809dfd5431290ddcc306992fd19de5ea3a24d6c3d0e77948edff46d)
  (all1 l333_50 all0) 575 (by decide +kernel)
def s333_22 : St := eval% sharedState 0x608143f8d0e03810416410501410403614480e14383c123c181143805021c41041600820861040801c205 0x10000000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x333_22 : ExclT d333 s333_22 := search_sound d333_right (eval% searchData d333 s333_22 546 0x3343d3167d381db178bde163e3deaf022dcc01a453da62b113f64d7d5c729dea560cd1873aa7d861e481e2e4fd46a671169e3967910054f49c8e22569e368aa3ca2a97427694ffe0ab79242e86b9926c8d28dbebf08422e1e2bc342a9f04d9c52c2a6caf2ebe73850afcc0fffb9dc5d59eb0355a4839497035b783ab9dc1525a4c8f11b2db62757a5e4132d7d39760863af29eb7cf3a26b9cd1dacab44d8db8336fc1e4f6dea08d5f1288d559bd43b9c6db4e12e6363a9c7b051d0533699c160746fc5a4cb023e6f57102b0c7b280181b381bd608717ba8956fc0b155d2bfc71d30a6b60a53e9dc249f7a8f7beb4fff3e27a0b6b62a357617284dc9e0b6f059ece37d3e9bc6305804891adee04231333555f20294fa0e9c4ffde1b70ba86dd224f0a00da06dbd06d06e9d85680fe92164eac425603934099aa8f782925a330343934ba68f94b99f2e478c76f07bde7ec2ec13ef58b5e9f3dcbc3e7314832196e16df681d78fca63834d69be1628aa6aa901b9c14b387be01c00082a4c51b5582f59dc27caf365d7ad40f8d53b1347d3d57867617ff4147eb630c6e98f7020d46338f3d724fa2aeb2bd9d6808bae973f6d796ad7b4ed20705b093daafd37f261255c59f8bfbe4254ba54477908eb2f0d024615b31e0efd77ffc02e6eeae7d59da6f660bde007f8cdedb611451f0acca7b63970d1f05cfb4f7d2d5522e73b35b3f340ee6084471d064888c0a885072a0e3cceb8c1b8701224878970eead10a781bf946abf65044566594d0561429f45ac0ffa5bdecf9a94ea68b7df4b2cb9286963474508b79bd59c3fd2825cca28eb60ca9418cdfafffccbc1fc91716c331e54210e29e07183c78c957f20bdd8173f58338e9abbfbb7963641f3180f1a34ec50ba67111acb29f6ce859771e2c2e6a2261245c97d0f9dac2d09152ba215ddd7fd3ee96c65d3d88b02f18737420190b21c0685097d5370e30f4525778f765b7cf3301b472b177743570d13e3cd09bd7544191d8ce94aee740a1cc1ef186d7a22f0c6b2f1480c9cb9c5bb0731ecce8513b084635cf310132bd86b87564330cf32e096e06d223550273c751ce6dea8615b36fb5b9bafcfc850aee70d7cedffa4a338bb911d8a48d82f9782a5cd8b2caff9976001c9704c8fa5616145c4febf972cec2774a3b147ed4cd548007b06a2f8ff63b741320b0fefd4f9901e5cc54e8a49cbec221151dbf5c944a75c8d28649cba8b7753afd26ef8f80a65a2a0bebd8bf2951208891b7)
  (all1 x333_21 all0) 546 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem r333_12 : EmptyT 3 0x608143f8d0e03800416410101410003214480e14383c123c789103805021e45041600820862448f01c205 :=
  all_end d333_right ⟨rfl,rfl,rfl⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem r333_11 : EmptyT 3 0x608143f8d0e03810416410501410403614480e14383c123c789143805021e45041600820863448f01c205 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 40) (by decide +kernel) (by decide)
    (by decide +kernel) x333_22 (by decide +kernel) r333_12
set_option maxRecDepth 100000 in
theorem r333_10 : EmptyT 3 0x60a143f8d0e03810416410d0141040b614480e14383e123c789163805021e450416008208e3448f01c205 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 47) (by decide +kernel) (by decide)
    (by decide +kernel) x333_20 (by decide +kernel) r333_11
set_option maxRecDepth 100000 in
theorem r333_9 : EmptyT 3 0x70a143f8d1e03810416410d0141040b614480e14387f123c789163c05021e450416008209e3448f01c205 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 48) (by decide +kernel) (by decide)
    (by decide +kernel) x333_19 (by decide +kernel) r333_10
set_option maxRecDepth 100000 in
theorem r333_8 : EmptyT 3 0x70a143f8d1e03810416410d0141040b614480e14387f123c789163c070a1e45041602820be3448f01c287 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 1) (by decide +kernel) (by decide)
    (by decide +kernel) x333_18 (by decide +kernel) r333_9
set_option maxRecDepth 100000 in
theorem r333_7 : EmptyT 3 0x70a143f8d1e03810416c10f0143840b614480e14387f123c7891e3c070a1e45041602820be3468f01c287 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 33) (by decide +kernel) (by decide)
    (by decide +kernel) x333_17 (by decide +kernel) r333_8
set_option maxRecDepth 100000 in
theorem r333_6 : EmptyT 3 0x70a143f8d1e03850417c10f0143850b614580e14387f123c78d1e3c070a1e45041602820be3478f01c287 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 32) (by decide +kernel) (by decide)
    (by decide +kernel) x333_16 (by decide +kernel) r333_7
set_option maxRecDepth 100000 in
theorem r333_5 : EmptyT 3 0x70a1c3f8d1e0385041fc10f0143850b634580e14387f1a3c78d1e3c070a1ec5841602820be3478f01c287 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 87) (by decide +kernel) (by decide)
    (by decide +kernel) x333_15 (by decide +kernel) r333_6
set_option maxRecDepth 100000 in
theorem r333_4 : EmptyT 3 0x70a1c3f8d1e0385041fc10f0143850b634580e14387f1a3c78d1e3c070e1ec5841603870fe3478f01c387 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 8) (by decide +kernel) (by decide)
    (by decide +kernel) x333_14 (by decide +kernel) r333_5
set_option maxRecDepth 100000 in
theorem r333_3 : EmptyT 3 0x70a1c3f8d1e0387041fc30f0143870b63c580e14387f1a3c78d1e3c070e1ec7861603870fe3478f01c387 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 81) (by decide +kernel) (by decide)
    (by decide +kernel) x333_11 (by decide +kernel) r333_4
set_option maxRecDepth 100000 in
theorem r333_2 : EmptyT 3 0x70a1c3f8f1e0387041fc38f01c3870b63c580e1c387f1a3c78d1e3c070e1ec78e1e03870fe3478f01c387 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 75) (by decide +kernel) (by decide)
    (by decide +kernel) x333_10 (by decide +kernel) r333_3
set_option maxRecDepth 100000 in
theorem r333_1 : EmptyT 3 0x70a1c3f8f1e03870e1fc38f01c3870be3c780e1c387f1a3c78f1e3c070e1ec78e1e03870fe3c78f01c387 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 39) (by decide +kernel) (by decide)
    (by decide +kernel) x333_8 (by decide +kernel) r333_2
set_option maxRecDepth 100000 in
theorem r333_0 : EmptyT 3 0x70e1c3f8f1e03870e1fc78f01c3870fe3c780e1c387f1e3c78f1e3c070e1fc78f1e03870fe3c78f01c387 :=
  all_step d333_right ⟨rfl,rfl,rfl⟩ (by decide) (n := 80) (by decide +kernel) (by decide)
    (by decide +kernel) x333_0 (by decide +kernel) r333_1
set_option maxRecDepth 100000 in
theorem excl333 : ExclT d333 (base d333) :=
  table_excl (D := d333) (p := 3) ⟨rfl,rfl,rfl⟩ (by decide +kernel) r333_0

theorem line333 : LineType (3,3,3) := fun _ _ _ H hA hB hC p q r =>
  line_claim d333_right excl333 H hA hB hC p q r
end OMA.S_g_gasca_maeztu_7.LineSeven

open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.LineSeven
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro A B C a0 b0 c0 signs P r d _ x y z L
  have H : CarrierNumbers (fun a b c => a*b*c = 1) (fun a b => b*P = a) A B C :=
    ⟨⟨x.1,y.1,z.1⟩,⟨x.2.1,y.2.1,z.2.1⟩,⟨x.2.2,y.2.2,z.2.2⟩⟩
  have plain := CarrierNumbers.plain H
  have l344 : LineType (3,4,4) := LineType.flip line333
  have l434 : LineType (4,3,4) := LineType.turn l344
  have l443 : LineType (4,4,3) := LineType.turn l434
  exact l443 A B C plain a0 b0 c0 signs.1 signs.2.1 signs.2.2
